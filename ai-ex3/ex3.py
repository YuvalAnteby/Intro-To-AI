# Use of AI
# Claude Opus 5.6 (Claude Code) wrote the original controller.
#   - Designed and implemented the learning (counts and prior beliefs), the graph of world states with its exact
#     finite-horizon solution, the value of learning, and the searches that extend the graph during the run.
#   - Adapted the weighted A* route search from my Assignment 2 controller, which was itself written with the help
#     of Claude Opus 5.5 (Claude Code) and OpenAI Codex.
#   - Wrote a separate proof of the properties the design relies on, and chose the constants below with local runs
#     on random problems made for this purpose, not on the problems of the course.
#   - Checked on random problems that only legal actions are chosen and that the time limit is kept.
# OpenAI Codex reviewed the controller and proof, fixed the time guard, graph solution reuse, search priorities
# and action ID checks, preserved integer reward subtraction, updated the proof and tested on synthetic problems.
# It also profiled synthetic runs and implemented and tested the early exploration rule for unsampled packages.
# No other online sources were used.

"""Hidden Island Logistics controller.

How it works:
  1. Learning (_Belief). Two consecutive states show which random checks the engine made and how they came out. The
     reliabilities of the trucks and ferries are estimated by the means of Beta distributions that start from the same
     general guess in every problem. The reward of a package is estimated from its deliveries; a package that was
     never delivered gets a guess from the others.
  2. Routes (_Model). A weighted A* finds cheap routes in a deterministic world in which every action costs its
     expected number of attempts, plus a penalty for the chance that a truck dies.
  3. Decisions (_Graph). The states and actions of all routes found so far form a graph. With the present estimates
     its best expected reward is computed exactly by backward induction over the steps left, including failures,
     drifts, deaths, the goal and a RESET. The controller takes the best action for the estimates and bonuses of
     the latest solution of this graph. While time is left, the graph grows where the best policy is likely
     to go: after deaths and drifts, and by trying every legal action.
  4. Exploring. _Cycles estimates how much one more reward sample would help future decisions. If the controller
     starts repeating deliveries while other packages are still unsampled, it gives those first samples a minimum
     bonus early in the run. The bonus only pays on delivery. Reliabilities are learned from the actions taken.
  5. Safety. Every returned action is checked against the legal actions of the state. If it is not legal, or anything
     fails, RESET (always legal) is returned. The searches have deadlines and share SAFETY of the time limit over the
     steps of the run, and after GUARD of it nothing new is searched.
"""

import heapq
import math
import re
import time
from collections import deque

import numpy as np

INF = float("inf")

# Actions use canonical decimal integers. The engine accepts at most 18 digits per argument, excluding the sign.
_OVERLONG_ARG = re.compile(r"[0-9]{19}")

RESET_STEPS = 5       # steps of a RESET (the rules of the assignment)
SAFETY = 0.20         # share of the time limit this controller plans to use
GUARD = 0.60          # after this share, stop searching and refresh estimates when a new solution is needed

# Prior beliefs (Beta distributions). They are general guesses, the same for every problem.
PRIOR_S = (3.0, 1.0)     # success of a truck: mean 0.75, worth 4 observations
PRIOR_D = (0.5, 14.5)    # death of a truck: mean 0.033, worth 15 observations
PRIOR_Q = (3.0, 1.0)     # success of a ferry: mean 0.75, worth 4 observations

# Five points and weights (Gauss-Hermite) that stand for a standard normal distribution
POINTS = np.array([-2.856970013872806, -1.355626179974266, 0.0, 1.355626179974266, 2.856970013872806])
WEIGHTS = np.array([0.011257411327721, 0.222075922005613, 0.533333333333332, 0.222075922005613, 0.011257411327721])

KAPPA = 4.0           # extra route cost (in steps) per expected truck death, for the route search only
CAREFUL = (10.0, 30.0)  # the same for careful routes, which take fewer risky moves
BETA = 0.35           # how much of the movement of the other packages the search heuristic adds
MAX_NODES = 120000    # states one route search may store

PRIOR_W = 0.25        # weight of the goal reward in the first guess of a package reward
PRIOR_CV = 2.0        # relative spread of the mean rewards of different packages
LIST_CV = 0.5         # relative spread inside one list of rewards, worth 3 observations

LEARN = 1.0           # weight of the value of learning
INIT_SHARE = 0.10     # share of the time for the routes of the constructor
ROUTE_SHARE = 0.03    # share of the time for one later search from the initial state
DEPTH = 200           # levels for which the cycle played now is solved separately
REBUILD = 20000       # actions of a graph that is built anew at the next search from the initial state
HOPE = 0.8            # value of an unplanned death, relative to the state before it, to guide the searches
REACH = 0.004         # states less likely than this are not searched
BATCH = 16            # states searched between two solutions
ROUNDS = 12           # rounds of searches after unplanned deaths in one step
KEEP = 40             # routes kept from the old graph
MAX_EDGES = 40000     # actions of a graph that is not extended any more
DEBUG = False         # raise the errors of the planner instead of a RESET (for tests)


# ------------------------------------------------------------------------------------ route search

class _Step:
    """One engine action of a route. before and after are world keys; tk is the acting truck (-1 for a SAIL);
    lethal tells whether the truck can die on it; pkg is the package it delivers (-1 if none); goal tells
    whether it delivers the last package; sail is (ferry, port) for a SAIL."""
    __slots__ = ("action", "before", "after", "tk", "lethal", "pkg", "goal", "sail")

    def __init__(self, action, before, after, tk, lethal=False, pkg=-1, goal=False, sail=None):
        self.action, self.before, self.after, self.tk = action, before, after, tk
        self.lethal, self.pkg, self.goal, self.sail = lethal, pkg, goal, sail


class _Model:
    """The public part of the problem with the current estimates, and the route search.

    A world key is a flat tuple: the place of every truck (a location, or n + f aboard ferry f), the port of
    every ferry, the place of every package (a location, n + t inside truck t, or -1 when delivered) and
    whether every truck is alive. Trucks, ferries and packages are numbered 0, 1, ... by sorted ID."""

    def __init__(self, game):
        n = self.n = int(game.locations)
        self.tids = sorted(game.truck_capacity)
        self.fids = sorted(game.ferry_ports)
        self.pids = sorted(game.package_weight)
        T, F, P = self.T, self.F, self.P = len(self.tids), len(self.fids), len(self.pids)
        self.FO, self.PO, self.AO = T, T + F, T + F + P
        self.tix = {t: i for i, t in enumerate(self.tids)}
        self.fix = {f: i for i, f in enumerate(self.fids)}
        self.pix = {p: i for i, p in enumerate(self.pids)}
        self.cap = [game.truck_capacity[t] for t in self.tids]
        self.w = [game.package_weight[p] for p in self.pids]
        self.goal = [int(game.package_goal[p]) for p in self.pids]
        self.fports = [tuple(sorted(int(x) for x in game.ferry_ports[f])) for f in self.fids]
        self.fcap = [int(game.ferry_capacity[f]) for f in self.fids]
        self.adj = [sorted(int(v) for v in game.neighbors.get(l, ())) for l in range(n)]

        # road distances and next hops
        rd = [[INF] * n for _ in range(n)]
        self.toward = []                    # toward[b][a]: the next location from a on a shortest road to b
        for b in range(n):
            dist, hop = rd[b], [-1] * n
            dist[b] = 0
            queue = deque([b])
            while queue:
                u = queue.popleft()
                for v in self.adj[u]:
                    if dist[v] == INF:
                        dist[v] = dist[u] + 1
                        hop[v] = u
                        queue.append(v)
            self.toward.append(hop)
        self.rd = rd
        self.rda = np.array(rd, dtype=float).reshape(n, n)
        self.comp = [min(v for v in range(n) if rd[l][v] < INF) for l in range(n)]    # the island of l

        # parts of the map joined by roads and ferries
        parent = list(range(n))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for a in range(n):
            parent[find(a)] = find(self.comp[a])
        for ports in self.fports:
            for x in ports[1:]:
                parent[find(ports[0])] = find(x)
        self.ucomp = [find(l) for l in range(n)]

        # can[t][p]: truck t can carry package p and starts in its part of the map (it never leaves that part)
        begin = [int(x[1][1]) for x in game.initial_state[0]]
        self.can = np.array([[self.cap[t] >= self.w[p] and self.ucomp[self.goal[p]] == self.ucomp[begin[t]]
                              for p in range(P)] for t in range(T)], dtype=bool).reshape(T, P)
        ports = sorted({x for ps in self.fports for x in ps})
        self.portlist = ports
        self.relay = frozenset({l for l in range(n) if len(self.adj[l]) >= 3} | set(ports))

    # -------------------------------------------------------------------------------- estimates

    def set_costs(self, s, d, q, kappa=KAPPA):
        """Set the cost of every action to its expected number of attempts under the estimates s, d, q (all in
        (0, 1)), plus kappa per expected death."""
        self.cact = [1.0 / x for x in s]
        self.kill = [y / (y + (1.0 - y) * x) for x, y in zip(s, d)]     # the chance that a move ends in death
        self.cdrive = [1.0 / (y + (1.0 - y) * x) + kappa * k for x, y, k in zip(s, d, self.kill)]
        # A failed SAIL lands on a uniform other choice. With 3 or more ports and a small q, aiming at a third
        # port reaches the wanted port more often than aiming at it.
        self.csail = []
        for f in range(self.F):
            k = len(self.fports[f])
            self.csail.append(1.0 / max(q[f], (1.0 - q[f]) / (k - 1) if k >= 3 else 0.0) if k >= 2 else INF)
        self._memo, self._rows = {}, {}
        self.dtk = [(self.cdrive[t], self.cact[t]) for t in range(self.T)]
        self.DT = [self._travel(k) for k in self.dtk]

    def _travel(self, k):
        """All-pairs travel costs over roads and ferries of a truck with move cost cd and handling cost ca. It
        ignores where the ferries are, so it is a lower bound of the route cost."""
        D = self._memo.get(k)
        if D is not None:
            return D
        cd, ca = k
        best = self.rda * cd
        ports = self.portlist
        if ports:
            ix = {l: i for i, l in enumerate(ports)}
            M = best[np.ix_(ports, ports)].copy()
            for f, ps in enumerate(self.fports):
                c = cd + self.csail[f] + ca
                for a in ps:
                    for b in ps:
                        if a != b and c < M[ix[a], ix[b]]:
                            M[ix[a], ix[b]] = c
            for i in range(len(ports)):
                M = np.minimum(M, M[:, i:i + 1] + M[i:i + 1, :])
            out = best[:, ports]                                    # to a port by road
            mid = np.min(out[:, :, None] + M[None, :, :], axis=1)   # to a port by road and ferries
            for i in range(len(ports)):
                best = np.minimum(best, mid[:, i:i + 1] + out[:, i][None, :])
        D = self._memo[k] = best.tolist()
        return D

    def dmin(self, trucks):
        """Travel costs in which every move costs the least it costs any of the trucks."""
        k = (min([self.cdrive[t] for t in trucks], default=INF), min([self.cact[t] for t in trucks], default=INF))
        if k[0] == INF:
            return k, [[0.0 if a == b else INF for b in range(self.n)] for a in range(self.n)]
        return k, self._travel(k)

    def row(self, t, tl, fport):
        """Travel costs of truck t from tl, its place in a key; fport is the port of its ferry if it is aboard."""
        if tl < self.n:
            return self.DT[t][tl]
        return self.arow(self.dtk[t], self.DT[t], self.cact[t], tl - self.n, fport)

    def arow(self, dk, D, ca, f, fport):
        """Travel costs of a truck aboard ferry f at fport: it disembarks there, or sails to another port first."""
        k = (dk, ca, f, fport)
        r = self._rows.get(k)
        if r is None:
            r = [ca + x for x in D[fport]]
            cs = self.csail[f]
            for b in self.fports[f]:
                if b != fport:
                    r = [min(x, cs + ca + y) for x, y in zip(r, D[b])]
            self._rows[k] = r
        return r

    # -------------------------------------------------------------------------------- keys

    def key_of(self, state):
        n, fix, tix, pix = self.n, self.fix, self.tix, self.pix
        trucks_t, ferries_t, packages_t, _ = state
        tl = [int(loc[1]) if loc[0] == "at" else n + fix[loc[1]] for _, loc, _, _ in trucks_t]
        pl = [-1] * self.P
        for pid, loc in packages_t:
            pl[pix[pid]] = int(loc[1]) if loc[0] == "at" else n + tix[loc[1]]
        return tuple(tl) + tuple(int(x[1]) for x in ferries_t) + tuple(pl) + tuple(bool(x[3]) for x in trucks_t)

    def pos(self, key, t):
        return key[t] if key[t] < self.n else key[self.FO + key[t] - self.n]

    def trow(self, key, t):
        c = key[t]
        return self.row(t, c, key[self.FO + c - self.n] if c >= self.n else -1)

    def feasible(self, key):
        """The undelivered packages that one live truck (or the truck that holds it, then one other) can bring to
        their destination."""
        n, T, PO, AO = self.n, self.T, self.PO, self.AO
        out = []
        for p in range(self.P):
            c = key[PO + p]
            if c < 0:
                continue
            g = self.goal[p]
            held = c >= n and key[AO + c - n]
            if held and self.trow(key, c - n)[g] < INF:
                out.append(p)
                continue
            x = c if c < n else self.pos(key, c - n)
            if any(key[AO + t] and self.cap[t] >= self.w[p] and t != c - n
                   and self.trow(key, t)[x] + self.DT[t][x][g] < INF for t in range(T)):
                out.append(p)
        return out

    # -------------------------------------------------------------------------------- search

    def search(self, key, tgt, act_trucks, act_ferries, deadline, weight, max_exp, ub=INF):
        """Weighted A* for a cheap route that delivers the packages tgt, using only the given trucks and ferries.
        Returns (macros, cost) with cost < ub, or None. Every action costs its expected number of attempts."""
        n, T, F, P = self.n, self.T, self.F, self.P
        FO, PO = 1 + T, 1 + T + F
        cap, w, goal = self.cap, self.w, self.goal
        cact, csail, cdrive = self.cact, self.csail, self.cdrive
        rd, comp, DT, relay = self.rd, self.comp, self.DT, self.relay
        fports, fcap = self.fports, self.fcap
        row, arow = self.row, self.arow
        alive = key[self.AO:]
        start = (-1,) + key[:self.AO]
        live = tuple(t for t in act_trucks if alive[t])
        act_ferries = tuple(f for f in act_ferries if csail[f] < INF)
        tgt = tuple(tgt)
        tgtset = frozenset(tgt)
        carriers, hl = {}, {}
        for p in tgt:
            carriers[p] = [t for t in live if cap[t] >= w[p]]
            hl[p] = 2.0 * min([cact[t] for t in carriers[p]], default=INF)

        # packages with the same weight, destination and role are interchangeable
        classes = {}
        for p in range(P):
            classes.setdefault((w[p], goal[p], p in tgtset), []).append(PO + p)
        multi = [tuple(ix) for ix in classes.values() if len(ix) > 1]

        def canon(s):
            l = None
            for ix in multi:
                vals = [s[i] for i in ix]
                order = sorted(vals)
                if vals != order:
                    if l is None:
                        l = list(s)
                    for i, v in zip(ix, order):
                        l[i] = v
            return s if l is None else tuple(l)

        # of identical ferries at the same port, only the cheapest to sail moves or takes a truck
        better = {f: [g for g in act_ferries if (fports[g], fcap[g]) == (fports[f], fcap[f])
                      and (csail[g], g) < (csail[f], f)] for f in act_ferries}
        dmk, Dm = self.dmin(live)

        def h(s):
            # the first value guides the search; the second is a lower bound used against the best route so far
            hand = mx = mxg = sm = 0.0
            for p in tgt:
                c = s[PO + p]
                if c < 0:
                    continue
                g = goal[p]
                if c >= n and alive[c - n]:
                    t = c - n
                    tl = s[1 + t]
                    if tl < n:
                        best = Dm[tl][g]
                        gb = DT[t][tl][g]
                    else:
                        fp = s[FO + tl - n]
                        best = arow(dmk, Dm, dmk[1], tl - n, fp)[g]
                        gb = DT[t][fp][g]
                    hand += dmk[1]
                else:
                    x = c if c < n else s[1 + c - n]
                    best = gb = INF
                    dx = Dm[x][g]
                    for t in carriers[p]:
                        tl = s[1 + t]
                        D = DT[t]
                        if tl < n:
                            v = D[tl][x] + dx
                            vg = D[tl][x] + D[x][g]
                        else:
                            fp = s[FO + tl - n]
                            v = row(t, tl, fp)[x] + dx
                            vg = D[fp][x] + D[x][g]
                        if v < best:
                            best = v
                        if vg < gb:
                            gb = vg
                    hand += hl[p]
                if best == INF:
                    return INF, INF
                sm += gb
                if gb > mxg:
                    mxg = gb
                if best > mx:
                    mx = best
            return hand + mxg + BETA * (sm - mxg), hand + mx

        def expand(s):
            # s[0] >= 0 means that the next action belongs to one truck: 2 t after a drive of truck t (it does not
            # drive again before it did something), 2 t + 1 after a load
            focus = s[0]
            loads = [0] * T
            lying, indead = {}, {}
            carried = [[] for _ in range(T)]
            for p in range(P):
                c = s[PO + p]
                if c < 0:
                    continue
                if c < n:
                    if p in tgtset:
                        lying.setdefault(c, []).append(p)
                else:
                    t = c - n
                    loads[t] += w[p]
                    if alive[t]:
                        carried[t].append(p)
                    elif p in tgtset:
                        indead.setdefault(s[1 + t], []).append(p)
            # a live truck at the destination of a package it carries unloads it now
            for t in live:
                l = s[1 + t]
                if l < n:
                    for p in carried[t]:
                        if goal[p] == l:
                            ns = list(s)
                            ns[0] = -1
                            ns[PO + p] = -1
                            return [(("U", p, t), tuple(ns), cact[t])]
            occ = [0] * F
            for t in range(T):
                c = s[1 + t]
                if c >= n:
                    occ[c - n] += 1
            room_at = {}
            for f in act_ferries:
                if occ[f] < fcap[f]:
                    room_at.setdefault(s[FO + f], []).append(f)
            out = []
            movers = (focus >> 1,) if focus >= 0 else live
            after_drive = focus >= 0 and (focus & 1) == 0
            for t in movers:
                l = s[1 + t]
                if l >= n:
                    ns = list(s)
                    ns[0] = -1
                    ns[1 + t] = s[FO + l - n]
                    out.append((("E", t, l - n), tuple(ns), cact[t]))
                    continue
                room = cap[t] - loads[t]
                lf = (t << 1) | 1
                for p in lying.get(l, ()):
                    if w[p] <= room:
                        ns = list(s)
                        ns[0] = lf
                        ns[PO + p] = n + t
                        out.append((("L", p, t), tuple(ns), cact[t]))
                for p in indead.get(l, ()):
                    if w[p] <= room:
                        ns = list(s)
                        ns[0] = lf
                        ns[PO + p] = n + t
                        out.append((("R", p, s[PO + p] - n, t), tuple(ns), cact[t]))
                mine = [p for p in carried[t] if p in tgtset]
                if mine and l in relay:
                    for p in mine:
                        ns = list(s)
                        ns[0] = -1
                        ns[PO + p] = l
                        out.append((("U", p, t), tuple(ns), cact[t]))
                for f in room_at.get(l, ()):
                    if any(s[FO + g] == l and occ[g] == occ[f] for g in better[f]):
                        continue
                    ns = list(s)
                    ns[0] = -1
                    ns[1 + t] = n + f
                    out.append((("B", t, f), tuple(ns), cdrive[t]))
                if after_drive:
                    continue
                dests = set(room_at)
                for places in (lying, indead):
                    for x, ps in places.items():
                        if any(w[p] <= room for p in ps):
                            dests.add(x)
                for p in carried[t]:
                    dests.add(goal[p])
                if mine:
                    dests |= relay
                dests.discard(l)
                for x in dests:
                    dd = rd[l][x]
                    if dd < INF:
                        ns = list(s)
                        ns[0] = t << 1
                        ns[1 + t] = x
                        out.append((("D", t, x), tuple(ns), dd * cdrive[t]))
            if focus < 0 and act_ferries:
                comps = {comp[s[1 + t]] for t in live if s[1 + t] < n}
                for f in act_ferries:
                    a = s[FO + f]
                    if occ[f] == 0 and any(s[FO + g] == a and occ[g] == 0 for g in better[f]):
                        continue
                    for b in fports[f]:
                        if b != a and (occ[f] or comp[b] in comps):
                            ns = list(s)
                            ns[FO + f] = b
                            out.append((("S", f, b), tuple(ns), csail[f]))
            return out

        h0 = h(start)
        if h0[0] == INF:
            return None
        c0 = canon(start)
        gbest, par, hcache = {c0: 0.0}, {start: None}, {c0: h0}
        heap = [(weight * h0[0], 0.0, 0, start)]
        closed = set()
        count = exp = pops = 0
        perf = time.perf_counter
        while heap:
            pops += 1
            if (pops & 63) == 0 and (perf() > deadline or exp > max_exp or len(par) > MAX_NODES
                                     or len(heap) > MAX_NODES):
                return None
            _, g, _, s = heapq.heappop(heap)
            cs = canon(s)
            if cs in closed:
                continue
            g = -g
            if all(s[PO + p] < 0 for p in tgt):
                acts = []
                while par[s] is not None:
                    s, a = par[s]
                    acts.append(a)
                acts.reverse()
                return acts, g
            closed.add(cs)
            exp += 1
            for a, ns, c in expand(s):
                g2 = g + c
                cn = canon(ns)
                if g2 >= ub or cn in closed or gbest.get(cn, INF) <= g2 + 1e-9:
                    continue
                hh = hcache.get(cn)
                if hh is None:
                    hh = hcache[cn] = h(ns)
                if hh[0] == INF or g2 + hh[1] >= ub:
                    continue
                gbest[cn] = g2
                par[ns] = (s, a)
                count += 1
                heapq.heappush(heap, (g2 + weight * hh[0], -g2, count, ns))
        return None

    def plan(self, key, tgt, deadline, weights, trucks=None, fallback=True, max_exp=2000000):
        """A route from key that delivers tgt (or None): independent parts of the map are searched one by one, each
        with the given weights in turn, keeping the cheapest route."""
        T = self.T
        groups = {}
        for p in tgt:
            c = key[self.PO + p]
            if c >= 0:
                groups.setdefault(self.ucomp[c if c < self.n else self.pos(key, c - self.n)], []).append(p)
        macros = []
        perf = time.perf_counter
        for i, (u, ps) in enumerate(groups.items()):
            use = [t for t in (range(T) if trucks is None else trucks) if self.ucomp[self.pos(key, t)] == u]
            ferries = [f for f in range(self.F) if self.ucomp[key[self.FO + f]] == u]
            now = perf()
            end = now + (deadline - now) / (len(groups) - i)
            best = None
            for k, wgt in enumerate(weights):
                now = perf()
                if now >= end and best is not None:
                    break
                dl = now + max(0.004, (end - now) * (0.4 if k == 0 and len(weights) > 1 else 1.0))
                res = self.search(key, ps, use, ferries, dl, wgt, max_exp, best[1] - 1e-6 if best else INF)
                if res is not None:
                    best = res
            if best is None and fallback:
                now = perf()
                best = self.search(key, ps, use, ferries, max(end, now + 0.01), 8.0, max_exp)
            if best is None:
                return None
            macros.extend(best[0])
        return self.steps(key, macros)

    def sail_name(self, f, a, b):
        return "SAIL{%d,%d,%d}" % (self.fids[f], a, b)

    def steps(self, key, macros):
        """Turn the macro actions of a route into engine actions with their world keys. Stops at the goal."""
        n, FO, PO, AO = self.n, self.FO, self.PO, self.AO
        tids, fids, pids = self.tids, self.fids, self.pids
        cur = list(key)
        out = []
        for a in macros:
            kind = a[0]
            before = tuple(cur)
            if kind == "D":
                _, t, x = a
                while cur[t] != x:
                    v = cur[t]
                    u = self.toward[x][v]
                    before = tuple(cur)
                    cur[t] = u
                    out.append(_Step("DRIVE{%d,%d,%d}" % (tids[t], v, u), before, tuple(cur), t, True))
            elif kind == "L":
                _, p, t = a
                cur[PO + p] = n + t
                out.append(_Step("LOAD{%d,%d}" % (pids[p], tids[t]), before, tuple(cur), t))
            elif kind == "R":
                _, p, d, t = a
                cur[PO + p] = n + t
                out.append(_Step("RESCUE{%d,%d,%d}" % (pids[p], tids[d], tids[t]), before, tuple(cur), t))
            elif kind == "U":
                _, p, t = a
                there = cur[t] == self.goal[p]
                cur[PO + p] = -1 if there else cur[t]
                goal = there and all(c < 0 for c in cur[PO:AO])
                out.append(_Step("UNLOAD{%d,%d}" % (pids[p], tids[t]), before, tuple(cur), t, False,
                                 p if there else -1, goal))
                if goal:
                    break
            elif kind == "B":
                _, t, f = a
                cur[t] = n + f
                out.append(_Step("BOARD{%d,%d}" % (tids[t], fids[f]), before, tuple(cur), t, True))
            elif kind == "E":
                _, t, f = a
                cur[t] = cur[FO + f]
                out.append(_Step("DISEMBARK{%d,%d}" % (tids[t], fids[f]), before, tuple(cur), t))
            else:
                _, f, b = a
                src = cur[FO + f]
                cur[FO + f] = b
                out.append(_Step(self.sail_name(f, src, b), before, tuple(cur), -1, sail=(f, b)))
        return out

    def moves(self, key):
        """The legal truck actions in a state, as macros of one engine action (see steps)."""
        n, FO, PO, AO = self.n, self.FO, self.PO, self.AO
        load = [0] * self.T
        for p in range(self.P):
            if key[PO + p] >= n:
                load[key[PO + p] - n] += self.w[p]
        for t in range(self.T):
            l = key[t]
            if not key[AO + t]:
                continue
            if l >= n:
                yield "E", t, l - n
                continue
            for x in self.adj[l]:
                yield "D", t, x
            for f in range(self.F):
                if key[FO + f] == l and sum(key[u] == n + f for u in range(self.T)) < self.fcap[f]:
                    yield "B", t, f
            for p in range(self.P):
                c = key[PO + p]
                if c == n + t:
                    yield "U", p, t
                elif load[t] + self.w[p] <= self.cap[t]:
                    if c == l:
                        yield "L", p, t
                    elif c >= n and not key[AO + c - n] and key[c - n] == l:
                        yield "R", p, c - n, t

# ------------------------------------------------------------------------------------ learning

class _Belief:
    """What was observed so far, and the estimates of the hidden numbers that follow from it."""

    def __init__(self, game, m):
        self.m = m
        self.G = game.goal_reward   # subtract integer goal rewards before converting the sample to float
        self.s = [list(PRIOR_S) for _ in range(m.T)]    # the parameters of the Beta distributions
        self.d = [list(PRIOR_D) for _ in range(m.T)]
        self.q = [list(PRIOR_Q) for _ in range(m.F)]
        self.rewards = [[] for _ in range(m.P)]         # the rewards seen for every package

    @staticmethod
    def _see(beta, success):
        beta[0 if success else 1] += 1.0

    def observe(self, prev, action, state, reward):
        """Update the counts from the action taken in the state prev and its outcome (state, reward)."""
        m = self.m
        name, args = action
        if name == "RESET":
            return
        if name == "SAIL":
            f, _, target = args
            port = next(x[1] for x in state[1] if x[0] == f)
            self._see(self.q[m.fix[f]], port == target)
            return
        t = args[2] if name == "RESCUE" else args[0] if name in ("DRIVE", "BOARD", "DISEMBARK") else args[1]
        i = m.tix[t]
        _, loc, _, alive = next(x for x in state[0] if x[0] == t)
        if name in ("DRIVE", "BOARD"):
            self._see(self.d[i], not alive)
            if not alive:
                return              # the success check was not made
            done = loc == (("at", args[2]) if name == "DRIVE" else ("on", args[1]))
        elif name == "DISEMBARK":
            done = loc[0] == "at"
        else:
            p = args[0]
            place = dict(state[2]).get(p)
            if name == "UNLOAD":
                # after the goal the world is new and p lies at its start, so "not inside t" is success there too
                done = place != ("in", t)
                here = next(x[1][1] for x in prev[0] if x[0] == t)
                if done and here == self.m.goal[m.pix[p]]:
                    if len(prev[2]) == 1:
                        reward -= self.G
                    self.rewards[m.pix[p]].append(max(0.0, float(reward)))
            else:
                done = place == ("in", t)
        self._see(self.s[i], done)

    # -------------------------------------------------------------------------------- estimates

    @staticmethod
    def _means(betas):
        """The posterior means, kept away from 0 and 1."""
        return [min(max(a / (a + b), 1e-4), 1.0 - 1e-4) for a, b in betas]

    def reliabilities(self):
        """The estimates of the success and death chances of the trucks and the success chances of the ferries."""
        return self._means(self.s), self._means(self.d), self._means(self.q)

    def packages(self):
        """For every package the estimated mean reward, and the relative standard deviation of the change that one
        more delivery makes to that estimate.

        A package that was never delivered gets the geometric mean of what was seen (and, weakly, of the goal reward
        per package); its real value may differ by a large factor (relative spread PRIOR_CV). The spread inside one
        list of rewards is estimated from the packages delivered more than once."""
        seen = [(sum(x) / len(x), x) for x in self.rewards if x and sum(x) > 0]
        guess = self.G / self.m.P if self.G > 0 else 1.0
        if seen:
            logs = PRIOR_W * math.log(guess) + sum(math.log(mean) for mean, _ in seen)
            guess = math.exp(logs / (PRIOR_W + len(seen)))
        guess *= math.sqrt(1.0 + PRIOR_CV ** 2)     # from the median to the mean of a lognormal distribution
        num, den = 3.0 * LIST_CV ** 2, 3.0
        for mean, x in seen:
            num += sum((v / mean - 1.0) ** 2 for v in x)
            den += len(x) - 1.0
        inner = num / den                           # squared relative spread inside a list
        kappa = inner / PRIOR_CV ** 2               # the guess counts as kappa deliveries
        means, change = [], []
        for x in self.rewards:
            n = len(x)
            means.append((kappa * guess + sum(x)) / (kappa + n))
            change.append(math.sqrt(inner / ((n + kappa) * (n + kappa + 1.0))))
        return means, change


# ------------------------------------------------------------------------------------ decisions

class _Graph:
    """A growing set of world states and actions, and its exact finite-horizon solution for given estimates.

    Node 0 is the initial state. Node 1 stands for the initial state reached by the goal (a new cycle), and node 2
    for any state in which only a RESET is considered. A RESET is possible in every node."""

    def __init__(self, k0, m):
        self.m = m
        self.index = {k0: 0}
        self.keys = [k0, None, None]
        self.out = [{}, {}, {}]                 # node -> {action: edge}; a SAIL edge e is stored as -1 - e
        self.edges = []                         # (src, dst, dead, truck, lethal, package, goal)
        self.sails = []                         # (src, dst, group, ferry)
        self.groups = {}                        # (key without the ferry's port, ferry) -> group number
        self.members = []                       # group -> its nodes, one per port
        self.dead = {}                          # key after a death that is no node yet -> the edges that lead there
        self.linked = {}                        # node -> the number of nodes when it was linked
        self.wide = set()                       # nodes where every legal action was tried
        self.done = set()                       # nodes from which routes were searched
        self.arrays = None
        self.hopes = {}

    def size(self):
        return len(self.edges) + len(self.sails)

    def signature(self):
        """Nodes and actions only grow. Rewiring a death always adds a node, and rebuilding creates a new graph."""
        return self, len(self.keys), self.size()

    def mark_done(self, key):
        i = self.node(key)
        if i not in self.done:
            self.done.add(i)
            if not self.out[i]:
                self.arrays = None  # the hopeful solve now treats this outcome as a known dead end

    def node(self, key):
        i = self.index.get(key)
        if i is None:
            i = self.index[key] = len(self.keys)
            self.keys.append(key)
            self.out.append({})
            self.arrays = None
            for e in self.dead.pop(key, ()):
                src, dst, _, t, lethal, p, goal = self.edges[e]
                self.edges[e] = (src, dst, i, t, lethal, p, goal)
        return i

    def add(self, steps, m):
        """Add the actions of a route, with all their outcomes. Returns whether anything was new."""
        old = self.size()
        for st in steps:
            if _OVERLONG_ARG.search(st.action):
                break
            i = self.node(st.before)
            if st.sail is not None:
                self._add_sails(st.before, st.sail[0], m)
            elif st.action not in self.out[i]:
                j = 1 if st.goal else self.node(st.after)
                e = len(self.edges)
                dead = 2
                if st.lethal:
                    key = list(st.before)
                    key[m.AO + st.tk] = False
                    key = tuple(key)
                    dead = self.index.get(key, 2)
                    if dead == 2:
                        self.dead.setdefault(key, []).append(e)
                self.edges.append((i, j, dead, st.tk, st.lethal, st.pkg, st.goal))
                self.out[i][st.action] = e
        if self.size() == old:
            return False
        self.arrays = None
        return True

    def link(self, m, t_end):
        """Add the actions that lead from one node to another and that no route used, so that the solution can
        change from one route to another. Nodes that were linked before are only linked to newer nodes."""
        for i in range(len(self.keys)):
            if i in (1, 2) or self.linked.get(i) == len(self.keys):
                continue
            if (i & 63) == 0 and time.perf_counter() > t_end:
                break
            self.linked[i] = len(self.keys)
            key = self.keys[i]
            for a in m.moves(key):
                st = m.steps(key, [a])[0]
                if st.action not in self.out[i] and (st.goal or st.after in self.index):
                    self.add([st], m)

    def adopt(self, old, nodes, m):
        """Copy all actions of some nodes of another graph."""
        for i in nodes:
            key = old.keys[i]
            for action, e in old.out[i].items():
                if e >= 0:
                    _, j, _, t, lethal, p, goal = old.edges[e]
                    self.add([_Step(action, key, old.keys[j], t, lethal, p, goal)], m)
                else:
                    self._add_sails(key, old.sails[-1 - e][3], m)
            if i in old.done:
                self.mark_done(key)

    def _add_sails(self, key, f, m):
        """Add every SAIL of ferry f between its ports, with the rest of the world as in key."""
        pos = m.FO + f
        rest = (key[:pos] + (-1,) + key[pos + 1:], f)
        if rest in self.groups:
            return
        self.arrays = None
        g = self.groups[rest] = len(self.members)
        ports = m.fports[f]
        nodes = [self.node(key[:pos] + (port,) + key[pos + 1:]) for port in ports]
        self.members.append(nodes)
        for i, a in zip(nodes, ports):
            for j, b in zip(nodes, ports):
                if i != j:
                    self.out[i][m.sail_name(f, a, b)] = -1 - len(self.sails)
                    self.sails.append((i, j, g, f))

    # -------------------------------------------------------------------------------- solution

    def _compile(self):
        """The edges as arrays sorted by source."""
        E = np.array(self.edges, dtype=np.int64).reshape(-1, 7)
        order = np.argsort(E[:, 0], kind="stable")
        E = E[order]
        S = np.array(self.sails, dtype=np.int64).reshape(-1, 4)
        S = S[np.argsort(S[:, 0], kind="stable")]
        members = np.array([x for g in self.members for x in g], dtype=np.int64)
        sizes = np.array([len(g) for g in self.members], dtype=np.int64)
        first = np.r_[0, np.cumsum(sizes)[:-1]] if len(sizes) else sizes

        def firsts(src):
            return np.flatnonzero(np.r_[True, src[1:] != src[:-1]]) if len(src) else np.zeros(0, dtype=np.int64)

        fe, fs = firsts(E[:, 0]), firsts(S[:, 0])
        # For the deaths after which no route was searched: the packages that some live truck can deliver, before and
        # after the death (used by solve with hope).
        m = self.m
        known = np.array([bool(o) or i in self.done for i, o in enumerate(self.out)])
        risky = np.flatnonzero(E[:, 4] > 0)
        risky = risky[~known[E[risky, 2]]]
        keys = np.array([self.keys[i] for i in E[risky, 0]], dtype=np.int64).reshape(len(risky), len(self.keys[0]))
        alive, left = keys[:, m.AO:] > 0, keys[:, m.PO:m.AO] >= 0
        before = left & (alive[:, :, None] & m.can[None, :, :]).any(axis=1)
        alive[np.arange(len(risky)), E[risky, 3]] = False
        after = left & (alive[:, :, None] & m.can[None, :, :]).any(axis=1)
        mend = (risky, order[risky], before.astype(float), after.astype(float), (before == left).all(axis=1),
                (after == left).all(axis=1))
        self.arrays = (len(self.keys), E, S, sizes, [E[:, k].copy() for k in range(3)], fe, E[fe, 0],
                       S[:, 1].copy(), S[:, 2].copy(), members, first, fs, S[fs, 0], mend)

    def solve(self, par, high, bonus=None, hope=0.0):
        """Best expected rewards by backward induction over the steps left, for the estimates par = (s, d, q, r, G).

        Returns (rows, start). start[L] is the value of the initial state with L = 0..high steps left when every cycle
        is played in this graph. rows[L] holds the values of all nodes for the last DEPTH levels up to high, for a run
        whose present cycle also earns bonus[p][L - 1] for a delivery of p with L steps left; after the goal or a RESET
        with L steps left the run is worth start[L].

        With hope = 0 every value is that of a real policy, in which a death that no route was searched after is
        followed by a RESET. With hope > 0 such a death is worth, if that is more, hope times the value before it
        times the share of the reward that the other trucks can still deliver. These values are only a guide to the
        states where a search could pay off: long routes look bad until the way on after a death is known."""
        if self.arrays is None:
            self._compile()
        N, E, S, sizes, (src, dst, dead), fe, ne, sdst, grp, members, first, fs, ns, mend = self.arrays
        s, d, q, r, G = par
        t = E[:, 3]
        su = np.array(s, dtype=float)[t]
        de = np.where(E[:, 4] > 0, np.array(d, dtype=float)[t], 0.0)
        ps, pf = (1.0 - de) * su, (1.0 - de) * (1.0 - su)
        gain = ps * (np.append(np.array(r, dtype=float), 0.0)[E[:, 5]] + G * E[:, 6])
        if len(S):
            qq = np.array(q, dtype=float)[S[:, 3]]
            drift = (1.0 - qq) / (sizes[grp] - 1.0)
            qa = qq - drift                 # the sum over a group counts the target too
        risky, names, before, after, all0, all1 = mend
        hope = hope if len(risky) else 0.0
        if hope > 0.0:
            worth = np.array(r, dtype=float)
            part = np.ones(len(E))
            part[risky] = hope * ((after * worth).sum(axis=1) + G * all1) / np.maximum(
                (before * worth).sum(axis=1) + G * all0, 1e-300)
            dead = dead.copy()
            dead[risky] = src[risky]
            self.hopes = dict(zip(names.tolist(), part[risky].tolist()))
        pays = np.flatnonzero(E[:, 5] >= 0)
        payp, payw = E[pays, 5], ps[pays]
        x, y = np.empty(len(src)), np.empty(len(src))
        take = np.take

        def level(V, reset, extra):
            """The values with one more step than V, where reset is the value of a RESET."""
            new = np.full(N, reset)
            if len(src):
                take(V, dst, out=x, mode="clip")
                np.multiply(x, ps, out=x)
                take(V, src, out=y, mode="clip")
                np.multiply(y, pf, out=y)
                np.add(x, y, out=x)
                take(V, dead, out=y, mode="clip")
                if hope > 0.0:
                    np.multiply(y, part, out=y)
                    np.maximum(y, V[2], out=y)
                np.multiply(y, de, out=y)
                np.add(x, y, out=x)
                np.add(x, gain, out=x)
                if extra is not None and len(pays):
                    x[pays] += payw * extra[payp]
                new[ne] = np.maximum(np.maximum.reduceat(x, fe), reset)
            if len(S):
                z = V[sdst] * qa + np.add.reduceat(V[members], first)[grp] * drift
                new[ns] = np.maximum(new[ns], np.maximum.reduceat(z, fs))
            return new

        low = max(0, high - DEPTH)
        start = np.zeros(high + 1)
        V = np.zeros(N)
        rows = {0: V} if low == 0 else {}
        for L in range(1, high + 1):
            V = level(V, start[L - RESET_STEPS] if L > RESET_STEPS else 0.0, None)
            start[L] = V[1] = V[0]
            if L >= low:
                rows[L] = V
        if bonus is not None and len(pays) and bonus[:, low:high].any():
            V = rows[low]
            for L in range(low + 1, high + 1):
                V = level(V, start[L - RESET_STEPS] if L > RESET_STEPS else 0.0, bonus[:, L - 1])
                V[1] = start[L]
                rows[L] = V
        return rows, start

    def best(self, i, L, sol):
        """The best action in node i with L steps left (None is a RESET) in a solution (rows, start, estimates,
        bonus, hopes) of the present cycle; hopes is empty except in the hopeful solution."""
        rows, start, (s, d, q, r, G), bonus, hopes = sol
        act, top = None, start[L - RESET_STEPS] if L > RESET_STEPS else 0.0
        V = rows.get(L - 1)
        if V is None:
            return None
        N = len(V)
        later = start[L - 1 - RESET_STEPS] if L - 1 > RESET_STEPS else 0.0

        def val(j):                 # a node that is newer than the solution counts as a RESET
            return V[j] if j < N else later

        for a, e in self.out[i].items():
            if e >= 0:
                _, j, dead, t, lethal, p, goal = self.edges[e]
                de = d[t] if lethal else 0.0
                x = (r[p] + bonus[p, L - 1] if p >= 0 else 0.0) + (G if goal else 0.0)
                lost = max(val(2), hopes[e] * val(i)) if e in hopes else val(dead)
                v = (1.0 - de) * (s[t] * (x + val(j)) + (1.0 - s[t]) * val(i)) + de * lost
            else:
                _, j, g, f = self.sails[-1 - e]
                nodes = self.members[g]
                drift = (1.0 - q[f]) / (len(nodes) - 1)
                v = q[f] * val(j) + drift * sum(val(x) for x in nodes if x != j)
            if v > top:
                act, top = a, v
        return act

class _Cycles:
    """The routes from the initial state as options for one cycle, to value what a delivery would teach.

    An option delivers a prefix of a route and then ends the cycle. It is described by its expected reward and its
    expected steps, so a table over the steps left takes milliseconds even for many reward vectors at once."""

    def __init__(self, m):
        self.m = m
        self.routes = {}            # the actions of a route -> its steps
        self._clear()

    def _clear(self):
        self.feat = []              # per delivery: moves per truck, other actions per truck, sails per ferry
        self.pkg = []
        self.goal = []
        self.first = []             # per delivery: index of the first delivery of its route
        self.arrays = None

    def prune(self, par, size):
        """Keep the routes with the best reward per step under the estimates par."""
        s, d, _, r, G = par
        m = self.m
        rated = []
        for k, steps in self.routes.items():
            best = gain = time = 0.0
            for st in steps:
                time += m.csail[st.sail[0]] if st.sail else m.cdrive[st.tk] if st.lethal else m.cact[st.tk]
                if st.pkg >= 0:
                    gain += r[st.pkg] + (G if st.goal else 0.0)
                    best = max(best, gain / (time + (0 if st.goal else RESET_STEPS)))
            rated.append((-best, len(rated), k, steps))
        rated.sort()
        self.routes = {}
        self._clear()
        for _, _, k, steps in rated[:size]:
            self.add(steps)

    def add(self, steps):
        k = tuple([x.action for x in steps])
        if k in self.routes or any(_OVERLONG_ARG.search(action) for action in k):
            return
        self.routes[k] = steps
        m = self.m
        count = [0] * (2 * m.T + m.F)
        first = len(self.pkg)
        for st in steps:
            if st.sail is not None:
                count[2 * m.T + st.sail[0]] += 1
            else:
                count[st.tk + (0 if st.lethal else m.T)] += 1
            if st.pkg >= 0:
                self.feat.append(list(count))
                self.pkg.append(st.pkg)
                self.goal.append(st.goal)
                self.first.append(first)
        self.arrays = None

    def value_of_learning(self, H, par, change):
        """bonus[p][L]: how much the value of L further steps is expected to grow when one more reward of package p
        is seen. The estimate r of p moves to a random value with mean r and relative deviation change[p]; it is
        modelled by five points of a lognormal distribution with exactly this mean. The table is a maximum of
        affine functions of r, so it is convex and the bonus is not negative."""
        m = self.m
        s, d, q, r, G = par
        P = m.P
        bonus = np.zeros((P, H + 1))
        if not self.pkg:
            return bonus
        if self.arrays is None:
            O = len(self.pkg)
            pairs = [(o, i) for o in range(O) for i in range(self.first[o], o + 1)]
            self.arrays = (np.array(self.feat, dtype=float), np.array(self.pkg), np.array(self.goal, dtype=float),
                           np.array([x[0] for x in pairs]), np.array([x[1] for x in pairs]))
        feat, pkg, goal, po, pi = self.arrays
        s, d, q = np.array(s), np.array(d), np.array(q).reshape(-1)
        move = d + (1.0 - d) * s                    # the chance that a move resolves (success or death)
        cost = np.concatenate((1.0 / move, 1.0 / s, 1.0 / np.maximum(q, 0.05)))
        steps = (feat * cost).sum(axis=1)
        alive = np.exp((feat[:, :m.T] * np.log((1.0 - d) * s / move)).sum(axis=1))
        O = len(pkg)
        gets = np.zeros((O, P))                     # chance that option o delivers package p
        np.add.at(gets, (po, pkg[pi]), alive[pi])
        r = np.array(r, dtype=float)
        cols = [r]
        for p in range(P):
            v = math.log(1.0 + change[p] ** 2)
            z = np.exp(POINTS * math.sqrt(v))
            z /= (WEIGHTS * z).sum()
            for x in z:
                c = r.copy()
                c[p] = r[p] * x
                cols.append(c)
        R = np.array(cols)                          # reward vectors
        gain = (gets[:, None, :] * R[None, :, :]).sum(axis=2) + (G * goal * alive)[:, None]
        length = np.maximum(1, np.ceil(steps + np.where(goal > 0, 0.0, RESET_STEPS))).astype(np.int64)
        keep = length <= H
        if not keep.any():
            return bonus
        gain, length = gain[keep], length[keep]
        # V[pad + L]: value with L steps left; a cycle longer than L counts as impossible
        pad = int(length.max())
        V = np.full((pad + H + 1, len(R)), -INF)
        V[pad] = 0.0
        for L in range(1, H + 1):
            V[pad + L] = np.maximum(V[pad + L - 1], (gain + V[pad + L - length]).max(axis=0))
        V = V[pad:]
        n = len(POINTS)
        for p in range(P):
            bonus[p] = np.maximum(0.0, (V[:, 1 + n * p:1 + n * p + n] * WEIGHTS).sum(axis=1) - V[:, 0])
        return bonus


class Controller:
    """Hidden Island Logistics controller. See the assignment PDF for the rules."""

    def __init__(self, game):
        """game: the read-only information about the problem, and the getters of the run."""
        self.t0 = time.perf_counter()
        self.game = game
        self.last = None            # (state, action) of the previous step
        self.m = None
        self.errors = 0
        try:
            self.H = max(1, int(game.horizon))
            self.limit = 0.5 * self.H + 20.0        # the time limit of the assignment, in seconds
            self.total = SAFETY * self.limit
            m = _Model(game)
            self.k0 = m.key_of(game.initial_state)
            self.belief = _Belief(game, m)
            self.graph = _Graph(self.k0, m)
            self.cycles = _Cycles(m)
            self.sol = None         # the solution of the present cycle: values, start, estimates, bonus, no hopes
            self.sol_for = None     # graph signature of that solution, independent of exploratory solves
            self.sol_change = None  # ... and the uncertainty of the rewards it was made with
            self.dream = None       # the same with HOPE, to guide the searches
            self.costs = None       # the action costs of the last route search
            self.cost_k0 = None     # ... and of the last one from the initial state, with the rewards then
            self.found = {}
            self.careful = 0        # which of the careful costs the model has (0: none)
            self.solve_time = 0.0
            self.kept = 0           # the size of the graph after it was built anew
            self.m = m
            self._estimates()
            self._routes(self.k0, self.H, self.t0 + INIT_SHARE * self.total, True)
        except Exception:
            self.errors += 1
            if DEBUG:
                raise

    # -------------------------------------------------------------------------------- acting

    def choose_next_action(self, state):
        """Return one legal action string. The state is the outcome of the previous action."""
        try:
            legal = self._legal(state)
        except Exception:
            self.last = None
            return "RESET"          # always legal
        action = None
        try:
            if self.m is not None:
                action = self._choose(state)
        except Exception:
            self.errors += 1
            if DEBUG:
                raise
        if action not in legal:
            action = "RESET"
        self.last = (state, action)
        return action

    def _legal(self, state):
        """Every legal action in the state (the rules of the assignment)."""
        game = self.game
        trucks_t, ferries_t, packages_t, _ = state
        trucks = {t: (loc, load, alive) for t, loc, load, alive in trucks_t}
        actions = {"RESET"}
        for f, port, _ in ferries_t:
            actions.update("SAIL{%d,%d,%d}" % (f, port, x) for x in game.ferry_ports[f] if x != port)
        for t, (loc, load, alive) in trucks.items():
            if not alive:
                continue
            kind, where = loc
            if kind == "on":
                actions.add("DISEMBARK{%d,%d}" % (t, where))
                continue
            room = game.truck_capacity[t] - load
            actions.update("DRIVE{%d,%d,%d}" % (t, where, x) for x in game.neighbors[where])
            actions.update("BOARD{%d,%d}" % (t, f) for f, port, aboard in ferries_t
                           if port == where and aboard < game.ferry_capacity[f])
            for p, (kind_p, place) in packages_t:
                if kind_p == "in" and place == t:
                    actions.add("UNLOAD{%d,%d}" % (p, t))
                elif game.package_weight[p] <= room:
                    if kind_p == "at" and place == where:
                        actions.add("LOAD{%d,%d}" % (p, t))
                    elif kind_p == "in" and not trucks[place][2] and trucks[place][0] == ("at", where):
                        actions.add("RESCUE{%d,%d,%d}" % (p, place, t))
        return {action for action in actions if not _OVERLONG_ARG.search(action)}

    def _choose(self, state):
        L = self.game.get_steps_left()
        if self.last is not None:
            before, action = self.last
            self.last = None
            name, _, args = action.partition("{")
            args = tuple(int(x) for x in args[:-1].split(",")) if args else ()
            self.belief.observe(before, (name, args), state, self.game.get_last_reward())
        key = self.m.key_of(state)
        late = time.perf_counter() - self.t0 > GUARD * self.limit
        if not late:
            self._estimates()
            self._search(key, L)
        g = self.graph
        i = g.index.get(key)
        if i is None:
            return None             # no route from here is worth anything: RESET
        if not late:
            self._solve(L)
            self._improve(i, L)
        if not self._has_solution(L):
            if late:
                self._estimates()   # observations accumulated while reusing the previous solution
            self._solve(L, True)
        return g.best(i, L, self.sol)

    # -------------------------------------------------------------------------------- time

    def _spare(self, L):
        """Seconds that may be spent now: the time is given out evenly over the steps of the run."""
        share = INIT_SHARE + (1.0 - INIT_SHARE) * (1.0 - (L - 1.0) / self.H)
        return share * self.total - (time.perf_counter() - self.t0)

    # -------------------------------------------------------------------------------- planning

    def _estimates(self):
        """The present estimates (s, d, q, r, G) and how much one more delivery may change those of the rewards."""
        r, self.change = self.belief.packages()
        self.now = self.belief.reliabilities() + (r, float(self.belief.G))

    @staticmethod
    def _differ(a, b):
        """The largest relative difference of two lists of positive numbers."""
        return max([abs(x - y) / max(x, y) for x, y in zip(a, b)], default=0.0)

    def _costs(self):
        """What the route search depends on: about the costs of the actions of every truck and ferry."""
        s, d, q, _, _ = self.now
        return [1.0 / x for x in s] + [1.0 / (y + (1.0 - y) * x) + KAPPA * y for x, y in zip(s, d)] \
            + [1.0 / x for x in q]

    def _search(self, key, L):
        """Search for routes when the state is new or the estimates have changed much since the last search."""
        g = self.graph
        costs, r = self._costs(), self.now[3]
        spare = self._spare(L)
        now = time.perf_counter()
        fresh = key not in g.index or not g.out[g.index[key]]
        if key == self.k0:
            old = self.cost_k0
            if spare > 0.05 and (self._differ(costs, old[0]) > 0.12 or self._differ(r, old[1]) > 0.25
                                 or g.size() > max(MAX_EDGES, 2 * self.kept)):
                self._routes(key, L, now + min(0.5 * spare, ROUTE_SHARE * self.total), True)
        elif fresh or (spare > 0.05 and self._differ(costs, self.costs) > 0.25):
            self._routes(key, L, now + min(max(0.05, 0.5 * spare), 0.5 * ROUTE_SHARE * self.total), False)

    def _route(self, key, tgt, t_end, weights, trucks=None, keep=True, fallback=True):
        """A route from key that delivers tgt, remembered while the costs stay the same."""
        k = (key, frozenset(tgt), trucks, self.careful, weights)
        if k in self.found:
            steps = self.found[k]
        else:
            steps = self.found[k] = self.m.plan(key, tgt, t_end, weights, trucks, fallback) or None
        if steps is not None and keep:
            self.graph.add(steps, self.m)
        return steps

    def _sweep(self, key, feas, width, t_end, note=None):
        """Build routes for many packages out of short ones: a beam search over the order of the deliveries, one or
        two packages at a time. bucket[k] holds, for every set of k delivered packages, the two cheapest ways found.
        The width cheapest sets and the width best sets by reward per step are extended. Their routes go to the
        graph. Returns the cheapest route that delivers everything in feas, or None."""
        PO, r, G = self.m.PO, self.now[3], self.now[4]
        perf = time.perf_counter
        size = len(feas)
        bucket = [{} for _ in range(size + 1)]
        bucket[0][frozenset()] = [(0.0, 0, key, [], 0.0)]
        count = 0
        for k in range(size):
            ways = [x + (done,) for done, xs in bucket[k].items() for x in xs]
            ways.sort(key=lambda x: x[:2])
            pick = ways[:width]
            if k:
                rated = sorted(ways, key=lambda x: (-x[4] / (x[0] + RESET_STEPS), x[1]))
                pick += [x for x in rated[:width] if x not in pick]
            for cost, _, cur, steps, gain, done in pick:
                if steps:
                    self.graph.add(steps, self.m)
                    if note:
                        note(steps)
                if width > 1 and perf() > t_end:
                    continue
                left = [p for p in feas if p not in done]
                groups = [(p,) for p in left]
                if len(left) > 1 and perf() < t_end:
                    near = sorted(((self._cost(x), p) for p in left
                                   for x in [self._route(cur, (p,), perf() + 0.02, (1.5,), keep=False)] if x))[:4]
                    groups += [(a, b) for i, (_, a) in enumerate(near) for _, b in near[i + 1:]]
                for tgt in groups:
                    if perf() > t_end and (width > 1 or len(tgt) > 1):
                        break
                    more = self._route(cur, tgt, perf() + 0.02, (1.5,), keep=False)
                    if not more:
                        continue
                    end = more[-1]
                    now = done | {p for p in feas if end.goal or end.after[PO + p] < 0}
                    count += 1
                    way = (cost + self._cost(more), count, end.after, steps + more,
                           gain + sum(r[x.pkg] + (G if x.goal else 0.0) for x in more if x.pkg >= 0))
                    old = bucket[len(now)].setdefault(now, [])
                    if all(x[2] != way[2] or x[0] > way[0] for x in old):
                        old[:] = sorted([x for x in old if x[2] != way[2]] + [way], key=lambda x: x[:2])[:2]
        last = [x for xs in bucket[size].values() for x in xs]
        for x in last:
            self.graph.add(x[3], self.m)
            if note:
                note(x[3])
        return min(last, key=lambda x: x[:2])[3] if last else None

    def _routes(self, key, L, t_end, first):
        """Add routes from key to the graph: all packages, single packages (from the initial state with every
        possible truck), one package and then the rest, two greedy orders, and growing sets of packages."""
        m = self.m
        perf = time.perf_counter
        t_begin = perf()
        s, d, q, r, G = self.now
        m.set_costs(s, d, q)
        self.found = {}
        self.costs = self._costs()
        if first:
            self.cost_k0 = (self.costs, list(r))
        if first and self.graph.size() > REBUILD:
            # a new graph, with the best routes of the old one
            old = self.graph
            self.cycles.prune(self.now, KEEP)
            self.graph = _Graph(self.k0, m)
            for steps in self.cycles.routes.values():
                self.graph.add(steps, m)
            for sol in (self.sol, self.dream):
                if sol is not None and L in sol[0]:
                    self.graph.adopt(old, [i for _, i, _, _ in self._visited(old, 0, L, sol)], m)
            self.sol = self.sol_for = self.dream = None   # node numbers belong to the old graph
            self.kept = self.graph.size()
        feas = m.feasible(key)
        if not feas:
            return
        PO = m.PO
        note = self.cycles.add if key == self.k0 else (lambda steps: None)
        single = {}
        for p in sorted(feas, key=lambda p: -r[p]):
            steps = self._route(key, (p,), perf() + 0.1, (1.5,))
            if steps:
                single[p] = steps
                note(steps)
        if len(feas) > 1:
            for width in (1, 3, 8) if first else (1, 3):
                if perf() < t_begin + 0.5 * (t_end - t_begin):
                    self._sweep(key, feas, width, t_begin + 0.6 * (t_end - t_begin), note)
            full = self._route(key, feas, perf() + 0.4 * (t_end - perf()), (2.0, 1.4, 1.1) if first else (2.0, 1.4))
            if full:
                note(full)
            # one package first, then the rest
            ranked = sorted(single, key=lambda p: -r[p] / (self._cost(single[p]) + RESET_STEPS))
            for p in ranked[:6]:
                end = single[p][-1]
                rest = [x for x in feas if end.after[PO + x] >= 0]
                if perf() > t_end:
                    break
                if rest and not end.goal:
                    more = self._route(end.after, rest, min(t_end, perf() + 0.2), (2.0, 1.4))
                    if more:
                        note(single[p] + more)
            # sets that grow by the package that gives the best reward per step of the cycle
            chosen = ranked[:1]
            while len(chosen) < len(feas) - 1 and perf() < t_end:
                best = None
                for p in [x for x in ranked if x not in chosen][:4]:
                    if perf() > t_end:
                        break
                    steps = self._route(key, chosen + [p], min(t_end, perf() + 0.2), (2.0, 1.2))
                    if steps:
                        rate = sum(r[x.pkg] for x in steps if x.pkg >= 0) / (self._cost(steps) + RESET_STEPS)
                        if best is None or rate > best[0]:
                            best = (rate, p, steps)
                if best is None:
                    break
                chosen.append(best[1])
                note(best[2])
        # every truck that could carry a package alone
        if m.T > 1:
            for p in sorted(feas, key=lambda p: -r[p]):
                for t in range(m.T):
                    if perf() > t_end:
                        break
                    if key[m.AO + t] and m.cap[t] >= m.w[p] and p in single and any(x.tk != t for x in single[p]
                                                                                    if x.tk >= 0):
                        steps = self._route(key, (p,), min(t_end, perf() + 0.05), (1.5,), (t,))
                        if steps:
                            note(steps)
        # careful routes, when moving is dangerous enough to matter
        if max(m.kill) > 0.01:
            self.careful = 1
            for kappa in CAREFUL:
                m.set_costs(s, d, q, kappa)
                if perf() < t_end:
                    for p in sorted(feas, key=lambda p: -r[p]):
                        steps = self._route(key, (p,), perf() + 0.05, (1.5,))
                        if steps:
                            note(steps)
                if len(feas) > 1:
                    now = perf()
                    end = max(now + 0.05, min(t_end, now + 0.25 * (t_end - t_begin)))
                    steps = self._route(key, feas, end, (2.0, 1.3), fallback=False)
                    if steps:
                        note(steps)
                    self._sweep(key, feas, 2, t_end, note)
                self.careful += 1
            self.careful = 0
            m.set_costs(s, d, q)
        self.graph.link(m, max(t_end, perf() + 0.05))

    def _cost(self, steps):
        m = self.m
        return sum(m.csail[x.sail[0]] if x.sail else m.cdrive[x.tk] if x.lethal else m.cact[x.tk] for x in steps)

    def _has_solution(self, L):
        return self.sol is not None and self.sol_for == self.graph.signature() and L - 1 in self.sol[0]

    def _delivery_bonus(self, L):
        """Keep early failures from making a first reward sample look worthless once deliveries start repeating."""
        bonus = self.cycles.value_of_learning(L, self.now, self.change)
        rewards = self.belief.rewards
        if 2 * L <= self.H or all(rewards) or not any(len(x) >= 2 for x in rewards):
            return bonus

        # Use LOAD, one move, UNLOAD and a manual RESET as a time scale for exploration.
        # Fade to zero at mid-run, indexed by steps left *after* the delivery.
        left = np.arange(L + 1)
        early = np.maximum(0.0, 2.0 * left / self.H - 1.0)
        weight = np.sqrt(2.0 * np.log1p(left / (RESET_STEPS + 3)) * early)
        best_seen = max(sum(x) / len(x) for x in rewards if x)
        reference = max(best_seen, self.now[4] / self.m.P)
        for p, samples in enumerate(rewards):
            if not samples:
                mean = self.now[3][p]
                # Reduce the incentive when a known delivery or the goal already pays much more.
                discount = mean / max(mean, reference)
                floor = mean * self.change[p] * discount * weight
                np.maximum(bonus[p], floor, out=bonus[p])
        return bonus

    def _solve(self, L, force=False):
        """Solve the graph again if it changed, if the estimates moved, or if the stored levels ran out. Small moves
        only count while there is time to spare."""
        g, now = self.graph, self.now
        if not force and self._has_solution(L):
            tol = 0.01 if self._spare(L) > 20.0 * self.solve_time else 0.04
            if not self._moved(self.sol[2], now, tol) and self._differ(self.sol_change, self.change) < 0.1:
                return
        t = time.perf_counter()
        bonus = LEARN * self._delivery_bonus(L)
        self.sol, self.sol_change = g.solve(now, L, bonus) + (now, bonus, {}), self.change
        self.sol_for = g.signature()
        self.solve_time = time.perf_counter() - t

    def _moved(self, a, b, tol):
        return (self._differ(a[0], b[0]) > tol or self._differ(a[2], b[2]) > tol or self._differ(a[3], b[3]) > tol
                or max([abs(x - y) for x, y in zip(a[1], b[1])], default=0.0) > 0.2 * tol)

    def _fringe(self, i0, L0):
        """States that the hopeful policy reaches by a death or a drift and that no route was searched from, the
        most likely first."""
        g, m, sol = self.graph, self.m, self.dream
        d, s = sol[2][1], sol[2][0]
        out = []
        for reach, i, e, odd in self._visited(g, i0, L0, sol):
            if odd and i not in g.done:
                out.append((reach, g.keys[i]))
            if e is not None and e >= 0 and g.edges[e][2] == 2 and g.edges[e][4]:
                t = g.edges[e][3]
                p = reach * d[t] / (d[t] + (1.0 - d[t]) * s[t])
                if p >= REACH:
                    key = list(g.keys[i])
                    key[m.AO + t] = False
                    out.append((p, tuple(key)))
        out.sort(key=lambda x: -x[0])
        return out

    def _widen(self, i0, L0, t_end, count):
        """At the likeliest states of the present policy, try every legal action: where it leads to a state that the
        graph does not know, search routes from there. The solution then decides whether the action is better."""
        m, g = self.m, self.graph
        perf = time.perf_counter
        done = 0
        for _, i, _, _ in self._visited(g, i0, L0, self.sol):
            if done >= count or perf() > t_end:
                break
            if i in g.wide or i in (1, 2):
                continue
            done += 1
            g.wide.add(i)
            key = g.keys[i]
            acts = list(m.moves(key)) + [("S", f, b) for f in range(m.F) for b in m.fports[f] if b != key[m.FO + f]]
            for a in acts:
                st = m.steps(key, [a])[0]
                if st.goal or (st.after in g.index and g.out[g.index[st.after]]):
                    g.add([st], m)
                    continue
                if perf() > t_end:
                    return done
                feas = m.feasible(st.after)
                size = g.size()
                if feas:
                    self._sweep(st.after, feas, 1, perf() + 0.05)
                if g.size() > size:
                    g.add([st], m)
        return done

    def _visited(self, g, i0, L0, sol):
        """Return (path weight, node, chosen edge or None, reached by death or drift), likeliest first.
        Use the estimated steps left at each node. Approximate retries by their mean duration and keep one
        path per node, so the weights guide search and need not equal the probability of ever visiting a node."""
        s, d, q, _, _ = sol[2]
        heap = [(-1.0, 0, i0, L0, False)]
        seen, out, count = set(), [], 0
        while heap and len(seen) < 3000:
            reach, _, i, L, odd = heapq.heappop(heap)
            if i in seen or L <= RESET_STEPS or L - 1 not in sol[0]:
                continue
            seen.add(i)
            a = g.best(i, L, sol)
            e = g.out[i][a] if a is not None else None
            out.append((-reach, i, e, odd))
            if e is None:
                continue
            if e >= 0:
                _, j, dead, t, lethal, _, _ = g.edges[e]
                de = d[t] if lethal else 0.0
                ends = de + (1.0 - de) * s[t]
                after = [(j, 1.0 - de / ends, False), (dead, de / ends, True)]
            else:
                _, j, grp, f = g.sails[-1 - e]
                ports = g.members[grp]
                drift = (1.0 - q[f]) / (len(ports) - 1)
                # A drift back to the current port retries the sail. Condition on the first change of port.
                ends = q[f] + (len(ports) - 2) * drift
                after = [(x, (q[f] if x == j else drift) / ends, x != j) for x in ports if x != i]
            low = L - int(1.0 / ends + 0.5)
            for j, p, odd in after:
                if j not in (1, 2) and -reach * p >= REACH:
                    count += 1
                    heapq.heappush(heap, (reach * p, count, j, low, odd))
        return out

    def _imagine(self, L):
        """The hopeful solution, which guides the searches."""
        g = self.graph
        old = self.dream
        if old is None or self.dream_for != (g.signature(), len(g.done)) or L - 1 not in old[0] \
                or self._moved(old[2], self.now, 0.04):
            g.hopes = {}
            self.dream = g.solve(self.now, L, self.sol[3], HOPE) + (self.now, self.sol[3], g.hopes)
            self.dream_for = (g.signature(), len(g.done))

    def _improve(self, i, L):
        """Search routes from the likeliest unplanned states of the hopeful policy, while time is left, and then
        try other actions in the likeliest states of the real one."""
        m, g = self.m, self.graph
        perf = time.perf_counter
        size = (g.size(), len(g.done))
        for _ in range(ROUNDS):
            if self._spare(L) < 0.1 + 8.0 * self.solve_time or g.size() > MAX_EDGES:
                break
            self._imagine(L)
            todo = self._fringe(i, L)
            if i != 0 and len(todo) < BATCH:
                todo = todo + [x for x in self._fringe(0, L) if x not in todo]
            if not todo:
                break
            for _, key in todo[:BATCH]:
                if self._spare(L) < 0.05 + 4.0 * self.solve_time:
                    break
                g.mark_done(key)
                feas = m.feasible(key)
                if feas:
                    self._sweep(key, feas, 1, perf() + 0.1)
                    if len(feas) > 1:
                        self._route(key, feas, perf() + 0.04, (2.0, 1.3), fallback=False)
        if size != (g.size(), len(g.done)):
            self._solve(L, True)
        spare = self._spare(L)
        if spare > 0.3 + 4.0 * self.solve_time and g.size() < MAX_EDGES:
            size = g.size()
            self._widen(i, L, perf() + min(0.4 * spare, 1.0), 6)
            if g.size() > size:
                self._solve(L, True)
