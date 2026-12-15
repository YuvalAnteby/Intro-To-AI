# Use of AI
#
# LLMs used: Claude Opus 5.5 (Claude Code).
#   - Wrote the code in this file: the expected-cost planner (weighted A* over trucks, ferries and
#     packages), the plan follower that retries failed actions and replans after a truck dies or a
#     ferry drifts, the candidate plans (different delivery orders and subsets), and the cycle / RESET
#     decisions based on a finite-horizon value table over the steps left.
#   - Chose and tuned the design with local test runs on problems built from the Assignment 1 maps
#     (with its own probabilities and rewards), including an exact value-iteration solver for the
#     smallest map that measured how close the controller gets to the optimal policy.
#   - Checked on random problems that only legal actions are chosen and that the time limit is kept.

"""Stochastic Island Logistics controller.

How it works:
  1. Planning. The stochastic world is replaced by a deterministic one where every action costs its
     expected number of attempts (1 / success probability) plus a penalty for the chance that a truck
     dies. A weighted A* (with macro drives along shortest roads) finds plans in that model. A ferry
     with 3 or more ports and a low success probability is steered by aiming at a third port, because a
     failed sail lands on a random other port.
  2. Cycles. After the goal or a RESET the world is back at the initial state, so a run is a sequence
     of cycles. From the initial state several plans are made: all packages, single packages,
     "this package first, then the rest", a greedy order by reward per step, a greedy order by the
     fewest steps, and growing subsets. A value table
     V0[L] (best expected reward with L steps left at the initial state) is built over these plans by
     finite-horizon dynamic programming; it says how many deliveries to make before a RESET.
  3. Acting. The controller follows the chosen plan. A failed action is simply repeated (nothing
     changed). A drifted ferry sails again. A dead truck triggers replanning from the current state.
     At every step the value of continuing is compared with RESET, using the probability of finishing
     each delivery in the steps left. After the goal is reached, the next cycle is chosen again.
  4. Safety. Every returned action is checked against the legal actions of the state; if it is not
     legal, or anything fails, RESET (always legal) is returned instead. Searches have deadlines and
     memory caps, and the controller uses at most SAFETY of the time limit.
"""

import heapq
import math
import time
from array import array
from bisect import bisect_left
from collections import OrderedDict, deque
from fractions import Fraction

id = ["212152896"]

INF = float("inf")

KAPPA = 4.0         # extra plan cost (in steps) per expected truck death
BETA = 0.35         # how much of the movement of the other packages the heuristic adds
PSI = 0.5           # value kept from a delivery that a truck death would have stopped
RESCUE_STEPS = 2    # spare plan steps that keeping that value needs (a RESCUE, and the failed move again)
SAFETY = 0.45       # share of the time limit this controller allows itself
RESET_STEPS = 5
MAX_NODES = 250000    # nodes one search may store (memory)
REPICK_SHARE = 0.05  # share of the time limit for building candidates in picks after failed attempts
SWITCH_GAIN = 0.03  # after a failed attempt, switch only to a plan worth this much more (relative)
PMIN = 1e-12        # success probabilities below this are planned as 0 (their moments would overflow)
LAW_CACHE = 256     # laws of plans (see _Plan.law) kept besides those of the constructor's candidates
LAW_WORDS = 2000000  # and at most this many 8-byte words of them (see _Plan.law), besides the newest
WORDS_ROW = 52      # words counted for one row of a law besides its numbers (an over-estimate, see _Plan.law)
CRED_WORDS = 18     # words counted for a credit record of a row, besides its entries (see _Plan.law)
ENTRY_WORDS = 24    # words counted for one entry (sv, free, pairs) of a credit record, besides its pairs
PAIR_WORDS = 20     # words counted for one (mass, items) pair of an entry, besides its items
ITEM_WORDS = 13     # words counted for one (steps, table) item of a pair (the tables are shared)
RES_REL = 1e-12     # a rescue law (_Model.rlaw) is stored until it is this close to its limit (relative)
RES_MAX = 100000    # and at most this long (later values are the last one)
VAL_MAX = 2.0 ** 1000  # rewards are scaled (by a power of 2) so that 2 (H + 1) (sum of means + G) stays below this
TINY = 2.0 ** -1022   # the smallest normal double: no positive mean reward is scaled below it
LAW_SHIFT = 1000    # laws of failures are computed times 2**LAW_SHIFT, so chances down to 2**-2022 stay normal
LAW_ONE = 2.0 ** LAW_SHIFT
LN2 = math.log(2.0)


# ---------------------------------------------------------------------------------------- model

def _reward_means(game):
    """Exact mean rewards of the packages (in the order of sorted IDs) and the goal reward, as rationals. The
    problem check allows a reward of +inf; it is replaced by a finite value TOP so large that a mean with a +inf in
    it exceeds every finite total of a run by a factor of 2**64 or more (a modified objective, see the proof)."""
    lists = [list(game.package_rewards[p]) for p in sorted(game.package_weight)]
    g = game.goal_reward

    def isinf(x):
        return isinstance(x, float) and math.isinf(x)

    fin = sum((max([Fraction(x) for x in r if not isinf(x)], default=Fraction(0)) for r in lists), Fraction(0))
    if not isinf(g):
        fin += Fraction(g)
    top = (fin + 1) * (2 ** 65 * (int(game.horizon) + 1) * max([len(r) for r in lists] + [1]))

    def ex(x):
        return top if isinf(x) else Fraction(x)

    return [sum(map(ex, r), Fraction(0)) / max(1, len(r)) for r in lists], ex(g)


class _Model:
    """Everything static about the problem, and the deterministic expected-cost planner."""

    def __init__(self, game):
        n = int(game.locations)
        self.n = n
        self.tids = sorted(game.truck_capacity)
        self.fids = sorted(game.ferry_ports)
        self.pids = sorted(game.package_weight)
        T, F, P = len(self.tids), len(self.fids), len(self.pids)
        self.T, self.F, self.P = T, F, P
        self.FO, self.PO = T, T + F                     # offsets inside a world key
        self.tix = {t: i for i, t in enumerate(self.tids)}
        self.fix = {f: i for i, f in enumerate(self.fids)}
        self.pix = {p: i for i, p in enumerate(self.pids)}
        self.cap = [game.truck_capacity[t] for t in self.tids]
        self.w = [game.package_weight[p] for p in self.pids]
        self.goal = [int(game.package_goal[p]) for p in self.pids]
        # mean rewards, exactly (float(sum(r)) overflows for [10**308, 10**308], whose mean is a double), scaled
        # by 2**-k so that no value the controller computes can overflow: every value is at most about
        # (H + 2) (sum of means + G) + 1 (proof, Lemma E.2a); k = 0 unless the rewards are astronomically large.
        # Every absolute margin on values (the tie tolerance, the switch margin, the 1 of the skip margin) is
        # scaled with them (self.unit), so in exact arithmetic the decisions are those of the unscaled problem. A
        # positive mean that the scaling would push below the smallest normal double is raised to it (proof, 1.1)
        means, gx = _reward_means(game)
        big = 2 * (int(game.horizon) + 1) * (sum(means, Fraction(0)) + gx)
        k = 0
        if big > VAL_MAX:
            k = big.numerator.bit_length() - big.denominator.bit_length() + 1 - 1000
        self.rscale = k             # values are in units of 2**k rewards
        self.unit = math.ldexp(1.0, -k)
        sc = Fraction(1, 1 << k)
        self.rmean = [max(float(x * sc), TINY) if x > 0 else 0.0 for x in means]
        self.G = max(float(gx * sc), TINY) if gx > 0 else 0.0
        self.fports = [tuple(sorted(game.ferry_ports[f])) for f in self.fids]
        self.fcap = [int(game.ferry_capacity[f]) for f in self.fids]

        adj = []
        for l in range(n):
            adj.append(sorted(int(v) for v in game.neighbors.get(l, ())))
        self.adj = adj

        # road distances and next hops
        rd = [[INF] * n for _ in range(n)]
        toward = []
        for b in range(n):
            dist = rd[b]
            hop = [-1] * n
            dist[b] = 0
            dq = deque([b])
            while dq:
                u = dq.popleft()
                for v in adj[u]:
                    if dist[v] == INF:
                        dist[v] = dist[u] + 1
                        hop[v] = u
                        dq.append(v)
            toward.append(hop)
        self.rd = rd                                     # symmetric
        self.toward = toward                             # toward[b][a]: next location from a to b

        comp = [-1] * n
        c = 0
        for l in range(n):
            if comp[l] < 0:
                for v in range(n):
                    if rd[l][v] < INF:
                        comp[v] = c
                c += 1
        self.comp = comp

        # components of roads + ferries, for splitting the planning
        parent = list(range(n))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for a in range(n):
            for b in adj[a]:
                parent[find(a)] = find(b)
        for ports in self.fports:
            for q in ports[1:]:
                parent[find(ports[0])] = find(q)
        self.ucomp = [find(l) for l in range(n)]

        # costs
        self.cact, self.cdrive, self.mact, self.vact, self.mdrive, self.vdrive, self.sdrive = [], [], [], [], [], [], []
        self.sact, self.dprob, self.kdrive = [], [], []
        for t in self.tids:
            s = float(game.truck_success_prob[t])
            d = float(game.truck_death_prob[t])
            if s < PMIN:
                s = 0.0     # for s = 1e-200, s * s is 0.0 and the variance below would divide by zero
            self.sact.append(s)
            self.dprob.append(d)
            if s > 0:
                self.cact.append(1.0 / s)
                self.mact.append(1.0 / s)
                self.vact.append((1.0 - s) / (s * s))
            else:
                self.cact.append(INF)
                self.mact.append(INF)
                self.vact.append(0.0)
            pi = d + (1.0 - d) * s
            ok = (1.0 - d) * s
            if ok > 0:
                self.mdrive.append(1.0 / pi)
                self.vdrive.append((1.0 - pi) / (pi * pi))
                self.sdrive.append(ok / pi)
                self.kdrive.append(d / pi)      # the chance that the move kills, computed without cancellation
                self.cdrive.append(1.0 / pi + KAPPA * d / pi)
            else:
                self.mdrive.append(INF)
                self.vdrive.append(0.0)
                self.sdrive.append(0.0)
                self.kdrive.append(0.0)         # never planned (cdrive is infinite)
                self.cdrive.append(INF)
        # rescue laws for the survival credit (rlaw, rescue), built when first needed
        self.rlen = min(int(game.horizon) + 2, RES_MAX)
        self._rlaws, self._resc = {}, {}
        self.r0 = _Rescue(self, ())     # no possible rescuer
        # A failed SAIL{f,a,c} leaves the ferry at a uniform port of P_f - {c}. With 3 or more ports, aiming at
        # a third port c reaches the wanted port b w.p. (1-q)/(|P_f|-1), which beats q when q < 1/|P_f|.
        self.csail, self.vsail, self.aim = [], [], []
        for i, f in enumerate(self.fids):
            q = float(game.ferry_success_prob[f])
            k = len(self.fports[i])
            aim = k >= 3 and (1.0 - q) / (k - 1) > q
            qe = (1.0 - q) / (k - 1) if aim else q
            if qe < PMIN:
                qe = 0.0
            self.aim.append(aim)
            self.csail.append(1.0 / qe if qe > 0 else INF)
            self.vsail.append((1.0 - qe) / (qe * qe) if qe > 0 else 0.0)

        # per truck travel costs over roads and ferries (lower bounds that ignore ferry positions)
        self.DT, self.DT0, self.dtk, self.dtk0 = [], [], [], []
        memo = {}
        for i in range(T):
            k = (self.cdrive[i], self.cact[i])
            if k not in memo:
                memo[k] = self._travel(self.cdrive[i], self.cdrive[i], self.cact[i])
            self.DT.append(memo[k])
            self.dtk.append(k)
            # without the death penalty, for lower bounds on the expected number of steps
            k0 = ("m", self.mdrive[i], self.mact[i])
            if k0 not in memo:
                memo[k0] = self._travel(self.mdrive[i], self.mdrive[i], self.mact[i])
            self.DT0.append(memo[k0])
            self.dtk0.append(k0)
        self._memo = memo
        self._rows = {}

        deg3 = {l for l in range(n) if len(adj[l]) >= 3}
        ports = set()
        for ps in self.fports:
            ports.update(ps)
        self.relay = frozenset(deg3 | ports)

        # the least number of DRIVEs between two locations over roads alone, and n if there is no such route (more
        # than any road route needs); only the survival credit of _eval uses it (a heuristic)
        self.hop = []
        for src in range(n):
            h = [n] * n
            h[src] = 0
            front = [src]
            while front:
                nxt = []
                for a in front:
                    for b in adj[a]:
                        if h[b] == n:
                            h[b] = h[a] + 1
                            nxt.append(b)
                front = nxt
            self.hop.append(h)

    def _travel(self, cd, cb, ca):
        n = self.n
        edges = [[] for _ in range(n)]
        if cd < INF:
            for a in range(n):
                for b in self.adj[a]:
                    edges[a].append((b, cd))
        if cb < INF and ca < INF:
            for f, ports in enumerate(self.fports):
                cs = self.csail[f]
                if cs == INF:
                    continue
                c = cb + cs + ca
                for a in ports:
                    for b in ports:
                        if a != b:
                            edges[a].append((b, c))
        D = []
        for src in range(n):
            dist = [INF] * n
            dist[src] = 0.0
            pq = [(0.0, src)]
            while pq:
                d0, u = heapq.heappop(pq)
                if d0 > dist[u]:
                    continue
                for v, c in edges[u]:
                    nd = d0 + c
                    if nd < dist[v]:
                        dist[v] = nd
                        heapq.heappush(pq, (nd, v))
            D.append(dist)
        return D

    def sail_action(self, f, a, b):
        """The engine action that best moves ferry f from port a to port b (see self.aim)."""
        if self.aim[f]:
            for c in self.fports[f]:
                if c != a and c != b:
                    return "SAIL{%d,%d,%d}" % (self.fids[f], a, c)
        return "SAIL{%d,%d,%d}" % (self.fids[f], a, b)

    def dmin(self, trucks, zero=False):
        """Travel costs over roads and ferries in which every move costs the least it costs any of the given
        trucks. A package that changes trucks on the way pays at least this (lower bounds for mixed trucks)."""
        dr = [self.mdrive[t] if zero else self.cdrive[t] for t in trucks]
        ac = [self.mact[t] if zero else self.cact[t] for t in trucks]
        cd = min(dr) if dr else INF
        ca = min(ac) if ac else INF
        k = ("min", cd, ca)
        D = self._memo.get(k)
        if D is None:
            D = self._travel(cd, cd, ca)
            self._memo[k] = D
        return k, D

    def row(self, t, tl, fport, zero=False):
        """Travel costs of truck t from where it is: tl is its key code, fport the port of its ferry if it is
        aboard. A truck aboard ferry f at port a either disembarks there or sails to another port b first
        (it does not have to board again)."""
        if tl < self.n:
            return (self.DT0[t] if zero else self.DT[t])[tl]
        if zero:
            return self.arow(self.dtk0[t], self.DT0[t], self.mact[t], tl - self.n, fport)
        return self.arow(self.dtk[t], self.DT[t], self.cact[t], tl - self.n, fport)

    def arow(self, dk, D, ca, f, fport):
        """Row of a truck aboard ferry f at fport whose disembark costs ca, with travel matrix D (key dk)."""
        k = (dk, ca, f, fport)
        r = self._rows.get(k)
        if r is None:
            r = [ca + x for x in D[fport]]
            cs = self.csail[f]
            if cs < INF:
                for b in self.fports[f]:
                    if b != fport:
                        Db = D[b]
                        for x in range(self.n):
                            v = cs + ca + Db[x]
                            if v < r[x]:
                                r[x] = v
            self._rows[k] = r
        return r

    # ------------------------------------------------------------------ keys

    def key_of(self, state):
        n, fix, tix, pix = self.n, self.fix, self.tix, self.pix
        trucks_t, ferries_t, packages_t, _ = state
        tl, alive = [], []
        for _, loc, _, al in trucks_t:
            if loc[0] == "at":
                tl.append(int(loc[1]))
            else:
                tl.append(n + fix[loc[1]])
            alive.append(bool(al))
        fp = [int(port) for _, port, _ in ferries_t]
        pl = [-1] * self.P
        for pid, loc in packages_t:
            if loc[0] == "at":
                pl[pix[pid]] = int(loc[1])
            else:
                pl[pix[pid]] = n + tix[loc[1]]
        return tuple(tl) + tuple(fp) + tuple(pl) + tuple(alive)

    def pos(self, key, t):
        c = key[t]
        return c if c < self.n else key[self.FO + c - self.n]

    def trow(self, key, t, zero=False):
        c = key[t]
        return self.row(t, c, key[self.FO + c - self.n] if c >= self.n else -1, zero)

    def helper(self, key, p, t):
        """The possible rescuers of package p if truck t dies, as a _Rescue (see rescue): the trucks u other than t
        with room for p, a usable action cost, a move they can survive (sdrive > 0) and a finite travel cost from
        where they stand in key to p's destination (ferries included); r0 if there is none. Whether u is alive is
        not checked (see the proof, D.6). Only the survival credit of _eval uses this (a heuristic)."""
        g = self.goal[p]
        us = tuple(u for u in range(self.T)
                   if u != t and self.sdrive[u] > 0.0 and self.cap[u] >= self.w[p] and self.cact[u] < INF
                   and self.trow(key, u)[g] < INF)
        return self.rescue(us)

    def rlaw(self, u, nm):
        """cdf[m], m = 0, 1, ..., of the chance that truck u, standing by a dead truck, does RESCUE, nm DRIVEs and
        UNLOAD within m attempts: a RESCUE or UNLOAD succeeds w.p. s, a DRIVE succeeds w.p. (1 - d) s and kills
        w.p. d (the engine's rules). The law of the attempts is built stage by stage like _Plan.law (every term is
        >= 0, so the cdf never falls). Stored up to m = rlen - 1, or until it is within RES_REL (relative) of its
        limit sdrive**nm; later values are the last one. Cached per (s, d, nm)."""
        key = (self.sact[u], self.dprob[u])
        sd = self.sdrive[u]
        got = self._rlaws.get(key)
        if got is None:
            s = key[0]
            f = [1.0] + [0.0] * (self.rlen - 1)
            f = _stage(_stage(f, s, 1.0 - s), s, 1.0 - s)      # RESCUE and UNLOAD
            got = self._rlaws[key] = [0, f, {0: _trim(f, 1.0)}]
        tabs = got[2]
        if nm not in tabs:
            s, d = key
            ok, stay = (1.0 - d) * s, (1.0 - d) * (1.0 - s)
            while got[0] < nm:
                got[1] = _stage(got[1], ok, stay)
                got[0] += 1
                tabs[got[0]] = _trim(got[1], sd ** got[0])
        return tabs[nm]

    def rescue(self, us):
        """The _Rescue of the trucks us (a tuple; r0 for none). Cached per tuple, so equal tuples give the same
        object."""
        got = self._resc.get(us)
        if got is None:
            got = self.r0 if not us else _Rescue(self, us)
            self._resc[us] = got
        return got

    def inside(self, key, t):
        """The packages inside truck t in key."""
        c = self.n + t
        PO = self.PO
        return tuple(p for p in range(self.P) if key[PO + p] == c)

    def feasible(self, key):
        """Undelivered packages that some live truck can still bring to their destination."""
        n, T, PO = self.n, self.T, self.PO
        alive = key[T + self.F + self.P:]
        out = []
        for p in range(self.P):
            c = key[PO + p]
            if c < 0:
                continue
            g = self.goal[p]
            ok = False
            x = -1
            if c >= n and alive[c - n]:
                t = c - n
                if self.cact[t] < INF:
                    ok = self.trow(key, t)[g] < INF
                    if not ok and key[t] < n:
                        x = key[t]          # it may still unload here for another truck to take on
            else:
                x = c if c < n else key[c - n]
            if not ok and x >= 0:
                for t in range(T):
                    if alive[t] and self.cap[t] >= self.w[p] and self.cact[t] < INF and t != c - n:
                        if self.trow(key, t)[x] + self.DT[t][x][g] < INF:
                            ok = True
                            break
            if ok:
                out.append(p)
        return out

    # ------------------------------------------------------------------ search

    def search(self, key, tgt, act_trucks, act_ferries, deadline, weight, max_exp, ub=INF):
        """Weighted A* on the deterministic expected-cost model. Returns (macro actions, cost) or None.
        Nodes whose cost reaches ub are dropped (ub is the cost of a plan found before)."""
        n, T, F, P = self.n, self.T, self.F, self.P
        FO, PO = 1 + T, 1 + T + F
        cap, w, goal = self.cap, self.w, self.goal
        cact, cdrive, csail = self.cact, self.cdrive, self.csail
        rd, comp, DT, relay = self.rd, self.comp, self.DT, self.relay
        fports, fcap = self.fports, self.fcap
        row = self.row
        alive = key[T + F + P:]
        start = (-1,) + key[:T + F + P]
        live = tuple(t for t in act_trucks if alive[t] and cact[t] < INF)
        act_ferries = tuple(f for f in act_ferries if csail[f] < INF)
        tgt = tuple(tgt)
        tgtset = frozenset(tgt)
        carriers = {}
        hl = {}
        for p in tgt:
            cs = [t for t in live if cap[t] >= w[p]]
            carriers[p] = cs
            hl[p] = 2.0 * min(cact[t] for t in cs) if cs else INF
        beta = BETA

        # identical packages (same weight, destination, and both targets or not) are interchangeable
        classes = {}
        for p in range(P):
            classes.setdefault((w[p], goal[p], p in tgtset), []).append(p)
        # forced unloads: targets first, then the higher mean reward (the order matters only when the horizon
        # cuts the plan short; all of a truck's packages for a place are unloaded in one forced chain)
        rmean = self.rmean
        uorder = [(0 if p in tgtset else 1, -rmean[p], p) for p in range(P)]
        multi = [ps for ps in classes.values() if len(ps) > 1]
        if multi:
            multi = [tuple(PO + p for p in ps) for ps in multi]

            def canon(s):
                l = None
                for ix in multi:
                    prev = -2
                    for i in ix:
                        v = s[i]
                        if v < prev:
                            break
                        prev = v
                    else:
                        continue
                    if l is None:
                        l = list(s)
                    vals = sorted([s[i] for i in ix])
                    for i, v in zip(ix, vals):
                        l[i] = v
                return s if l is None else tuple(l)
        else:
            def canon(s):
                return s
        # of identical ferries docked at the same port, only the cheapest to sail moves or takes a truck
        fclass = {}
        for f in act_ferries:
            fclass.setdefault((fports[f], fcap[f]), []).append(f)
        better = {f: [] for f in act_ferries}
        for fs in fclass.values():
            for f in fs:
                better[f] = [g for g in fs if (csail[g], g) < (csail[f], f)]

        # hlow charges every move of a package at the least any live truck pays for it (Dm), so it stays a
        # lower bound when packages change trucks on the way (trucks may differ in s and d)
        dmk, Dm = self.dmin(live)
        arow = self.arow

        def h(s):
            # two values: the search is guided by the first; the second (hlow) prunes against the best plan so far.
            # The guide charges a package as if its truck carried it all the way and a truck aboard a ferry as
            # if it stood at the ferry's port, which steers the weighted search better on the maps tried.
            hand = 0.0
            mx = 0.0
            mxg = 0.0
            sm = 0.0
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
                        if gb == INF:
                            # a truck that cannot drive may unload here for another truck
                            for t2 in carriers[p]:
                                if t2 != t:
                                    tl2 = s[1 + t2]
                                    v = row(t2, tl2, s[FO + tl2 - n] if tl2 >= n else -1)[tl] + DT[t2][tl][g]
                                    if v < gb:
                                        gb = v
                    else:
                        fp = s[FO + tl - n]
                        best = arow(dmk, Dm, cact[t], tl - n, fp)[g]
                        gb = DT[t][fp][g]
                    hand += cact[t]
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
                if gb == INF:
                    gb = best
                sm += gb
                if gb > mxg:
                    mxg = gb
                if best > mx:
                    mx = best
            return hand + mxg + beta * (sm - mxg), hand + mx

        def expand(s):
            focus = s[0]
            loads = [0] * T
            lying = {}
            indead = {}
            carried = [[] for _ in range(T)]
            for p in range(P):
                c = s[PO + p]
                if c < 0:
                    continue
                if c < n:
                    if p in tgtset:
                        if c in lying:
                            lying[c].append(p)
                        else:
                            lying[c] = [p]
                else:
                    t = c - n
                    loads[t] += w[p]
                    if alive[t]:
                        carried[t].append(p)
                    elif p in tgtset:
                        x = s[1 + t]
                        if x in indead:
                            indead[x].append(p)
                        else:
                            indead[x] = [p]
            # a live truck standing at the destination of a package it carries unloads it now
            for t in live:
                l = s[1 + t]
                if l < n:
                    pick = -1
                    for p in carried[t]:
                        if goal[p] == l and (pick < 0 or uorder[p] < uorder[pick]):
                            pick = p
                    if pick >= 0:
                        ns = list(s)
                        ns[0] = -1
                        ns[PO + pick] = -1
                        return [(("U", pick, t), tuple(ns), cact[t])]
            occ = [0] * F
            for t in range(T):
                c = s[1 + t]
                if c >= n:
                    occ[c - n] += 1
            room_at = {}
            for f in act_ferries:
                if occ[f] < fcap[f]:
                    port = s[FO + f]
                    if port in room_at:
                        room_at[port].append(f)
                    else:
                        room_at[port] = [f]
            out = []
            if focus >= 0:
                movers = (focus >> 1,)
                after_drive = (focus & 1) == 0
            else:
                movers = live
                after_drive = False
            for t in movers:
                c = s[1 + t]
                if c >= n:
                    if focus < 0:
                        f = c - n
                        ns = list(s)
                        ns[1 + t] = s[FO + f]
                        out.append((("E", t, f), tuple(ns), cact[t]))
                    continue
                l = c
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
                        d = s[PO + p] - n
                        ns = list(s)
                        ns[0] = lf
                        ns[PO + p] = n + t
                        out.append((("R", p, d, t), tuple(ns), cact[t]))
                mine = carried[t]
                carrying_tgt = False
                for p in mine:
                    if p in tgtset:
                        carrying_tgt = True
                        break
                if carrying_tgt and (l in relay or cdrive[t] == INF):
                    for p in mine:
                        if p in tgtset:
                            ns = list(s)
                            ns[0] = -1
                            ns[PO + p] = l
                            out.append((("U", p, t), tuple(ns), cact[t]))
                for f in room_at.get(l, ()):
                    skip = False
                    for g in better[f]:
                        if s[FO + g] == l and occ[g] == occ[f]:
                            skip = True
                            break
                    if skip:
                        continue
                    ns = list(s)
                    ns[0] = -1
                    ns[1 + t] = n + f
                    out.append((("B", t, f), tuple(ns), cdrive[t]))
                if after_drive:
                    continue
                dests = set(room_at)
                for x, ps in lying.items():
                    for p in ps:
                        if w[p] <= room:
                            dests.add(x)
                            break
                for x, ps in indead.items():
                    for p in ps:
                        if w[p] <= room:
                            dests.add(x)
                            break
                for p in mine:
                    dests.add(goal[p])
                if carrying_tgt:
                    dests |= relay
                dests.discard(l)
                rdl = rd[l]
                cdt = cdrive[t]
                df = t << 1
                for x in dests:
                    dd = rdl[x]
                    if dd == INF:
                        continue
                    ns = list(s)
                    ns[0] = df
                    ns[1 + t] = x
                    out.append((("D", t, x), tuple(ns), dd * cdt))
            if focus < 0 and act_ferries:
                comps = set()
                for t in live:
                    c = s[1 + t]
                    if c < n:
                        comps.add(comp[c])
                for f in act_ferries:
                    a = s[FO + f]
                    if occ[f] == 0:
                        skip = False
                        for g in better[f]:
                            if s[FO + g] == a and occ[g] == 0:
                                skip = True
                                break
                        if skip:
                            continue
                    for b in fports[f]:
                        if b == a:
                            continue
                        if occ[f] == 0 and comp[b] not in comps:
                            continue
                        ns = list(s)
                        ns[FO + f] = b
                        out.append((("S", f, b), tuple(ns), csail[f]))
            return out

        h0, _ = h(start)
        if h0 == INF:
            return None
        cnt = 0
        heap = [(weight * h0, 0.0, 0, start)]
        c0 = canon(start)
        gbest = {c0: 0.0}
        par = {start: None}
        hcache = {c0: (h0, 0.0)}
        closed = set()
        exp = 0
        pops = 0
        cap2 = 3 * MAX_NODES
        perf = time.perf_counter
        while heap:
            # limits, checked every 128 pops (a pop of an already closed node counts too)
            pops += 1
            if (pops & 127) == 0 and (perf() > deadline or exp > max_exp or len(gbest) > MAX_NODES
                                      or len(heap) > cap2 or len(par) > cap2 or len(hcache) > cap2):
                return None
            _, ng, _, s = heapq.heappop(heap)
            cs = canon(s)
            if cs in closed:
                continue
            g = -ng
            done = True
            for p in tgt:
                if s[PO + p] >= 0:
                    done = False
                    break
            if done:
                acts = []
                x = s
                while par[x] is not None:
                    prev, a = par[x]
                    acts.append(a)
                    x = prev
                acts.reverse()
                return acts, g
            closed.add(cs)
            exp += 1
            for a, ns, c in expand(s):
                g2 = g + c
                if g2 >= ub:
                    continue
                cn = canon(ns)
                if cn in closed:
                    continue
                old = gbest.get(cn)
                if old is not None and old <= g2 + 1e-9:
                    continue
                hh = hcache.get(cn)
                if hh is None:
                    hh = h(ns)
                    hcache[cn] = hh
                hv, hlow = hh
                if hv == INF or g2 + hlow >= ub:
                    continue
                gbest[cn] = g2
                par[ns] = (s, a)
                cnt += 1
                heapq.heappush(heap, (g2 + weight * hv, -g2, cnt, ns))
        return None

    def lower_bound(self, key, tgt):
        """Lower bounds of the expected steps (no death penalty, no sharing between packages): to deliver all
        of tgt, and to deliver the cheapest single package of tgt. Returns (all, single). Every move of a
        package is charged the least any live truck pays for it, so packages may change trucks on the way."""
        n, T, F, P = self.n, self.T, self.F, self.P
        alive = key[T + F + P:]
        live = [t for t in range(T) if alive[t] and self.mact[t] < INF]
        dmk, Dm = self.dmin(live, True)
        mx = 0.0
        hand = 0.0
        single = INF
        for p in tgt:
            c = key[T + F + p]
            if c < 0:
                continue
            g = self.goal[p]
            if c >= n and alive[c - n]:
                t = c - n
                tl = key[t]
                if tl < n:
                    best = Dm[tl][g]
                else:
                    best = self.arow(dmk, Dm, self.mact[t], tl - n, key[self.FO + tl - n])[g]
                hp = self.mact[t]
            else:
                x = c if c < n else key[c - n]
                best = INF
                m = INF
                dx = Dm[x][g]
                for t in live:
                    if self.cap[t] >= self.w[p]:
                        m = min(m, self.mact[t])
                        best = min(best, self.trow(key, t, True)[x] + dx)
                hp = 2 * m
            hand += hp
            mx = max(mx, best)
            single = min(single, hp + best)
        return hand + mx, single

    # ------------------------------------------------------------------ plans

    def plan(self, key, tgt, deadline, weights=(2.0, 1.5), must=True):
        """Plan the delivery of tgt from key. Independent parts of the map are planned one by one."""
        n, T = self.n, self.T
        groups = {}
        for p in tgt:
            c = key[T + self.F + p]
            if c < 0:
                continue                    # delivered already (by an earlier plan or a forced unload)
            x = c if c < n else self.pos(key, c - n)
            groups.setdefault(self.ucomp[x], []).append(p)
        parts = []
        for u, ps in groups.items():
            trucks = [t for t in range(T) if self.ucomp[self.pos(key, t)] == u]
            ferries = [f for f in range(self.F) if self.ucomp[key[self.FO + f]] == u]
            parts.append((u, ps, trucks, ferries))
        macros = []
        cost = 0.0
        summary = []
        for i, (u, ps, trucks, ferries) in enumerate(parts):
            now = time.perf_counter()
            share = (deadline - now) / (len(parts) - i)
            res = self.robust_search(key, ps, trucks, ferries, now + share, weights, must)
            if res is None:
                return None
            acts, c = res
            reward = sum(self.rmean[p] for p in ps)
            summary.append((reward / max(c, 1e-9), acts, c))
        summary.sort(key=lambda x: -x[0])
        for _, acts, c in summary:
            macros.extend(acts)
            cost += c
        return macros, cost

    def robust_search(self, key, ps, trucks, ferries, deadline, weights, must=True):
        """Anytime: a quick weighted search first, then smaller weights while time is left.
        Keeps the cheapest plan. If nothing is found, greedier searches are tried."""
        best = None
        perf = time.perf_counter
        n = len(weights)
        for i, wgt in enumerate(weights):
            now = perf()
            left = deadline - now
            if left <= 0:
                break
            dl = now + (left * 0.4 if i == 0 and n > 1 else left / max(1, n - i))
            res = self.search(key, ps, trucks, ferries, dl, wgt, 2000000, best[1] - 1e-6 if best else INF)
            if res is not None and (best is None or res[1] < best[1]):
                best = res
        if best is None and (must or perf() < deadline):
            for wgt in (5.0, 20.0):
                now = perf()
                dl = max(deadline, now + 0.05) if wgt == 20.0 else max(now + (deadline - now) * 0.5, now + 0.03)
                best = self.search(key, ps, trucks, ferries, dl, wgt, 2000000)
                if best is not None:
                    break
        return best

    def expand(self, key, macros, K0):
        """Turn macro actions into engine actions with their predicted keys and statistics."""
        n, T, F, P = self.n, self.T, self.F, self.P
        FO, PO = T, T + F
        tids, fids, pids = self.tids, self.fids, self.pids
        cur = list(key)
        steps = []

        for a in macros:
            kind = a[0]
            if kind == "D":
                _, t, x = a
                v = cur[t]
                while v != x:
                    u = self.toward[x][v]
                    before = tuple(cur)
                    cur[t] = u
                    steps.append(_Step("DRIVE{%d,%d,%d}" % (tids[t], v, u), before, tuple(cur),
                                       self.mdrive[t], self.vdrive[t], self.sdrive[t], -1, False, None,
                                       None, t, self.inside(before, t), self.kdrive[t]))
                    v = u
            elif kind == "L" or kind == "R":
                if kind == "L":
                    _, p, t = a
                    act = "LOAD{%d,%d}" % (pids[p], tids[t])
                else:
                    _, p, d, t = a
                    act = "RESCUE{%d,%d,%d}" % (pids[p], tids[d], tids[t])
                before = tuple(cur)
                cur[PO + p] = n + t
                steps.append(_Step(act, before, tuple(cur), self.mact[t], self.vact[t], 1.0, -1, False, None,
                                   None, t))
            elif kind == "U":
                _, p, t = a
                before = tuple(cur)
                here = cur[t]
                act = "UNLOAD{%d,%d}" % (pids[p], tids[t])
                if here == self.goal[p]:
                    cur[PO + p] = -1
                    hp = self.helper(before, p, t)
                    if all(cur[PO + q] < 0 for q in range(P)):
                        steps.append(_Step(act, before, K0, self.mact[t], self.vact[t], 1.0, p, True, None, hp, t))
                        cur = list(K0)
                        break
                    steps.append(_Step(act, before, tuple(cur), self.mact[t], self.vact[t], 1.0, p, False, None, hp,
                                       t))
                else:
                    cur[PO + p] = here
                    steps.append(_Step(act, before, tuple(cur), self.mact[t], self.vact[t], 1.0, -1, False, None,
                                       None, t))
            elif kind == "B":
                _, t, f = a
                before = tuple(cur)
                cur[t] = n + f
                steps.append(_Step("BOARD{%d,%d}" % (tids[t], fids[f]), before, tuple(cur),
                                   self.mdrive[t], self.vdrive[t], self.sdrive[t], -1, False, None,
                                   None, t, self.inside(before, t), self.kdrive[t]))
            elif kind == "E":
                _, t, f = a
                before = tuple(cur)
                cur[t] = cur[FO + f]
                steps.append(_Step("DISEMBARK{%d,%d}" % (tids[t], fids[f]), before, tuple(cur),
                                   self.mact[t], self.vact[t], 1.0, -1, False, None, None, t))
            elif kind == "S":
                _, f, b = a
                before = tuple(cur)
                src = cur[FO + f]
                cur[FO + f] = b
                steps.append(_Step(self.sail_action(f, src, b), before, tuple(cur),
                                   self.csail[f], self.vsail[f], 1.0, -1, False, (f, b)))
        return steps


def _trim(f, lim):
    """The cdf of the law f, stored up to its first value within RES_REL (relative) of lim (its limit)."""
    lim *= 1.0 - RES_REL
    cdf = []
    tot = 0.0
    for v in f:
        tot += v
        cdf.append(tot)
        if tot >= lim:
            break
    return cdf


def _stage(f, p, x):
    """The law of the attempts after one more stage, from the law f: the stage succeeds w.p. p per attempt and is
    tried again w.p. x (p + x < 1 when it can kill): h[t] = p f[t-1] + x h[t-1]."""
    h = [0.0] * len(f)
    acc = 0.0
    for t in range(1, len(f)):
        acc = p * f[t - 1] + x * acc
        h[t] = acc
    return h


class _Rescue:
    """The possible rescuers us of a delivery (_Model.helper). table(nm)[m] is the largest chance that one of them
    does RESCUE, nm DRIVEs and UNLOAD within m attempts (past its end: the last value). Compared by identity."""
    __slots__ = ("mdl", "us", "tabs")

    def __init__(self, mdl, us):
        self.mdl, self.us, self.tabs = mdl, us, {}

    def table(self, nm):
        got = self.tabs.get(nm)
        if got is None:
            if not self.us:
                got = [0.0]
            else:
                ts = [self.mdl.rlaw(u, nm) for u in self.us]
                got = ts[0] if len(ts) == 1 else [max(t[m] if m < len(t) else t[-1] for t in ts)
                                                  for m in range(max(map(len, ts)))]
            self.tabs[nm] = got
        return got


class _Step:
    """One engine action of a plan. helper, for a delivery, is _Model.helper (a _Rescue) of the delivering truck in
    the key before it; tk is the acting truck (-1 for a SAIL); carry, for a step a truck can die in, the packages
    in that truck; kill the chance that the step, tried until it resolves, kills its truck (positive exactly when
    it is a DRIVE or BOARD of a truck with d > 0). helper, tk, carry and kill are used only by the survival credit
    of _eval (a heuristic)."""
    __slots__ = ("action", "before", "after", "mean", "var", "surv", "pkg", "goal", "sail", "helper", "tk", "carry",
                 "kill")

    def __init__(self, action, before, after, mean, var, surv, pkg, goal, sail, helper=None, tk=-1, carry=(),
                 kill=0.0):
        self.action = action
        self.before = before
        self.after = after
        self.mean = mean
        self.var = var
        self.surv = surv
        self.pkg = pkg
        self.goal = goal
        self.sail = sail
        self.helper = helper
        self.tk = tk
        self.carry = carry
        self.kill = kill


class _Credit:
    """Bookkeeping of the survival credit of _eval (a heuristic; proof, D.6) along a plan from its start a: lsu, the
    log survival of each truck's steps since a; and since a or the last goal step: cq, per (truck, package), the
    number of the truck's steps that can kill (its moves) with the package inside; kills, per truck, a death entry
    (pk, truck, cq before the step of the packages inside, step index, location) for each such step, where pk is
    the chance that the truck dies there (it survived its own steps since a) and the location is where it stands
    (a truck that dies stays there); car, the trucks that carried each package; and ev, these entries and the
    deliveries in order. Deaths of different trucks are independent (each is drawn on the truck's own actions)."""
    __slots__ = ("mdl", "lsu", "cq", "kills", "car", "ev")

    def __init__(self, mdl, lsu=None):
        self.mdl = mdl
        self.lsu = {} if lsu is None else lsu
        self.cq, self.kills, self.car, self.ev = {}, {}, {}, []

    def kill(self, st, k):
        t = st.tk
        lt = self.lsu.get(t, 0.0)
        pk = math.exp(lt) * st.kill
        self.lsu[t] = lt + (math.log(st.surv) if st.surv > 0 else -50.0)   # as in _Plan.ls
        before = {}
        for q in st.carry:
            c = self.cq.get((t, q), 0)
            before[q] = c
            self.cq[t, q] = c + 1
            self.car.setdefault(q, set()).add(t)
        e = (pk, t, before, k, self.mdl.pos(st.before, t))   # the truck stays where it is if it dies
        self.kills.setdefault(t, []).append(e)
        self.ev.append(e)

    def _record(self, stop, pairs):
        """(blk, entries): blk is the survival of the trucks without a death that can stop the reward (stop: their
        mass of such deaths), and entries hold, for each other truck u, (sv_u, free_u, pairs_u): its survival, the
        chance that it dies at a step that cannot stop the reward, and (mass, items) pairs (see _credit)."""
        ents = []
        lb = 0.0
        for u, lu in self.lsu.items():
            if u in stop:
                tot = -math.expm1(lu) if lu < 0.0 else 0.0
                ents.append((math.exp(lu), max(0.0, tot - stop[u]), tuple(pairs[u])))
            else:
                lb += lu
        return math.exp(lb), tuple(ents)

    def delivery(self, st, j):
        """The credit record of the delivery st (plan step j) of package q by truck t. A death of t since a or the
        last goal step, or of a truck with q inside, can stop it; it gets the chance that a rescuer (st.helper) does
        RESCUE, nm DRIVEs and UNLOAD in time, where nm is the least of the dead truck's moves with q inside from the
        death up to here and the road distance (hop, n if there is no road route) from where it died to q's
        destination (1 if q was not inside), and the attempts allowed are the plan steps from the death to here plus
        the spare steps."""
        t, q = st.tk, st.pkg
        h = st.helper
        hg = self.mdl.hop
        g = self.mdl.goal[q]
        stop, pairs = {}, {}
        for u in {t} | self.car.get(q, set()):
            for pk, _, before, k, x in self.kills.get(u, ()):
                if q in before:
                    nm = min(self.cq[u, q] - before[q], hg[x][g])
                elif u == t:
                    nm = 1
                else:
                    continue
                stop[u] = stop.get(u, 0.0) + pk
                pairs.setdefault(u, []).append((pk, ((j - k, h.table(nm)),)))
        got = self._record(stop, pairs)
        self.ev.append((None, t, q, h, dict(self.cq), j))
        return got

    def goal(self, r0):
        """The credit record of the goal reward at the delivery just recorded: a death at a step k can stop the
        later deliveries by its truck and of the packages inside it (D_k); it gets the least of their rescue
        chances (as in delivery; 0 if one has no rescuer; if none can be stopped, it cannot stop the goal)."""
        byt, byp = {}, {}
        stop, pairs = {}, {}
        hg, goal = self.mdl.hop, self.mdl.goal
        for ev in reversed(self.ev):
            if ev[0] is None:
                _, t, q, h, cq, j = ev
                byt.setdefault(t, []).append((q, h, cq, j))
                byp[q] = (q, h, cq, j)
                continue
            pk, t, before, k, x = ev
            later = list(byt.get(t, ()))
            for q in before:
                if q in byp:
                    later.append(byp[q])
            if not later:
                continue
            stop[t] = stop.get(t, 0.0) + pk
            ps = pairs.setdefault(t, [])
            if all(dl[1] is not r0 for dl in later):
                items = {}
                for q, h, cq, j in later:
                    nm = min(cq.get((t, q), 0) - before[q], hg[x][goal[q]]) if q in before else 1
                    items[j - k, nm, h] = None
                ps.append((pk, tuple((o, h.table(nm)) for o, nm, h in items)))
        return self._record(stop, pairs)


def _credit(cr, r):
    """The survival weight of a credit record (blk, entries) with r spare plan steps (a heuristic; proof, D.6):
    sv + PSI (A - sv), where sv = blk times the survivals of the entries is the chance that no truck dies, and
    A is the product, over the entries (sv_u, free, pairs), of sv_u + free + the sum of mass * the least of
    table[o + r] over the items (o, table) of a pair: the chance that every truck either lives, dies where it
    cannot stop the reward, or dies where it can and is rescued in time. table[i] is the chance that a rescuer
    does RESCUE, nm DRIVEs and UNLOAD within i attempts (past its end: its last value) and o is the number of plan
    steps from the death to the delivery. Non-decreasing in r, and in exact arithmetic between sv and 1."""
    blk, ents = cr
    sv = blk
    a = 1.0
    for su, free, pairs in ents:
        c = free
        for mass, items in pairs:
            c += mass * min(t[o + r] if o + r < len(t) else t[-1] for o, t in items)
        sv *= su
        a *= su + c
    return sv + PSI * (a - sv)


class _Plan:
    """A list of steps with prefix sums of their expected durations and of their log survival, and, per start
    position, the exact law of the failures up to each delivery (see law)."""

    def __init__(self, steps, mdl):
        self.steps = steps
        self.mdl = mdl
        rmean = mdl.rmean
        m = [0.0]
        ls = [0.0]
        dels = []
        for i, st in enumerate(steps):
            m.append(m[-1] + st.mean)
            ls.append(ls[-1] + (math.log(st.surv) if st.surv > 0 else -50.0))
            if st.pkg >= 0:
                dels.append((i, rmean[st.pkg], st.goal))
        self.m, self.ls, self.dels = m, ls, dels
        self.dpos = [d[0] for d in dels]
        self.full = bool(dels) and dels[-1][2]
        self.laws = {}      # start a -> (L, rows, fin, words), see law
        self.kept = False   # the constructor's candidates keep their laws (the others are in an LRU cache)

    def mean(self, a, b):
        """Expected attempts of steps a..b-1. A difference of prefix sums loses the small terms when a step before
        a is huge (a mean of 1e12 absorbs later means of 2), so then sum directly."""
        mu = self.m[b] - self.m[a]
        if mu < 1e-6 * self.m[b]:
            mu = math.fsum(self.steps[k].mean for k in range(a, b))
        return mu

    def credit0(self, q):
        """The credit record (see law) of the first delivery of package q from step 0, and its step; None and -1 if
        there is none."""
        cr = _Credit(self.mdl)
        for k, st in enumerate(self.steps):
            if st.kill > 0.0:
                cr.kill(st, k)
            if st.pkg >= 0:
                got = cr.delivery(st, k)
                if st.pkg == q:
                    return got, k
                if st.goal:
                    cr = _Credit(self.mdl, cr.lsu)
        return None, -1

    def law(self, a, L):
        """From step a with L steps left: rows (j, reward, goal, mu, sv, lsv, cd, cg, cdf) for the deliveries
        j >= a with j - a + 1 <= L, and fin = cdf of the last step (None if it is more than L steps away).
        mu is the expected number of attempts of steps a..j (summed between deliveries, so each step is re-summed at
        most once), sv the chance that no truck dies in them and lsv its logarithm. cd and cg (None if j is not a
        goal step) are the credit records (blk, entries) of the delivery and of the goal reward (see _Credit and
        _credit): per truck, its deaths in a..j that can stop the reward get the chance of a rescue in time, the
        others count as kept. With N = min(n - a, L) steps and K <= N steps that can kill since the last goal step,
        the bookkeeping costs O(P) per step that can kill, O(T P + T + K) per delivery and O(K (N + P)) per goal
        step, besides the rescue tables it builds (shared with the model, proof D.7).
        cdf[r] is 2**LAW_SHIFT times the exact chance that they have at most r failures in all, for
        r = 0..L - (j - a + 1) (stored up to the first value >= LAW_ONE; later values are LAW_ONE). The factor
        2**LAW_SHIFT is exact and keeps chances down to 2**-2022 normal doubles. Each step's failures before it
        resolves are geometric, P(F_k = t) = p x**t with p = 1/mean, x = 1 - p, so the law of the sum after one
        more step is g[t] = p f[t] + x g[t-1], exact up to any truncation (every term is >= 0).
        Computed once per (a, L or more) and cached in self.laws. Cost O(log D + N (L + N + T P)) besides those
        tables, for D deliveries, n steps, P packages and T trucks. words is the memory it holds, counted in 8-byte
        words: two per stored number, WORDS_ROW per row (the tuple, its numbers and the array header), CRED_WORDS
        per credit record, ENTRY_WORDS per entry, PAIR_WORDS per pair and ITEM_WORDS per item (the tables are
        shared with the model), and 2 WORDS_ROW for the law itself and its entries in self.laws and in the LRU
        cache of the controller. On 64-bit CPython 3.13 each of these covers the sizes of its objects, rounded up
        to 16-byte blocks (proof, B.6)."""
        got = self.laws.get(a)
        if got is not None and got[0] >= L:
            return got
        steps = self.steps
        n = len(steps)
        f = [LAW_ONE] + [0.0] * L   # law of the failures so far (index = failures), times 2**LAW_SHIFT; only
        #                             f[:L - c + 1] is used
        rows = []
        fin = None
        mu = 0.0
        prev = a
        ls0 = self.ls[a]
        dels = self.dels
        di = bisect_left(self.dpos, a)      # the first delivery at or after a
        words = 2 * WORDS_ROW
        cr = _Credit(self.mdl)      # the survival credit's bookkeeping since a (or the last goal step)
        for k in range(a, min(n, a + L)):
            m = L - (k - a)         # failures 0..m-1 still fit after this step
            st = steps[k]
            if st.kill > 0.0:       # a DRIVE or BOARD of a truck with d > 0
                cr.kill(st, k)
            p = 1.0 / st.mean
            x = 1.0 - p
            if x > 0.0:
                g = [0.0] * m
                acc = 0.0
                for t in range(m):
                    acc = p * f[t] + x * acc
                    g[t] = acc
                f = g
            if st.pkg >= 0 or k == n - 1:
                cdf = array("d")
                tot = 0.0
                for t in range(m):
                    tot += f[t]
                    cdf.append(tot)
                    if tot >= LAW_ONE:
                        break
                if st.pkg >= 0:
                    mu += self.mean(prev, k + 1)
                    prev = k + 1
                    lsv = self.ls[k + 1] - ls0
                    cd = cr.delivery(st, k)
                    cg = cr.goal(self.mdl.r0) if st.goal else None
                    rows.append((k, dels[di][1], st.goal, mu, math.exp(lsv), lsv, cd, cg, cdf))
                    for rec in (cd, cg) if st.goal else (cd,):
                        words += CRED_WORDS + sum(ENTRY_WORDS + sum(PAIR_WORDS + ITEM_WORDS * len(pr[1])
                                                                    for pr in e[2]) for e in rec[1])
                    if st.goal:
                        cr = _Credit(self.mdl, cr.lsu)  # the world is back at the start: only later deaths can stop

                    di += 1
                if k == n - 1:
                    fin = cdf
                words += 2 * len(cdf) + WORDS_ROW
        got = (L, rows, fin, words)
        self.laws[a] = got
        return got


def _cdf(cdf, r):
    """cdf[r] of a stored law (values past the stored part are LAW_ONE), capped at LAW_ONE: 2**LAW_SHIFT times
    the chance."""
    return min(LAW_ONE, cdf[r]) if r < len(cdf) else LAW_ONE


def _weight(sv, lsv, w2=None):
    """frexp of the survival weight of _eval: with a credited weight w2 (see _credit), min(1, max(sv, w2)) if that is
    at least 1e-300; else sv = exp(lsv), also when that is below the range of doubles. (exp(-700) < 1e-300, so the
    weight with the credit is never below the one without.)"""
    if w2 is not None:
        w = min(1.0, max(sv, w2))
        if w >= 1e-300:
            return math.frexp(w)
    if lsv > -700.0:
        return math.frexp(sv)
    e = math.floor(lsv / LN2) + 1       # lsv - e ln 2 lies in [-ln 2, 0), so the mantissa in [0.5, 1)
    return math.exp(lsv - e * LN2), e


def _term(r, pf, w):
    """r * (pf / 2**LAW_SHIFT) * w for w = (mantissa, exponent), rounded as in r * chance * w with an unbounded
    exponent range and then once more to a double: equal to r * chance * w whenever all of them are normal."""
    rm, re = math.frexp(r)
    pm, pe = math.frexp(pf)
    return math.ldexp(rm * pm * w[0], re + pe + w[1] - LAW_SHIFT)


# ---------------------------------------------------------------------------------------- controller

class Controller:
    def __init__(self, game):
        self._t0 = time.perf_counter()
        self.game = game
        self.H = 0
        self.limit = 20.0
        self.m = None
        self.plan = None
        self.pi = 0
        self.last = None
        self.cache = {}
        self.V0 = [0.0]
        self.cands = []
        self.bugs = 0
        self.errors = 0
        self.checked = False    # whether the current use of the plan has had its first re-pick check
        self.rp_time = 0.0      # seconds spent in picks after failed attempts
        self.lru = OrderedDict()  # (plan, start) -> words of the laws kept by _law, least recently used first
        self.lru_words = 0
        # everything above has a fixed size; what depends on the problem is built here, and any failure (also
        # a horizon too large for a list or a float) leaves self.m = None, so that the controller only resets
        try:
            self.H = int(game.horizon)
            self.limit = 0.5 * self.H + 20.0
            self.V0 = [0.0] * (self.H + 2)
            self.m = _Model(game)
            self.K0 = self.m.key_of(game.initial_state)
            self._prepare()
        except Exception:
            self.errors += 1000
            self.m = None

    # ------------------------------------------------------------------ time

    def _left(self):
        return SAFETY * self.limit - (time.perf_counter() - self._t0)

    def _search_deadline(self, cap):
        left = self._left()
        return time.perf_counter() + max(0.0, min(cap, 0.25 * left))

    # ------------------------------------------------------------------ preparation

    def _make_plan(self, key, tgt, deadline, weights=(2.0, 1.5), must=False):
        res = self.m.plan(key, tgt, deadline, weights, must)
        if res is None:
            return None
        macros, _ = res
        steps = self.m.expand(key, macros, self.K0)
        if not steps:
            return None
        return _Plan(steps, self.m)

    def _candidates(self, key, feas, t_end, full_weights, full_share=0.4):
        """Plans from key: all of feas at the least cost, each single package, each package first and
        then the rest, a greedy order by reward per step, and a greedy order by the fewest steps.
        The value table picks among them."""
        m = self.m
        perf = time.perf_counter
        cands = []
        full = self._make_plan(key, feas, perf() + full_share * max(0.0, t_end - perf()), full_weights, True)
        if full is not None:
            cands.append(full)
        if len(feas) < 2:
            return cands, {}
        single = {}
        for p in feas:
            if perf() > t_end:
                break
            pl = self._make_plan(key, [p], min(t_end, perf() + 0.3))
            if pl is not None:
                cands.append(pl)
                single[p] = pl
        ranked = sorted(single, key=lambda p: -self._rate(single[p]))
        for p in ranked:
            if perf() > t_end:
                break
            after = single[p].steps[-1].after
            rest = [q for q in feas if q != p and after[m.PO + q] >= 0]
            if not rest:
                continue
            p2 = self._make_plan(after, rest, min(t_end, perf() + 0.5))
            if p2 is not None:
                cands.append(_Plan(single[p].steps + p2.steps, m))
        seen = set()
        for by_rate in (True, False):
            steps, cur, left, order = [], key, list(feas), ()
            while left and perf() < t_end:
                best = None
                for q in left:
                    if perf() > t_end:
                        break
                    if steps or q not in single:
                        pl = self._make_plan(cur, [q], min(t_end, perf() + 0.2))
                    else:
                        pl = single[q]
                    if pl is None:
                        continue
                    if by_rate:
                        score = self._gscore(q, pl)
                    else:
                        score = -pl.m[-1]
                    if best is None or score > best[0]:
                        best = (score, q, pl)
                if best is None:
                    break
                steps = steps + best[2].steps
                cur = steps[-1].after
                # packages the plan delivered on the way are not targets any more (after a goal, cur is
                # the start again and they are back)
                left = [q for q in left if q != best[1] and cur[m.PO + q] >= 0]
                order = order + (best[1],)
                if order not in seen:
                    seen.add(order)
                    cands.append(_Plan(steps, m))
        return cands, single

    def _prepare(self):
        m = self.m
        K0 = self.K0
        feas = m.feasible(K0)
        perf = time.perf_counter
        t_end = self._t0 + min(20.0, 0.35 * SAFETY * self.limit)
        cands = []
        if feas:
            cands, single = self._candidates(K0, feas, t_end, (2.0, 1.3, 1.1), 0.5)
            ranked = sorted(single, key=lambda p: -self._rate(single[p]))
            # greedy growth of a delivered set, by reward per step of a cycle
            if ranked and len(feas) > 2:
                S = [ranked[0]]
                while len(S) < len(feas) - 1 and perf() < t_end:
                    best = None
                    order = [p for p in ranked if p not in S][:4]
                    for q in order:
                        if perf() > t_end:
                            break
                        pl = self._make_plan(K0, S + [q], min(t_end, perf() + 0.5))
                        if pl is None:
                            continue
                        r = self._rate(pl)
                        if best is None or r > best[0]:
                            best = (r, q, pl)
                    if best is None:
                        break
                    S.append(best[1])
                    cands.append(best[2])
        self.cands = cands
        for c in cands:
            c.kept = True
            c.law(0, self.H)        # once for every L <= H of the value table
        self._compute_V0()

    def _rate(self, pl):
        r = sum(x[1] for x in pl.dels)
        t = pl.m[-1]
        if pl.full:
            r += self.m.G
        else:
            t += RESET_STEPS
        return r / max(t, 1e-9)

    def _gscore(self, q, pl):
        """Greedy score of package q with its plan pl: expected reward per step, with the survival weight of _eval
        for q's delivery (the steps left are not known here: the credit assumes H minus the plan's steps up to it),
        formed by _term so that a survival below 2**-1022 does not make it 0."""
        ls = pl.ls[-1]
        cr, j = pl.credit0(q)
        sp = self.H - (j + 1)
        w2 = _credit(cr, sp) if j >= 0 and sp >= RESCUE_STEPS else None
        return _term(self.m.rmean[q], LAW_ONE, _weight(math.exp(ls), ls, w2)) / max(pl.m[-1], 1e-9)

    def _compute_V0(self):
        V0 = self.V0
        for L in range(1, self.H + 1):
            best = 0.0
            for c in self.cands:
                v, _ = self._eval(c, 0, L)
                if v > best:
                    best = v
            # anything that can be done with L-1 steps can be done with L (rewards are >= 0)
            V0[L] = max(best, V0[L - 1])

    def _V(self, x):
        if x <= 0:
            return 0.0
        V0 = self.V0
        i = int(x)
        if i >= self.H:
            return V0[self.H]
        f = x - i
        a = V0[i]
        if f <= 0.0:
            return a        # (V0[i+1] may not be computed yet in _compute_V0)
        # V0[i] + f * (V0[i+1] - V0[i]), kept <= V0[i+1]: non-decreasing in x even in floating point (V0 is), and
        # exact where V0 is flat (the form V0[i] * (1 - f) + V0[i+1] * f is neither)
        b = V0[i + 1]
        return min(b, a + f * (b - a))

    def _law(self, pl, i, L):
        """pl.law(i, L). Laws take O(min(deliveries, L) * L) memory each, so apart from those of the constructor's
        candidates from step 0, they are kept in an LRU cache of at most LAW_CACHE laws and LAW_WORDS words
        (the newest law is always kept, whatever its size)."""
        if pl.kept and i == 0:
            return pl.law(0, L)
        got = pl.law(i, L)
        k = (pl, i)             # (the module's name id is the student ID, so the plan object itself is the key)
        self.lru_words += got[3] - self.lru.pop(k, 0)
        self.lru[k] = got[3]    # (re-inserted last: the most recently used)
        while len(self.lru) > 1 and (len(self.lru) > LAW_CACHE or self.lru_words > LAW_WORDS):
            (p0, i0), w0 = self.lru.popitem(last=False)
            self.lru_words -= w0
            p0.laws.pop(i0, None)
        return got

    def _pfin(self, pl, i, L):
        """Exact chance that the attempts of plan pl from step i all resolve within L steps."""
        n = len(pl.steps) - i
        if n > L:
            return 0.0
        fin = self._law(pl, i, L)[2]
        return math.ldexp(_cdf(fin, L - n), -LAW_SHIFT)

    def _eval(self, pl, i, L):
        """Value of following plan pl from step i with L steps left, stopping after the best number
        of deliveries (then RESET, or the goal if the plan reaches it). Returns (value, deliveries)."""
        best = self._V(L - RESET_STEPS)
        bestk = 0
        acc = 0.0
        k = 0
        G = self.m.G
        eps = 1e-9 * self.m.unit    # the tie tolerance, 1e-9 of the problem's reward unit
        # a delivery more than L steps away has chance 0, and so has every later one: they cannot beat the
        # options before them, so the law lists only the deliveries within L steps
        for j, r, isgoal, mu, sv, lsv, cd, cg, cdf in self._law(pl, i, L)[1]:
            c = j - i + 1
            if c > L:
                break
            k += 1
            pf = _cdf(cdf, L - c)      # 2**LAW_SHIFT times the exact chance that steps i..j resolve in L attempts
            # weight of the reward: the chance sv that no truck dies, and, heuristically, PSI of the chance that
            # some truck dies but the reward is still delivered: per truck, a death that cannot stop the reward
            # counts fully, one that can counts with the chance that a rescuer does RESCUE, the moves and UNLOAD
            # in time (see _credit and _Credit.delivery). The credit needs at least RESCUE_STEPS spare plan steps
            # (a RESCUE, and the move that killed the truck done again). The goal reward uses the deliveries each
            # death can stop (cg)
            sp = L - c
            spare = sp >= RESCUE_STEPS
            acc += _term(r, pf, _weight(sv, lsv, _credit(cd, sp) if spare else None))
            if isgoal:
                acc += _term(G, pf, _weight(sv, lsv, _credit(cg, sp) if spare else None))
                val = acc + self._V(L - mu)
            else:
                val = acc + self._V(L - mu - RESET_STEPS)
            if val > best + eps:
                best = val
                bestk = k
        return best, bestk

    # ------------------------------------------------------------------ acting

    def choose_next_action(self, state):
        try:
            legal = self._legal(state)
        except Exception:
            return "RESET"
        try:
            a = self._choose(state)
        except Exception:
            self.errors += 1
            a = None
            self.plan = None
            self.last = None
        if a in legal:
            return a
        self.bugs += 1
        self.plan = None
        self.last = None
        return "RESET"

    def _legal(self, state):
        game = self.game
        trucks_t, ferries_t, packages_t, _ = state
        trucks = {t: (loc, load, alive) for t, loc, load, alive in trucks_t}
        actions = {"RESET"}
        for f, port, _ in ferries_t:
            for q in game.ferry_ports[f]:
                if q != port:
                    actions.add("SAIL{%d,%d,%d}" % (f, port, q))
        for t, (loc, load, alive) in trucks.items():
            if not alive:
                continue
            kind, where = loc
            if kind == "on":
                actions.add("DISEMBARK{%d,%d}" % (t, where))
                continue
            room = game.truck_capacity[t] - load
            for near in game.neighbors[where]:
                actions.add("DRIVE{%d,%d,%d}" % (t, where, near))
            for f, port, aboard in ferries_t:
                if port == where and aboard < game.ferry_capacity[f]:
                    actions.add("BOARD{%d,%d}" % (t, f))
            for p, (kind_p, place) in packages_t:
                fits = game.package_weight[p] <= room
                if kind_p == "in" and place == t:
                    actions.add("UNLOAD{%d,%d}" % (p, t))
                elif kind_p == "at" and place == where and fits:
                    actions.add("LOAD{%d,%d}" % (p, t))
                elif (kind_p == "in" and fits and trucks[place][0] == ("at", where)
                      and not trucks[place][2]):
                    actions.add("RESCUE{%d,%d,%d}" % (p, place, t))
        return actions

    def _choose(self, state):
        if self.m is None:
            return "RESET"
        m = self.m
        L = self.game.get_steps_left()
        key = m.key_of(state)

        # where are we in the plan?
        goal_done = False
        failed = False      # the last action failed: its key did not change, or its ferry drifted
        if self.plan is not None and self.last is not None:
            st = self.plan.steps[self.last]
            if key == st.after:
                self.pi = self.last + 1
                goal_done = st.goal
            elif key == st.before:
                self.pi = self.last
                failed = True
            elif self._patch_drift(key, st):
                failed = True
            else:
                self.plan = None
        self.last = None

        if key == self.K0 and (self.plan is None or self.pi == 0 or self.pi >= len(self.plan.steps) or goal_done
                               or failed):
            keep = None
            if self.plan is not None and 0 < self.pi < len(self.plan.steps):
                keep = (self.plan, self.pi)       # the rest of this plan starts at K0 too
            self._start_cycle(L, keep)

        if self.plan is not None and self.pi >= len(self.plan.steps):
            finished_partial = not self.plan.full
            self.plan = None
            if finished_partial and key != self.K0 and self._V(L - RESET_STEPS) > 0:
                return "RESET"

        if self.plan is None:
            self._replan(key, L, failed)
            if self.plan is None:
                return "RESET"

        # pick again what to deliver. A plan is checked at the first decision away from K0 in each use, and after
        # every failed attempt (tracked above, whatever the plan object or the earlier checks). The first check
        # picks again only if the plan will likely not finish or is worth less than a RESET; a check after a
        # failure always picks again, but switches only for a gain of SWITCH_GAIN: the best of many estimated
        # values tends to be too high, and switching at every small gain lost reward on my random problems. A pick
        # that has to build candidates for a new key costs up to 1.5 s, so the after-failure picks together get at
        # most REPICK_SHARE of the time limit for it (each is given what is left of that share)
        if key != self.K0 and (failed or not self.checked):
            pl = self.plan
            v_old, k_old = self._eval(pl, self.pi, L)
            first = not self.checked and (k_old == 0 or self._pfin(pl, self.pi, L) < 0.8)
            if first or failed:
                feas = m.feasible(key)
                if feas:
                    if failed:
                        t = time.perf_counter()
                        alt = self._pick(key, L, feas, cap=REPICK_SHARE * self.limit - self.rp_time)
                        self.rp_time += time.perf_counter() - t
                    else:
                        alt = self._pick(key, L, feas)
                    if alt is not None:
                        v_new, _ = self._eval(alt, 0, L)
                        if v_new > v_old + 1e-6 * m.unit + (0.0 if first else SWITCH_GAIN * v_old):
                            self.plan = alt
                            self.pi = 0
            self.checked = True

        _, k = self._eval(self.plan, self.pi, L)
        if k == 0:
            self.plan = None
            return "RESET"
        st = self.plan.steps[self.pi]
        self.last = self.pi
        return st.action

    def _start_cycle(self, L, keep=None):
        best, bp, bi = -1.0, None, 0
        if keep is not None:
            v, k = self._eval(keep[0], keep[1], L)
            if k > 0:
                best, bp, bi = v, keep[0], keep[1]
        for c in self.cands:
            v, k = self._eval(c, 0, L)
            if k > 0 and v > best:
                best, bp, bi = v, c, 0
        self.plan = bp
        self.pi = bi
        self.checked = False    # a new use of a plan, even of a candidate used in an earlier cycle

    def _patch_drift(self, key, st):
        """A ferry drifted while sailing: sail again from where it is now, keep the rest of the plan."""
        if st.sail is None:
            return False
        f, b = st.sail
        idx = self.m.FO + f
        before = st.before
        if len(key) != len(before):
            return False
        for i in range(len(key)):
            if i != idx and key[i] != before[i]:
                return False
        src = key[idx]
        if src == b:
            return False
        new = _Step(self.m.sail_action(f, src, b), key, st.after,
                    st.mean, st.var, st.surv, st.pkg, st.goal, st.sail)
        # the patched plan continues the same use (self.checked stays), and the caller counts the drift as a
        # failed attempt
        self.plan = _Plan([new] + self.plan.steps[self.last + 1:], self.m)
        self.pi = 0
        return True

    def _replan(self, key, L, failed=False):
        m = self.m
        self.plan = None
        self.pi = 0
        self.checked = False
        feas = m.feasible(key)
        if not feas:
            return
        # skip the search when no delivery from here can beat a reset now: every option delivers some of feas
        # and then resets (taking at least the cheapest single-package bound), or delivers all of them and
        # reaches the goal (taking at least the bound for all of them)
        allp = all(key[m.PO + p] < 0 or p in feas for p in range(m.P))
        lb_all, lb_one = m.lower_bound(key, feas)
        cont = self._V(L - lb_one - RESET_STEPS)
        if allp:
            cont = max(cont, m.G + self._V(L - lb_all))
        rsum = sum(m.rmean[p] for p in feas)
        ub = rsum + cont
        # skip only with a margin: ub and _eval add the same numbers in different orders, and with very large
        # rewards the rounding can differ (2**53 + 1 + 1 is 2**53, but 2**53 + (1 + 1) is not)
        tol = 1e-9 * (m.unit + rsum + m.G + self.V0[self.H])
        if ub < self._V(L - RESET_STEPS) - tol:
            return
        if failed:
            # right after a failed attempt (at K0 when no plan of the cycle choice can finish, or after a failure
            # that left the plan): the pick is timed and capped like the other after-failure picks (Lemma B.7)
            t = time.perf_counter()
            self.plan = self._pick(key, L, feas, cap=REPICK_SHARE * self.limit - self.rp_time)
            self.rp_time += time.perf_counter() - t
        else:
            self.plan = self._pick(key, L, feas)
        self.pi = 0

    def _pick(self, key, L, feas, cap=None):
        """The best candidate plan from key for L steps left (candidates are cached per key). With cap, building
        missing candidates gets at most cap seconds (none if cap < 0.1), and candidates built with less than the
        usual budget are used once but not cached."""
        ck = (key, tuple(feas))
        if ck in self.cache:
            cands = self.cache[ck]
        else:
            left = self._left()         # read once: two readings could differ (Lemma B.7)
            if left < 0.5 or (cap is not None and cap < 0.1):
                return None
            budget = max(0.0, min(1.5, 0.2 * left))
            capped = cap is not None and cap < budget
            if capped:
                budget = cap
            cands, _ = self._candidates(key, feas, time.perf_counter() + budget, (2.0, 1.5))
            if not capped:
                self.cache[ck] = cands
        best, bp = -1.0, None
        for c in cands:
            v, k = self._eval(c, 0, L)
            if k > 0 and v > best:
                best, bp = v, c
        return bp
