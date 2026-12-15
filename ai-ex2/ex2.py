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
     each delivery in the steps left, and a lower bound on the chance that truck deaths do not stop it
     (another truck can take over a dead truck's packages). After the goal is reached, the next cycle
     is chosen again.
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
SAFETY = 0.45       # share of the time limit this controller allows itself
RESET_STEPS = 5
MAX_NODES = 250000    # nodes one search may store (memory)
REPICK_SHARE = 0.05  # share of the time limit for building candidates in picks after failed attempts
SWITCH_GAIN = 0.03  # after a failed attempt, switch only to a plan worth this much more (relative)
PMIN = 1e-12        # success probabilities below this are planned as 0 (their moments would overflow)
LAW_CACHE = 256     # laws of plans (see _Plan.law) kept besides those of the constructor's candidates
LAW_WORDS = 2000000  # and at most this many 8-byte words of them (see _Plan.law), besides the newest
WORDS_ROW = 72      # words counted for one row of a law besides its arrays (an over-estimate, see _Plan.law)
CRED_WORDS = 28     # words counted for a rescue credit of a row besides its numbers (see _Plan.law)
RES_WORK = 500000   # work a law may spend on rescues besides that of its own recursion (see _Plan.law)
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
                                       t, self.kdrive[t]))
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
                                   t, mv=p))
            elif kind == "U":
                _, p, t = a
                before = tuple(cur)
                here = cur[t]
                act = "UNLOAD{%d,%d}" % (pids[p], tids[t])
                if here == self.goal[p]:
                    cur[PO + p] = -1
                    if all(cur[PO + q] < 0 for q in range(P)):
                        steps.append(_Step(act, before, K0, self.mact[t], self.vact[t], 1.0, p, True, None, t,
                                           mv=p))
                        cur = list(K0)
                        break
                    steps.append(_Step(act, before, tuple(cur), self.mact[t], self.vact[t], 1.0, p, False, None, t,
                                       mv=p))
                else:
                    cur[PO + p] = here
                    steps.append(_Step(act, before, tuple(cur), self.mact[t], self.vact[t], 1.0, -1, False, None,
                                       t, mv=p))
            elif kind == "B":
                _, t, f = a
                before = tuple(cur)
                cur[t] = n + f
                steps.append(_Step("BOARD{%d,%d}" % (tids[t], fids[f]), before, tuple(cur),
                                   self.mdrive[t], self.vdrive[t], self.sdrive[t], -1, False, None,
                                   t, self.kdrive[t]))
            elif kind == "E":
                _, t, f = a
                before = tuple(cur)
                cur[t] = cur[FO + f]
                steps.append(_Step("DISEMBARK{%d,%d}" % (tids[t], fids[f]), before, tuple(cur),
                                   self.mact[t], self.vact[t], 1.0, -1, False, None, t))
            elif kind == "S":
                _, f, b = a
                before = tuple(cur)
                src = cur[FO + f]
                cur[FO + f] = b
                steps.append(_Step(self.sail_action(f, src, b), before, tuple(cur),
                                   self.csail[f], self.vsail[f], 1.0, -1, False, (f, b)))
        return steps


class _Step:
    """One engine action of a plan. tk is the acting truck (-1 for a SAIL); kill the chance that the step, tried
    until it resolves, kills its truck (positive exactly when it is a DRIVE or BOARD of a truck with d > 0); mv the
    package that a LOAD, UNLOAD or RESCUE moves (-1 for the other steps). tk, kill and mv are used only by the
    recovery bookkeeping of _Plan.law."""
    __slots__ = ("action", "before", "after", "mean", "var", "surv", "pkg", "goal", "sail", "tk", "kill", "mv")

    def __init__(self, action, before, after, mean, var, surv, pkg, goal, sail, tk=-1, kill=0.0, mv=-1):
        self.action = action
        self.before = before
        self.after = after
        self.mean = mean
        self.var = var
        self.surv = surv
        self.pkg = pkg
        self.goal = goal
        self.sail = sail
        self.tk = tk
        self.kill = kill
        self.mv = mv


class _Keep:
    """Which deaths stop which rewards under the recovery policy of _Plan.law (proof, D.6), within one segment (from
    the start or a goal step to the next goal step). ls[u] is the log of the chance that truck u survives its steps
    that can kill in the segment so far; mov[q][u] is ls[u] at u's last LOAD, UNLOAD or RESCUE of package q in the
    segment; gcut[u] the least ls[u] that a delivery of the segment so far needs; dreq lists (package, needs
    {truck: ls}) for each delivery of the segment so far, in order; elig[u] is ls[u] just after u's last rescue
    step (a death there starts a rescue, see _Plan.law) in the segment; lw0 is the log of the chance to reach the
    segment."""
    __slots__ = ("lw0", "ls", "mov", "gcut", "dreq", "elig")

    def __init__(self):
        self.lw0 = 0.0
        self.ls, self.mov, self.gcut, self.dreq, self.elig = {}, {}, {}, [], {}

    def lethal(self, st, rescue):
        """Step st can kill its truck (st.surv > 0, since plans never use a move that always fails or kills)."""
        t = st.tk
        lt = self.ls.get(t, 0.0) + math.log(st.surv)
        self.ls[t] = lt
        if rescue:
            self.elig[t] = lt

    def moved(self, st):
        self.mov.setdefault(st.mv, {})[st.tk] = self.ls.get(st.tk, 0.0)

    def delivery(self, st):
        """The log weight of delivery st (package st.pkg by st.tk): it needs st.tk alive, and every earlier mover of
        the package in the segment alive at its last move of it. Its needs are added to those of the goal."""
        t = st.tk
        req = {t: self.ls.get(t, 0.0)}
        for u, v in self.mov.get(st.pkg, {}).items():
            if u != t:
                req[u] = v
        self.dreq.append((st.pkg, req))
        g = self.gcut
        for u, v in req.items():
            if v < g.get(u, 0.0):
                g[u] = v
        return self.lw0 + sum(req.values())

    def goal(self):
        """The log weight of the goal reward at the delivery just recorded; the next segment starts."""
        lw = self.lw0 + sum(self.gcut.values())
        self.lw0 = lw
        self.ls, self.mov, self.gcut, self.dreq, self.elig = {}, {}, {}, [], {}
        return lw


def _least(need, more, u):
    """need[z] = min(need[z], more[z]) for every truck z != u of more (a requirement that z survives its steps that
    can kill up to some point: the least log survival is the strongest)."""
    for z, val in more.items():
        if z != u and val < need.get(z, 0.0):
            need[z] = val


def _ends(cand):
    """The number of actions of a rescue (v, d0, nin, todo) of _Plan.rescuers up to each of its UNLOADs."""
    _, d0, nin, todo = cand
    i = d0 + nin
    out = []
    for _, _, dl, dq in todo:
        if dl >= 0:
            i += dl + 1
        i += dq + 1
        out.append(i)
    return out


def _wt(lw):
    """The weight exp(lw) as (mantissa, exponent), also when it is below the range of doubles."""
    if lw > -700.0:
        return math.frexp(math.exp(lw))
    e = math.floor(lw / LN2) + 1        # lw - e ln 2 lies in [-ln 2, 0), so the mantissa in [0.5, 1)
    return math.exp(lw - e * LN2), e


def _combine(items, nr):
    """The rescue credit of a row from its items (log factor, cdf, shift): C[r] = sum of exp(factor - e ln 2) times
    cdf[r + shift] (0 below index 0, capped at LAW_ONE, LAW_ONE past the end), for r = 0..nr - 1, stored until every
    item is past its end (later values are the last one), and e, so that the credit is 2**(e - LAW_SHIFT) C[r].
    None if there is no item. The items are summed in the order of their first index max(0, -shift) (then in the
    order given), the same order for every r; an item is visited only from its first index on (before it, its term
    is 0 and would come last), so C[r] is 0 below the smallest first index, and each item costs O(1) per r from its
    first index to the end of the loop, which is at most the length of its cdf (see _Plan.law). Every C[r] is a sum,
    in the same order, of non-decreasing terms, so C never falls."""
    if not items or nr <= 0:
        return None
    lmax = max(it[0] for it in items)
    e = math.floor(lmax / LN2)
    first = {}              # first index -> the items that start there, in the order given
    for l, c, sh in items:
        first.setdefault(max(0, -sh), []).append((math.exp(l - e * LN2), c, sh))
    r0 = min(first)
    out = array("d", bytes(8 * min(r0, nr)))       # zeros: no item has started
    act = []                # the items started so far, in the order of their first index
    left = len(items)
    for r in range(r0, nr):
        new = first.get(r)
        if new:
            act += new
            left -= len(new)
        v = 0.0
        done = left == 0
        for k, c, sh in act:
            i = r + sh
            if i < len(c):
                x = c[i]
                if x < LAW_ONE:
                    done = False
                    v += k * x
                else:
                    v += k * LAW_ONE
            else:
                v += k * LAW_ONE
        out.append(v)
        if done:
            break
    return out, e


class _Plan:
    """A list of steps with prefix sums of their expected durations and of their log survival, and, per start
    position, the exact law of the failures up to each delivery and the weights of the recovery policy (see law)."""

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

    def weight0(self, q):
        """The log weight (see law) of the first delivery of package q from step 0 without rescues, and its step;
        the log survival of the whole plan and -1 if there is none."""
        kp = _Keep()
        for k, st in enumerate(self.steps):
            if st.kill > 0.0:
                kp.lethal(st, False)
            if st.mv >= 0:
                kp.moved(st)
            if st.pkg >= 0:
                lw = kp.delivery(st)
                if st.pkg == q:
                    return lw, k
                if st.goal:
                    kp.goal()
        return self.ls[-1], -1

    def seg_end(self, k, last):
        """min(the first goal step at or after k (the last step if there is none), last), found by scanning: cost
        O(1 + the result - k)."""
        steps = self.steps
        e = k
        while e < last and not steps[e].goal:
            e += 1
        return e

    def rescue_at(self, k, last, e=None):
        """(u, Q, g, s) if a death at step k can start a rescue in the plan cut after step last, else None. Step k
        can kill truck u. A later delivery of its segment (up to the next goal step, or the cut) is *stopped* by u's
        death if it is by u or of a package that u moves after k. s is the last step after k with a delivery that is
        not stopped (k if there is none): the policy follows the plan up to s and then rescues. Q lists, in the
        plan's order, the stopped deliveries that another truck can take over, (package, step of its delivery,
        place): the packages inside u at k (place -1: they stay in the dead truck) and the packages that lie at a
        location in the key before step k that no truck other than u moves in k+1..s (place = that
        location: they are still there when the rescue starts). Q must not be empty. g is the segment's goal step
        if it is at most last and Q holds every stopped delivery of the segment, else -1. e is seg_end(k, last) (found
        here if not given). Cost O(1 + e - k)."""
        steps = self.steps
        if e is None:
            e = self.seg_end(k, last)
        st = steps[k]
        u = st.tk
        moved = set()
        for i in range(k + 1, e + 1):
            x = steps[i]
            if x.tk == u and x.mv >= 0:
                moved.add(x.mv)
        stop = []
        s = k
        for i in range(k + 1, e + 1):
            x = steps[i]
            q = x.pkg
            if q >= 0:
                if x.tk == u or q in moved:
                    stop.append((q, i))
                else:
                    s = i
        if not stop:
            return None
        others = {steps[i].mv for i in range(k + 1, s + 1) if steps[i].tk != u}
        key = st.before
        n, PO = self.mdl.n, self.mdl.PO
        Q = []
        lost = False
        for q, i in stop:
            c = key[PO + q]
            if c == n + u:      # inside u
                Q.append((q, i, -1))
            elif 0 <= c < n and q not in others:
                Q.append((q, i, c))
            else:
                lost = True
        if not Q:
            return None
        return u, tuple(Q), (e if steps[e].goal and not lost else -1), s

    def rescuers(self, k, rsc):
        """The possible rescuers of a death at step k (rsc from rescue_at): (v, d0, nin, todo) for each truck v other
        than u that is alive and on land in the key before step k, has a usable action cost, and has no step in
        k+1..s (so it is where it was at k when the rescue starts). The rescue: v drives d0 roads to u and RESCUEs
        the nin packages of todo that are inside u (d0 = 0 if there is none), then takes the packages of todo in
        the plan's order: for one that lies at a location, it drives there (dl roads) and LOADs it; then it drives
        dq roads to its destination and UNLOADs it. todo, not empty, is the longest prefix of Q, (package, step, dl
        or -1 if inside u, dq), for which this fits in v's room at every moment and every leg has a road route (a
        truck that cannot drive must find everything where it stands). Cost O(T P + T N + T |Q|^2)."""
        mdl = self.mdl
        u, Q, _, s = rsc
        key = self.steps[k].before
        n, T, P, PO = mdl.n, mdl.T, mdl.P, mdl.PO
        AO = T + mdl.F + P
        busy = {self.steps[i].tk for i in range(k + 1, s + 1)}
        loc = mdl.pos(key, u)
        rd, goal, w = mdl.rd, mdl.goal, mdl.w
        out = []
        for v in range(T):
            if v == u or v in busy or not key[AO + v] or key[v] >= n or mdl.cact[v] == INF:
                continue
            drive = mdl.mdrive[v] < INF
            room = mdl.cap[v] - sum(w[p] for p in range(P) if key[PO + p] == n + v)
            best = None
            for mq in range(1, len(Q) + 1):     # the prefix Q[:mq]; if it does not fit, no longer one does
                pre = Q[:mq]
                held = sum(w[q] for q, _, c in pre if c < 0)
                nin = sum(1 for q, _, c in pre if c < 0)
                d0 = rd[key[v]][loc] if nin else 0
                ok = held <= room and d0 < INF and (d0 == 0 or drive)
                todo, here = [], (loc if nin else key[v])
                for q, j, c in pre:
                    if not ok:
                        break
                    dl = -1
                    if c >= 0:
                        dl = rd[here][c]
                        held += w[q]
                        here = c
                        ok = held <= room and dl < INF and (dl == 0 or drive)
                    dq = rd[here][goal[q]]
                    ok = ok and dq < INF and (dq == 0 or drive)
                    held -= w[q]
                    here = goal[q]
                    todo.append((q, j, dl, dq))
                if not ok:
                    break
                best = (v, d0, nin, tuple(todo))
            if best is not None:
                out.append(best)
        return out

    def _rescue(self, a, L, f, m, kp, pend, items):
        """Values the rescue pend = (k, rsc, cands, snapshot) once the plan has reached step s of rsc, where f is the
        law of the failures of steps a..s (its first m values): for each possible rescuer, the law of the attempts of
        steps a..s and then of the rescue's actions, and the chance that it delivers each package of its todo (and
        completes the goal) in time. The policy's choice is the first rescuer (in this order) with the largest score:
        the logarithm of the sum, over its items whose row is at most L steps away, of the reward times the item's
        chance with L steps left (computed in logarithms, so nothing underflows). The item chances use the plan's
        failure law up to s, which also counts the steps that the policy skips after the death, so the score is a
        lower bound of the rescue's expected reward, not that reward; any choice keeps the bound of the proof (D.6).
        Its items (log factor, cdf, shift) go to items[j] (delivery rows) and items['g', j] (the goal row)."""
        mdl = self.mdl
        k, rsc, cands, (lbase, need0, lsv0, mov0, gcut0, nd0) = pend
        u, Q, ge, s = rsc
        best = None
        for v, d0, nin, todo in cands:
            drive = mdl.mdrive[v] < INF
            pd, pa = (1.0 / mdl.mdrive[v] if drive else 0.0), 1.0 / mdl.mact[v]
            lsd = math.log(mdl.sdrive[v]) if drive else 0.0
            stages = [pd] * d0 + [pa] * nin
            ends = []
            nds = []                # the drives of the rescue up to each UNLOAD
            nd = d0
            for _, _, dl, dq in todo:
                if dl >= 0:
                    stages += [pd] * dl + [pa]
                    nd += dl
                stages += [pd] * dq + [pa]
                nd += dq
                ends.append(len(stages))
                nds.append(nd)
            nu = sum(1 for e in ends if e < m)  # the deliveries it can finish: action i needs i < m
            if nu == 0:
                continue
            ends, nds = ends[:nu], nds[:nu]
            need = dict(need0)
            _least(need, {v: lsv0[v]}, u)
            g = f
            out = []
            ei = 0
            for i, p in enumerate(stages, 1):
                ln = m - i
                if ln <= 0:
                    break
                x = 1.0 - p
                if x > 0.0:
                    h = [0.0] * ln
                    acc = 0.0
                    for t in range(ln):
                        acc = p * g[t] + x * acc
                        h[t] = acc
                    g = h
                if i == ends[ei]:
                    q, j = todo[ei][:2]
                    nd = nds[ei]
                    cdf = []
                    tot = 0.0
                    for t in range(ln):
                        tot += g[t]
                        cdf.append(tot)
                        if tot >= LAW_ONE:
                            break
                    out.append((q, j, i, nd * lsd, cdf))
                    ei += 1
                    if ei == len(ends):
                        break
            its, terms = [], []
            for q, j, i, lsv, cdf in out:
                nq = dict(need)
                _least(nq, mov0.get(q, {}), u)
                lf = sum(nq.values()) + lsv
                its.append((j, lbase + lf, cdf, (j - s) - i))
                if j - a + 1 <= L and mdl.rmean[q] > 0.0 and cdf[-1] > 0.0:
                    terms.append(math.log(mdl.rmean[q]) + lf + math.log(min(LAW_ONE, cdf[-1])) - LAW_SHIFT * LN2)
            if ge >= 0 and out and len(out) == len(Q):
                ng = dict(need)
                _least(ng, gcut0, u)
                for q, _, _ in Q:
                    _least(ng, mov0.get(q, {}), u)
                inq = {q for q, _, _ in Q}
                for q, req in kp.dreq[nd0:]:    # the deliveries after k that are not stopped
                    if q not in inq:
                        _least(ng, req, u)
                q, j, i, lsv, cdf = out[-1]
                lf = sum(ng.values()) + lsv
                its.append((("g", ge), lbase + lf, cdf, (ge - s) - i))
                if ge - a + 1 <= L and mdl.G > 0.0 and cdf[-1] > 0.0:
                    terms.append(math.log(mdl.G) + lf + math.log(min(LAW_ONE, cdf[-1])) - LAW_SHIFT * LN2)
            score = -INF
            if terms:
                top = max(terms)
                score = top + math.log(math.fsum(math.exp(x - top) for x in terms))
            if its and (best is None or score > best[0]):
                best = (score, its)
        if best is not None:
            for j, lf, cdf, sh in best[1]:
                items.setdefault(j, []).append((lf, cdf, sh))

    def law(self, a, L):
        """From step a with L steps left: rows (j, reward, goal, mu, wd, cdf, cd, wg, cg) for the deliveries
        j >= a with j - a + 1 <= L, and fin = cdf of the last step (None if it is more than L steps away).
        mu is the expected number of attempts of steps a..j (summed between deliveries, so each step is re-summed at
        most once). cdf[r] is 2**LAW_SHIFT times the exact chance that steps a..j have at most r failures in all, for
        r = 0..L - (j - a + 1) (stored up to the first value >= LAW_ONE; later values are LAW_ONE). The factor
        2**LAW_SHIFT is exact and keeps chances down to 2**-2022 normal doubles. Each step's failures before it
        resolves are geometric, P(F_k = t) = p x**t with p = 1/mean, x = 1 - p, so the law of the sum after one
        more step is g[t] = p f[t] + x g[t-1], exact up to any truncation (every term is >= 0).
        The weights value the deliveries under a recovery policy (proof, D.6): follow the plan; after a death, skip
        the steps of dead trucks and the steps of packages that are no longer where the plan expects them; and at a
        rescue step (see rescue_at), if its truck dies there, follow the plan up to its last delivery that the death
        does not stop, then let one other truck take over the stopped deliveries of Q by roads, then stop. A
        segment whose goal is missed ends the policy too. The policy depends on L (the cut after the step L steps
        away, and the choice of the rescuer); the law is the policy's for this L. wd (wg, None if j is not
        a goal step) is the chance, as (mantissa, exponent), that no death stops the delivery (the goal reward):
        the deaths of the delivering truck since the segment's start and of every truck that moved the package
        before its move, and those that stop an earlier goal. cd (cg) is the rescue credit (C, e) of _combine, or
        None: the chance that a rescue delivers the package (completes the goal) with at most r failures in all is
        2**(e - LAW_SHIFT) C[r]. In exact arithmetic, the reward times (wd cdf[r] + that chance) is at most the
        policy's expected reward from this delivery with L = j - a + 1 + r steps left (proof, D.6).
        The work on rescues is limited: the steps that can kill are examined in order while the work counted so far
        (used) is below RES_WORK + W, where W = N L - N (N - 1) / 2 is the work of the recursion itself (the values
        it updates); examining step k counts the steps seg_end and rescue_at scan and, if Q is not empty,
        T (P + |Q|^2) for rescuers; k is a rescue step only if the work of its rescue (the snapshot, and in _rescue
        the actions and needs of every possible rescuer, the recursion and cdfs of those that can finish a delivery,
        and their credits in _combine) still fits. Which steps are rescue steps is part of the policy, so it depends
        only on the plan, a and L. Computed once per (a, L or more) and cached in self.laws. Cost O(log D + N (L + T)
        + RES_WORK + T P^2) for D deliveries, N = min(n - a, L) steps, P packages and T trucks.
        words is the memory it holds, counted in 8-byte words: two per stored number, WORDS_ROW per row (the tuple,
        its weights, its numbers and the array header), CRED_WORDS per rescue credit (its tuple, its exponent and
        the array header), and 2 WORDS_ROW for the law itself and its entries in self.laws and in the LRU cache of
        the controller. On 64-bit CPython 3.13 each of these covers the sizes of its objects, rounded up to 16-byte
        blocks (proof, B.6)."""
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
        dels = self.dels
        di = bisect_left(self.dpos, a)      # the first delivery at or after a
        words = 2 * WORDS_ROW
        last = min(n, a + L) - 1    # no step after it can be done with L steps left
        nst = last - a + 1
        budget = RES_WORK + nst * L - nst * (nst - 1) // 2     # RES_WORK + the work of the recursion below
        used = 0                # the work of the rescues taken so far (see _rescue)
        kp = _Keep()
        later = {}              # step s -> the rescues to value when the plan has reached s
        items = {}              # row step j (or ("g", j) for its goal reward) -> rescue items (see _rescue)
        for k in range(a, last + 1):
            m = L - (k - a)         # failures 0..m-1 still fit after this step
            st = steps[k]
            p = 1.0 / st.mean
            x = 1.0 - p
            if x > 0.0:
                g = [0.0] * m
                acc = 0.0
                for t in range(m):
                    acc = p * f[t] + x * acc
                    g[t] = acc
                f = g
            if st.kill > 0.0:       # a DRIVE or BOARD of a truck with d > 0
                pend = None
                rsc = None
                if used < budget:       # the work of the law on rescues is limited (see the docstring)
                    e = self.seg_end(k, last)
                    used += e - k + 1
                    rsc = self.rescue_at(k, last, e)
                if rsc is not None:
                    cands = self.rescuers(k, rsc)
                    T, nq, s = self.mdl.T, len(rsc[1]), rsc[3]
                    used += T * (self.mdl.P + nq * nq)
                    work = T * (nq + 2)     # the snapshot below
                    ms = L - (s - a)        # _rescue runs at step s with m = ms: action i of a rescue needs i < ms
                    for c in cands:
                        en = _ends(c)
                        work += en[-1] + 1 + T * (nq + 3 + s - k)     # its actions and needs in _rescue
                        en = [e for e in en if e < ms]
                        if en:              # the steps of the recursion in _rescue, the cdfs, and _combine
                            work += en[-1] * ms - en[-1] * (en[-1] + 1) // 2 + (len(en) + 1) * ms
                    if cands and used + work <= budget:     # else k is not a rescue step
                        used += work
                        u = st.tk
                        need0 = {z: v for z, v in kp.elig.items() if z != u}
                        pend = (k, rsc, cands, (kp.lw0 + math.log(st.kill) + kp.ls.get(u, 0.0), need0,
                                                {c[0]: kp.ls.get(c[0], 0.0) for c in cands},
                                                {q: dict(kp.mov.get(q, {})) for q, _, _ in rsc[1]}, dict(kp.gcut),
                                                len(kp.dreq)))
                        later.setdefault(rsc[3], []).append(pend)
                kp.lethal(st, pend is not None)
            if st.mv >= 0:
                kp.moved(st)
            lwd = kp.delivery(st) if st.pkg >= 0 else None
            for pend in later.pop(k, ()):
                self._rescue(a, L, f, m, kp, pend, items)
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
                    wg = _wt(kp.goal()) if st.goal else None
                    rows.append((k, dels[di][1], st.goal, mu, _wt(lwd), cdf, None, wg, None))
                    di += 1
                if k == n - 1:
                    fin = cdf
                words += 2 * len(cdf) + WORDS_ROW
        # the rescue credits, now that every rescue is valued
        for ix, row in enumerate(rows):
            j = row[0]
            nr = L - (j - a)
            cd = _combine(items.get(j), nr)
            cg = _combine(items.get(("g", j)), nr) if row[2] else None
            if cd is not None or cg is not None:
                rows[ix] = row[:6] + (cd,) + row[7:8] + (cg,)
                for c in (cd, cg):
                    if c is not None:
                        words += CRED_WORDS + 2 * len(c[0])
        got = (L, rows, fin, words)
        self.laws[a] = got
        return got


def _cdf(cdf, r):
    """cdf[r] of a stored law (values past the stored part are LAW_ONE), capped at LAW_ONE: 2**LAW_SHIFT times
    the chance."""
    return min(LAW_ONE, cdf[r]) if r < len(cdf) else LAW_ONE


def _cred(c, r):
    """C[r] of a rescue credit (C, e) of _combine (values past the stored part are the last one)."""
    C = c[0]
    return C[r] if r < len(C) else C[-1]


def _mix(b, a, p):
    """(1 - p) b + p a for 0 <= p <= 1 and finite b, a, computed exactly and rounded once, so it is non-decreasing in
    a, in b and, when b <= a, in p, also in floating point (proof, E.3). Each double is an integer over a power of 2
    (as_integer_ratio), so the exact value is an integer quotient, and int / int is correctly rounded."""
    if p >= 1.0 or a == b:
        return a
    if p <= 0.0:
        return b
    na, da = a.as_integer_ratio()
    nb, db = b.as_integer_ratio()
    np_, dp = p.as_integer_ratio()
    d = max(da, db)         # powers of 2, so d is a multiple of both
    diff = na * (d // da) - nb * (d // db)  # (a - b) d
    return (nb * (d // db) * dp + np_ * diff) / (d * dp)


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
        """Greedy score of package q with its plan pl: expected reward per step, with the weight wd of _eval for
        q's delivery but without rescues (the steps left are not known here, and a rescue's chance depends on
        them), formed by _term so that a weight below 2**-1022 does not make it 0."""
        lw, _ = pl.weight0(q)
        return _term(self.m.rmean[q], LAW_ONE, _wt(lw)) / max(pl.m[-1], 1e-9)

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
        of deliveries (then RESET, or the goal if the plan reaches it: the goal's free reset counts with the chance
        that the goal is completed, and a RESET otherwise). Returns (value, deliveries)."""
        best = self._V(L - RESET_STEPS)
        bestk = 0
        acc = 0.0
        k = 0
        G = self.m.G
        eps = 1e-9 * self.m.unit    # the tie tolerance, 1e-9 of the problem's reward unit
        # a delivery more than L steps away has chance 0, and so has every later one: they cannot beat the
        # options before them, so the law lists only the deliveries within L steps
        for j, r, isgoal, mu, wd, cdf, cd, wg, cg in self._law(pl, i, L)[1]:
            c = j - i + 1
            if c > L:
                break
            k += 1
            sp = L - c                 # spare steps
            pf = _cdf(cdf, sp)         # 2**LAW_SHIFT times the exact chance that steps i..j resolve in L attempts
            # the reward counts with the chance that the recovery policy of _Plan.law delivers it in time, or a
            # lower bound of it: no death stops it (wd) and the plan's steps resolve in time, or a rescue delivers it
            # in time (cd); the same for the goal reward (wg, cg). In exact arithmetic acc is at most the policy's
            # expected reward from these deliveries (proof, D.6); each term is kept <= its reward also in floats
            t = _term(r, pf, wd)
            if cd is not None:
                t = min(r, t + _term(r, _cred(cd, sp), (0.5, cd[1] + 1)))
            acc += t
            if isgoal:
                t = _term(G, pf, wg)
                pg = _term(1.0, pf, wg)     # the chance that the policy completes the goal in time (or a lower bound)
                if cg is not None:
                    t = min(G, t + _term(G, _cred(cg, sp), (0.5, cg[1] + 1)))
                    pg = min(1.0, pg + _term(1.0, _cred(cg, sp), (0.5, cg[1] + 1)))
                acc += t
                # the free reset after the goal only comes with the goal: otherwise the run needs a RESET
                val = acc + _mix(self._V(L - mu - RESET_STEPS), self._V(L - mu), pg)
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
