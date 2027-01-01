# Correctness of the Assignment 3 controller

This document is for ourselves and is not submitted. It proves the properties of the controller in `ex3.py` that
can be proved, states the assumptions of every proof, and lists separately everything that is a heuristic.
The engine it is checked against is the course's `ext_logistics.py`. Code is cited by function name.

How to read it: Section 0 lists every claim with its status. Section 1 fixes the model. Parts A to G are the
proofs. Part H lists what is **not** proved. Part I lists numerical checks, which are evidence and not proof.

---

## 0. Claims and their status

| # | Claim | Status | Where |
|---|---|---|---|
| L1 | Every string returned by `choose_next_action` is a legal action in the state it was given. | **Proved** (A-ENG, A-PY) | Thm A.2 |
| L2 | Every method call terminates. From the first step that starts after `GUARD` of the time limit is used, no route is searched and the graph is solved at most ⌈H/DEPTH⌉ more times. | **Proved** for normal execution | Lemmas G.1, G.2 |
| L3 | A run stays inside the time limit 0.5·H + 20 s. | **No guarantee** (depends on the machine). G.3 estimates the main costs between clock checks. | G.3 |
| O1 | From two consecutive states, the action and the reward, the controller recovers exactly which random checks the engine made and how each came out. | **Proved** (A-ENG, A-FP) | Thm B.1 |
| O2 | The stored parameters are the exact Bayesian posterior of every reliability, although the controller itself chose which actions to try. | **Proved** (A-ENG, A-RNG) | Thm C.1 |
| O3 | With probability at least 1 − δ, the simultaneous error bound holds for every reliability with at least one check, including the clipping term. | **Proved** (A-ENG, A-RNG) | Thm C.3 |
| O4 | The reward estimate of a package converges to its true mean when it is delivered again and again. | **Proved** (A-ENG, A-RNG) | Thm C.4 |
| P1 | Every action that is put in the graph is legal where it is used, and its outcomes and their chances in the graph are those of the engine under the estimates. | **Proved** (A-ENG, A-ID) | Lemmas D.1, D.2 |
| P2 | The array `start` of `solve` holds the best expected reward, under the estimates, among all policies that use only actions of the graph and RESET. This never exceeds the true optimum of the estimated world. | **Proved** in exact arithmetic (A-FP) | Thm D.3 |
| P3 | More routes in the graph never lower the value of P2, and a graph with every legal action has the true optimum of the estimated world. | **Proved** in exact arithmetic (A-FP) | Cor. D.6 |
| P4 | The controller maximizes expected remaining reward plus the present cycle's bonuses within the stored depth, for the graph and estimates of the solution used for play. | **Proved** in exact arithmetic for normal execution on a matching graph | Thm D.4 |
| V1 | Not knowing the rewards can only be improved by learning: the value of learning is never negative, and is at most E[V\*(r)] − V\*(E r). | **Proved** | Thm E.2 |
| V2 | The delivery bonus is nonnegative. For a fixed number of remaining steps it tends to 0 as observations of the package accumulate, at each fresh solve. | **Proved** | Lemmas E.3, E.4 and the first-sample rule |
| V3 | In one cycle, following the bonus costs at most the sum over the packages of their largest bonus, measured by the present estimates. Later cycles can cost this again, with the bonus of that time. | **Proved** for one cycle | Thm E.5 |
| R1 | If the estimates are close to the truth, the best graph policy for the estimates is in the real world at most 2L(ε_R + ε_P·B) worse than the best graph policy for the truth. | **Proved** for a policy computed once and then followed | Thm F.2 |
| R2 | The whole adaptive run is near-optimal, or its exploration is optimal. | **Not proved**, and not claimed | Part H |

---

## 1. Model and assumptions

### 1.1 The world

A problem has public data (locations 0..n−1, roads, ports, trucks with capacities, ferries with port sets P_f and
capacities, packages with weights w_p and destinations g_p, the goal reward G ≥ 0, the horizon H ≥ 1 and the initial
state x₀) and hidden data θ: for every truck t the success chance s_t and the death chance d_t, for every ferry f the
success chance q_f, and for every package p a finite list R_p of positive rewards with mean r_p.

The controller sees the public data, and in each step the state, the last reward and the steps left. A(x) is the set
of legal actions in state x. RESET ∈ A(x) always. An action takes c(a) = 1 step and c(RESET) = 5 steps. A run starts
with L = H steps left; after an action L becomes max(0, L − c(a)), and the run ends at L = 0.

For a legal action the engine draws independent checks:

- DRIVE, BOARD of truck t: a death check (chance d_t). Only if the truck survives, a success check (chance s_t).
- LOAD, UNLOAD, DISEMBARK of truck t, and RESCUE by truck t: a success check (chance s_t).
- SAIL of ferry f from port a to b: a success check (chance q_f). On failure the port is uniform on {a} ∪ (P_f∖{b}).
- UNLOAD that succeeds at g_p: a reward drawn uniformly from R_p. If p was the last package, G is added and the next
  state is x₀.

V^π_θ(x, L) is the expected reward of policy π from state x with L steps left, and V\*_θ(x, L) = max_π V^π_θ(x, L).
Rewards are not negative, so all values are ≥ 0. Policies may depend on the whole history. With known θ, the maximum
is attained by a policy that depends on (x, L) only (finite horizon, finite sets).

### 1.2 World keys

`_Model.key_of` maps a state to a tuple with the place of every truck, the port of every ferry, the place of every
package (−1 if delivered) and whether each truck is alive.

**Lemma 1.1.** On states that the engine can reach, `key_of` is injective.

*Proof.* The key lists every component of a state except the load of each truck, the number of trucks aboard each
ferry and the number of packages left. The last is the number of entries that are not −1. We show by induction over
the run that (i) the load of t is the total weight of the packages inside t and (ii) the number aboard f is the number
of trucks at ("on", f). Both hold in x₀, where all loads and counts are 0, all trucks stand at locations and all
packages lie at locations. LOAD and UNLOAD of p by t change the load of t by ±w_p together with the place of p;
RESCUE moves w_p from the dead truck to the acting one together with p; BOARD and DISEMBARK change the count of f by
±1 together with the place of t; DRIVE, SAIL and a death change none of these. The goal and RESET lead to x₀. So the
key determines the state. ∎

### 1.3 Assumptions

- **A-ENG.** The engine is `ext_logistics.py`. It gives `choose_next_action` the outcome of the previous action, the
  getters are up to date, and IDs and locations are integers.
- **A-ID.** For route construction and the planning proofs in D to F, IDs and locations fit the engine's 18-digit
  action format. The final safety check in A also handles longer arguments.
- **A-RNG.** The random numbers of the engine are independent and uniform.
- **A-PY.** Python and numpy work as documented. The only exceptions raised are subclasses of `Exception`.
- **A-FP.** Numerical identities and optimality claims use exact arithmetic. Floating-point rounding can affect
  close comparisons. See B.1 for reward subtraction and D.3 for the ferry calculation.

Learning, planning and work bounds assume normal execution with sufficient resources and calls completing without
exceptions. The safety argument in A also covers caught exceptions with the submitted setting `DEBUG = False`.

---

## Part A. Safety

**Theorem A.1.** For every reachable state x, `_legal(x)` is exactly the set of the legal action strings in x.

*Proof.* We first compare the candidates with the conditions (`_require`) of each engine function. Each candidate
uses the required name, arity and separators. The `%d` conversion writes integers without leading zeros or a plus sign.

- RESET is always in the set, and always legal.
- SAIL{f,a,b}: the engine requires that f is docked at a, b ∈ P_f and b ≠ a. The set contains exactly these.
- For a dead truck the engine refuses every action in which it acts (`_acting_truck` and `_disembark` require it to be
  alive), and the loop skips dead trucks.
- A live truck aboard f: only DISEMBARK{t,f} is legal, since every other action needs the truck at a location. The
  loop adds it and goes on to the next truck.
- A live truck at location l, with room = capacity − load:
  - DRIVE{t,l,b} is legal iff b is a neighbor of l. The set contains exactly these.
  - BOARD{t,f} is legal iff f is docked at l and has fewer trucks aboard than its capacity. Same condition.
  - UNLOAD{p,t} is legal iff p is inside t. First branch of the loop over the packages.
  - LOAD{p,t} is legal iff p lies at l and w_p ≤ room. Second branch.
  - RESCUE{p,u,t} is legal iff p is inside u, u is dead, u stands at l, and w_p ≤ room. Third branch. The first
    branch does not hide it: it needs u = t, and t is alive.
- Only packages in the state are listed, so a delivered package is never named.

Finally, `_OVERLONG_ARG` rejects exactly the candidates containing 19 consecutive digits. The separators and optional
minus signs are outside the digits, so the remaining arguments each have at most 18 digits, as required by
`parse_action`. RESET always passes. This last check matters because problem validation can admit longer IDs. ∎

**Theorem A.2.** Every value returned by `choose_next_action(x)` is a string in A(x). If a call raises an exception
inside the planning code, the call still returns a legal action.

*Proof.* The method has two return statements. The first returns "RESET" when `_legal` raised. The second returns
`action` after the test `if action not in legal: action = "RESET"`, so the value is in `legal` or is "RESET", which are
legal by Theorem A.1. The call of `_choose` is inside a `try` that catches every `Exception` and leaves `action` as
None, which is not in `legal`. (If the constructor failed, either `self.m` is None and the method returns "RESET", or
`_choose` runs with what the constructor left, inside the same `try`.) The statement `self.last = (state, action)` cannot raise. ∎

So the legality of a run does not depend on anything else in this document.

---

## Part B. What one step reveals

**Theorem B.1.** Let a be a legal action in x, and let the engine return state x′ and reward ρ. The checks that the
engine made, and their results, are functions of (x, a, x′, ρ), and `_Belief.observe` records exactly them:

| action | death check of t | success check | other |
|---|---|---|---|
| DRIVE{t,l₁,l₂}, BOARD{t,f} | made; t died iff t is dead in x′ | made iff t is alive in x′; success iff t is at l₂ (on f) | |
| DISEMBARK{t,f} | | of t; success iff t is at a location | |
| LOAD{p,t}, RESCUE{p,u,t} | | of t; success iff p is inside t | |
| UNLOAD{p,t} | | of t; success iff p is not inside t in x′ | if it succeeded at g_p: the drawn reward is ρ, or ρ − G if p was the only package left in x |
| SAIL{f,a,b} | | of f; success iff f is at b | |

*Proof.* In x the acting truck is alive.

*DRIVE.* Roads join different locations, so l₁ ≠ l₂. The three outcomes give (l₁, dead), (l₂, alive), (l₁, alive),
which are different. No package is delivered, so x′ is not a new cycle. *BOARD*: the same with ("on", f) in place of
l₂. *DISEMBARK*: success puts t at a location, failure leaves it aboard. *LOAD*: p is inside t after a success and
at a location after a failure. *RESCUE*: p is inside t after a success and inside u after a failure, and u ≠ t because u
is dead and t alive.

*UNLOAD.* p is inside t in x. After a failure nothing changed, so p is inside t. After a success there are three
cases. If t is not at g_p, p lies at a location. If t is at g_p and other packages are left, p is not in x′. If p was
the last one, x′ = x₀, where p lies at its start. In no case is p inside t. The location of t before the action is read
from x, so the delivery is recognized, and the engine adds G exactly when no package is left, that is, when p was the
only package in x.

*SAIL.* b ≠ a. After a success f is at b. After a failure it is at a port of {a} ∪ (P_f∖{b}), which does not contain b.

*RESET* makes no check, and `observe` returns at once. `observe` calls `_see` for a death check exactly in the first
row, and then for the success check unless the truck died, as in the table. ∎

*Remark (rounding).* For integer rewards and integer G, the engine adds and `observe` subtracts G in Python integer
arithmetic. Even if the sum exceeds 2⁵³, the recovered sample is exact before its conversion to float. Every integer
sample through 2⁵³ is exactly representable. If the engine already rounded a floating-point sum, subtraction can
lose precision relative to a small sample.

---

## Part C. What the counts mean

Write N_t, S_t for the number of success checks of truck t so far and the number that succeeded, M_t, D_t for its
death checks and deaths, and N_f, S_f for ferry f. By Theorem B.1 the controller knows these numbers.

**Theorem C.1 (posterior).** Let the prior make all s_t, d_t, q_f and all lists R_p independent, with s_t ~ Beta(a, b),
d_t ~ Beta(a′, b′), q_f ~ Beta(a″, b″). For every history h of the run, under every way of choosing actions that uses
only the history, the posterior given h makes them independent too, with

s_t | h ~ Beta(a + S_t, b + N_t − S_t), d_t | h ~ Beta(a′ + D_t, b′ + M_t − D_t), q_f | h ~ Beta(a″ + S_f, b″ + N_f − S_f).

*Proof.* The history is h = (x₀, a₀, x₁, ρ₁, a₁, …, x_k, ρ_k). Given θ its probability is

∏ᵢ Pr(aᵢ | x₀, a₀, …, xᵢ, ρᵢ) · ∏ᵢ P_θ(xᵢ₊₁, ρᵢ₊₁ | xᵢ, aᵢ).

The first product is the choice rule of the controller. It does not contain θ: the controller sees only the history
(and its own random numbers and clock, which are independent of θ given the history). By Theorem B.1 each factor of the
second product is the probability of the results of the checks that were made, times a factor of the reward draw that
depends on R_p only, times the uniform choice of a drift port, which does not depend on θ. So the likelihood is

C(h) · ∏_t s_t^{S_t}(1−s_t)^{N_t−S_t} · ∏_t d_t^{D_t}(1−d_t)^{M_t−D_t} · ∏_f q_f^{S_f}(1−q_f)^{N_f−S_f} · ∏_p ℓ_p(R_p).

Multiplication by the independent priors preserves the factorization. Each reliability factor is a Beta density up
to normalization, with the updated parameters above. Each list R_p has its own prior weighted by ℓ_p(R_p).
The controller only stores the Beta parameters and the observed reward samples. ∎

So nothing has to be corrected for the fact that the controller prefers some actions: only the counts matter. In
particular a DRIVE on which the truck died adds nothing to N_t.

**The estimate.** With prior weight w = a + b, prior mean m = a/w, n checks and S successes, `_means` returns the posterior
mean

ŷ = (a + S)/(w + n) = (w·m + S)/(w + n), moved into [10⁻⁴, 1 − 10⁻⁴].

**Lemma C.2 (tapes).** For every truck t let X₁, X₂, … be independent Bernoulli(s_t) variables, independent for all
trucks, death checks and ferries. A run in which the k-th success check of t has the result X_k (and so on for the other
checks) has the same distribution as a run of the engine, for every controller.

*Proof.* In the engine every check uses fresh random numbers, so given the history, and given which check comes next, its
result is Bernoulli with the right parameter, independent of the past. In the tape run the next entry of the tape
has not been used, so the same holds. Both runs have the same conditional law of the next event for every history,
so by induction the same law. ∎

**Theorem C.3 (accuracy at all times).** Let 0 < δ < 1 and K = 2T + F the number of unknown reliabilities. With
probability at least 1 − δ, at every moment of the run and for every reliability y with n ≥ 1 checks so far,

|ŷ − y| ≤ w/(w + n) + √( ln(2KH/δ) / (2n) ) + 10⁻⁴.

*Proof.* Take the run on tapes. Fix a reliability y and n ≤ H, and let X̄ₙ be the mean of the first n tape entries. By
Hoeffding's inequality Pr(|X̄ₙ − y| ≥ ε) ≤ 2e^{−2nε²}, which is δ/(KH) for ε = √(ln(2KH/δ)/(2n)). A run makes at most H
checks of each kind, since every action takes at least one step and makes at most one check of each kind. The union
bound over the K reliabilities and n = 1..H shows that with probability at least 1 − δ no such deviation occurs for any
n ≤ H, in particular for the random number of checks made so far. On this event, before moving into [10⁻⁴, 1 − 10⁻⁴],
ŷ − y = [w(m − y) + n(X̄ₙ − y)]/(w + n), so |ŷ − y| ≤ w/(w+n) + |X̄ₙ − y|. Moving into the interval changes ŷ by at
most 10⁻⁴. ∎

The union over n is needed because the controller decides, from what it sees, how often it uses a truck. The bound for
one fixed n would not be valid at a time chosen by looking at the data.

**Rewards.** For a package with n deliveries of total Σ, `packages` uses r̂ = (κ·g + Σ)/(κ + n), where g > 0 is a
guess from all observed package means and G, and κ = inner/PRIOR_CV², with `inner` the estimated squared relative spread in a list.

**Theorem C.4.** For a fixed problem, κ and g stay in a fixed bounded interval, and r̂_p → r_p almost surely as the
number of deliveries of p grows (in an unlimited run).

*Proof.* Let ρ ≥ 1 be the largest ratio of two rewards in one list. For a package with n deliveries of mean μ, every
reward v has v/μ ∈ [1/ρ, ρ], so Σ(v/μ − 1)² ≤ n(ρ−1)² (and it is 0 for n = 1). Let S be the packages with at least
one observation and c = LIST_CV. Then `inner` is (3c² + Σ_{p∈S} Σ(v/μ_p−1)²)/(3 + Σ_{p∈S}(n_p − 1)).
For n ≥ 2 we have n ≤ 2(n − 1), so inner ≤ max(c², 2(ρ−1)²), and κ is bounded.
The guess is a constant times a geometric mean of G/P (or 1) and package means, which lie between the least and the
largest reward, so it is bounded. By Lemma C.2 (for the reward draws) and the strong law of large numbers Σ/n → r_p,
and |r̂ − Σ/n| = κ|g − Σ/n|/(κ + n) → 0. ∎

---

## Part D. Planning with the estimates

Fix estimates θ̂ = (ŝ, d̂, q̂, r̂) with ŝ, d̂, q̂ ∈ (0, 1). "The estimated world" is the engine with these numbers and
the one-element lists R_p = [r̂_p].

Call a key *valid* if it describes a well-formed state with at least one remaining package, every ferry at one of its
ports, correct loads and counts as in Lemma 1.1, every dead truck at a location and all capacities respected. Every
reachable state is valid. A death precedes movement, LOAD, RESCUE and BOARD check capacity, and the last delivery
immediately starts a new cycle.

A step is *sound* if `before` is valid, the action is legal there and `lethal`, `tk`, `pkg`, `sail` and `goal` are
as in `_Step`. On ordinary success `after` must be the resulting valid key. For a last delivery the successor is x₀.
The graph ignores `after` in that case. Route construction records the empty-package intermediate key there and
`adopt` may use None.

**Lemma D.1 (all steps are sound).** Let k be a valid key. (a) If `plan(k, tgt, …)` returns steps, they are sound, the
first starts in k, each other one starts where the one before it ended, and only the last can have goal = True. (b) For
every macro a of `moves(k)`, and for a = ("S", f, b) with b ∈ P_f not the port of f, `steps(k, [a])` is one sound
step. (c) Every step list that the controller adds to the graph consists of sound steps.

*Proof.* (a) `expand` works on tuples (focus, truck places, ferry ports, package places), and `alive` does not change in
a search. We check each macro against the engine; loads and the numbers aboard are computed from the tuple, as in Lemma
1.1, over **all** packages and trucks and not only over the targets.

- L(p,t): p lies where t stands and w_p ≤ capacity − load. R(p,u,t): p is inside u, u is dead (`indead` lists only
  packages whose truck is not alive), u stands where t stands, and p fits. U(p,t): p is inside the live truck t at a
  location. E(t,f): t is aboard f. B(t,f): f is docked where t stands and `occ` < capacity. S(f,b): b ∈ P_f, b ≠ port
  of f. D(t,x): x ≠ place of t is reachable by roads.
- `movers` are live trucks. A focus t is set only by an action of t that leaves t at a location, so a mover with a focus
  is at a location.
- `steps` turns D(t,x) into the drives along `toward[x]`, each over one road, one step closer to x, so it ends. Every
  other macro is one action. In each case `cur` is changed as the engine changes the state after a success.
- The search stores for each state s the pair par[s] = (s′, a), where s′ was being expanded, and `closed` contains
  the canonical form of s′ from then on. A closed state gets no new parent, because a state is given one only if its
  canonical form is not closed. So along the chain of parents the times of closing strictly decrease, the chain ends at
  the start, and it is a sequence of transitions produced by `expand`. (Canonical forms are used only to compare
  states; the tuples that are expanded and stored are the real ones.)
- `plan` joins routes for groups of packages in different parts of the map (no road or ferry route between them).
  Each search uses only the trucks and ferries of its part, and an action there changes only places of trucks,
  ferries and packages in that part. So the actions of a later group are legal after those of an earlier one. (A
  package inside a truck is in the part of that truck, because no truck leaves its part.)
- An UNLOAD at the destination delivers p. When all packages are delivered `steps` sets goal and stops.

(b) Under A-ID the argument length check always passes. The conditions in `moves` are those of the list in Theorem A.1
for live trucks, on the entries of the key. The condition for a SAIL is the one of the engine. `steps` changes `cur` as above.

(c) Step lists come from five places. `_route` adds the result of `plan`. `_sweep` and `_routes` add results of `plan`
one after the other: the next one is searched from `after` of the last step of the one before, which is valid, and only if
that step is not the goal. (In `_sweep` a list whose last step is the goal is in the last bucket, because then all of
`feas` is delivered, and lists of that bucket are not extended.) `link` and `_widen` add single steps as in (b), at keys
of nodes. `_Cycles.prune` returns lists that were added before. `adopt` copies stored actions with the keys of
their nodes; for a goal action `after` is not used. The keys that searches start from are valid: they are keys of the
present state, of nodes, `after` of a step as in (b) (`_widen`), or of a node with one more dead truck, where the node
has a stored DRIVE or BOARD of this truck, which is then alive and at a location (`_fringe`). ∎

Note that Lemma D.1 is not needed for safety (Theorem A.2). It is needed for the value statements below: the graph
contains no action that the engine would refuse.

**Lemma D.2 (outcomes).** For every action stored in the graph at a node with key k, the outcomes and chances used by
`solve` are those of the estimated world in the state of k, except that the value of a state after a death that is not
a node is replaced by the value of a RESET there (node 2).

*Proof.* `add` stores, for a truck action, the node of `after` (or node 1 if it reaches the goal), and for DRIVE and
BOARD the node of the key in which only the alive entry of t is changed, which is the engine's death outcome, or node
2 if there is no such node. In that case the edge is remembered in `dead` under this key, and `node` replaces the 2 as
soon as the key becomes a node. The chances are (1−d̂)ŝ for the success, (1−d̂)(1−ŝ) for no change and d̂ for the death,
with d̂ = 0 for actions without a death check, as in the engine. A delivery's expected immediate reward is its
success probability times (r̂_p + G·[last package]).

`_add_sails` adds all k(k−1) SAILs between the k ports of f for one state of the rest of the world. For the target b,
`solve` uses (q̂ − z)·V(b) + z·Σ_{ports x} V(x) with z = (1−q̂)/(k−1), which equals q̂·V(b) + z·Σ_{x≠b} V(x). In the
engine a failed SAIL from a lands on a uniform port of {a} ∪ (P_f∖{b}) = P_f∖{b}, a set of k−1 ports. ∎

All values from here on are those of `solve` with `hope` = 0. With `hope` > 0 a death without a node gets a guessed value
instead of that of a RESET. These values are used only by `_imagine`, `_fringe` and `adopt`, to choose from which states
routes are searched and which nodes are kept, and never by the call of `best` that chooses an action (`_choose` passes
`self.sol`, whose last entry is empty).

**Theorem D.3 (value of the graph).** Let 𝒢 be the set of policies of the estimated world that, in a state whose key is
a node with stored actions, use one of them or RESET, and in every other state use RESET. Then the array `start`
of `solve(par, h, …)` satisfies start[L] = max_{π∈𝒢} V^π(x₀, L) for 0 ≤ L ≤ h, and start[L] ≤ V\*(x₀, L), the optimum of
the estimated world.

*Proof.* Let U(i, L) be the best expected reward of policies in 𝒢 from the state of node i with L steps left, for
i ≠ 1, 2; let U(1, L) = U(0, L), and U(2, L) = U(0, max(0, L−5)). In a finite-horizon problem the best value over a set
of policies that is given by a set of allowed actions in each state satisfies the Bellman equations with these
actions:

U(i, 0) = 0, U(i, L) = max( U(0, max(0, L−5)), max_{a stored at i} E[ρ + U(i′, L−1)] ).

The first loop over the levels computes exactly this for L = 1, 2, …, h. The array V holds U(·, L−1). `reset` is U(0, L−5), and 0 for L ≤ 5.
By Lemma D.2 the arrays x and z hold E[ρ + U(i′, L−1)] of the truck actions and the SAILs. The edges are sorted by
source, `fe` and `fs` are the first positions of each source, and `reduceat` takes the maximum of each block between
two first positions. Nodes without edges, among them node 2, get `reset`. Then V[1] = V[0]: after the goal the next
cycle starts at x₀ with one step less, which is counted because the goal action reads V[1] at level L−1. By induction
V = U(·, L) after each level. The states of a policy in 𝒢 that are no nodes are only deaths, valued as RESET.
Finally 𝒢 is a subset of all policies, so its best value is at most V\*. ∎

*Rounding.* When q̂ < 1/k the term (q̂ − z)V(b) is negative and its addition to z·ΣV can suffer cancellation.
The lower bound (k−1)z·min V can be zero. The algebra in D.2 proves equality in exact arithmetic only. In floating
point the grouped sum in `solve` and the explicit sum in `best` can differ, especially for nearly tied actions.

**Theorem D.4 (the solution that is played).** Fix a graph, its estimates and a bonus table b for both `solve` and
`best`. Let U be as in Theorem D.3 and m = max(0, h − DEPTH). For m ≤ L ≤ h and an ordinary node i (including 0),
rows[L][i] is the largest value, over the policies of 𝒢 started in
the state of node i with L steps left, of the expected value of

(all rewards from now to the end of the run) + Σ b[p][ℓ−1],

where the sum is over the deliveries of the present cycle made with ℓ > m steps left (p is the package). The present cycle
ends at the next goal or RESET. For m < L ≤ h, `best(i, L)` returns an action that attains this maximum.

*Proof.* When the present cycle has ended with L′ steps left, no bonus is left to earn, and the best continuation is worth
U(0, L′) = start[L′] by Theorem D.3. When level m is reached inside the cycle, no bonus is left either, and the best
continuation from node i is worth U(i, m). So the best values W satisfy W(i, m) = U(i, m), and for L > m

W(i, L) = max( start[max(0, L−5)], max_a E[ρ + b[p][L−1]·(a delivers p) + W(i′, L−1)] ), with W(1, L) = start[L].

The first loop stores rows[L] = U(·, L) for m ≤ L ≤ h. If all bonuses at these levels are 0, then W = U and nothing else
is needed. Otherwise the second loop starts from rows[m] and computes this recursion: `extra` adds the bonus with the
chance of a success of each delivery, `reset` is start[L−5] or 0, and V[1] is set to start[L]. `best` evaluates the right
side with the same numbers for the stored actions of i and returns one with the largest value, or None (a RESET) if no
action is worth more than a RESET. ∎

**Why the solution matches the graph at play time.** `_solve` saves the graph object, node count and action count in
`sol_for` alongside the solution. Within one graph, nodes and actions are only appended. An existing edge's death
destination can change only when `node` creates the corresponding node, increasing the node count. A rebuild creates
a different graph object. Thus matching signatures imply identical actions and successors. Flags such as `done`
only affect the hopeful estimates for search. Compiling arrays for a hopeful solve cannot validate an old play solution.

After search and improvement, and also when the time guard holds, `_choose` checks `_has_solution(L)` immediately
before play. A mismatch or missing row L−1 forces a new solution. No graph change intervenes before `best`.
The remaining horizon only decreases, so h ≥ L and the presence of row L−1 implies m < L. The estimates and bonus
table are those stored in `sol`, and its hope dictionary is empty. A state outside the graph uses RESET as required
by 𝒢. Search heuristics may consult an older solution while expanding or copying nodes. D.4 makes no optimality
claim for those lookups.

**Corollary D.5.** With b = 0, rows[L][i] = U(i, L), and playing `best` in every state for m < L ≤ h is optimal in 𝒢. So the
bonus is the only reason for the second loop: it must count in the present cycle and not in all later ones.

*Proof.* The formula of Theorem D.4 with b = 0 is the definition of U. ∎

An earlier version solved the present cycle with the boundary "RESET at level m" and took `start` from an older solution
with slightly other estimates. Both were wrong in the same way: the value of playing on and the value of a RESET were not
the best values of one and the same world. On a problem whose cycles take about 190 steps it chose RESET dozens of times
in a row. Now one call of `solve` computes both with the same estimates, the same graph and the exact values at level m.

**Corollary D.6 (growing the graph).** For fixed estimates, adding sound steps to the graph never lowers any value of
Theorem D.3. If all legal actions of all states that can be reached from x₀ are stored, start[L] = V\*(x₀, L).

*Proof.* Let 𝒢 and 𝒢′ be the policy sets before and after. The best value of 𝒢 is attained by a policy that depends on
(state, steps left). In a state that was a node, it uses a stored action or a RESET, which are still allowed. In a state
that was none it uses a RESET, which is allowed. So it is in 𝒢′. In the second case 𝒢 contains every policy that depends on
(state, steps left), and one of these is optimal. ∎

So `link` and `_widen`, which add single actions without knowing whether they are good, can never lower the value of the
next solution for the same estimates.

---

## Part E. The value of learning about rewards

**Lemma E.1.** For fixed ŝ, d̂, q̂, the function r ↦ V\*(x, L; r) is convex and non-decreasing in every r_p, and
V\*(x, L; r) − V\*(x, L; r′) ≤ L·Σ_p |r_p − r′_p|. The same holds for max_{π∈𝒢} and for the option table of
`value_of_learning`.

*Proof.* For fixed reliabilities and a fixed policy mapping (state, steps left) to an action, the distribution of
deliveries and goals is independent of the reward means and samples. Its expected reward is
Σ_p r_p·N^π_p + G·(expected number of goals), where N^π_p ≥ 0 is the expected number of deliveries of p. This is
affine and non-decreasing in r, with slopes at most L, since a step delivers at most one package. For each r the
Bellman equations attain the optimum with such a policy, also under the graph restriction. Their pointwise maximum is
convex and non-decreasing with the same Lipschitz bound. With the option set fixed, the option table is
V(L) = max(V(L−1), max_o [gain_o(r) + V(L − len_o)]). It maximizes, over the sequences of options that fit in L,
sums of the affine functions gain_o. Their slopes are at most 1 for each
delivery of an option, and an option has at least as many steps as deliveries. ∎

**Theorem E.2 (learning cannot hurt, and how much it can help).** Let the reliabilities be known, and let r be random
with a distribution of finite mean r̄ (our belief). Let V^B(x, L) be the best expected reward of a controller that knows
the distribution and sees the delivered rewards. Then

V\*(x, L; r̄) ≤ V^B(x, L) ≤ E[V\*(x, L; r)].

*Proof.* A policy π that ignores the rewards it sees has the expected reward E[V^π(r)] = V^π(r̄), because V^π is affine in
r and π does not depend on r. The best such policy has V\*(r̄), and V^B is a maximum over more policies. For the upper
bound: for each value of r, a controller that does not know r earns at most V\*(r) on average (it is one of the policies
in the maximum, and randomness from the drawn rewards does not help when r is known, by the Bellman equations). Take the
expectation over r. ∎

The difference E[V\*(r)] − V\*(r̄) is ≥ 0 by Jensen's inequality and Lemma E.1. It bounds what all learning about rewards
together can be worth. `value_of_learning` computes the same kind of difference for much less: the learning from one more
delivery of one package, in a simplified world (the option table). It is a heuristic estimate of the value of that
delivery, and only its sign and its limit are proved.

**Lemma E.3 (the bonus is not negative).** In `value_of_learning`, before the maximum with 0 (which only removes
rounding errors), the bonus of p is E[V(L; r with r_p replaced by r̂_p·Z)] − V(L; r̂), where Z takes five positive
values with the positive weights WEIGHTS (sum 1) and E[Z] = 1. Hence it is ≥ 0 in exact arithmetic.

*Proof.* z is divided by Σ WEIGHTS·z, so E[Z] = 1. V is convex in r_p by Lemma E.1; use Jensen's inequality. ∎

**Lemma E.4 (the option-table bonus fades).** The bonus from `value_of_learning` for p with L steps left is at most L·r̂_p·E|Z − 1|, and E|Z − 1| → 0 as the
number n of deliveries of p grows.

*Proof.* The first part is the Lipschitz bound of Lemma E.1. For the second, change[p]² = inner/((n+κ)(n+κ+1)) → 0 because
inner is bounded (proof of Theorem C.4). So v = ln(1 + change²) → 0, exp(√v·x) → 1 for each of the five points x, and
therefore Z → 1. ∎

*Meaning of change[p].* If the mean of p had a normal prior worth κ deliveries and the draws had variance σ² = inner·r̂²,
the posterior mean after n deliveries would move at the next delivery by a normal amount with variance
σ²/((n+κ)(n+κ+1)): the posterior variance of the mean falls from σ²/(n+κ) to σ²/(n+κ+1), and the variance of the move is
the difference. The lognormal shape instead of the normal one is a choice (rewards are positive).

**First-sample rule in `_delivery_bonus`.** If a truck dies before delivering a package, we learn about its
reliability but still have no sample of that package's reward. Lower estimated reliability can depress the
option-table bonus enough to stop exploration. Repeated deliveries of another package can then continue
for the rest of the run.

At a fresh solve, let n_p be the sample count of p, and j the steps remaining **after** a possible delivery.
Use a floor only if n_p = 0 and some package has at least two samples. Let A be the larger of G/P and the
largest observed package sample mean, and let c = RESET_STEPS + 3. The three actions represent a load, one
move and an unload on a short trip followed by a manual reset. This is a time scale for the heuristic.

F_p(j) = r̂_p · change[p] · (r̂_p / max(r̂_p, A)) · √(2 ln(1 + j/c) · max(0, 2j/H − 1)).

In all other cases set F_p(j) = 0. The controller takes the maximum of the option-table bonus and F_p(j),
then applies the nonnegative multiplier LEARN. This avoids counting the two estimates of exploration value
twice. A large observed mean or a large goal payment per package can reduce the floor. The formula uses only
public data and observations within this run.

Every factor is nonnegative. The floor is zero when j ≤ H/2, and for p it vanishes at the first recomputation
after a sample of p. For fixed j the full bonus therefore has the same limit as in E.4. The floor affects only
the current-cycle delivery bonus in D.4. It leaves the reward estimates, transition probabilities and the
unbonused values `start` in D.3 unchanged for a fixed graph. As with the other bonuses, a cached solution uses
the counts at the time it was computed.

**Theorem E.5 (the price of the bonus).** Assume b ≥ 0 as above. Let J(π) be the expected reward of the rest of the run in the estimated world, π\* a
policy of 𝒢 that maximizes J, and π̂ one that maximizes the value with the bonus of Theorem D.4. Then
J(π̂) ≥ J(π\*) − Σ_p max_{ℓ≤L} b[p][ℓ].

*Proof.* Let B(π) be the expected sum of the bonuses that π collects. In one cycle a package is delivered at most once:
a delivered package comes back only at the goal or a RESET, which end the cycle. So 0 ≤ B(π) ≤ Σ_p max_ℓ b[p][ℓ]. From
J(π̂) + B(π̂) ≥ J(π\*) + B(π\*) we get J(π̂) ≥ J(π\*) − B(π̂). ∎

*Scope.* π̂ earns the bonus in the present cycle only and plays optimally afterwards. The controller solves again and adds the
bonus of that time in every new cycle, so over a whole run the price can be paid once per cycle. The theorem bounds the
price of one of these decisions, not that of the whole run.

With Lemma E.4 the price goes to 0 for packages that are delivered often.

---

## Part F. What wrong estimates cost

Let θ be the true numbers and θ̂ the estimates, and let the true and estimated worlds have the same graph policies 𝒢
(the graph depends on public data only once it is built). Define

ε_P = max( max_t (|s_t − ŝ_t| + |d_t − d̂_t|), max_f |q_f − q̂_f| ), ε_R = max_p |r_p − r̂_p| + ε_P·(max_p r̂_p + G),

and let B be a bound on V^π_θ̂(x, L′) for all states, L′ ≤ L and *simple* policies π, that is, policies whose choice
depends only on the state and the steps left (for example B = L·(max r̂ + G)).

**Lemma F.1.** For every simple policy π, |V^π_θ(x, L) − V^π_θ̂(x, L)| ≤ L(ε_R + ε_P·B).

(The restriction is needed. A policy that also looks at the drawn rewards can behave differently in the two worlds even if
all means are equal, for example if the true list is [1, 3] and the estimated one is [2].)

*Proof.* First, for every legal action the total variation distance of the next-state distributions under θ and θ̂ is at
most ε_P. For a SAIL the success chance differs by |q−q̂| and the failures share the rest uniformly, so the distance is
|q−q̂|. For one success check it is |s−ŝ|. For DRIVE and BOARD use the same uniform random numbers for both
worlds, one for the death check and one for the success check: the outcomes differ only if the first falls between d and
d̂ or the second between s and ŝ, with probability at most |d−d̂| + |s−ŝ|. RESET is the same in both worlds.

Second, the expected reward of an action differs by at most ε_R: it is (chance of success)·(r_p + G·[last]), and
|s·(r+g) − ŝ·(r̂+g)| ≤ s·|r − r̂| + |s − ŝ|·(r̂ + g) with g ∈ {0, G}.

Let e(L) be the largest |V^π_θ(x, L) − V^π_θ̂(x, L)| over all simple π and all states x. For a simple policy the value depends
only on (x, L), and V^π(x, L) = E[ρ] + Σ_y P(y)·V^π(y, L′), with the same first action and the same L′ < L in both worlds. So

e(L) ≤ ε_R + max_{L′<L} e(L′) + ε_P·B,

because |Σ_y P_θ(y) V_θ(y) − P_θ̂(y) V_θ̂(y)| ≤ Σ_y P_θ(y)|V_θ(y) − V_θ̂(y)| + |Σ_y (P_θ(y) − P_θ̂(y))V_θ̂(y)|, and the second term
is at most B times the total variation distance, as 0 ≤ V_θ̂ ≤ B. With e(0) = 0 the claim follows by induction. ∎

**Theorem F.2.** Let π̂ be a simple best policy of 𝒢 for θ̂, as computed by `solve` for fixed estimates and a fixed graph. Then in
the real world V^{π̂}_θ(x₀, L) ≥ max_{π∈𝒢} V^π_θ(x₀, L) − 2L(ε_R + ε_P·B).

*Proof.* By the Bellman equations some simple policy π\* is a best one of 𝒢 for θ, among all policies of 𝒢. By Lemma F.1: V^{π̂}_θ ≥ V^{π̂}_θ̂ − Δ ≥ V^{π\*}_θ̂ − Δ ≥ V^{π\*}_θ − 2Δ, with Δ = L(ε_R + ε_P·B). ∎

Together with Theorem C.3: with probability at least 1 − δ, if every truck and ferry has at least n checks of each
kind, then ε_P ≤ 2(w/(w+n) + √(ln(2KH/δ)/(2n)) + 10⁻⁴), where w is the largest prior weight. The bound is a worst case and
numerically weak for the horizons of the assignment (L ≤ 800). For fixed L the loss bound vanishes as the estimates
become exact. The maxima in this bound range over all the indicated parameters.

---

## Part G. Termination and time

**Lemma G.1.** Every call terminates.

*Proof.* Loops over trucks, ferries, packages, ports, steps, levels, routes, stored actions and nodes are finite; `link`
walks over the nodes that exist when it starts. It remains to look at the loops with another end.

- `search`: every pop skips a closed canonical state or closes a new one. There are finitely many states, and each
  closed state pushes finitely many entries, so the heap empties after finitely many pops even without the limits.
- `plan` runs at most len(weights) + 1 searches for each part of the map. In `steps` each drive lowers the road
  distance to x by one.
- `_sweep`: the outer loop runs |feas| times, over finitely many partial routes, each extended by finitely many groups. A
  new list goes to the bucket of its number of delivered packages, which is at least k + 1, because a route returned for tgt
  delivers at least the packages of tgt. So the bucket that is read is not changed any more.
- `_routes`: `chosen` grows by one package in each round.
- `_visited`: a round of its loop takes one entry from the heap. Entries are pushed only for a node that is seen for the
  first time, at most max(2, ports) for each, and at most 3000 nodes are seen.
- `_improve`: at most ROUNDS rounds of at most BATCH states. `_widen`: at most `count` nodes, each with finitely many legal
  actions. `find` in the constructor follows parents in a forest. ∎

**G.2 Work that watches the clock.** Let τ = 0.5H + 20 be the time limit and t the elapsed time since the constructor.

- *The guard.* After observing the previous action and computing the key, `_choose` checks t > GUARD·τ. Once the
  guard holds it skips search and improvement. When a solution is needed, it refreshes the estimates from all
  observations before solving. It can still reuse a matching solution while it covers the current horizon.
- *The schedule.* `_spare(L)` allocates a share of SAFETY·τ to the steps played so far and deducts t. `_improve`
  starts a round only if the remainder covers several solutions. Away from x₀, `_search` can start a search even
  without spare time if the state is missing from the graph or has no outgoing action.
- *Deadlines.* `search` checks its clock every 64 heap pops. Setup, reconstruction, minimum time allocations, fallback
  attempts and work between checks can extend past the requested deadline. `_routes` can still call `_route` for
  individual packages and for the full set, change costs, and run `link` after its deadline.
- *Width-one sweeps.* Write p = |feas| ≤ P. Even after its deadline, a width-one sweep can extend both the cheapest
  prefix and the one with the best reward rate in each bucket. Bucket 0 has one prefix. Bucket k ≥ 1 extends at
  most two, each with p−k single-package choices. The total number of single-package `plan` calls in a sweep is
  bounded by p + 2·Σ_{k=1}^{p−1}(p−k) = p². The preliminary ranking of nearby packages uses the same cached
  `_route` requests, including cached failures. Each such plan has one component and one weight, so it can invoke
  `search` at most twice including fallback. Pair extensions are separate and require a deadline check.

**Lemma G.2.** From the first step at whose start the guard holds, the graph does not change, no route is searched, and
`_solve` runs at most ⌈H/DEPTH⌉ times.

*Proof.* Elapsed time is monotone, so later calls also skip `_search` and `_improve`. The graph signature stays
fixed. The first guarded solve may be needed because the solution is absent, stale or missing row L−1. A completed
solve at L covers max(0, L−DEPTH) through L. Later observations do not invalidate this coverage, and `_estimates`
leaves the graph unchanged. Another solve requires L′ ≤ L−DEPTH. Starting at L ≤ H gives the stated bound. ∎

**G.3 Work without an internal deadline.** Let N count nodes, E stored actions, L levels, T trucks, F ferries,
P packages, K distinct served ports, D risky edges selected by `_compile`, and M delivery prefixes in the option
table. Counting scalar operations, the main terms are as follows.

- Road distances take O(n·(n + number of roads)). For each uncached cost pair, `_travel` costs
  O(n²·(1 + K) + Σ_f |P_f|²). This includes the port closure since K ≤ n. Different live truck subsets can
  produce different minimum cost pairs.
- `_compile` sorts edges and groups outcomes in O(N + E·log(2 + E)) work. Constructing the before and after
  feasibility arrays adds O(D·(T + F + P + T·P)) for key extraction and the truck-by-package masks.
- The two Bellman passes take O((L + DEPTH)·(N + E)) after compilation and parameter setup. Hope weighting
  also reads O(D·P) entries. MAX_EDGES limits when improvement starts. New routes can still take E past it.
- `value_of_learning` builds M rows of 2T + F features, with at most P deliveries in each prefix. Evaluating
  1 + 5P reward vectors over P packages takes O(M·P²) work. The table takes O(L·M·P) work. Including setup and
  output, a bound is O(M·(T + F + P²) + L·P·(M + 1) + P²). Applying the first-sample rule adds at most
  O(H + P·(L + 1)) work per solve, since at most H delivery samples can have been recorded.
- `_visited` processes at most 3000 distinct nodes, with heap operations and comparisons over outgoing actions
  and ferry destinations. `prune` scores and sorts stored routes. `adopt` copies selected actions, potentially
  building whole ferry groups. Route reconstruction and work between deadline checks also take time.

These estimates depend on the graph and routes actually built. They imply no machine-independent wall-clock bound.

---

## Part H. What is not proved

These parts are heuristics. They change how much is earned, never whether an action is legal.

1. **The priors.** Beta(3, 1) for successes, Beta(0.5, 14.5) for deaths, the lognormal spread of package rewards and its
   first guess G/P are general guesses. They are the same for every problem. No property of a particular course problem
   is used.
2. **Which routes are in the graph.** The searches are weighted A\* with time limits and a guide that is not admissible, so
   routes need not be the cheapest, and the graph can miss the best policy. Theorem D.3 gives the best policy *in the graph*.
   The death penalties KAPPA and CAREFUL, the beam search `_sweep`, the hopeful values (HOPE) that decide from which
   deaths routes are searched, and the limits REACH, BATCH, ROUNDS and MAX_EDGES are choices.
3. **The bonus.** The option table uses expected lengths, omits rescue and looks ahead one observation per package.
   The first-sample floor, the repeat trigger and the midpoint cutoff are heuristic choices. The floor can spend
   steps investigating low-value packages. Neither it nor the sum of the bonuses has a guaranteed payoff.
4. **No bonus for reliabilities.** Learning about trucks and ferries is encouraged only by the prior mean, which is
   what an untried truck is compared with. There is no proof that every useful truck is
   tried: a good truck whose first few checks fail can be left alone for the rest of a run.
5. **When to solve again.** The tolerances in `_solve` and the triggers in `_search` are choices. Between solutions the
   controller acts on the estimates and bonuses saved at the last solve. After the guard, observations still update
   the counts and samples. Their effect on decisions can be delayed until the next solve, possibly beyond the run.
6. **Search priorities.** `_visited` approximates retries by assuming the same action until the state changes.
   For a sail to b among k ports, let z = (1−q̂)/(k−1). A drift to the present port repeats the trial. A change has
   probability e = q̂ + (k−2)z = 1−z. Conditional on a change, b has weight q̂/e and each of the k−2 other new
   ports has weight z/e. These sum to one before pruning. For a truck, e = d̂ + (1−d̂)ŝ, with d̂ set to zero on
   safe actions. Both cases deduct the nearest integer to 1/e, the mean number of attempts. `_fringe` uses
   the edge chosen at that estimated remaining horizon. The real policy can change after a retry and several
   paths can reach one node. The search keeps one path and prunes small weights. D.3 and D.4 use the original
   one-step probabilities and account for every failed attempt separately.
7. **Regret.** Theorem F.2 is about one policy for fixed estimates. The real controller changes its estimates, graph and
   policy all the time. No regret bound is claimed for it.

---

## Part I. Numerical checks

The checks below use synthetic problems. They give no guarantee about course baselines or unseen seeds.

**First-sample experiment.** In 12 paired synthetic runs, two trucks could serve two short trips and a
more valuable distant delivery. Road length and reliability varied, with horizons from 300 to 800.
Each pair used the same problem and seed with the previous controller (`a7d9b5e`) and the new rule, with
normal search settings. The distant package was sampled in 8 of 12 runs before and 12 of 12 after.
Mean total reward rose from 620.25 to 749.25. Six scores improved, five stayed equal and one dropped from
599 to 591. These problems deliberately test missed discoveries. The size of the improvement depends on the
problem distribution.

In 12 additional pairs with mixed routes and normal search settings, one score improved and 11 stayed
equal. In 64 further pairs with optional search disabled after initialization, eight improved, 52 stayed
equal and four fell. These shorter 350-step runs test the exploration tradeoff with a smaller graph.

Eight focused tests checked the repeat trigger, the packages affected, the cutoff for odd and even horizons,
preservation of larger bonuses, removal after the first sample, the discount, isolation between runs and
agreement with the original rule late in a run.

**Checks after the correctness fixes.** On five small maps, enumeration reached 529 states. Comparing candidates
with the engine gave matching legal sets across 20,162 state/action pairs. All 3,452 enumerated outcomes gave the
expected updates to the counts and reward samples. An independent Bellman recursion built from engine outcomes
checked 116,319 choices on partial and full graphs, including bonuses and horizons beyond DEPTH. Values and the
chosen actions' expected returns agreed within 10⁻⁹.

Focused checks included a forced solve after 200 failed loads, a goal with an integer total above 2⁵³, an enlarged
graph compiled for a hopeful solve, and an 18-step traversal where a death branch appears with 15 steps left.
For three ports with q̂ = 0.5, the two new ports received weights 2/3 and 1/3. With two ports and q̂ = 0.25,
the search deducted four steps. A width-one sweep with two packages needed four single-package plans.
The ID checks included positive and negative 18- and 19-digit IDs.

Seven additional synthetic runs of 300 steps each used the engine with a simulated time guard after eight
decisions. All seven completed without an illegal action or controller exception. Together they exercised all
eight action types. These runs checked the guard's behavior, without measuring its wall-clock performance.

**Earlier results reported for the original controller (1832567).** The following checks and timing measurements
predate these changes. The original experiments used `gen.py`, `checks.py`, `stress.py` and `longrun.py`.

| Check | What was compared | Result |
|---|---|---|
| Thm A.1 | `_legal` with the engine's verdict on every conceivable action string, 16 problems, 7.6 million strings | equal |
| Thm B.1 | the counts with the random numbers the engine really drew, 56 problems of 4000 steps, 944 deliveries | equal |
| D.1, D.2 | every action of 60 graphs at the end of a run (157,323 actions), each outcome made by the engine | legal, same outcomes |
| D.3, D.4 | `solve` with an independent plain-loop recursion on these outcomes, random bonuses, a cut inside the horizon | equal up to 10⁻⁹ |
| D.3, D.5 | value of the graph (true numbers known) with the exact optimum of the full state space, 80 tiny problems, up to 14,760 states | never above; median 1.000, lowest 0.960 of the optimum |
| E.3 | the bonus for random rewards and deviations, 12 problems | never negative |
| L1, no errors | 400 odd problems (no trucks, capacity 0, one-port ferries, chances 0 and 1, horizon 1 to 120, undeliverable packages) through the engine's isolated `run` with the time limit | all "ok" |
| L3 | 4 problems with 90 locations, 6 trucks, 14 packages, horizon 300 to 800, real settings, through `run` | at most 20% of the limit |

**On versions with the same algorithm shortly before it.** 12 of the 90-location problems at the same time on 4 cores: at most 21% of the limit.
An independent reviewer repeated the checks of A.1, B.1 and D.1 to D.5 with other scripts (5349 tiny runs, 11,333 solutions) and found no
difference.

**How good is it?** On my random problems with several islands and mostly unreliable trucks, the same controller earns 18% more (156
paired runs, standard error 3%) when it is told the hidden numbers. In a sample of 92 of these problems it was 25% more
(±4%), of which knowing only the rewards gives 14% (±3%) and knowing only the reliabilities 8% (±2%). Part of this gap is the
unavoidable price of learning. Four times the computing time changed the result by +1% (±3%).

On smaller random maps (6 to 36 locations, all levels, 60 problems, 120 paired runs) knowing all hidden numbers gives only 6% more (±1.5%).

**What made no measurable difference** (156 paired runs): a bonus twice as large (+1% ± 4%), three instead of five quadrature
points (0% ± 2%). A larger prior spread (PRIOR_CV = 3) was, if anything, worse (−2% ± 2%). So the constants are not finely tuned.
