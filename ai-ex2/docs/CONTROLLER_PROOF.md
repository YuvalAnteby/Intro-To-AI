# Correctness of the Assignment 2 controller

This document proves the properties of the controller in `ai-ex2/ex2.py` that can be proved, states the
assumptions each proof uses, and lists separately everything that is a heuristic or an approximation.
The engine it is checked against is `ai-ex2/ext_logistics.py`.

Line numbers such as `ex2.py:959` refer to the version of `ex2.py` in the same commit as this file.
Line numbers such as `engine:309` refer to `ext_logistics.py`.

How to read it:

- Section 0 lists every claim and its status (proved, exact, proved only in a special case, heuristic).
- Section 1 fixes the model and the assumptions.
- Parts A to E are the proofs.
- Part F lists what is not proved: heuristics, approximations, and five gaps I found while writing this.
- Part G lists empirical checks. They are evidence, not proof.

---

## 0. Claims and their status

| # | Claim | Status | Where |
|---|---|---|---|
| S1 | Every value returned by `choose_next_action` is a legal action in the state it was given. | **Proved** (assumptions A-ID, A-PY) | Thm A.5 |
| S2 | Every method call terminates. Each search stops within a bounded time after its deadline, and the number of nodes it stores is capped. | **Proved** | Part B |
| S3 | A whole run stays inside the time limit 0.5·H + 20 s. | **Not provable** (depends on machine speed). The search share is bounded by 0.45 of the limit (proved); the rest is measured. | B.5, G |
| S4 | Every plan is executable: each step is legal in the state the plan predicts, and success leads to the next predicted state. | **Proved** | Thm C.5 |
| S5 | Plan tracking classifies every outcome of a step correctly (advance, retry, ferry drift, replan), and the controller never returns an illegal plan step, even without the final legality check. | **Proved** | Thm C.7, Cor C.8 |
| S6 | The expected durations, variances and survival probabilities stored with a plan are exact for "follow the plan, repeat failed actions". | **Proved, exact** | Thm D.5 |
| S7 | The value table `V0` is well defined, non-negative and non-decreasing. | **Proved** | Lemmas E.2, E.3 |
| S8 | Deterministic case (every s = 1, d = 0, q = 1): `V0[L]` equals the best expected reward of any "cycle policy" built from the candidate plans. | **Proved** | Thm E.4 |
| S9 | Deterministic case: the controller's expected reward is at least `V0[H]`. | **Proved** under hypothesis (H1), which holds unless the end-of-horizon re-pick has replaced a plan | Thm E.6 |
| S10 | Stochastic case: `V0` and the RESET decisions. | **Approximation.** The exact parts and the approximations are listed. | D.6, E.9, F.2 |
| S11 | The plans have minimal cost. | **Not claimed.** Weighted A\* with an inadmissible heuristic and pruning. | F.1 |

Safety (S1) uses only Section 1 and Part A. Parts B to E are about time and reward, not legality.

---

## 1. Model and assumptions

### 1.1 Problem data

From `Game.from_problem` and `validate_problem` (engine:81–165):

- Locations are 𝓛 = {0, …, n−1}. Roads are undirected and join two different locations. N(l) is the set of
  neighbours of l, and it is symmetric.
- Each truck t has:
  - capacity cap_t ≥ 0;
  - success probability s_t ∈ [0,1];
  - death probability d_t ∈ [0,1].
  It starts standing at a location, alive, with load 0.
- Each ferry f has:
  - a set of ports P_f;
  - capacity k_f ≥ 1;
  - success probability q_f ∈ [0,1].
  It starts docked at a port in P_f with 0 trucks aboard.
- Each package p (there is at least one) has:
  - weight w_p ≥ 1;
  - start a_p and goal g_p, with a_p ≠ g_p;
  - a non-empty reward list R_p whose entries are all ≥ 0.
  It starts lying at a_p. Write r̄_p for the mean of R_p.
- The goal reward is G ≥ 0, and the horizon is H ≥ 1.
- Truck, ferry and package IDs are distinct Python `int`s (`int(·)` in `from_problem`).

### 1.2 States

A state is S = (trucks, ferries, packages, c):

- trucks: one entry (t, loc_t, load_t, alive_t) per truck, with loc_t ∈ {("at", l), ("on", f)};
- ferries: one entry (f, port_f, aboard_f) per ferry;
- packages: one entry (p, loc_p) per *undelivered* package, with loc_p ∈ {("at", l), ("in", t)};
- c: the number of package entries.

Entries are sorted by ID. S0 denotes the initial state.

### 1.3 Actions (engine:201–318)

| Action | Precondition (otherwise `IllegalAction`) | Outcome of one attempt |
|---|---|---|
| DRIVE{t,l1,l2} | t alive, at l1; l2 ∈ N(l1) | w.p. d_t: t dies and stays. Otherwise w.p. s_t: t moves to l2. Otherwise: nothing. |
| BOARD{t,f} | t alive, at l; port_f = l; aboard_f < k_f | Death as for DRIVE. Success: loc_t = ("on", f) and aboard_f increases by 1. |
| DISEMBARK{t,f} | loc_t = ("on", f); t alive | w.p. s_t: loc_t = ("at", port_f) and aboard_f decreases by 1. |
| LOAD{p,t} | t alive, at l; loc_p = ("at", l); load_t + w_p ≤ cap_t | w.p. s_t: loc_p = ("in", t) and load_t increases by w_p. |
| UNLOAD{p,t} | t alive, at l; loc_p = ("in", t) | w.p. s_t: load_t decreases by w_p. If l ≠ g_p, p lies at l. If l = g_p, p is delivered (removed) with a reward drawn uniformly from R_p. |
| RESCUE{p,d,t} | d dead; loc_p = ("in", d); t alive, at l; loc_d = ("at", l); load_t + w_p ≤ cap_t | w.p. s_t: p moves from d into t, and both loads change by w_p. |
| SAIL{f,l1,l2} | port_f = l1; l2 ∈ P_f; l2 ≠ l1 | w.p. q_f: port_f = l2. Otherwise port_f is drawn uniformly from ({l1} ∪ P_f) ∖ {l2}. Trucks aboard move with the ferry. |
| RESET | always legal | next state S0 |

The engine has two further rules:

- **Goal and free reset.** If no package is left after a non-RESET action, the engine adds G and the next state is S0, within the same step (engine:315–317).
- **Legality never depends on the random numbers.** Every precondition is checked before any random number is drawn. An action whose precondition fails raises `IllegalAction` and changes nothing.

So legality is a property of the pair (S, a) alone. Write Legal(S) for the set of legal actions in S.

### 1.4 Steps

- Every action uses 1 step, and RESET uses 5. The engine sets `steps_left = max(0, steps_left − cost)` (engine:342), and the run ends at 0.
- The controller is called only while steps_left > 0, and `game.get_steps_left()` returns that value.
- At a decision, L denotes the number of steps left.

### 1.5 Assumptions

- **(A-ID)** Every truck, ferry and package ID x has |x| < 10¹⁸. The engine's action regex accepts at most
  18 digits (`NUMBER`, engine:27). The course's `ex2_random.py` needs the same assumption.
- **(A-PY)** Python runs the code as written. Only exceptions of class `Exception` occur inside the
  controller, so no `KeyboardInterrupt` or `SystemExit` is injected from outside.
- **(A-RNG)** Used only in Part D: the engine's random draws are independent. Each is either a uniform
  number in [0,1) or a uniform index.

### 1.6 Indexing

- The controller numbers trucks, ferries and packages 0, 1, … in sorted ID order (`tids`, `fids`, `pids`, ex2.py:62–64).
- Write T, F and P for the numbers of trucks, ferries and packages.
- Distances: rd(a,b) is the road distance between locations a and b. `toward[b][a]` is the next location on a shortest road path from a to b.

---

## Part A. Safety: the controller never returns an illegal action

**Lemma A.1 (invariants of reachable states).** Every state reachable from S0 satisfies:

1. load_t = Σ { w_p : loc_p = ("in", t) } ≤ cap_t for every truck t;
2. aboard_f = |{ t : loc_t = ("on", f) }| ≤ k_f for every ferry f;
3. c equals the number of package entries;
4. every dead truck stands at a location (loc_t = ("at", l));
5. every truck aboard a ferry is alive.

*Proof.* By induction on the number of transitions.

- **S0.** Loads are 0, nothing is aboard, every package lies at its start, and every truck is alive and at a location.
- **RESET and the goal.** Both lead to S0.
- **Failed attempts without death.** These change nothing.
- **LOAD, RESCUE, UNLOAD.** Each moves one package into or out of one truck, and changes that truck's load (and, for RESCUE, the dead truck's load) by w_p in the same direction. This keeps (1). The capacity precondition gives ≤ cap_t.
- **BOARD and DISEMBARK.** These set or clear loc_t = ("on", f) and change aboard_f by ±1. This keeps (2). BOARD's precondition gives ≤ k_f.
- **Package count.** `freeze` recomputes c = len(packages), which keeps (3).
- **Death.** A truck dies only in `_leaves` (engine:214), which DRIVE and BOARD call after `_acting_truck` has checked that the truck stands at a location, and a dying truck does not move.
- **Dead trucks never move.** Every action that moves a truck requires that truck to be alive. RESCUE moves a package out of a dead truck, not the truck. This keeps (4).
- **Aboard trucks are alive.** Only live trucks board, and DISEMBARK and SAIL have no death check. This keeps (5). ∎

**Lemma A.2 (the key determines the state).** `key_of` (ex2.py:215) maps S to κ(S) = (τ, ρ, π, α):

- τ_i = l if truck i is at l, and n + j if it is aboard ferry j;
- ρ_j = port of ferry j;
- π_k = l if package k lies at l, n + i if it is inside truck i, and −1 if it is delivered (no entry);
- α_i = alive flag of truck i.

For reachable S and S′, κ(S) = κ(S′) implies S = S′.

*Proof.*

- **Recorded fields.** κ records every field of S except load_t, aboard_f and c, and Lemma A.1 (1)–(3) determines those from the recorded fields.
- **Encodings.** Each encoding is injective: values < n are locations, values ≥ n name a ferry or a truck, and −1 means delivered.
- **Order.** Entries are listed in sorted ID order in both S and κ(S). ∎

**Lemma A.3 (action strings).** For an int x with |x| < 10¹⁸, `"%d" % x` equals `str(x)`, and it fully matches the
engine's `NUMBER`. So for every string NAME{x₁,…,x_k} that the controller builds with k = ARITY[NAME],
`parse_action` returns (NAME, (x₁,…,x_k)).

*Proof.*

- **Formatting.** `%d` writes an int in base 10 with no leading zeros and a leading `-` for negatives, exactly like `str`.
- **The regex.** Such a string is `0` or matches `-?[1-9][0-9]{0,17}` when |x| < 10¹⁸.
- **Locations.** These lie in [0, n).
- **IDs.** IDs are ints (§1.1), and the state tuples the controller receives keep them as ints. ∎

**Lemma A.4 (`_legal` is exactly the legal set).** For every reachable S, `Controller._legal(S)` (ex2.py:978) = Legal(S).

*Proof.* `_legal` reads the same fields as the engine: loc, load, alive, port, aboard, the package locations, and
the game tables `ferry_ports`, `neighbors`, `ferry_capacity`, `truck_capacity`, `package_weight`.

**(⊆) Every listed action is legal.**

- **RESET.** Always legal.
- **SAIL{f, port_f, q}** for q ∈ P_f ∖ {port_f}. This is the engine's precondition.
- **DISEMBARK{t, f}** for an alive t with loc_t = ("on", f). This is the precondition.
- **Actions of an alive t standing at l (`where`), with room = cap_t − load_t:**
  - DRIVE to every l2 ∈ N(l): legal.
  - BOARD{t, f} when port_f = l and aboard_f < k_f: legal.
  - UNLOAD{p, t} when loc_p = ("in", t): legal.
  - LOAD{p, t} when loc_p = ("at", l) and w_p ≤ room: legal.
  - RESCUE{p, d, t} when loc_p = ("in", d), w_p ≤ room, loc_d = ("at", l) and d is dead: legal.
- **Strings.** Each string is parsed back to these numbers by Lemma A.3.

**(⊇) Every legal action is listed.**

- **The engine's legal actions.** By §1.3, every legal action is one of these forms with the stated condition.
- **The package branches.** These use `if/elif`. For a fixed (p, t), the conditions "inside t", "lying at l" and "inside a dead truck d at l" are mutually exclusive. In the third, d ≠ t because t is alive. So the `elif` drops nothing.

`ex2_random.legal_actions` (the course's reference list of legal actions) uses the same conditions. ∎

**Theorem A.5 (safety).** Assume (A-ID) and (A-PY). For every reachable state S that the engine passes,
`choose_next_action(S)` (ex2.py:959–976) returns a `str` in Legal(S).

*Proof.* There are three cases.

1. **`_legal(S)` raises.** The method returns `"RESET"` ∈ Legal(S).
2. **Otherwise `legal` = Legal(S)** by Lemma A.4.
   - **What `_choose` can return.** `_choose(S)` either returns a value `a`, or raises an `Exception`, which sets `a = None`. Every `return` in `_choose` (ex2.py:1013, 1036, 1041, 1064, 1067) returns `"RESET"` or `st.action`. Here `st.action` is a `str` built with `%` in `Model.expand` (ex2.py:666–731) or `_patch_drift` (ex2.py:1093).
   - **The membership test.** So `a` is a `str` or `None`. Both are hashable, so the test `a in legal` cannot raise.
   - **The result.** If a ∈ legal, the method returns a. Otherwise it returns `"RESET"`. In both cases the result lies in Legal(S).
3. **The constructor.** Before its `try`, the constructor only evaluates `int(game.horizon)` and assigns attributes. If `_Model` or `_prepare` raises, `self.m = None` and `_choose` returns `"RESET"` on every call. ∎

Theorem A.5 does not depend on the planner. Part C shows the planner never needs this fallback (Corollary C.8).

---

## Part B. Termination and resources

**B.1 Search nodes.**

- **Node form.** A node of `search` (ex2.py:266) is s = (φ, τ, ρ, π):
  - focus φ ∈ {−1} ∪ {0, …, 2T−1};
  - τ_i ∈ [0, n+F);
  - ρ_j ∈ [0, n);
  - π_k ∈ {−1} ∪ [0, n+T).
- **Alive flags.** The flags α are fixed during a search.
- **Finiteness.** So the node set 𝒮 is finite, with |𝒮| ≤ (2T+1)·(n+F)^T·n^F·(n+T+1)^P.

**Lemma B.2 (every search terminates).**

*Proof.*

- **Pops.** Each loop iteration pops one heap entry.
- **Closed nodes.** An entry whose canonical form is already in `closed` is dropped. Otherwise the canonical form is added to `closed` and the node is expanded once. So there are at most |𝒮| expansions.
- **Pushes.** Each expansion pushes at most b_max entries, where b_max is the largest successor list.
- **Conclusion.** Pushes and pops are therefore finite. ∎

**Lemma B.3 (deadline and node cap).** Every 128 expansions, the loop returns `None` if any of these holds:

- the clock is past `deadline`;
- the number of expansions is past `max_exp` (2·10⁶);
- more than `MAX_NODES` = 250,000 canonical nodes are stored in `gbest`.

Therefore:

- **Deadline.** A search ends at most 127 expansions after its deadline.
- **Node cap.** |`gbest`| ≤ MAX_NODES + 128·b_max at all times.
- **Other structures.** `par`, `hcache` and the heap grow by at most b_max entries per expansion. ∎

Let δ be the longest time 128 expansions take on the machine (a constant for a given problem).

**Lemma B.4 (planner budgets).**

1. **`robust_search` (ex2.py:642).** It returns by max(deadline, call time) + 0.08 s + 3δ.
   - **The weight loop.** It starts a search only while `left > 0`, and each such search has a deadline ≤ `deadline`. So the loop ends by `deadline` + δ.
   - **The greedy fallback.** It has two searches. Weight 5 has deadline ≤ max(deadline, now + 0.03). Weight 20 has deadline max(deadline, now + 0.05). Each can overrun by δ.
2. **`plan` (ex2.py:611).** Component i gets deadline now + (deadline − now)/(parts left). This is ≤ `deadline` while now ≤ `deadline`, and it is in the past otherwise, so the weight loop does not start. So `plan` returns by `deadline` + (number of components)·(0.08 s + 3δ).
3. **`_prepare` (ex2.py:865).** It starts no new plan after t_end = start + min(20 s, 0.35·SAFETY·limit) = start + min(20 s, 0.1575·limit).
   - **Clock checks.** Every loop checks the clock before it calls `_make_plan`.
   - **Deadlines.** Every call gets a deadline ≤ t_end. The full plan gets start + 0.5·(t_end − start); the others get `min(t_end, ·)`.
   - **Finish.** So `_prepare` ends at most one bounded overrun (item 2) after t_end.
   - **`_compute_V0`.** This costs O(H·|C|·P) arithmetic after that.
4. **`_pick` (ex2.py:1119).** It computes candidates only if `_left()` ≥ 0.5 s, with a budget of min(1.5 s, 0.2·left), where left = 0.45·limit − elapsed.
   - **Start.** A call that computes candidates starts at an elapsed time e ≤ 0.45·limit − 0.5.
   - **End.** It ends by e + 0.2·(0.45·limit − e) + ε_pick ≤ 0.45·limit − 0.4 s + ε_pick, where ε_pick is the bounded overrun from items 1 and 2.
   - **Consequence.** Searches never run past 0.45·limit + ε_pick.
5. **Other work per decision.** It is polynomial:
   - `_legal`: O(T·(Δ + F + P) + Σ_f |P_f|), where Δ is the maximum degree;
   - `key_of` and `feasible`: O(T·P + F);
   - `_eval`: O(D) per call, where D is the number of deliveries in the plan;
   - `_start_cycle` and evaluating a cached candidate list: O(|candidates|·D);
   - `_patch_drift`: O(length of the plan).

All loops in these methods are over finite collections. The drive-expansion loop in `Model.expand` ends by Lemma C.1. ∎

**Corollary B.5 (time).** The controller's total time is at most:

0.45·limit + ε_pick + Σ over decisions (the per-decision work in B.4 item 5).

- **Decisions.** There are at most H decisions, since each uses at least 1 step.
- **Margin.** With limit = 0.5·H + 20 s, the margin left for the per-decision work is 0.55·limit ≥ 0.275·H + 11 s.
- **No absolute guarantee.** This is a bound in terms of the machine's speed, not an absolute wall-clock guarantee (claim S3).
- **Time the controller does not see.** The grader's clock also counts importing `ex2.py`, building `Game`, and the pipe round trip of every decision (engine:433–540). The controller's own clock starts in `__init__`, so these belong to the per-decision overhead.
- **Measured.** The worst measured run used 26% of the limit (Part G).

**B.6 Memory.**

- **Per search.** `gbest` is capped (B.3). The other dictionaries of a search are O(b_max · expansions).
- **The `_pick` cache.** It holds at most one candidate list per decision that computed candidates.

---

## Part C. Plans are executable

**Notation.**

- **Keys.** For a search node s = (φ, τ, ρ, π) with fixed alive vector α, let key(s) = (τ, ρ, π, α).
- **Matching.** A reachable state S matches s if κ(S) = key(s).
- **Successors.** `expand(s)` (ex2.py:359–519) returns triples (a, s′, c), where a is a macro action and c its cost.
- **Primitive steps.** `Model.expand` (ex2.py:666) turns macros into primitive steps `_Step(action, before, after, …)`.
- **Live trucks.** `live` is the set of trucks of the search that are alive and have s_t > 0.
- **Plan costs.** The cost of a primitive step is:
  - `cdrive[t]` for DRIVE and BOARD;
  - `csail[f]` for SAIL;
  - `cact[t]` for the other actions of truck t.

**Lemma C.1 (next hop).** For every x and every v ≠ x with rd(v,x) < ∞, u = `toward[x][v]` satisfies u ∈ N(v)
and rd(u,x) = rd(v,x) − 1.

*Proof.*

- **What `toward[x]` is.** It is the parent array of a breadth-first search from x on `adj`, which is built from the symmetric `game.neighbors` (ex2.py:82–104).
- **The parent.** hop[v] = u is set when v is discovered from u. So v ∈ adj[u], hence u ∈ adj[v], and dist[v] = dist[u] + 1.
- **Symmetry.** rd is symmetric because the graph is undirected. ∎

**Lemma C.2 (successor soundness).** Let S be reachable and match s, and let (a, s′, c) ∈ expand(s), where a
expands to primitive actions a₁, …, a_m. Then:

- a₁ is legal in S;
- if a₁, …, a_i all succeed, a_{i+1} is legal in the resulting state;
- if all succeed, the result matches s′ (focus ignored). The exception is an UNLOAD that delivers the last package: its result is S0.

Also, c equals the sum of the primitive step costs.

*Proof.* Let l = τ_t when truck t stands. Each case below names the macro, checks legality (§1.3, Lemma A.1) and checks the effect.

- **Forced UNLOAD (ex2.py:386–395).**
  - *Condition.* t ∈ live stands at l, π_p = n+t, and g_p = l.
  - *Legal.* UNLOAD{p,t} needs t alive at l with p inside t.
  - *Effect.* Since l = g_p, p is delivered, which is π_p = −1 in s′. If no package is left, the result is S0.
- **DISEMBARK ("E", t, f).**
  - *Condition.* τ_t = n+f and t is alive.
  - *Legal.* The truck is aboard f and alive.
  - *Effect.* t ends at port ρ_f, which is s′.
- **LOAD ("L", p, t).**
  - *Condition.* p is a target lying at l, and w_p ≤ cap_t − loads_t. Here loads_t = Σ{w_q : π_q = n+t} = load_t by A.1(1).
  - *Legal.* Yes.
  - *Effect.* π_p = n+t.
- **RESCUE ("R", p, d, t).**
  - *Condition.* π_p = n+d with α_d = false, and τ_d = l. The table `indead` is keyed by τ_d, and τ_d < n by A.1(4). The package fits.
  - *Legal.* Every precondition of RESCUE holds.
  - *Effect.* π_p = n+t.
- **Relay UNLOAD (ex2.py:447–453).**
  - *Condition.* t ∈ live stands at l ∈ `relay`, and p is a target inside t.
  - *Legal.* Yes.
  - *Effect.* The forced-unload rule returns first whenever some package inside a live truck has its goal at that truck's location. So here g_p ≠ l, success leaves p lying at l, and π_p = l.
- **BOARD ("B", t, f).**
  - *Condition.* f ∈ `act_ferries`, ρ_f = l, and occ_f < k_f. Here occ_f = |{i : τ_i = n+f}| = aboard_f by A.1(2).
  - *Legal.* Yes.
  - *Effect.* τ_t = n+f.
- **DRIVE macro ("D", t, x) (ex2.py:466–494).**
  - *Condition.* x ≠ l and rd(l,x) < ∞.
  - *Primitive steps.* `Model.expand` emits DRIVE{t, v, toward[x][v]} until v = x.
  - *Legal.* By Lemma C.1, each step is legal once the earlier ones succeeded.
  - *Effect.* The loop ends after exactly rd(l,x) steps, at x. The cost rd(l,x)·cdrive[t] is the sum of the step costs.
- **SAIL ("S", f, b).**
  - *Condition.* φ = −1, f ∈ `act_ferries` (so q_f > 0), b ∈ P_f and b ≠ ρ_f.
  - *Legal.* Yes.
  - *Effect.* ρ_f = b.

`Model.expand` applies each macro to a running key `cur` that starts at the plan's start key. By induction, `cur` is
the key of the state reached when all earlier steps succeed. So each step's `before` and `after` are the keys before
and after it succeeds. ∎

**Lemma C.3 (canonical forms).** A *class* is a maximal set of packages with equal (w_p, g_p, [p is a target]). Let
σ be a permutation of packages that maps every class to itself. It acts on nodes by permuting the π coordinates. Then:

1. for every (a, s′, c) ∈ expand(s) there is (a″, s″, c) ∈ expand(σs) with s″ = σ′σs′ for some permutation σ′ of
   the same kind, and the same holds with s and σs exchanged;
2. the goal test and h are invariant under σ;
3. so s and σs have the same cheapest remaining cost.

`canon` (ex2.py:297–316) maps a node to one member of its σ-orbit: it sorts the π values inside every class with at
least 2 members. Therefore:

4. Keying `closed`, `gbest` and `hcache` by canonical form merges only nodes with identical futures.
5. Every returned action sequence is a real path.

*Proof.*

- **(1)–(2).** `expand` and `h` use a package only through π_p, w_p, g_p and target membership. The tables `carriers` and `hl` depend on w_p and on target membership. Rewards are not used. So renaming packages inside a class renames the successors, with the same costs. The only place where package order matters is the forced unload, which returns the first qualifying package. Two qualifying packages of one class are in the same truck at their common goal, so the two possible results differ only by a swap inside that class. This gives (1). `h` sums over the targets, so a renaming only reorders its terms, which gives (2). (3) follows from (1) and (2) by induction on the length of the cheapest path.
- **(5): par entries.** `par` is keyed by real nodes, and par[x] = (y, a) records a real successor x of y.
- **(5): par entries stay fixed.** After x is expanded, canon(x) is in `closed`. Every later child whose canonical form is closed is skipped before `par` is written. So par[x] never changes after x is expanded.
- **(5): following par.** From the returned node, the chain visits nodes in strictly decreasing order of expansion, so it ends, and it ends at the start node, the only node with par = `None`. ∎

**Lemma C.4 (independent components).** Let u(l) = `ucomp[l]` (ex2.py:117–131) be the connected component of l in the
graph whose edges are the roads and, for each ferry, the pairs of its ports. Give each object a component:

- a truck: the component of its position;
- a ferry: the component of its ports (one component, because its ports are joined);
- an undelivered package: the component of its location, or of its truck's position.

Then:

- no action changes the component of any object;
- the precondition and the effect of an action involve objects of one component only.

So macros planned separately for different components from the same key can be run one after the other. This is what
`plan` (ex2.py:611) does.

*Proof.*

- **Components never change.** Trucks move along roads or with a ferry between that ferry's ports. Packages move only inside trucks. Ferries move among their own ports.
- **Actions stay inside one component.** Each precondition in §1.3 involves:
  - one truck and the objects at its location;
  - or one ferry and its ports;
  - or one ferry and the trucks aboard it.
  The same holds for each effect.
- **The search of component u.** It receives only u's trucks and ferries, and its targets are u's packages. A forced unload delivers only a package inside a truck of u. ∎

**Theorem C.5 (plan soundness).** Let Π = (σ₀, …, σ_{m−1}) be any plan the controller can hold. It may be built by:

- `_make_plan` (ex2.py:804);
- a concatenation in `_candidates` (ex2.py:837–862);
- `_patch_drift` (ex2.py:1078).

Write β_i = σ_i.before and α_i = σ_i.after. Then:

1. β₀ is the key Π was built from (for a patched plan, the current key), and β_{i+1} = α_i;
2. for every reachable S with κ(S) = β_i, σ_i.action ∈ Legal(S), and its successful outcome has key α_i;
3. σ_i.goal is true exactly when σ_i delivers the last undelivered package, and then α_i = K0 := κ(S0);
4. m ≥ 1, and σ_{m−1} is an UNLOAD that delivers a target package.

*Proof.*

- **Single `_make_plan`.** Items 1–3 follow from Lemmas C.2 and C.4, macro by macro. `Model.expand` stops right after the goal step (ex2.py:703–706).
- **Concatenations.** The second part was planned from the `after` key of the first part's last step (ex2.py:837–840, 841–862).
- **Patched plans.** See Theorem C.7(c).
- **Item 4: the last macro.** A search returns only when every target has π = −1 (ex2.py:539–552), and only an UNLOAD at the goal sets π to −1. So the last macro is a delivery of a target.
- **Item 4: non-empty plans.** `_make_plan` returns `None` for an empty plan.
- **Item 4: other plan kinds.** A concatenation ends with the end of its last part. A patched plan keeps the tail of the old plan, which cannot end with the SAIL it patches. ∎

**Lemma C.6 (every step changes the key).** α_i ≠ β_i for every step.

*Proof.* If σ_i is not a goal step, α_i differs from β_i in exactly one coordinate, and that coordinate changes value:

| Step | Coordinate | Change |
|---|---|---|
| DRIVE | τ_t | v → u, with u ≠ v (C.1) |
| BOARD | τ_t | l → n+f |
| DISEMBARK | τ_t | n+f → a port < n |
| LOAD | π_p | l → n+t |
| RESCUE | π_p | n+d → n+t, with d ≠ t (d is dead, t is alive) |
| Relay UNLOAD | π_p | n+t → l |
| UNLOAD at the goal | π_p | n+t → −1 |
| SAIL | ρ_f | a → b, with b ≠ a |

If σ_i is a goal step, then α_i = K0, while β_i has π_p = n+t ≥ n for the delivered package p. Every package of K0 lies at its start, which is < n, so again α_i ≠ β_i. ∎

A step that is not a goal step can still have α_i = K0 by coincidence (for example a plan built after a re-pick that drives
a truck back to its start). Nothing below assumes otherwise.

**Theorem C.7 (tracking).** Suppose the controller returned σ = σ_i (so `last` = i) in a state S with κ(S) = β_i,
and let S′ be the next state. Then exactly one of these holds, and `_choose` (ex2.py:1019–1027) reacts as stated:

- **(a) Success.** κ(S′) = α_i. The controller advances: `pi = i+1`, and κ(S′) = β_{i+1} by C.5(1).
- **(b) Failure with no effect, or a SAIL that drifted back to its start port.** κ(S′) = β_i. The controller retries: `pi = i`. By Lemma A.2, S′ = S, so σ_i is legal again.
- **(c) SAIL{f,a,b} drifted to a port c ∉ {a, b}.** κ(S′) differs from β_i only in ρ_f = c.
  - `_patch_drift` builds σ′ = SAIL{f,c,b} with before = κ(S′) and after = α_i, followed by σ_{i+1}, ….
  - σ′ is legal, because the ferry is at c, b ∈ P_f, and c ≠ b.
  - Its success gives ρ_f = b, which is the key α_i. So C.5 holds for the patched plan.
- **(d) The acting truck died (DRIVE or BOARD).** κ(S′) differs from β_i only in α_t, which is now false. The plan is dropped, and `_replan` plans from κ(S′).

*Proof.*

- **Possible outcomes.** By §1.3:
  - a failed truck action changes nothing;
  - a death changes only alive_t (A.1(4));
  - a failed SAIL moves the ferry to a port in ({a} ∪ P_f) ∖ {b}, while trucks aboard keep τ = n+f.
- **The cases are disjoint.**
  - (a) and (b) are distinct by C.6.
  - In (c), ρ_f = c ≠ b, while α_i has ρ_f = b (a SAIL never gives K0).
  - In (d), alive_t is false, while α_i has alive_t true: for a DRIVE or BOARD, α_i is β_i with τ_t changed, and t was alive to act.
- **The order of the code.** The code tests (a), then (b), then `_patch_drift`. `_patch_drift` returns `True` exactly when the step is a SAIL, the key differs from β_i only at ρ_f, and the new port is ≠ b (ex2.py:1080–1097). Everything else is (d). ∎

**Corollary C.8 (plan steps are always legal).** Assume (A-PY). Whenever `_choose` returns `self.plan.steps[self.pi].action`, the current key equals that step's `before`, so the action is legal by C.5(2).

*Proof.* Every assignment of (`plan`, `pi`) keeps κ(S) = β_pi:

- `_start_cycle`: a plan built at K0, with `pi = 0`, at key K0;
- `_replan` and `_pick`: plans built from the current key, or taken from the cache entry for that key, with `pi = 0`;
- the end-of-horizon re-pick: the same;
- tracking: by Theorem C.7.

So the fallback RESET in `choose_next_action` is only a second line of defence. In the fuzz runs it never fired (Part G). ∎

---

## Part D. Probability bookkeeping (exact)

**D.1 One attempt** (from §1.3 and (A-RNG)):

- **LOAD, UNLOAD, RESCUE, DISEMBARK by truck t.** The attempt succeeds w.p. s_t; otherwise nothing happens.
- **DRIVE and BOARD by truck t.** The truck dies w.p. d_t, succeeds w.p. (1−d_t)·s_t, and otherwise nothing happens.
  Let π_t = d_t + (1−d_t)·s_t be the probability that an attempt *resolves*.
- **SAIL by ferry f.** The attempt succeeds w.p. q_f; otherwise the ferry drifts to a port ≠ its target.

**Lemma D.2 (geometric attempts).** Suppose each attempt succeeds independently w.p. p > 0, and failures change nothing. Then the number N of
attempts up to and including the success has P(N = k) = (1−p)^{k−1}·p, E[N] = 1/p, and Var[N] = (1−p)/p².

This is the standard geometric law. These are `mact` and `vact` (ex2.py:136–145), and `csail` and `vsail` (ex2.py:158–162).

**Lemma D.3 (DRIVE and BOARD).** Repeat a DRIVE or BOARD of truck t until it resolves, with (1−d_t)·s_t > 0. Let N
be the number of attempts and O ∈ {success, death} the outcome. Then:

- N ~ Geometric(π_t);
- P(O = success) = (1−d_t)·s_t / π_t;
- N and O are independent.

*Proof.* P(N = k, O = success) = (1−π_t)^{k−1}·(1−d_t)·s_t = [(1−π_t)^{k−1}·π_t] · [(1−d_t)·s_t/π_t], and in the same way
P(N = k, O = death) = [(1−π_t)^{k−1}·π_t] · [d_t/π_t]. The joint law is a product. ∎

These are `mdrive` = 1/π, `vdrive` = (1−π)/π² and `sdrive` = (1−d)·s/π (ex2.py:146–157).

**Lemma D.4 (SAIL with patching).** Under C.7(b) and (c), a planned SAIL to b is repeated from wherever the ferry is,
until the ferry is at b. Every attempt succeeds w.p. q_f, whatever the current port, so the number of attempts is
Geometric(q_f). ∎

**Theorem D.5 (plan statistics).**

- **Setting.** Follow steps i, i+1, …, j of a plan from a state with key β_i, with the rules of C.7 (a)–(c) and no replanning.
- **Notation.**
  - For each step k, let N_k be its number of attempts until it resolves, as in D.2 to D.4.
  - Let T_{i,j} = Σ_{k=i}^{j} N_k.
  - Let E_{i,j} be the event that no truck dies in steps i..j.
- **Claims.** With m, v and ls the prefix sums of `_Plan` (ex2.py:751–764):
  1. E[T_{i,j}] = m[j+1] − m[i];
  2. Var[T_{i,j}] = v[j+1] − v[i];
  3. P(E_{i,j}) = exp(ls[j+1] − ls[i]);
  4. T_{i,j} is independent of E_{i,j};
  5. on E_{i,j}, step j completes exactly T_{i,j} steps after the start.

*Proof.*

- **Independence across steps.** The N_k use disjoint sets of draws, so they are independent.
- **Each step.** Each N_k has the law of D.2, D.3 or D.4, and it is independent of its own outcome (D.3; trivial for actions without death).
- **Means and variances.** These add over independent terms.
- **Survival.** P(E_{i,j}) = ∏_k P(O_k = success) = ∏ `sdrive`.
- **Independence of T and E.** This follows from the product form in D.3 and the independence across steps.
- **Timing.** Every attempt uses one step. ∎

The value `-50.0` that `_Plan` uses for a step with survival 0 is never used. A truck with (1−d)·s = 0 has
`cdrive` = ∞, and every macro of cost ∞ is dropped by the test `g2 >= ub`, since ∞ ≥ ub always holds.

**Corollary D.6 (what `_eval` uses exactly).** Fix a plan, a position i and L steps left. Consider delivery j ≥ i of
package p under "follow the plan, repeat failures, stop at the first death".

- **Probability of the delivery.** By D.5, it happens within the horizon with probability P(T_{i,j} ≤ L) · sv_j, where sv_j = P(E_{i,j}).
- **Expected reward.** Its expected reward is r̄_p · P(T_{i,j} ≤ L) · sv_j, because the reward index is uniform.
- **What `_eval` uses.** `_eval` (ex2.py:926) uses r̄_p · Φ((L + ½ − μ)/σ) · (sv + PSI·(1 − sv)), where μ and σ² are from D.5.
- **When it is exact.** Suppose PSI = 0 and Φ(…) is replaced by the exact distribution function of T_{i,j}. Then `acc` is exactly the expected reward of deliveries 1..k, and the G term is exactly the expected goal reward.
- **The zero-variance case.** When σ² = 0 (every probability on the path is 1), T = μ surely, and the code's `pf = [μ ≤ L]` is exact.

The rest of `_eval` is approximate (F.2).

---

## Part E. The value table and the RESET decision

**E.1 Definitions.**

- **Candidates.** Let C = `self.cands`, the candidate plans that `_prepare` builds at K0.
- **`_V(x)` (ex2.py:916).** It is 0 for x ≤ 0, the linear interpolation of `V0` for 0 < x < H, and `V0[H]` for x ≥ H.
- **`_eval(Π, i, L)` (ex2.py:926).** It returns (best, k⋆) over these options:
  - **Option 0 (RESET now):** value V(L − 5).
  - **Option k ≥ 1 (stop after the k-th remaining delivery, at step j_k):** value Q_k = Σ_{m≤k} r̄_m·pf_m·wt_m + C_k.
    - pf_m = Φ((L + ½ − μ_m)/σ_m), or [μ_m ≤ L] when σ_m = 0;
    - wt_m = sv_m + PSI·(1 − sv_m);
    - C_k = G·pf_k·wt_k + V(L − μ_k) if step j_k is a goal step;
    - C_k = V(L − μ_k − 5) otherwise.
- **The chosen option.** k⋆ is the first option that beats every earlier option by more than ε = 10⁻⁹, so ties go to the smaller k and to RESET. best is the value of option k⋆. In particular best ≥ V(L − 5) always.
- **`_compute_V0` (ex2.py:906).** V0[0] = 0, and for L = 1..H, V0[L] = max(0, max_{c∈C} best(c, 0, L)).

Until Remark E.8, take ε = 0 (exact maximization).

**Lemma E.2 (well defined).** V0[L] reads only V0[0..L−1] with non-zero weight.

*Proof.*

- **Step means.** Every step mean is ≥ 1 (1/s, 1/π or 1/q, with s, π, q ≤ 1), so μ_k ≥ 1.
- **Floating point.** `_compute_V0` evaluates at i = 0, so μ_k = m[j_k + 1] is a floating-point sum of numbers each ≥ 1.0. Rounding is monotone, so this sum is ≥ 1.0 too.
- **Continuations.** V(L − μ_k) and V(L − μ_k − 5) read indices ≤ L − 1 with non-zero weight. If L − μ_k = L − 1 exactly, V0[L] gets weight 0.
- **RESET.** V(L − 5) reads indices ≤ L − 5. ∎

**Lemma E.3 (sign and monotonicity).** 0 ≤ V0[L] ≤ V0[L+1] for 0 ≤ L < H. This holds in the stochastic case too.

*Proof.*

- **Sign.** Non-negativity comes from the max with 0.
- **Induction hypothesis.** Assume V0 is non-decreasing on [0, L]. Then V is non-decreasing on (−∞, L], because the linear interpolation of a non-decreasing sequence is non-decreasing.
- **Each term grows with L.** In every option:
  - pf is non-decreasing in L;
  - the rewards are ≥ 0 (§1.1);
  - wt does not depend on L;
  - the continuation V(L − μ) or V(L − μ − 5) is non-decreasing.
- **Conclusion.** So best(c, 0, L+1) ≥ best(c, 0, L) for every c, and V0[L+1] ≥ V0[L]. ∎

**The deterministic case.** The problem is *deterministic* (case D) if s_t = 1 and d_t = 0 for every truck and
q_f = 1 for every ferry. Rewards may still be random. In case D:

- every attempt succeeds, because `rng.random() < 1` always holds and `< 0` never does;
- every step mean is 1, every variance is 0, and every sv is 1;
- so pf_m = [μ_m ≤ L] and wt = 1;
- the trajectory does not depend on the random numbers, and only the reward draws are random.

**Definition (cycle policies over C).**

- **A cycle.** A cycle is a pair (c, n) with c ∈ C and 0 ≤ n ≤ |c|. From S0, run the first n steps of c, then RESET, unless the n-th step was a goal step (then the state is already S0).
- **A cycle policy.** It chooses a cycle at every visit to S0, possibly depending on the steps left and on the history, until the steps run out. The horizon may cut off any cycle.
- **W_C(ℓ).** The supremum of the expected total reward of cycle policies from S0 with ℓ steps left. Set W_C(x) = 0 for x ≤ 0.
- **Well defined.** In case D every step of c is legal and leads to its predicted state (Theorem C.5), so cycles are well defined.

**Hypothesis (H1) for a plan.** The plan has no goal step except possibly its last step.

**Lemma E.5 (where (H1) holds).** Every plan built from a key in which no truck carries a package satisfies (H1). This covers
`_make_plan` and the concatenations in `_candidates`. In particular, every plan in C satisfies (H1): C is built at K0,
where every package lies at its start.

*Proof.*

- **A single `_make_plan`.** It stops at the goal step.
- **Non-targets stay out of trucks.** In a search with target set S, a non-target package never enters a truck: L and R are generated only for targets. So a search delivers only targets and packages that were already inside trucks when it started.
- **First segment.** If no package was inside a truck, a segment delivers exactly its targets, and it ends with every truck empty. In a concatenation, the first segment's targets S₁ are a strict subset of `feas`. The packages in `feas` ∖ S₁ are undelivered at its start and are not delivered by it. So its last step is not a goal step.
- **Later segments.** The next segment starts with all trucks empty, and the same argument applies. ∎

**Theorem E.4 (V0 is the best cycle value in case D).** In case D with ε = 0, V0[ℓ] = W_C(ℓ) for 0 ≤ ℓ ≤ H.

*Proof.*

*Step 1 (recursion for W_C).*

- **Expected rewards.** In case D the trajectory is fixed by the choices, and the expected reward of a delivery of p is r̄_p.
- **Running one cycle.** A cycle (c, n) started with ℓ steps left takes n steps, plus 5 for the RESET unless step n is a goal step.
  - A delivery at position j (1-based) is collected iff j ≤ ℓ.
  - G is collected iff the goal step's position is ≤ ℓ.
  - Afterwards the state is S0 with ℓ − n − 5·[step n not a goal step] steps left. If that is ≤ 0, the run has ended, possibly in the middle of the RESET.
- **Markov decisions suffice.** At every cycle boundary the state is (S0, ℓ), so history gains nothing. Standard finite-horizon dynamic programming gives

  W_C(ℓ) = max over (c, n) of [ A(c,n,ℓ) + W_C(ℓ − n − 5·[step n is not a goal step]) ],   (1)

  where A(c,n,ℓ) is the total of r̄ over deliveries at positions ≤ min(n, ℓ), plus G·[step n is the goal step and n ≤ ℓ]. The pair (c, 0) gives the term W_C(ℓ − 5).
- **Goal steps.** By Lemma E.5, a goal step can only be the last step of c.

*Step 2 (stop only right after a delivery).*

- **W_C is non-decreasing.** This follows by induction on (1), because rewards are ≥ 0.
- **Moving the stop earlier.** Suppose n lies after the k-th delivery and before the (k+1)-th (n_k = position of the k-th delivery, n₀ = 0). Then A(c, n, ℓ) = A(c, n_k, ℓ) and W_C(ℓ − n − 5) ≤ W_C(ℓ − n_k − 5).
- **Result.** So the maximum in (1) is attained at some n ∈ {n₀, n₁, …}:

  W_C(ℓ) = max( W_C(ℓ − 5), max over c ∈ C and k ≥ 1 of Q̃_k(c, ℓ) ),

  where Q̃_k = Σ_{m≤k} r̄_m·[n_m ≤ ℓ] plus either G·[n_k ≤ ℓ] + W_C(ℓ − n_k) (if step n_k is the goal step) or W_C(ℓ − n_k − 5).

*Step 3 (match with the code).*

- **The code's terms in case D.** μ_k = n_k (n_k step means, each equal to 1), pf_m = [n_m ≤ ℓ], wt = 1, and V(x) = V0[x] for every integer x ≤ H (with V = 0 for x ≤ 0).
- **Each candidate.** So best(c, 0, ℓ) = max(V(ℓ−5), max_k Q_k), where Q_k is Q̃_k with V0 in place of W_C.
- **The table.** So V0[ℓ] = max(V(ℓ − 5), max_{c,k} Q_k). The 0 in the code's max is dominated by V(ℓ − 5) ≥ 0. If C is empty, then V0 = 0 = W_C.

*Step 4 (induction).* V0[0] = 0 = W_C(0). If V0[x] = W_C(x) for every x < ℓ, then Steps 2 and 3 and Lemma E.2 give
V0[ℓ] = W_C(ℓ). ∎

**Theorem E.6 (in case D the controller earns at least V0[H]).** Assume case D, (A-PY) and ε = 0, and assume every plan the
controller holds satisfies (H1). Then the controller's expected total reward is ≥ V0[H] = W_C(H).

*When (H1) holds.*

- **From empty trucks.** By Lemma E.5, (H1) can fail only for a plan that `_pick` built from a key where a truck carries a package.
- **In case D, at plan ends.** A plan built from such an empty-truck key ends with all trucks empty.
- **What remains.** So a plan built at a key with a loaded truck appears only after the end-of-horizon re-pick (ex2.py:1043–1059) has replaced a plan in the middle of a cycle. See F.3(c).

*Proof.*

- **Decisions.** Number the decisions t = 0, 1, …. Let L_t be the steps left at decision t, and R_t the expected reward collected before it.
- **The commitment Γ_t.**
  - If decision t returns RESET, Γ_t = V(L_t − 5).
  - If it returns step i of plan Π, Γ_t = best(Π, i, L_t), from the final `_eval` call (ex2.py:1061), and then k⋆ ≥ 1.
  - At the end of the run, Γ = 0.
- **Two claims.**
  - **(I)** Γ₀ ≥ V0[H].
  - **(II)** R_{t+1} + Γ_{t+1} ≥ R_t + Γ_t for every t, where t+1 means "the end of the run" after the last decision.
- **Conclusion.** Then the expected total reward is R_end ≥ R₀ + Γ₀ ≥ V0[H], since R₀ = 0.
- **A failed constructor.** If the constructor failed, V0 is all zeros and the claim holds because rewards are ≥ 0. So assume it succeeded.

*Facts used.*

- **(F0)** At every decision, Γ ≥ V(L − 5), because option 0 is always among the options.
- **(F1)** In case D every action succeeds. By C.5 and C.7, after the controller returns step i, the next key is α_i and `pi` becomes i+1. By C.8 the fallback in `choose_next_action` never fires.
- **(F2) Cycle start.** Suppose a decision is at K0 with L steps left and `_start_cycle` runs. It runs whenever `plan` is `None`, or `pi` = 0, or `pi` ≥ |Π|. Then Γ ≥ V0[L].
  - *Some c ∈ C has k⋆ ≥ 1 at (c, 0, L).*
    - `_start_cycle` picks the largest best among those c.
    - Every c with k⋆ = 0 has best = V(L − 5), which is below the picked value.
    - So the picked value is max_c best(c, 0, L) = V0[L].
    - The re-pick block is skipped at K0, and the final `_eval` returns the same k⋆ ≥ 1.
    - So Γ = V0[L].
  - *No c ∈ C has k⋆ ≥ 1.*
    - Every c has best = V(L − 5), so V0[L] = V(L − 5).
    - `_replan` then runs. It either ends with RESET, so Γ = V(L − 5) = V0[L], or `_pick` returns a plan with k⋆ ≥ 1, so Γ > V(L − 5) = V0[L].
- **(F3) One step.** Let Π satisfy (H1), let L ≥ 1, let (best, k⋆) = eval(Π, i, L) with k⋆ ≥ 1, and suppose step i is not a goal step. Let r = r̄_p if step i delivers p, and r = 0 otherwise. Then best(Π, i+1, L−1) ≥ best − r. When i+1 = |Π|, only option 0 is left, and its value is V(L − 6).
  - *Proof of (F3).*
    - **The terms match after one step.** In case D, μ_m measured from i+1 equals μ_m measured from i, minus 1. So L − 1 − μ_m(i+1) = L − μ_m(i), and every pf and continuation term at (i+1, L−1) equals the matching term at (i, L).
    - **If step i is not a delivery,** the options k ≥ 1 at the two points are the same, with the same values.
    - **If step i is a delivery,** it is option 1 at (i, L), and r̄·[1 ≤ L] = r̄.
      - Option k ≥ 2 at (i, L) matches option k−1 at (i+1, L−1), whose value is Q_k − r̄.
      - Option 1 at (i, L) has value r̄ + V(L − 6), which is r̄ plus option 0 at (i+1, L−1).

*Proof of (I).* The first decision is at S0 with `plan = None` and L = H, so (I) is (F2).

*Proof of (II), by the kind of decision t.*

- **Case 1: decision t returned RESET.**
  - If L_t ≤ 5, the run ends, Γ_t = 0, and there is nothing to prove.
  - Otherwise every RESET path sets `plan = None`, the next state is S0, and L_{t+1} = L_t − 5.
  - By (F2), Γ_{t+1} ≥ V0[L_t − 5] = Γ_t, and R_{t+1} = R_t.
- **Case 2: decision t returned the goal step i of Π.** By (H1), i = |Π| − 1.
  - Step i is the only delivery left, and k⋆ ≥ 1, so Γ_t = r̄ + G + V(L_t − 1).
  - If L_t = 1, the run ends with R_end = R_t + r̄ + G = R_t + Γ_t.
  - Otherwise the next state is S0 and `pi` = |Π|. By (F2), Γ_{t+1} ≥ V0[L_t − 1] = V(L_t − 1), and R_{t+1} = R_t + r̄ + G.
- **Case 3: decision t returned the last step of Π, which is not a goal step.** By C.5(4) it is a delivery, so Γ_t = r̄ + V(L_t − 6).
  - At t+1 the key is not K0: the delivered package has π = −1, but in K0 it is lying.
  - If V(L_t − 6) > 0, the controller returns RESET (ex2.py:1035–1036), so Γ_{t+1} = V(L_t − 6).
  - Otherwise `_replan` runs. Every later branch ends with some Γ_{t+1} ≥ V(L_{t+1} − 5) = V(L_t − 6) by (F0).
  - Either way R_{t+1} + Γ_{t+1} ≥ R_t + r̄ + V(L_t − 6) = R_t + Γ_t.
  - If L_t = 1, Γ_t = r̄ and the run ends with R_end = R_t + r̄.
- **Case 4: decision t returned a step i that is not the last step of Π.** By (H1) it is not a goal step.
  - At t+1, `pi` = i+1. `_start_cycle` is not called even if the key is K0, because `pi` ≠ 0 and `pi` < |Π|.
  - The re-pick block either keeps Π or replaces it with a plan whose `_eval` value is larger by more than 10⁻⁶.
  - Γ_{t+1} is the value of the final `_eval`, also when it chooses RESET.
  - So Γ_{t+1} ≥ best(Π, i+1, L_t − 1) ≥ Γ_t − r by (F3), and R_{t+1} = R_t + r.
  - If L_t = 1, (F3) with best(Π, i+1, 0) = 0 gives Γ_t ≤ r = R_end − R_t. ∎

**Corollary E.7.** In case D, under the assumptions of E.6, the controller does at least as well as every cycle policy over C,
by E.4 and E.6. The controller is not limited to cycle policies:

- `_replan`, `_pick` and the re-pick add other options;
- the controller accepts such an option only when its `_eval` value is larger;
- in case D, this value is exact: it is the expected reward of "follow this plan up to its k⋆-th remaining delivery, RESET unless that was the goal, then play the best cycle policy over C".

**Remark E.8 (the tolerance ε = 10⁻⁹).**

- **Near-maximal best.** `_eval` returns an option value within ε of the true maximum: a later option replaces the current best only if it is larger by more than ε, so best ≥ max − ε.
- **Effect on E.4.** It becomes W_C(ℓ) − ℓ·ε ≤ V0[ℓ] ≤ W_C(ℓ). best is always the value of a real option, so the upper bound holds by induction.
- **Effect on E.6.** It becomes E[reward] ≥ V0[H] − H·ε. Each use of (F3) loses at most ε, while `_start_cycle` maximizes with no tolerance. For H ≤ 10⁴ the loss is below 10⁻⁵.

**E.9 Exact facts about the true MDP that hold in every case** (the design rests on these):

1. **Renewal.** After RESET or a goal, the state is exactly S0 (engine:312–317). So the optimal value at S0 depends only on the steps left: V*(S0, L) =: V*₀(L).
2. **RESET is always available.** So V*(S, L) ≥ V*₀(L − 5) for every state S. The controller compares an estimate of the value of continuing with V(L − 5), an estimate of V*₀(L − 5).
3. **Monotonicity.** V*₀ is non-decreasing, because rewards are ≥ 0.

Nothing more is claimed for the stochastic case. There, V0 estimates the value of the best cycle policy over C, with
the approximations of F.2.

---

## Part F. What is not proved

### F.1 Planner (affects plan quality only; plans are still sound by Part C)

1. **Determinization.** Each random action is replaced by its expected number of attempts (Part D), plus a penalty of KAPPA·d/π per DRIVE or BOARD for the chance of death (`cdrive`, ex2.py:152). A cheapest plan in this deterministic model is not an optimal policy of the MDP in general.
2. **Weighted A\*.** The search uses weights > 1 and the heuristic h = hand + mx + BETA·(sm − mx). The BETA term can count travel that packages share, so h is not admissible. No bound on plan cost relative to the optimum is claimed.
3. **Pruning against the best plan so far** uses hlow = hand + mx (`g2 + hlow >= ub`). Lemma F.1 shows this loses nothing when all live trucks of the component have equal `cact` and `cdrive`. With different trucks, a relay through a cheaper truck can beat every single-truck route, so the pruning is then heuristic.
4. **Search-space restrictions.** Completeness is not claimed for any of these:
   - the focus rule;
   - purposeful drive destinations only;
   - relay unloads only at ports and road junctions;
   - empty sails only toward components with a live standing truck;
   - dominance among identical ferries;
   - the node cap and the deadlines.
   If these remove every plan, `plan` returns `None`, and those packages are not served. This loses reward but is never unsafe.
5. **Component order.** Components are planned one after another, ordered by reward per cost.

**Lemma F.1 (when hlow is admissible).** Suppose every truck in `live` has the same `cact` and `cdrive`. Then, for every
node s, hlow(s) is at most the cheapest cost, in the search graph, of delivering every target from s.

*Proof.*

- **The `hand` part.** Every remaining path delivers each undelivered target p. That needs one UNLOAD at the goal (cost `cact`) and, if p is not in a live truck, one LOAD or RESCUE (`cact`) first. These actions are different for different packages. They account for `hand`.
- **The approach of the max package.** Take the target p* that attains mx. If it is not in a live truck, some truck must first reach its position x, which costs ≥ DT(pos, x).
- **The journey of the max package.** Then p* travels from x (or from its truck's position) to g_{p*} inside trucks. Each road costs `cdrive`. Each ferry crossing needs a BOARD, at least one SAIL of that ferry and a DISEMBARK, which costs ≥ `cdrive` + `csail` + `cact`. So these moves cost ≥ DT(x, g_{p*}).
- **No double counting.** The approach moves and the carrying moves are different actions (before and after the pick-up), and neither is a LOAD, UNLOAD or RESCUE.
- **Equal trucks.** Since all trucks share one DT, mx is at most the cost of these moves. ∎

### F.2 Value estimates in the stochastic case

1. **Normal approximation.** Φ approximates P(T ≤ L) by a normal law with continuity correction. The exact law is a sum of independent geometric variables.
2. **PSI = 0.5.** A delivery that a death would prevent keeps half its value. This is meant to model recovery by replanning with other trucks; it is not derived.
3. **Continuation at the mean.** The continuation is V(L − μ − 5) at the mean duration, not E[V(L − T − 5)], and it is not weighted by survival. V0 need not be concave, so no sign of this error is claimed.
4. **After a death.** The true continuation after a death (fewer trucks until the next RESET) is only captured through PSI.
5. **The candidate set C** is a heuristic choice: the full plan, single packages, "p first, then the rest", a greedy order by reward per step, and growing subsets.
6. **Other rules.** The re-pick threshold 0.8, the replan skip test (F.3(a)) and the feasibility filter (F.3(b)).
7. **Time constants.** SAFETY = 0.45, the 0.35 share for the constructor, and the `_pick` budget of 0.2·left capped at 1.5 s.

### F.3 Gaps found while writing this proof

None of these affects safety. Each can only lose reward, and only in unusual situations. This commit does not change
the code.

**(a) The replan skip test (ex2.py:1107–1115) is not an upper bound on every option.**

- **What it compares.** It compares ub = Σ_{p∈feas} r̄_p + [allp]·G + V(L − lb(feas) − 5·[not allp]) with V(L − 5).
- **Why that is not enough.** A plan that delivers only a quick subset S of `feas` is worth Σ_S r̄ + V(L − μ_S − 5), and μ_S can be far below lb(feas).
- **Example.**
  - *The setting.* Take feas = {p, q}, with r̄_p = 100 and r̄_q = 40. Suppose lb(feas) > L, V(L−5) = V(L−6) = 150, and p can be delivered in 1 step.
  - *The test.* ub = 140 ≤ 150, so the controller makes no plan and resets, for a value of 150.
  - *The better option.* Delivering p first is worth 100 + V(L − 6) = 250.
- **A sound version, for case D.** In case D, `lower_bound` is a true lower bound on the number of steps, and lb(S) ≥ lb({p}) for every p ∈ S. So every option with k ≥ 1 is worth at most

  ub′ = Σ_{p∈feas} r̄_p + max( [allp]·(G + V(L − lb(feas))), V(L − lb_min − 5) ),

  where lb_min = min_p lb({p}). This holds because a non-goal option that delivers a subset S takes μ_S ≥ lb(S) ≥ lb_min steps, a goal option takes at least lb(feas) steps, and V is non-decreasing.
- **Effect on Theorem E.6.** None. In case D the test only removes options that would replace a RESET that already meets (F2) and (F0).

**(b) `feasible` (ex2.py:238) can wrongly call a package infeasible.**

- **A package in a truck that cannot drive.** The truck has d = 1, so `cdrive` = ∞. The package is reported infeasible, even though that truck could unload it where it stands and another truck could carry it on. (With s = 0 the truck cannot unload at all, so that package really is stuck.)
- **A ferry with q_f = 0.** It is treated as unusable. Yet a failed SAIL of a ferry with ≥ 3 ports can move it to a third port.

Such packages are never planned.

**(c) A goal in the middle of a plan ((H1)).** Suppose a concatenated candidate, built at a key where a truck carries a
package, reaches the goal before its last step.

- **What happens.** The controller then continues that candidate from S0, instead of choosing a new cycle with `_start_cycle`.
- **When it can happen.** Lemma E.5 shows it cannot happen for plans built at K0.
- **A one-line fix.** Also call `_start_cycle` when the step just completed was a goal step.

**(d) `lower_bound` (ex2.py:580) uses DT, which includes the KAPPA death penalty.** For d > 0 it is therefore not a lower
bound on the expected time. This makes the skip test in (a) less conservative still.

**(e) Time.** Part B bounds the search time relative to the clock. The total time is not a hard guarantee (claim S3).

### F.4 Tuned constants

None of these is derived. They were chosen with test runs on my own problems built from the Assignment 1 maps.

| Constant | Value | Used for |
|---|---|---|
| KAPPA | 4.0 | death penalty in plan costs |
| BETA | 0.35 | the heuristic's share of the other packages' travel |
| PSI | 0.5 | value kept from a delivery that a death would stop |
| SAFETY | 0.45 | share of the time limit the controller allows itself |
| MAX_NODES | 250,000 | nodes per search |
| weights | (2.0, 1.3, 1.1) for the constructor's full plan; (2.0, 1.5) otherwise; fallback (5, 20) | anytime search |
| re-pick threshold | P(finish) < 0.8 | end-of-horizon re-pick |
| `_pick` budget | min(1.5 s, 0.2·left), only if left ≥ 0.5 s | searches during the run |

---

## Part G. Empirical checks (evidence, not proof)

These checks use my own tools: problems built from the Assignment 1 maps and random problems, run in-process against
`ext_logistics.py`. They do not use the course checker.

1. **Lemma A.4.** On 2,423 states, `_legal(S)` was compared with two references:
   - the course's `ex2_random.legal_actions`;
   - the set of every syntactically valid action over the problem's IDs that `ext_logistics.step` accepts.

   The states came from random problems, played with a mix of the controller's own actions and random legal actions. There were 0 mismatches.
2. **Theorem C.5, Lemma C.6 and Lemma E.5.** On the 402 problems of item 3, every candidate plan in C was checked. Each starts at K0, each step's `before` equals the previous step's `after`, every step changes the key, the last step is a delivery, and (H1) holds. Defects: 0.
3. **Theorem E.6.** 402 problems were made deterministic (s = 1, d = 0, q = 1) with one reward per package, so a run's reward equals its expectation. They were the 17 Assignment 1 maps × 3 reward types × H ∈ {30, 100}, plus 300 random problems. Runs with reward below V0[H]: 0. The smallest slack was 0, so in some runs the bound is reached exactly.
4. **Earlier fuzzing.** 1,800 random odd problems (zero probabilities, dead-end maps, tiny horizons, heavy packages) produced 0 illegal actions, 0 exceptions and 0 fallback RESETs. The slowest run used 26% of its time limit.
5. **Exact value iteration** on the smallest map (p1, 76,500 states, 18 variants) shows the controller reaches 91–100% of the optimal expected reward.

---

## Appendix. Notation and code

| Here | Code |
|---|---|
| κ(S), K0 | `_Model.key_of`, `Controller.K0` |
| τ, ρ, π, α | the key's parts: truck codes, ferry ports, package codes, alive flags |
| Legal(S) | `Controller._legal` |
| s = (φ, τ, ρ, π) | search node; φ = `s[0]` (focus) |
| `live`, `act_ferries` | trucks and ferries a search may use |
| DT | `_Model.DT`, per-truck travel costs (Dijkstra over roads and ferry edges) |
| hlow, h | the two values returned by `h(s)` in `search` |
| β_i, α_i | `_Step.before`, `_Step.after` |
| m, v, ls | `_Plan.m`, `_Plan.v`, `_Plan.ls` (prefix sums of mean, variance, log survival) |
| best, k⋆ | `_eval`'s return values |
| V, V0 | `Controller._V`, `Controller.V0` |
| C | `Controller.cands` |
