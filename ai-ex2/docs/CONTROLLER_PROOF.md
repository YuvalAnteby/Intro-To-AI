# Correctness of the Assignment 2 controller

This document proves the properties of the controller in `ai-ex2/ex2.py` that can be proved, states the
assumptions each proof uses, and lists separately everything that is a heuristic or an approximation.
The engine it is checked against is `ai-ex2/ext_logistics.py`.

Line numbers such as `ex2.py:1185` refer to the version of `ex2.py` in the same commit as this file.
Line numbers such as `engine:309` refer to `ext_logistics.py`.

How to read it:

- Section 0 lists every claim and its status (proved, exact, proved only in a special case, heuristic).
- Section 0.1 lists what changed since the first version of this document, which had false claims.
- Section 1 fixes the model and the assumptions.
- Parts A to E are the proofs.
- Part F lists what is not proved: heuristics, approximations, and the status of every gap found so far.
- Part G lists empirical checks. They are evidence, not proof.

---

## 0. Claims and their status

| # | Claim | Status | Where |
|---|---|---|---|
| S1 | Every value returned by `choose_next_action` is a legal action in the state it was given. | **Proved** (assumptions A-ID, A-PY) | Thm A.5 |
| S2 | Every method call terminates. A search checks its limits every 128 heap pops, so it stops at most 128 pops after its deadline, and each of its four stored structures has a fixed cap. | **Proved** | Part B |
| S3 | A whole run stays inside the time limit 0.5·H + 20 s. | **Not provable** (depends on machine speed). Search time is bounded relative to the clock; model construction, the value table and the per-decision work are not budgeted, and are listed. | B.5, G |
| S4 | Every plan is executable: each step is legal in the state the plan predicts, and one outcome of positive probability (its *success*) leads to the next predicted state. | **Proved** | Thm C.5 |
| S5 | Plan tracking classifies every outcome of a step (advance, back to the same step, ferry drift, replan) and sets the plan position to match. It does not promise that a failed step is tried again: later rules may still choose RESET or another plan. The controller never returns an illegal plan step, even without the final legality check. | **Proved** | Thm C.7, Cor C.8 |
| S6 | The mean, variance and survival probability stored with a plan are exact for the attempt-count sum T defined in D.5. On survival, T is the real completion time, and T is independent of survival, so the stored mean and variance are also those of the completion time *given survival*. They are not the moments of "time until completion or death". | **Proved, exact** | Thm D.5 |
| S7 | Aiming a ferry at a third port when (1 − q)/(\|P_f\| − 1) > q minimizes the expected number of SAIL attempts to reach a port, among all ways of choosing SAIL targets. | **Proved** | Lemma D.4 |
| S8 | The value table `V0` is well defined, non-negative and non-decreasing. | **Proved** (non-decreasing is now enforced by the code) | Lemmas E.2, E.3 |
| S9 | Deterministic case (every s = 1, d = 0, q = 1): W_C(ℓ) − ℓ·ε ≤ `V0[ℓ]` ≤ W_C(ℓ), where W_C is the best expected reward of a "cycle policy" over the candidate plans and ε = 10⁻⁹ is the tie tolerance. | **Proved** | Thm E.4 |
| S10 | Deterministic case: the controller's expected reward is at least `V0[H]` − (H+1)·ε. | **Proved** (assumption A-EXC). The earlier version needed a hypothesis (H1); this one does not. | Thm E.6 |
| S11 | Stochastic case: `V0` and the RESET decisions. | **Approximation.** The exact parts and the approximations are listed. | D.6, E.8, F.3 |
| S12 | Merging search nodes by canonical form never merges two nodes with different cheapest remaining costs. | **Proved** (the first version's claim was false; see C.3) | Lemma C.3 |
| S13 | When all trucks that matter have equal costs (always so in case D): the pruning bound `hlow` and the bounds of `lower_bound` are true lower bounds, and the replan skip test never skips an option that stops at or before the plan's first goal step and beats RESET. | **Proved** under that condition; heuristic otherwise | Lemmas F.1, F.2, Cor. F.2 |
| S14 | The plans have minimal cost, and the candidate set contains the best subset of packages. | **Not claimed.** Weighted A\* with an inadmissible heuristic, search restrictions, and a heuristic candidate set. | F.1, F.3 |

Safety (S1) uses only Section 1 and Part A. Parts B to E are about time and reward, not legality.

### 0.1 Changes since the first version

The first version of this document (commit 121727b) had false claims. A review found nine problems, and I had
listed five gaps myself. Every counterexample was reproduced before the code or the text was changed. Their status is
in F.4. In short:

- **Code fixes.** The pruning bound for a truck already aboard a ferry (it pruned the best plan in a small
  deterministic example), the order of forced unloads (it made canonical merging unsound), a monotone `V0`, limit
  checks per heap pop with caps on every search structure, a sound replan skip test, `lower_bound` without the death
  penalty, a re-choice of the cycle after a goal reached in the middle of a plan, aiming low-success ferries at a third
  port, and a greedy "fewest steps first" candidate order.
- **Two plan-quality losses found after these fixes, also fixed.** Exact aboard terms in the search's guide (not
  only in the pruning bound) steered the weighted search to a worse plan on one of my test maps. And a later anytime
  search could stop at the very plan it was asked to beat, with the same cost summed in another order; the old,
  too-strong pruning had hidden this. The guide now keeps its old aboard terms (only the pruning bound must be exact),
  and a later search must beat the best plan so far by 10⁻⁶ (F.1 items 2 and 3).
- **Text fixes.** D.5 (what the stored statistics mean), C.7 (a failure does not imply a retry), Part B (what the
  time bounds cover), and all line numbers.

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
| SAIL{f,l1,l2} | port_f = l1; l2 ∈ P_f; l2 ≠ l1 | w.p. q_f: port_f = l2. Otherwise port_f is drawn uniformly from ({l1} ∪ P_f) ∖ {l2} = P_f ∖ {l2} (engine:292–302). Trucks aboard move with the ferry. |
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
- **(A-EXC)** Used only in Theorem E.6: no exception is raised inside `_choose` during the run (for example no
  `MemoryError`). Safety does not need it: an exception leads to RESET (Theorem A.5). I have not proved that
  `_choose` cannot raise; the fuzz runs of Part G recorded none.

### 1.6 Indexing

- The controller numbers trucks, ferries and packages 0, 1, … in sorted ID order (`tids`, `fids`, `pids`, ex2.py:65–67).
- Write T, F and P for the numbers of trucks, ferries and packages, and m_f = |P_f|.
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
- **Failed attempts without death.** These change nothing, except a failed SAIL, which only changes port_f.
- **LOAD, RESCUE, UNLOAD.** Each moves one package into or out of one truck, and changes that truck's load (and, for RESCUE, the dead truck's load) by w_p in the same direction. This keeps (1). The capacity precondition gives ≤ cap_t.
- **BOARD and DISEMBARK.** These set or clear loc_t = ("on", f) and change aboard_f by ±1. This keeps (2). BOARD's precondition gives ≤ k_f.
- **Package count.** `freeze` recomputes c = len(packages), which keeps (3).
- **Death.** A truck dies only in `_leaves` (engine:214), which DRIVE and BOARD call after `_acting_truck` has checked that the truck stands at a location, and a dying truck does not move.
- **Dead trucks never move.** Every action that moves a truck requires that truck to be alive. RESCUE moves a package out of a dead truck, not the truck. This keeps (4).
- **Aboard trucks are alive.** Only live trucks board, and DISEMBARK and SAIL have no death check. This keeps (5). ∎

**Lemma A.2 (the key determines the state).** `key_of` (ex2.py:265) maps S to κ(S) = (τ, ρ, π, α):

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

**Lemma A.4 (`_legal` is exactly the legal set).** For every reachable S, `Controller._legal(S)` (ex2.py:1097) = Legal(S).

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
`choose_next_action(S)` (ex2.py:1078–1095) returns a `str` in Legal(S).

*Proof.* There are three cases.

1. **`_legal(S)` raises.** The method returns `"RESET"` ∈ Legal(S).
2. **Otherwise `legal` = Legal(S)** by Lemma A.4.
   - **What `_choose` can return.** `_choose(S)` either returns a value `a`, or raises an `Exception`, which sets `a = None`. Every `return` in `_choose` (ex2.py:1132, 1160, 1165, 1188, 1191) returns `"RESET"` or `st.action`. Here `st.action` is a `str` built with `%` in `Model.expand` (ex2.py:774–838), `sail_action` (ex2.py:230–236) or `_patch_drift` (ex2.py:1221).
   - **The membership test.** So `a` is a `str` or `None`. Both are hashable, so the test `a in legal` cannot raise.
   - **The result.** If a ∈ legal, the method returns a. Otherwise it returns `"RESET"`. In both cases the result lies in Legal(S).
3. **The constructor.** Before its `try`, the constructor only reads the clock, evaluates `int(game.horizon)` and assigns attributes. If `_Model` or `_prepare` raises, `self.m = None` and `_choose` returns `"RESET"` on every call. ∎

Theorem A.5 does not depend on the planner. Part C shows the planner never needs this fallback (Corollary C.8).

---

## Part B. Termination and resources

**B.1 Search nodes.**

- **Node form.** A node of `search` (ex2.py:324) is s = (φ, τ, ρ, π):
  - focus φ ∈ {−1} ∪ {0, …, 2T−1};
  - τ_i ∈ [0, n+F);
  - ρ_j ∈ [0, n);
  - π_k ∈ {−1} ∪ [0, n+T).
- **Alive flags.** The flags α are fixed during a search.
- **Finiteness.** So the node set 𝒮 is finite, with |𝒮| ≤ (2T+1)·(n+F)^T·n^F·(n+T+1)^P.
- **Branching.** One call of `expand` returns at most b_max ≤ T·(3P + F + n) + Σ_f m_f successors: per moving truck
  at most one DISEMBARK, P loads, P rescues, P unloads, F boards and n − 1 drives, plus at most m_f − 1 sails per ferry.
  A forced unload returns a single successor.

**Lemma B.2 (every search terminates).**

*Proof.*

- **Pops.** Each loop iteration pops one heap entry.
- **Closed nodes.** An entry whose canonical form is already in `closed` is dropped. Otherwise the canonical form is added to `closed` and the node is expanded once. So there are at most |𝒮| expansions.
- **Pushes.** Each expansion pushes at most b_max entries.
- **Conclusion.** Pushes, and therefore pops, are finite. ∎

**Lemma B.3 (deadline and caps).** Before every pop whose number is a multiple of 128 (pops of already closed nodes
count too), the loop (ex2.py:629–634) returns `None` if any of these holds:

- the clock is past `deadline`;
- the number of expansions is past `max_exp` (2·10⁶);
- more than `MAX_NODES` = 250,000 canonical nodes are stored in `gbest`;
- the heap, `par` or `hcache` holds more than 3·`MAX_NODES` entries.

Therefore:

- **Deadline.** A search pops at most 128 entries after its deadline, so it expands at most 128 nodes after it.
- **Caps.** At all times |`gbest`| ≤ MAX_NODES + 128·b_max, and the heap, `par` and `hcache` each hold at most
  3·MAX_NODES + 128·b_max entries.
- **`closed`.** Every expanded node was pushed (or is the start), and its canonical form was then put in `gbest`. So `closed` ⊆ dom(`gbest`).

*Proof.* Between two checks there are at most 128 pops, so at most 128 expansions, and each expansion adds at most
b_max entries to each structure. A check that does not return finds every structure within its limit. ∎

The first version of this document said "every 128 expansions" and capped only `gbest`. That was false: pops of
closed nodes did not count, and the other structures had no cap (review finding 6).

Let δ be the longest time that the setup of one search, 128 pops with their expansions, and the expansion of one
returned plan into steps (`Model.expand`, `_Plan`) take on the machine. It is a constant for a given problem.

**Lemma B.4 (planner budgets).**

1. **`robust_search` (ex2.py:750).** It returns by max(deadline, call time) + 0.08 s + 3δ.
   - **The weight loop.** It starts a search only while `left > 0`, and each such search has a deadline ≤ `deadline`. So the loop ends by `deadline` + δ.
   - **The greedy fallback.** It has two searches. Weight 5 has deadline ≤ max(deadline, now + 0.03). Weight 20 has deadline max(deadline, now + 0.05). Each can overrun by δ.
2. **`plan` (ex2.py:719).** Component i gets deadline now + (deadline − now)/(parts left). This is ≤ `deadline` while now ≤ `deadline`, and it is in the past otherwise, so the weight loop does not start. So `plan` returns by max(deadline, call time) + Ω, where Ω = (number of components)·(0.08 s + 3δ).
3. **`_prepare` (ex2.py:982).** t_end = t₀ + min(20 s, 0.35·SAFETY·limit) = t₀ + min(20 s, 0.1575·limit), where t₀ is the start of the constructor (ex2.py:879, 987). So model construction counts against this budget.
   - **Clock checks.** Every loop in `_candidates` and `_prepare` checks the clock against t_end before it calls `_make_plan`. Each such call gets a deadline ≤ t_end.
   - **The one unchecked call.** The first call (the full plan) is made even if construction already passed t_end. Its deadline is then the call time, and only the greedy fallback runs.
   - **Finish.** So the searches of `_prepare` end by max(t_end, t₀ + T_model) + Ω, where T_model is the time of model construction (`_Model.__init__`).
   - **`_compute_V0`** runs after that, without a budget (B.5).
4. **`_pick` (ex2.py:1248).** It computes candidates only if `_left()` ≥ 0.5 s, with a budget of min(1.5 s, 0.2·left), where left = 0.45·limit − elapsed.
   - **Start.** A call that computes candidates starts at an elapsed time e ≤ 0.45·limit − 0.5 s.
   - **End.** It ends by e + 0.2·(0.45·limit − e) + Ω ≤ 0.45·limit − 0.4 s + Ω.
   - **Consequence.** No search started during the run (after the constructor) ends later than 0.45·limit + Ω.
5. **Work that is not budgeted.** All of it is polynomial and runs over finite collections:
   - model construction: breadth-first search from every location, the components, and n runs of Dijkstra for
     every distinct (`cdrive`, `cact`) pair and every distinct (`mdrive`, `mact`) pair, so at most 2T sets;
   - `_compute_V0`: O(H · Σ_{c∈C} (deliveries of c)) evaluations, each with one `erf` and one `exp`. Every c ∈ C
     delivers at most P packages and |C| ≤ 5P, so this is O(H·P²);
   - per decision: `_legal`: O(T·(Δ + F + P) + Σ_f m_f), where Δ is the maximum degree; `key_of`, `feasible` and
     `lower_bound`: O(T²·P + F) plus building any missing aboard row (O(m_f·n)); `_eval`: O(D) per call, where D is
     the number of deliveries in the plan; `_start_cycle` and evaluating a cached candidate list: O(|candidates|·D);
     `_patch_drift`: O(length of the plan).

   The drive-expansion loop in `Model.expand` ends by Lemma C.1. ∎

**Corollary B.5 (time).** Let W_t be the non-search work of decision t (item 5), and T_V0 the time of `_compute_V0`.
Measured from the start of the constructor, the controller's last action is returned by

0.45·limit + Ω + T_model + T_V0 + Σ_t W_t.

- **Why.** The constructor ends by max(0.1575·limit, T_model) + Ω + T_V0. Searches during the run end by 0.45·limit + Ω in absolute time (B.4 item 4). Everything else is the W_t.
- **Decisions.** There are at most H decisions, since each uses at least 1 step.
- **Margin.** With limit = 0.5·H + 20 s, 0.55·limit ≥ 0.275·H + 11 s is left for T_model, T_V0, Ω and the W_t.
- **No absolute guarantee.** This is a bound in terms of the machine's speed, not an absolute wall-clock guarantee (claim S3).
- **Time the controller does not see.** The grader's clock also counts importing `ex2.py`, building `Game`, and the pipe round trip of every decision (engine:433–540).
- **Measured.** See Part G.

**B.6 Memory.**

- **Per search.** All four structures are capped (B.3), and `closed` ⊆ dom(`gbest`).
- **The aboard rows.** `_rows` holds at most 2·T·F·n rows of n numbers (one per kind, truck type, ferry and port).
- **The `_pick` cache.** It holds at most one candidate list per decision that computed candidates.

---

## Part C. Plans are executable

**Notation.**

- **Keys.** For a search node s = (φ, τ, ρ, π) with fixed alive vector α, let key(s) = (τ, ρ, π, α).
- **Matching.** A reachable state S matches s if κ(S) = key(s).
- **Successors.** `expand(s)` (ex2.py:450–613) returns triples (a, s′, c), where a is a macro action and c its cost.
- **Primitive steps.** `Model.expand` (ex2.py:774) turns macros into primitive steps `_Step(action, before, after, …)`.
- **Live trucks.** `live` is the set of trucks of the search that are alive and have s_t > 0 (`cact` < ∞).
- **Usable ferries.** `act_ferries` are the ferries of the search with `csail` < ∞.
- **Plan costs.** The cost of a primitive step is:
  - `cdrive[t]` for DRIVE and BOARD;
  - `csail[f]` for SAIL;
  - `cact[t]` for the other actions of truck t.
- **Aimed ferries.** Ferry f is *aimed* (`aim[f]`, ex2.py:163–171) if m_f ≥ 3 and (1 − q_f)/(m_f − 1) > q_f. Its
  effective success probability is q̂_f = (1 − q_f)/(m_f − 1) if it is aimed and q̂_f = q_f otherwise, and
  `csail[f]` = 1/q̂_f (∞ if q̂_f = 0).
- **`sail_action(f, a, b)`** (ex2.py:230) is SAIL{f, a, b} for a ferry that is not aimed, and SAIL{f, a, x} for an
  aimed ferry, where x is the first port of P_f outside {a, b}. It exists because m_f ≥ 3.

**Lemma C.1 (next hop).** For every x and every v ≠ x with rd(v,x) < ∞, u = `toward[x][v]` satisfies u ∈ N(v)
and rd(u,x) = rd(v,x) − 1.

*Proof.*

- **What `toward[x]` is.** It is the parent array of a breadth-first search from x on `adj`, which is built from the symmetric `game.neighbors` (ex2.py:85–107).
- **The parent.** hop[v] = u is set when v is discovered from u. So v ∈ adj[u], hence u ∈ adj[v], and dist[v] = dist[u] + 1.
- **Symmetry.** rd is symmetric because the graph is undirected. ∎

**Lemma C.2 (successor soundness).** Let S be reachable and match s, and let (a, s′, c) ∈ expand(s), where a
expands to primitive actions a₁, …, a_m. Then:

- a₁ is legal in S;
- each a_i has an outcome of positive probability, its *success*, and if a₁, …, a_i all succeed, a_{i+1} is legal in the resulting state;
- if all succeed, the result matches s′ (focus ignored). The exception is an UNLOAD that delivers the last package: its result is S0.

Also, c equals the sum of the primitive step costs, and every macro with c = ∞ is dropped by the test `g2 >= ub` (ex2.py:658), because ∞ ≥ ub always holds.

*Proof.* Let l = τ_t when truck t stands. Each case below names the macro, checks legality (§1.3, Lemma A.1) and
checks the effect. For truck actions, success is the engine's success, with probability s_t > 0 (t ∈ `live`) or
(1 − d_t)·s_t, which is > 0 whenever `cdrive[t]` < ∞.

- **Forced UNLOAD (ex2.py:477–489).**
  - *Condition.* t ∈ live stands at l, π_p = n+t, and g_p = l.
  - *Legal.* UNLOAD{p,t} needs t alive at l with p inside t.
  - *Effect.* Since l = g_p, p is delivered, which is π_p = −1 in s′. If no package is left, the result is S0.
- **DISEMBARK ("E", t, f).**
  - *Condition.* τ_t = n+f and t ∈ live.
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
- **Relay UNLOAD (ex2.py:541–547).**
  - *Condition.* t ∈ live stands at l, l ∈ `relay` or `cdrive[t]` = ∞, and p is a target inside t.
  - *Legal.* Yes.
  - *Effect.* The forced-unload rule returns first whenever some package inside a live truck has its goal at that truck's location. So here g_p ≠ l, success leaves p lying at l, and π_p = l.
- **BOARD ("B", t, f).**
  - *Condition.* f ∈ `act_ferries`, ρ_f = l, and occ_f < k_f. Here occ_f = |{i : τ_i = n+f}| = aboard_f by A.1(2).
  - *Legal.* Yes.
  - *Effect.* τ_t = n+f.
- **DRIVE macro ("D", t, x) (ex2.py:562–588).**
  - *Condition.* x ≠ l and rd(l,x) < ∞.
  - *Primitive steps.* `Model.expand` emits DRIVE{t, v, toward[x][v]} until v = x (ex2.py:784–793).
  - *Legal.* By Lemma C.1, each step is legal once the earlier ones succeeded.
  - *Effect.* The loop ends after exactly rd(l,x) steps, at x. The cost rd(l,x)·cdrive[t] is the sum of the step costs.
- **SAIL ("S", f, b) (ex2.py:589–613).**
  - *Condition.* φ = −1, f ∈ `act_ferries`, b ∈ P_f and b ≠ a := ρ_f.
  - *Primitive step.* `sail_action(f, a, b)` (ex2.py:831–837).
  - *Legal.* The ferry is at a. The target is b, or a port x ∈ P_f ∖ {a, b}. Either way it is a port of f other than a.
  - *Success.* The ferry ends at b, which is s′. For a ferry that is not aimed, this is the engine's success, with probability q_f = q̂_f. For an aimed ferry, it is an engine *failure* that lands on b: the failure draws uniformly from P_f ∖ {x}, which has m_f − 1 ports and contains b, so the probability is (1 − q_f)/(m_f − 1) = q̂_f. In both cases q̂_f > 0 because `csail[f]` < ∞.

`Model.expand` applies each macro to a running key `cur` that starts at the plan's start key. By induction, `cur` is
the key of the state reached when all earlier steps succeed. So each step's `before` and `after` are the keys before
and after its success. ∎

**Lemma C.3 (canonical forms).** A *class* is a maximal set of packages with equal (w_p, g_p, [p is a target]). Let
σ be a permutation of packages that maps every class to itself. It acts on nodes by moving π values:
(σs)_{π, σ(p)} = s_{π, p}. Then:

1. for every (a, s′, c) ∈ expand(s) there is (a″, s″, c) ∈ expand(σs) with s″ = σ′σs′ for some permutation σ′ of
   the same kind, and the same holds with s and σs exchanged;
2. the goal test and h are invariant under σ;
3. so s and σs have the same cheapest remaining cost.

`canon` (ex2.py:362–381) maps a node to one member of its σ-orbit: it sorts the π values inside every class with at
least 2 members. Therefore:

4. Keying `closed`, `gbest` and `hcache` by canonical form merges only nodes with the same h and the same cheapest
   remaining cost, whose successors correspond one to one with equal costs.
5. Every returned action sequence is a real path.

*Proof.*

- **What `expand` and `h` read.** They use a package only through π_p, w_p, g_p and target membership. The tables `carriers`, `hl` and `uorder` depend only on these. Rewards are not used.
- **(1), all successors except forced unloads.** Each is generated from a package, a truck, a ferry or a location by conditions on these class properties, or on sets that a class-preserving renaming leaves unchanged (for example the set of locations where a target lies). Renaming packages inside classes therefore renames these successors: s″ = σs′, with σ′ the identity and the same cost.
- **(1), forced unloads (ex2.py:477–489).** For the first truck t (in truck order) that stands at l and carries packages with goal l, let Q be that set of packages in s. In σs the set is σ(Q), and t is still the first such truck.
  - The code picks the package of Q with the smallest `uorder`, ties broken by index. Here `uorder[p]` = (0 for a target and 1 otherwise, the index of p's class in sorted order) (ex2.py:354–357). It is the same for all packages of one class.
  - So the picked package of s lies in K, the class of smallest `uorder` that meets Q. σ(Q) meets the same classes as Q, so the picked package p* of σs lies in K as well.
  - Let p be the package picked in s. Then σs′ is σs with π_{σ(p)} = −1, and s″ is σs with π_{p*} = −1. Both σ(p) and p* lie in K and have π = n+t in σs. Let σ′ be the transposition of σ(p) and p* (the identity if they are equal). It maps K to itself, and σ′σs′ = s″. The cost is `cact[t]` in both.
- **(2).** The goal test asks that every target has π = −1. `h` sums over the targets, and a renaming only reorders its terms.
- **(3).** By (1), every path from s to a goal node maps to a path from σs with the same costs, step by step, and the end is a goal node by (2). The same holds in the other direction.
- **(5): par entries.** `par` is keyed by real nodes, and par[x] = (y, a) records a real successor x of y.
- **(5): par entries stay fixed.** After x is expanded, canon(x) is in `closed`. Every later child whose canonical form is closed is skipped before `par` is written. So par[x] never changes after x is expanded.
- **(5): following par.** From the returned node, the chain visits nodes in strictly decreasing order of expansion, so it ends, and it ends at the start node, the only node with par = `None`. ∎

*The first version was wrong here* (review finding 2). It picked the forced unload with the smallest package index
across all classes. Then a renaming inside one class could change which class is unloaded first. Example: one truck at
location 1 carries packages 20 and 21 (state A) or 21 and 22 (state B), the other package is delivered, all three
weigh 1 and have goal 1, and the targets are 20 and 22. A and B have the same canonical form. Under the old rule, A
unloads 20 and is done (cost 1), while B unloads the non-target 21 first (cost 2). The new order puts targets first
and is the same for every member of a class.

**Lemma C.4 (independent components).** Let u(l) = `ucomp[l]` (ex2.py:120–134) be the connected component of l in the
graph whose edges are the roads and, for each ferry, the pairs of its ports. Give each object a component:

- a truck: the component of its position (its ferry's port if it is aboard);
- a ferry: the component of its ports (one component, because its ports are joined);
- an undelivered package: the component of its location, or of its truck's position.

Then:

- no action changes the component of any object;
- the precondition and the effect of an action involve objects of one component only.

So macros planned separately for different components from the same key can be run one after the other. This is what
`plan` (ex2.py:719) does.

*Proof.*

- **Components never change.** Trucks move along roads or with a ferry between that ferry's ports. Packages move only inside trucks. Ferries move among their own ports, also when a SAIL fails.
- **Actions stay inside one component.** Each precondition in §1.3 involves:
  - one truck and the objects at its location;
  - or one ferry and its ports;
  - or one ferry and the trucks aboard it.
  The same holds for each effect.
- **The search of component u.** It receives only u's trucks and ferries, and its targets are u's packages. A forced unload delivers only a package inside a truck of u. ∎

**Theorem C.5 (plan soundness).** Let Π = (σ₀, …, σ_{m−1}) be any plan the controller can hold. It may be built by:

- `_make_plan` (ex2.py:912);
- a concatenation in `_candidates` (ex2.py:922–980): "p first, then the rest", and the prefixes of the two greedy chains;
- `_patch_drift` (ex2.py:1206).

Write β_i = σ_i.before and α_i = σ_i.after. Then:

1. β₀ is the key Π was built from (for a patched plan, the current key), and β_{i+1} = α_i;
2. for every reachable S with κ(S) = β_i, σ_i.action ∈ Legal(S), and its success (Lemma C.2) has positive probability and leads to a state with key α_i;
3. σ_i.goal is true exactly when σ_i delivers the last package that is undelivered in β_i, and then α_i = K0 := κ(S0);
4. m ≥ 1, and σ_{m−1} is an UNLOAD that delivers a target package.

*Proof.*

- **Single `_make_plan`.** Items 1–3 follow from Lemmas C.2 and C.4, macro by macro. `Model.expand` stops right after the goal step (ex2.py:811–814).
- **Concatenations.** Each later part was planned from the `after` key of the earlier part's last step (ex2.py:946–949, 958–959, 973–980).
- **Patched plans.** See Theorem C.7(c).
- **Item 4: the last macro.** A search returns only when every target has π = −1 (ex2.py:640–653), and only an UNLOAD at the goal sets π to −1. A node on the returned path before its end was expanded, so it was not a goal node. So the last macro is a delivery of a target, and a goal step can only be the last step of one search. Components are planned for disjoint sets of undelivered packages, so the goal cannot be reached before the last component's last macro either.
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
| SAIL (aimed or not) | ρ_f | a → b, with b ≠ a |

If σ_i is a goal step, then α_i = K0, while β_i has π_p = n+t ≥ n for the delivered package p. Every package of K0 lies at its start, which is < n, so again α_i ≠ β_i. ∎

A step that is not a goal step can still have α_i = K0 by coincidence (for example a plan built away from S0 that drives
a truck back to its start). Nothing below assumes otherwise.

**Theorem C.7 (tracking).** Suppose the controller returned σ = σ_i (so `last` = i) in a state S with κ(S) = β_i,
and let S′ be the next state. Then exactly one of these holds, and the tracking code of `_choose` (ex2.py:1137–1148)
reacts as stated:

- **(a) Success.** κ(S′) = α_i. It sets `pi = i+1`, and κ(S′) = β_{i+1} by C.5(1). If σ_i was a goal step, it also sets `goal_done`, and `_start_cycle` then runs with the rest of the plan as one of its options (ex2.py:1150–1154).
- **(b) No effect.** κ(S′) = β_i. This happens after a failed truck action, or a SAIL whose ferry landed on its start port a. It sets `pi = i`. By Lemma A.2, S′ = S, so σ_i is legal again.
- **(c) SAIL to b landed on a port c ∉ {a, b}.** κ(S′) differs from β_i only in ρ_f = c. For a ferry that is not aimed this is a drift; for an aimed ferry it includes the engine's success, which lands on x.
  - `_patch_drift` builds σ′ with action `sail_action(f, c, b)`, before = κ(S′) and after = α_i, followed by σ_{i+1}, … (ex2.py:1221).
  - σ′ is legal by the SAIL case of Lemma C.2 with a = c, and its success leads to ρ_f = b, which is the key α_i. So C.5 holds for the patched plan.
- **(d) The acting truck died (DRIVE or BOARD).** κ(S′) differs from β_i only in α_t, which is now false. The plan is dropped, and `_replan` plans from κ(S′).

Tracking only sets the plan and its position. The rest of `_choose` may still return RESET or switch to another plan,
for example when `_eval` finds that the remaining steps are worth less than a RESET. So in case (b) the failed step is
the current step again, but it is not necessarily tried again. (Example from the review, finding 5: H = 3, a plan of 3
steps, a LOAD fails with 2 steps left, and the controller then returns RESET because the plan can no longer finish.)

*Proof.*

- **Possible outcomes.** By §1.3:
  - a failed truck action changes nothing;
  - a death changes only alive_t (A.1(4));
  - a SAIL from a moves the ferry to some port of P_f, which is b, a, or another port, while trucks aboard keep τ = n+f.
- **The cases are disjoint.**
  - (a) and (b) are distinct by C.6.
  - In (c), ρ_f = c ≠ b, while α_i has ρ_f = b (a SAIL never gives K0), and c ≠ a, while β_i has ρ_f = a.
  - In (d), alive_t is false, while α_i has alive_t true: for a DRIVE or BOARD, α_i is β_i with τ_t changed, and t was alive to act.
- **The order of the code.** The code tests (a), then (b), then `_patch_drift`. `_patch_drift` returns `True` exactly when the step is a SAIL, the key differs from β_i only at ρ_f, and the new port is ≠ b (ex2.py:1208–1225). Everything else is (d). ∎

**Corollary C.8 (plan steps are always legal).** Assume (A-PY). Whenever `_choose` returns `self.plan.steps[self.pi].action`, the current key equals that step's `before`, so the action is legal by C.5(2).

*Proof.* Every assignment of (`plan`, `pi`) keeps κ(S) = β_pi:

- `_start_cycle` (ex2.py:1193): it runs only at key K0. It takes a candidate built at K0 with `pi = 0`, or the kept rest of a plan at index i+1 after a goal step i, where β_{i+1} = α_i = K0;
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
- **A planned SAIL of ferry f to b, from a port c ≠ b.** The engine action is `sail_action(f, c, b)`. The ferry reaches b w.p. q̂_f (Lemma C.2); otherwise it stays at c or lands on another port ≠ b.

**Lemma D.2 (geometric attempts).** Suppose each attempt succeeds independently w.p. p > 0, and failures change nothing. Then the number N of
attempts up to and including the success has P(N = k) = (1−p)^{k−1}·p, E[N] = 1/p, and Var[N] = (1−p)/p².

This is the standard geometric law. These are `mact` and `vact` (ex2.py:141–147).

**Lemma D.3 (DRIVE and BOARD).** Repeat a DRIVE or BOARD of truck t until it resolves, with (1−d_t)·s_t > 0. Let N
be the number of attempts and O ∈ {success, death} the outcome. Then:

- N ~ Geometric(π_t);
- P(O = success) = (1−d_t)·s_t / π_t;
- N and O are independent.

*Proof.* P(N = k, O = success) = (1−π_t)^{k−1}·(1−d_t)·s_t = [(1−π_t)^{k−1}·π_t] · [(1−d_t)·s_t/π_t], and in the same way
P(N = k, O = death) = [(1−π_t)^{k−1}·π_t] · [d_t/π_t]. The joint law is a product. ∎

These are `mdrive` = 1/π, `vdrive` = (1−π)/π² and `sdrive` = (1−d)·s/π (ex2.py:149–161).

**Lemma D.4 (SAIL: aiming, and why it is optimal).** Let f be a ferry with m = m_f ports and success probability q, and
let b ∈ P_f.

1. **The controller.** Under C.7 (b) and (c), a planned SAIL to b is repeated from wherever the ferry is, until the
   ferry is at b. Every attempt reaches b w.p. q̂_f, whatever the current port, so the number of attempts is
   Geometric(q̂_f). Its mean and variance are `csail` and `vsail` (ex2.py:163–171).
2. **Optimality.** Consider any rule that, while the ferry is not at b, picks the next SAIL target as any function of
   the history. Its number of attempts τ until the ferry is at b satisfies E[τ] ≥ 1/p*, where
   p* = max(q, (1−q)/(m−1)) for m ≥ 3 and p* = q for m = 2. The controller's rule has q̂_f = p*, so it attains the minimum.

*Proof.*

- **One attempt from c ≠ b.** SAIL{f, c, y} with y = b reaches b w.p. q. With y ∉ {c, b} (possible only if m ≥ 3), the engine succeeds and goes to y w.p. q, and otherwise lands uniformly on P_f ∖ {y} (§1.3), a set of m − 1 ports that contains b. So it reaches b w.p. (1−q)/(m−1).
- **Item 2.** So every attempt, whatever the history, reaches b with conditional probability ≤ p*. By (A-RNG), P(τ > k) ≥ (1 − p*)^k, and E[τ] = Σ_{k≥0} P(τ > k) ≥ 1/p*.
- **Item 1.** The controller always uses the same kind of target (y = b, or the first port outside {c, b}), so each attempt reaches b w.p. q̂_f independently of the past, and τ is geometric. q̂_f = p* by the definition of `aim`. ∎

Item 2 is about one ferry trip. It does not say that the plan chose the best ports or the best ferry.

Before this version every ferry used SAIL{f, c, b}. With m = 3 and q = 0.01, that needs 100 attempts on average, while
aiming at the third port needs 2.02 (review finding 9). A ferry with q = 0 and 3 or more ports was also treated as
unusable, although aiming reaches b w.p. 1/(m−1). A ferry with q = 0 and 2 ports really is unusable: its failure lands
on its start port.

**Theorem D.5 (plan statistics).**

- **Setting.** Follow steps i, i+1, …, j of a plan from a state with key β_i, with the rules of C.7 (a)–(c) and no replanning.
- **The attempt counts.** By (A-RNG), we may couple the run with independent families of draws, one family per
  step k, so that the attempts of step k use its own family. Let N_k be the number of attempts that step k needs to
  resolve with its own draws, as in D.2 to D.4. N_k is defined even if the run never reaches step k (for example after
  a death); then it is a virtual quantity.
- **Notation.** Let T_{i,j} = Σ_{k=i}^{j} N_k, and let E_{i,j} be the event that no truck dies in steps i..j (with every O_k defined the same way).
- **Claims.** With m, v and ls the prefix sums of `_Plan` (ex2.py:856–872):
  1. E[T_{i,j}] = m[j+1] − m[i];
  2. Var[T_{i,j}] = v[j+1] − v[i];
  3. P(E_{i,j}) = exp(ls[j+1] − ls[i]);
  4. T_{i,j} is independent of E_{i,j}, so E[T_{i,j} | E_{i,j}] = E[T_{i,j}] and Var[T_{i,j} | E_{i,j}] = Var[T_{i,j}];
  5. on E_{i,j}, the run completes step j exactly T_{i,j} steps after the start.

*Proof.*

- **Independence across steps.** The pairs (N_k, O_k) use disjoint families of draws, so they are independent.
- **Each step.** Each N_k has the law of D.2, D.3 or D.4, and it is independent of its own outcome (D.3; trivial for actions without death).
- **Means and variances.** These add over independent terms.
- **Survival.** P(E_{i,j}) = ∏_k P(O_k = success) = ∏ `sdrive`.
- **Independence of T and E.** The joint law of all (N_k, O_k) is a product of the laws of the N_k and of the O_k, by D.3 and the independence across steps.
- **Timing.** On E_{i,j} every step is reached, and every attempt uses one step. ∎

**What the stored numbers are not.** They are not the moments of the time until completion or death. Example from
the review (finding 4): LOAD, DRIVE, UNLOAD with s = 1 and d = 0.5. The stored mean is 3. The run ends the plan at
time 3 if the truck survives and stops at time 2 if it dies, so the expected "time until completion or death" is 2.5.
The first version's wording suggested the latter.

The value `-50.0` that `_Plan` uses for a step with survival 0 is never used. A truck with (1−d)·s = 0 has
`cdrive` = ∞, and every macro of cost ∞ is dropped (Lemma C.2).

**Corollary D.6 (what `_eval` uses exactly).** Fix a plan, a position i and L steps left. Consider delivery j ≥ i of
package p under "follow the plan, repeat failures, stop at the first death".

- **Probability of the delivery.** By D.5, it happens within the horizon with probability P(T_{i,j} ≤ L) · sv_j, where sv_j = P(E_{i,j}).
- **Expected reward.** Its expected reward is r̄_p · P(T_{i,j} ≤ L) · sv_j, because the reward index is uniform. For a goal step, G is collected with the same probability.
- **What `_eval` uses.** `_eval` (ex2.py:1044) uses (r̄_p + G·[goal step]) · Φ((L + ½ − μ)/σ) · (sv + PSI·(1 − sv)), where μ and σ² are from D.5.
- **When it is exact.** Suppose PSI = 0 and Φ(…) is replaced by the exact distribution function of T_{i,j}. Then `acc` is exactly the expected reward (goal reward included) of deliveries 1..k.
- **The zero-variance case.** When σ² = 0 (every probability on the path is 1), T = μ surely, and the code's `pf = [μ ≤ L]` is exact.

The rest of `_eval` is approximate (F.3).

---

## Part E. The value table and the RESET decision

**E.1 Definitions.**

- **Candidates.** Let C = `self.cands`, the candidate plans that `_prepare` builds at K0: the full plan, single
  packages, "p first, then the rest", every prefix of a greedy chain by reward per step and of a greedy chain by fewest
  steps, and a greedy growth of subsets. |C| ≤ 5P.
- **`_V(x)` (ex2.py:1034).** It is 0 for x ≤ 0, the linear interpolation of `V0` for 0 < x < H, and `V0[H]` for x ≥ H.
- **`_eval(Π, i, L)` (ex2.py:1044).** It returns (best, k⋆) over these options:
  - **Option 0 (RESET now):** value V(L − 5).
  - **Option k ≥ 1 (stop after the k-th remaining delivery, at step j_k):** value
    Q_k = Σ_{m≤k} (r̄_m + G·[step j_m is a goal step])·pf_m·wt_m + C_k, where
    - pf_m = Φ((L + ½ − μ_m)/σ_m), or [μ_m ≤ L] when σ_m = 0 (in the code: σ_m² ≤ 10⁻¹², and μ_m ≤ L + 10⁻⁹);
    - wt_m = sv_m + PSI·(1 − sv_m);
    - C_k = V(L − μ_k) if step j_k is a goal step, and C_k = V(L − μ_k − 5) otherwise.
- **The tolerance.** k⋆ is the first option that beats the running best by more than ε = 10⁻⁹, so ties go to the
  smaller k and to RESET, and best is the value of option k⋆. Every option value is ≤ best + ε: an option either
  replaced the running best, or was at most ε above it, and the running best only grows. In particular best ≥ V(L − 5),
  and k⋆ ≥ 1 implies best > V(L − 5) + ε.
- **`_compute_V0` (ex2.py:1023).** V0[0] = 0, and for L = 1..H, V0[L] = max(0, max_{c∈C} best(c, 0, L), V0[L − 1]).
- **Exact option values.** Write true(Π, i, L) for the largest option value (no tolerance). So
  true − ε ≤ best ≤ true.

In the first version, the goal reward was added only to the option that stops at the goal, and `V0` had no
max with V0[L − 1]. Now G stays in the running sum, so an option that continues past a goal in the middle of a plan
keeps it.

**Lemma E.2 (well defined).** V0[L] reads only V0[0..L−1] with non-zero weight.

*Proof.*

- **Step means.** Every step mean is ≥ 1 (1/s, 1/π or 1/q̂, with s, π, q̂ ≤ 1), so μ_k ≥ 1.
- **Floating point.** `_compute_V0` evaluates at i = 0, so μ_k = m[j_k + 1] is a floating-point sum of numbers each ≥ 1.0. Rounding is monotone, so this sum is ≥ 1.0 too.
- **Continuations.** V(L − μ_k) and V(L − μ_k − 5) read indices ≤ L − 1 with non-zero weight. If L − μ_k = L − 1 exactly, V0[L] gets weight 0.
- **RESET.** V(L − 5) reads indices ≤ L − 5. ∎

**Lemma E.3 (sign and monotonicity).** 0 ≤ V0[L] ≤ V0[L+1] for 0 ≤ L < H, in every case. Moreover:

1. every option value of `_eval(Π, i, L)` is non-decreasing in L, and so is true(Π, i, L);
2. if C ≠ ∅, then max_{c∈C} best(c, 0, L) ≥ V0[L] − ε for 1 ≤ L ≤ H;
3. with ε = 0, the max with V0[L − 1] never changes the value.

*Proof.*

- **Sign and order.** Both follow from the max with 0 and with V0[L − 1].
- **Item 1.** V is non-decreasing, because it interpolates a non-decreasing sequence. In every option, pf is non-decreasing in L, the rewards are ≥ 0 (§1.1), wt does not depend on L, and the continuation is V at a point that grows with L.
- **Item 2.** By induction, V0[L] = max(0, max over 1 ≤ x ≤ L and c ∈ C of best(c, 0, x)). For x ≤ L, best(c, 0, x) ≤ true(c, 0, x) ≤ true(c, 0, L) ≤ best(c, 0, L) + ε by item 1, and 0 ≤ V(L − 5) ≤ best(c, 0, L).
- **Item 3.** With ε = 0, best = true, which is non-decreasing in L by item 1. ∎

*Why the max is needed* (review finding 3). With ε > 0, best(c, 0, L) can be smaller than best(c, 0, L − 1) by up
to ε. At L − 1 a later option beats an earlier one by more than ε and is taken. At L the earlier option has grown, so
the later one no longer beats it by more than ε, and best falls back to the earlier option, whose value can be almost ε
below the later option's. My reproduction found a small problem with V0[8] = 1.0000000005
and V0[9] = 1.0. Without monotonicity, Lemma E.3's induction (and everything that uses it) fails.

**The deterministic case.** The problem is *deterministic* (case D) if s_t = 1 and d_t = 0 for every truck and
q_f = 1 for every ferry. Rewards may still be random. In case D:

- every attempt succeeds, because `rng.random() < 1` always holds and `< 0` never does;
- no ferry is aimed, and every step mean is 1, every variance is 0, and every sv is 1;
- so pf_m = [μ_m ≤ L], wt = 1, and V(x) = V0[x] for every integer x ≤ H (with V = 0 for x ≤ 0);
- the trajectory depends only on the controller's choices. The controller does not see the rewards, but its choices
  can depend on time (which plans a deadline allows). Everything below holds for every such outcome.

**Definition (cycle policies over C).**

- **A cycle.** A cycle is a pair (c, n) with c ∈ C and 0 ≤ n ≤ |c|. From S0, run the first n steps of c, then RESET, unless the n-th step was a goal step (then the state is already S0).
- **A cycle policy.** It chooses a cycle at every visit to S0, possibly depending on the steps left and on the history, until the steps run out. The horizon may cut off any cycle.
- **W_C(ℓ).** The supremum of the expected total reward of cycle policies from S0 with ℓ steps left. Set W_C(x) = 0 for x ≤ 0, and W_C ≡ 0 if C = ∅.
- **Well defined.** In case D every step of c is legal and leads to its predicted state (Theorem C.5), so cycles are well defined.

**Lemma E.5 (candidates reach the goal only at their end).** Every plan built from a key in which no truck carries a
package has no goal step except possibly its last step. This covers `_make_plan` and the concatenations in `_candidates`.
In particular it holds for every c ∈ C: C is built at K0, where every package lies at its start.

*Proof.*

- **A single `_make_plan`.** It stops at the goal step.
- **Non-targets stay out of trucks.** In a search with target set S, a non-target package never enters a truck: L and R are generated only for targets. So a search delivers only targets and packages that were already inside trucks when it started.
- **First segment.** If no package was inside a truck, a segment delivers exactly its targets, and it ends with every truck empty. In a concatenation, the first segment's targets are a strict subset of the packages still to be delivered by the whole plan, so its last step is not a goal step.
- **Later segments.** The next segment starts with all trucks empty, and the same argument applies. ∎

Lemma E.5 is used only for C. The controller itself may hold plans with a goal step in the middle (built by `_pick`
away from S0); Theorem E.6 does not need to exclude them.

**Theorem E.4 (V0 and the best cycle policy in case D).** In case D, W_C(ℓ) − ℓ·ε ≤ V0[ℓ] ≤ W_C(ℓ) for
0 ≤ ℓ ≤ H. With ε = 0, V0 = W_C.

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

*Step 3 (match with the code).* In case D, μ_k = n_k, pf_m = [n_m ≤ ℓ] and wt = 1. So the option values of
`_eval(c, 0, ℓ)` are exactly Q̃_k and W_C(ℓ − 5) with V0 in place of W_C. (By Lemma E.5 the G term appears only in the
option that stops at the goal, as in Q̃.)

*Step 4 (induction).* V0[0] = 0 = W_C(0). Suppose the claim holds below ℓ. If C = ∅, V0 ≡ 0 ≡ W_C. Otherwise:

- **Upper bound.** best(c, 0, ℓ) is one option value computed with V0 at points < ℓ. Since V0 ≤ W_C there, it is ≤ the same option with W_C, which is ≤ W_C(ℓ) by Step 2. Also V0[ℓ − 1] ≤ W_C(ℓ − 1) ≤ W_C(ℓ), and 0 ≤ W_C(ℓ).
- **Lower bound.** Every option with V0 is at least the same option with W_C minus (ℓ − 1)·ε, because its continuation is at a point x ≤ ℓ − 1 and V0[x] ≥ W_C(x) − x·ε. So V0[ℓ] ≥ max_c best(c, 0, ℓ) ≥ max_c true(c, 0, ℓ) − ε ≥ W_C(ℓ) − (ℓ − 1)·ε − ε.

Lemma E.2 makes the induction well founded. With ε = 0 both bounds are equal. ∎

**Theorem E.6 (in case D the controller earns at least V0[H] − (H+1)·ε).** Assume case D, (A-PY) and (A-EXC). Then
the controller's expected total reward is ≥ V0[H] − (H+1)·ε ≥ W_C(H) − (2H+1)·ε.

*Proof.*

- **Decisions.** Number the decisions t = 0, 1, …. Let L_t be the steps left at decision t, and R_t the expected reward collected before it.
- **The commitment Γ_t.**
  - If decision t returns RESET, Γ_t = V(L_t − 5).
  - If it returns step i of plan Π, Γ_t = best(Π, i, L_t), from the final `_eval` call (ex2.py:1185), and then k⋆ ≥ 1.
  - At the end of the run, Γ = 0.
- **Two claims.**
  - **(I)** Γ₀ ≥ V0[H] − ε.
  - **(II)** R_{t+1} + Γ_{t+1} ≥ R_t + Γ_t − ε for every t, where t+1 means "the end of the run" after the last decision.
- **Conclusion.** There are at most H decisions, since each uses at least 1 step. So R_end ≥ R₀ + Γ₀ − H·ε ≥ V0[H] − (H+1)·ε, since R₀ = 0. The second inequality of the theorem is Theorem E.4.
- **A failed constructor.** If the constructor failed, V0 is all zeros and the claim holds because rewards are ≥ 0. So assume it succeeded.

*Facts used.*

- **(F0)** At every decision, Γ ≥ V(L − 5), because option 0 is always among the options.
- **(F1)** In case D every action succeeds. By C.5 and C.7, after the controller returns step i, the next key is α_i and `pi` becomes i+1. By C.8 and (A-EXC) the fallback in `choose_next_action` never fires.
- **(F2) Cycle start.** Suppose `_start_cycle(L, keep)` runs at a decision with key K0 and L steps left. Let M_keep be the largest value of an option k ≥ 1 of keep (−∞ if keep is `None` or has no delivery left). Then Γ ≥ max(V0[L], M_keep) − ε.
  - *Some option (a candidate at index 0, or keep) has k⋆ ≥ 1.* `_start_cycle` takes the largest best among those. An option with k⋆ = 0 has best = V(L − 5), which is smaller. So the picked value is ≥ best(c, 0, L) for every c ∈ C and ≥ best(keep). The re-pick block is skipped at K0, and the final `_eval` returns the same (best, k⋆ ≥ 1), so Γ is the picked value. Finally max_c best(c, 0, L) ≥ V0[L] − ε by E.3(2), and best(keep) ≥ M_keep − ε by E.1.
  - *No option has k⋆ ≥ 1.* Then `plan` is `None` and `_replan` runs. It ends with RESET (Γ = V(L − 5)) or with a plan whose k⋆ ≥ 1 (Γ > V(L − 5)). Here every candidate has best = V(L − 5), so V(L − 5) ≥ V0[L] − ε by E.3(2) (if C = ∅, V0 ≡ 0), and best(keep) = V(L − 5) ≥ M_keep − ε.
- **(F3) One step.** Let (best, k⋆) = eval(Π, i, L) with k⋆ ≥ 1 and L ≥ 1, and suppose step i is not a goal step. Let r = r̄_p if step i delivers p, and r = 0 otherwise. Then best(Π, i+1, L−1) ≥ best − r − ε. When i+1 = |Π|, only option 0 is left, and its value is V(L − 6).
  - *The terms match after one step.* In case D, μ_m measured from i+1 equals μ_m measured from i, minus 1. So L − 1 − μ_m(i+1) = L − μ_m(i), and every pf, G and continuation term at (i+1, L−1) equals the matching term at (i, L).
  - *If step i is not a delivery,* the options k ≥ 1 at the two points are the same, with the same values.
  - *If step i is a delivery,* it is option 1 at (i, L), with value r + V(L − 6), which is r plus option 0 at (i+1, L−1). Option k ≥ 2 at (i, L) matches option k−1 at (i+1, L−1), whose value is Q_k − r.
  - *So* every option k ≥ 1 at (i, L) has a counterpart at (i+1, L−1) whose value is smaller by r. Since best is the value of option k⋆ ≥ 1, true(Π, i+1, L−1) ≥ best − r, and best(Π, i+1, L−1) ≥ true − ε.

*Proof of (I).* The first decision is at S0 with `plan = None` and L = H, so (I) is (F2) with keep = `None`.

*Proof of (II), by the kind of decision t.*

- **Case 1: decision t returned RESET.**
  - If L_t ≤ 5, the run ends, Γ_t = 0, and there is nothing to prove.
  - Otherwise every RESET path sets `plan = None`, the next state is S0, and L_{t+1} = L_t − 5.
  - By (F2), Γ_{t+1} ≥ V0[L_t − 5] − ε = Γ_t − ε, and R_{t+1} = R_t.
- **Case 2: decision t returned a goal step i of Π (anywhere in Π).** Let r = r̄_p for the package it delivers.
  - Option 1 at (i, L_t) has value r + G + V(L_t − 1). Option k ≥ 2 has value r + G plus option k−1 of the rest of Π at (i+1, L_t − 1), by the matching of (F3). So Γ_t ≤ r + G + max(V0[L_t − 1], M), where M is the largest value of an option k ≥ 1 of (Π, i+1) at L_t − 1.
  - If L_t = 1, every later delivery has pf = 0 and every continuation is 0, so Γ_t = r + G, and the run ends with R_end = R_t + r + G.
  - Otherwise the next key is K0 and `goal_done` is set, so `_start_cycle(L_t − 1, keep)` runs with keep = (Π, i+1) when i+1 < |Π|. By (F2), Γ_{t+1} ≥ max(V0[L_t − 1], M) − ε, and R_{t+1} = R_t + r + G.
- **Case 3: decision t returned the last step of Π, which is not a goal step.** By C.5(4) it is a delivery, so Γ_t = r̄ + V(L_t − 6).
  - At t+1 the key is not K0: the delivered package has π = −1, but in K0 it is lying.
  - The plan is finished and not `full`. If V(L_t − 6) > 0, the controller returns RESET (ex2.py:1156–1160), so Γ_{t+1} = V(L_t − 6).
  - Otherwise `_replan` runs. Every later branch ends with some Γ_{t+1} ≥ V(L_{t+1} − 5) = V(L_t − 6) by (F0).
  - Either way R_{t+1} + Γ_{t+1} ≥ R_t + r̄ + V(L_t − 6) = R_t + Γ_t.
  - If L_t = 1, Γ_t = r̄ and the run ends with R_end = R_t + r̄.
- **Case 4: decision t returned a step i that is not the last step of Π and not a goal step.**
  - At t+1, `pi` = i+1 and `goal_done` is false. `_start_cycle` is not called even if the key is K0, because `pi` ≠ 0 and `pi` < |Π|.
  - The re-pick block either keeps Π or replaces it with a plan whose `_eval` value is larger by more than 10⁻⁶.
  - Γ_{t+1} is the value of the final `_eval`, also when it chooses RESET.
  - So Γ_{t+1} ≥ best(Π, i+1, L_t − 1) ≥ Γ_t − r − ε by (F3), and R_{t+1} = R_t + r.
  - If L_t = 1, every option at (i, 1) collects at most r, so Γ_t ≤ r = R_end − R_t. ∎

*What changed.* The first version proved E.6 only for plans with no goal step before their last step (its hypothesis
(H1)), and with ε = 0. Two code changes remove (H1): G now stays in `_eval`'s running sum, and after a goal step the
controller chooses the next cycle again, with the rest of the current plan as one option (Case 2).

**Corollary E.7.** In case D, under the assumptions of E.6, the controller does at least as well as every cycle policy
over C, up to (2H+1)·ε. The controller is not limited to cycle policies:

- `_replan`, `_pick` and the re-pick add other options;
- the controller accepts such an option only when its `_eval` value is larger;
- in case D, this value is exact: it is the expected reward of "follow this plan up to its k⋆-th remaining delivery, RESET unless that was the goal, then play as the table V0 assumes".

**E.8 Exact facts about the true MDP that hold in every case** (the design rests on these):

1. **Renewal.** After RESET or a goal, the state is exactly S0 (engine:312–317). So the optimal value at S0 depends only on the steps left: V*(S0, L) =: V*₀(L).
2. **RESET is always available.** So V*(S, L) ≥ V*₀(L − 5) for every state S. The controller compares an estimate of the value of continuing with V(L − 5), an estimate of V*₀(L − 5).
3. **Monotonicity.** V*₀ is non-decreasing, because rewards are ≥ 0.

Nothing more is claimed for the stochastic case. There, V0 estimates the value of the best cycle policy over C, with
the approximations of F.3.

---

## Part F. What is not proved

### F.1 Planner (affects plan quality only; plans are still sound by Part C)

1. **Determinization.** Each random action is replaced by its expected number of attempts (Part D), plus a penalty of KAPPA·d/π per DRIVE or BOARD for the chance of death (`cdrive`, ex2.py:155). A cheapest plan in this deterministic model is not an optimal policy of the MDP in general.
2. **Weighted A\*.** The search uses weights > 1 and is guided by h = hand + mx′ + BETA·(sm′ − mx′) (ex2.py:391–448). Here mx′ and sm′ are the largest and the sum of per-package travel terms in which a truck aboard a ferry is charged as if it stood at the ferry's port. The BETA term can count travel that packages share, and the aboard terms can be too high or too low, so h is not admissible. No bound on plan cost relative to the optimum is claimed.
   - *Why the guide is not the exact bound.* Using the exact aboard rows of Lemma F.1 in the guide as well made the weighted search find a worse plan on one of my test maps (a full plan of 67.0 expected steps instead of 63.2, which cost one goal in a run of 200 steps). The guide only steers the search, so it was kept as before.
3. **Pruning against the best plan so far** uses hlow = hand + mx, the second value of `h`, with exact aboard rows (`g2 + hlow >= ub`, ex2.py:671). In the anytime loop, ub is the best cost found so far minus 10⁻⁶ (ex2.py:762), so a later search must find a strictly cheaper plan; without the margin, a later search could stop at the same plan, summed in another order. Lemma F.1 shows that the pruning loses no plan cheaper than ub when all live trucks of the search have equal `cact` and `cdrive`. With different trucks, a hand-over to a cheaper truck can beat every single-truck route, so the pruning is then heuristic.
4. **Search-space restrictions.** Completeness is not claimed for any of these:
   - the focus rule;
   - purposeful drive destinations only;
   - hand-over unloads only at ports and road junctions, or by trucks that cannot drive;
   - empty sails only toward components with a live standing truck;
   - dominance among identical ferries;
   - the node cap and the deadlines.
   If these remove every plan, `plan` returns `None`, and those packages are not served. This loses reward but is never unsafe.
5. **Component order.** Components are planned one after another, ordered by reward per cost.

**Aboard rows.** For truck t with travel matrix D_t (`DT[t]`, or `DT0[t]` without the death penalty), the row of t
in a node is (`row`, ex2.py:238):

- D_t[l] if t stands at l;
- if t is aboard ferry f at port a: row_t[x] = min( cact_t + D_t[a][x], min over b ∈ P_f ∖ {a} of csail_f + cact_t + D_t[b][x] ),
  with `mact` in place of `cact` for `DT0`. The truck may disembark where it is, or sail first; it does not board again.

The first version used D_t from the ferry's port. That charges a BOARD (and its death penalty) the truck does not
need, so hlow was not a lower bound for a truck already aboard (review finding 1).

**Lemma F.1 (when hlow is admissible).** Suppose every truck in `live` has the same `cact` = c_a and `cdrive` = c_d,
so they share one matrix D. Then, for every node s, hlow(s) is at most the cheapest cost, in the search graph, of
delivering every target from s.

*Proof.* Consider any path from s that delivers every target, and split its cost into primitive steps (Lemma C.2).

- **The `hand` part.** Each undelivered target p needs one UNLOAD at its goal (cost c_a). If p is not in a live truck, it also needs a LOAD or RESCUE first (c_a; `hl[p]` = 2·c_a). These steps are different for different packages. They account for `hand`.
- **The journey of the max package.** Take the target p* that attains mx. Its moves after s are made inside trucks, possibly several in turn. A road edge costs c_d. A crossing needs a BOARD by the truck that carries p* (c_d), at least one SAIL (csail_f) and a DISEMBARK (c_a), so it costs at least the ferry edge of D; the one exception is a truck that is already aboard at s, whose first crossing needs no BOARD, which the aboard row accounts for. By the triangle inequality of D (and row_t[y] + D[y][z] ≥ row_t[z], because each term of the row is a constant plus D[b][·]), the journey from p*'s position costs at least the term of `h`:
  - if p* is in a live truck t: row_t[g_{p*}]. If that is ∞ and t stands at y, the term uses min over carriers t2 ≠ t of row_{t2}[y] + D[y][g]; with equal trucks, D[y][g] = row_t[g] = ∞ too, so `h` returns ∞ only when no completion exists;
  - otherwise p* lies at x (or in a dead truck at x), and the first truck that takes it must first reach x: its moves before that cost ≥ its row to x. Then the journey from x costs ≥ D[x][g_{p*}].
- **No double counting.** The approach moves and the carrying moves are different steps (before and after the pick-up), and none of them is a LOAD, UNLOAD or RESCUE. ∎

So the pruning `g2 + hlow >= ub` never removes a node from which a plan cheaper than ub could be reached, when the
trucks are equal. This is what failed in the reviewer's example (finding 7): a road 0–2–3–4–1 (6 steps with LOAD and
UNLOAD) against a ferry {0, 1} (5 steps), with H = 5. After LOAD and BOARD (cost 2), the old hlow was 4 instead of 3,
so 2 + 4 ≥ 6 pruned the ferry route, and the only plan found took 6 > H steps. The controller earned 0; it now earns
the optimum 1.

**Lemma F.2 (`lower_bound` and the replan skip test).** `lower_bound(key, tgt)` (ex2.py:679) returns (lb_all, lb_one)
computed like hlow, but with `DT0`, `mact` and aboard rows without the death penalty, over all alive trucks, and with
lb_one = min over p of (handling of p + journey term of p). Suppose all alive trucks with finite `mact` have the same
(`mdrive`, `mact`). This holds in case D, where every truck has mdrive = mact = 1. Take any plan built from `key`, and
measure stored means from its start (the prefix sums m of D.5). Then:

1. if the plan delivers every package of tgt, the stored mean up to the step that delivers the last of them is ≥ lb_all;
2. the stored mean up to its first delivery of a package of tgt is ≥ lb_one.

*Proof.* As for Lemma F.1, with step means instead of costs: DRIVE and BOARD have mean `mdrive`, SAIL `csail`, the other
actions `mact`. Every plan step is one of these primitive steps (Lemma C.2), and a plan's mean is their sum (D.5). The handling of a package (its UNLOAD, and its LOAD or RESCUE) and the journey of the package with the
largest term are distinct steps, which gives item 1. The first package delivered needs at least its own handling and
journey, which gives item 2. ∎

**Corollary F.2 (the skip test loses nothing, under the condition of F.2).** `_replan` (ex2.py:1237–1244) skips planning when

ub = Σ_{p∈feas} r̄_p + max( V(L − lb_one − 5), [allp]·(G + V(L − lb_all)) ) ≤ V(L − 5),

where allp says that every undelivered package is in `feas`. Under the condition of Lemma F.2, in every case
(stochastic or not), every option of every plan that `_pick` could build here, if it stops at or before the plan's first
goal step, has an `_eval` value ≤ ub. So no such option would beat RESET by more than ε, and `_pick` would have
returned no plan with k⋆ ≥ 1 on their account.

*Proof.*

- **Rewards.** A plan from here delivers only targets (⊆ `feas`) and packages already inside live trucks that can reach their goal; those are in `feas` too, because `feasible` uses the same rows. Each is delivered at most once before the first goal step, and pf·wt ≤ 1. So the reward part is ≤ Σ_{feas} r̄.
- **A non-goal stop.** It stops after at least one delivery, at μ_k ≥ μ_1 ≥ lb_one, so its continuation is V(L − μ_k − 5) ≤ V(L − lb_one − 5).
- **A goal stop.** It needs every undelivered package delivered, so allp holds and μ ≥ lb_all. Its value adds G·pf·wt ≤ G and V(L − μ) ≤ V(L − lb_all). ∎

Options that continue past a goal step in the middle of a plan are not covered: after the goal the plan continues from
S0 with a suffix that need not be in C, and V0 does not bound its value. With different trucks the test is a heuristic.

### F.3 Value estimates in the stochastic case

1. **Normal approximation.** Φ approximates P(T ≤ L) by a normal law with continuity correction. The exact law is a sum of independent geometric variables.
2. **PSI = 0.5.** A delivery that a death would prevent keeps half its value. This is meant to model recovery by replanning with other trucks; it is not derived.
3. **Continuation at the mean.** The continuation is V(L − μ − 5) at the mean duration, not E[V(L − T − 5)], and it is not weighted by survival. V0 need not be concave, so no sign of this error is claimed.
4. **After a death.** The true continuation after a death (fewer trucks until the next RESET) is only captured through PSI.
5. **The candidate set C** is a heuristic choice. Choosing which packages to deliver before a RESET is like a knapsack problem, and C contains only some subsets and orders: the full plan, single packages, "p first, then the rest", greedy orders by reward per step and by fewest steps, and a greedy growth of subsets. There is no guarantee that C contains the best one, even in case D. Example from the review (finding 8): three separate parts A, B and C with (steps, reward) = (4, 4), (4, 4) and (5, 6), and H = 8. A and B together are worth 8, but every candidate of the first version took C (6). The fewest-steps order now finds A then B; other examples can still defeat both greedy orders.
6. **Other rules.** The re-pick threshold 0.8, the skip test with different trucks (F.2), and the feasibility filter (F.4 (b)).
7. **Time constants.** SAFETY = 0.45, the 0.35 share for the constructor, and the `_pick` budget of 0.2·left capped at 1.5 s.

### F.4 Status of every gap found so far

The first version listed five gaps of its own, (a) to (e). A review of that version found nine problems, R1 to R9.
Each was reproduced with a small problem before anything was changed (my own script, not the course checker). None of
them affected safety (S1).

| # | Problem | Status now |
|---|---|---|
| (a) | The replan skip test was not an upper bound on every option. | **Fixed.** New test, lossless under the condition of Lemma F.2 for options up to the first goal step (Cor. F.2). |
| (b) | `feasible` could wrongly drop packages: one inside a truck that cannot drive, and packages that need a ferry with q = 0 and ≥ 3 ports. | **Fixed for both.** A package in a truck that cannot reach its goal counts if another truck can take it on from where that truck stands, and such a truck may unload anywhere. Aiming gives the ferry q̂ = 1/(m−1). **Still open:** a truck that is aboard a ferry and cannot reach the goal from any of its ports; its package is not considered for a hand-over. |
| (c) | A goal in the middle of a plan did not start a new cycle, and E.6 needed (H1). | **Fixed.** G stays in `_eval`'s sum, and a goal step starts a new cycle choice with the rest of the plan as one option. E.6 no longer needs (H1). |
| (d) | `lower_bound` included the death penalty KAPPA. | **Fixed.** It uses `DT0`, without the penalty. |
| (e) | The total time is not a hard guarantee. | **Unchanged** (it depends on the machine). Part B now lists every piece of unbudgeted work. |
| R1 | hlow was not a lower bound for a truck already aboard a ferry. | **Fixed** with aboard rows (Lemma F.1). |
| R2 | Canonical merging could merge nodes with different costs, because forced unloads went by package index. | **Fixed.** The order is now the same inside a class (Lemma C.3). |
| R3 | `V0` was not monotone, because of the tolerance ε. | **Fixed.** V0[L] is at least V0[L−1] by construction (Lemma E.3). |
| R4 | D.5 described the stored statistics wrongly. | **Fixed in the text** (D.5). |
| R5 | C.7 said a failed action is retried, which is not always so. | **Fixed in the text** (C.7). The behaviour (RESET when the plan can no longer pay off) is intended. |
| R6 | Part B overstated the bounds: checks per 128 expansions skipped closed pops, only `gbest` was capped, and model construction and `V0` were outside the budget. | **Fixed.** Checks per 128 pops, caps on all four structures, and the unbudgeted work is listed (B.3–B.5). |
| R7 | A deterministic ferry shortcut earned 0 instead of 1. | **Fixed** (it was caused by R1, see after Lemma F.1). |
| R8 | The candidates missed a better subset (A + B). | **Partly fixed.** The fewest-steps order finds this case; the candidate set stays heuristic (F.3 item 5). |
| R9 | A ferry with low q and ≥ 3 ports should aim at a third port. | **Implemented.** Proved optimal per trip (Lemma D.4). In the reviewer's example (ports {0, 1, 2}, q = 0.01, H = 5), the mean reward went from 0.0075 to about 0.49 over 400 seeds. |

### F.5 Tuned constants

None of these is derived. They were chosen with test runs on my own problems built from the Assignment 1 maps.

| Constant | Value | Used for |
|---|---|---|
| KAPPA | 4.0 | death penalty in plan costs |
| BETA | 0.35 | the heuristic's share of the other packages' travel |
| PSI | 0.5 | value kept from a delivery that a death would stop |
| SAFETY | 0.45 | share of the time limit the controller allows itself |
| MAX_NODES | 250,000 | canonical nodes per search; heap, `par` and `hcache` get 3·MAX_NODES |
| check interval | 128 pops | how often a search checks its limits |
| weights | (2.0, 1.3, 1.1) for the constructor's full plan; (2.0, 1.5) otherwise; fallback (5, 20) | anytime search |
| re-pick threshold | P(finish) < 0.8 | end-of-horizon re-pick |
| `_pick` budget | min(1.5 s, 0.2·left), only if left ≥ 0.5 s | searches during the run |

---

## Part G. Empirical checks (evidence, not proof)

These checks use my own tools: problems built from the Assignment 1 maps and random problems, run in-process against
`ext_logistics.py`. They do not use the course checker.

All numbers are for the code in this commit unless marked otherwise.

1. **Lemma A.4.** On 2,440 states, `_legal(S)` was compared with two references:
   - the course's `ex2_random.legal_actions`;
   - the set of every syntactically valid action over the problem's IDs that `ext_logistics.step` accepts.

   The states came from random problems, played with a mix of the controller's own actions and random legal actions. There were 0 mismatches.
2. **Theorem C.5, Lemma C.6 and Lemma E.5.** On the 402 problems of item 3, every candidate plan in C was checked. Each starts at K0, each step's `before` equals the previous step's `after`, every step changes the key, the last step is a delivery, and no goal step comes before the last step. Defects: 0.
3. **Theorem E.6.** 402 problems were made deterministic (s = 1, d = 0, q = 1) with one reward per package, so a run's reward equals its expectation. They were the 17 Assignment 1 maps × 3 reward types × H ∈ {30, 100}, plus 300 random problems. Runs with reward below V0[H] − 10⁻⁶: 0. The smallest slack was 0, so in some runs the bound is reached exactly.
4. **Fuzzing.** 1,800 random odd problems (zero probabilities, dead-end maps, tiny horizons, heavy packages, ferries with many ports) produced 0 illegal actions, 0 exceptions and 0 fallback RESETs. The slowest run used 30% of its time limit while sharing 4 cores with other test runs. Timed again with fewer runs in parallel, the slowest was 29%: a random problem with 21 locations, 4 trucks, 7 packages, 4 ferries and H = 50, which took 13.1 s of its 45 s, 7.1 s of them in the constructor.
5. **The review's counterexamples** (my script `repro.py`, small problems built for each finding):

   | Finding | First version | This version |
   |---|---|---|
   | R1: an aboard truck, search cost vs. `lower_bound` | cost 3, bound 4 (not a lower bound) | cost 3, bound 3 |
   | R2: states A and B of C.3 | costs 1 and 2 | both 1 |
   | R3: 400 small problems with tiny rewards | V0[8] = 1.0000000005 > V0[9] = 1.0 | V0 monotone in all |
   | R5: H = 3, the first LOAD fails | RESET with 2 steps left | the same (intended) |
   | R7: ferry shortcut, H = 5 | reward 0 | reward 1 (optimal) |
   | R8: parts A, B, C, H = 8 | V0[8] = 6, reward 6 | V0[8] = 8, reward 8 (optimal) |
   | R9: ports {0, 1, 2}, q = 0.01, H = 5, 400 seeds | mean reward 0.0075 | 0.485 (exact value of aiming: 0.495) |

6. **Overall reward.** The 60 problem combinations of `BASELINE.md`, built from the Assignment 1 maps with my own probabilities and rewards, 6 seeds each. Against the first version: geometric-mean ratio 1.00, 5 problems better and 6 worse by more than 3%. I reran the 5 problems with the largest losses with 16 to 40 seeds; all were within noise (from −2.5% to +5.6%). These problems have ferry success ≥ 0.5, so aiming never triggers in them. The slowest run used 24.7% of its time limit. These runs were made just before a one-line fix of a cache key in `row` that only matters when two trucks have s = 0.2 and different d; no truck in these problems has s = 0.2.
7. **Exact value iteration** on the smallest map (p1, 76,500 states, 18 variants) showed 91–100% of the optimal expected reward. This was measured on the first version and not rerun.

---

## Appendix. Notation and code

| Here | Code |
|---|---|
| κ(S), K0 | `_Model.key_of`, `Controller.K0` |
| τ, ρ, π, α | the key's parts: truck codes, ferry ports, package codes, alive flags |
| Legal(S) | `Controller._legal` |
| s = (φ, τ, ρ, π) | search node; φ = `s[0]` (focus) |
| `live`, `act_ferries` | trucks and ferries a search may use |
| q̂_f, aimed | `aim[f]`, `csail[f]` = 1/q̂_f, `sail_action` |
| DT, DT0 | `_Model.DT` (with the death penalty) and `_Model.DT0` (without), per-truck travel costs over roads and ferry edges |
| row_t | `_Model.row`, `_Model.trow`: travel costs of a truck from where it is, also when aboard |
| h, hlow | the two values returned by `h(s)` in `search`: the guide, and the pruning bound |
| lb_all, lb_one | `_Model.lower_bound` |
| β_i, α_i | `_Step.before`, `_Step.after` |
| m, v, ls | `_Plan.m`, `_Plan.v`, `_Plan.ls` (prefix sums of mean, variance, log survival) |
| best, k⋆ | `_eval`'s return values |
| V, V0 | `Controller._V`, `Controller.V0` |
| C | `Controller.cands` |
