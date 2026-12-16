# Correctness of the Assignment 2 controller

This document proves the properties of the controller in `ai-ex2/ex2.py` that can be proved, states the
assumptions each proof uses, and lists separately everything that is a heuristic or an approximation.
The engine it is checked against is `ai-ex2/ext_logistics.py`.

Line numbers such as `ex2.py:1929` refer to the version of `ex2.py` in the same commit as this file.
Line numbers such as `engine:309` refer to `ext_logistics.py`.

How to read it:

- Section 0 lists every claim and its status (proved, exact, proved only in a special case, heuristic).
- Sections 0.1 to 0.19 record the reviews and changes. Measurements in earlier entries apply to those revisions.
- Section 1 fixes the model and the assumptions.
- Parts A to E are the proofs.
- Part F lists what is not proved: heuristics, approximations, and the status of every gap found so far.
- Part G lists empirical checks. They are evidence, not proof.

---

## 0. Claims and their status

| # | Claim | Status | Where |
|---|---|---|---|
| S1 | Every value returned by `choose_next_action` is a legal action in the state it was given. | **Proved** (assumptions A-ID, A-PY; the constructor's first fixed-size assignments must not run out of memory) | Thm A.5 |
| S2 | Every method call terminates. A search checks its limits every 128 heap pops, so it stops at most 128 pops after its deadline, and each of its four stored structures has a fixed cap. | **Proved** | Part B |
| S3 | A whole run stays inside the time limit 0.5·H + 20 s. | **Not provable** (depends on machine speed). Search time is bounded relative to the clock; model construction, the value table and the per-decision work are not budgeted, and are listed. | B.5, G |
| S4 | Every plan is executable: each step is legal in the state the plan predicts, and one outcome of positive probability (its *success*) leads to the next predicted state. | **Proved** | Thm C.5 |
| S5 | At a covered state the controller takes the graph's action and clears plan tracking. Otherwise its plan follower checks the current key and updates or replaces the plan. Both choose legal actions before the final membership check. | **Proved** | C.7–C.9 |
| S6 | The mean and survival probability stored with a plan, and the law of its failures that it computes (D.7), are exact for the attempt-count sum T of D.5, defined for a virtual run that keeps following the plan with no horizon. T is independent of survival. In the real run, with L steps left and the same keep-following rule, the plan's step j is completed iff no truck dies and T ≤ L, and then exactly at time T. The stored numbers are not the moments of "time until completion or death", and they do not describe the controller's own run, which may RESET or switch plans. | **Proved in exact arithmetic** (A-FP). In floating point a difference of prefix sums can lose small terms after a huge one; the code then sums the steps directly, which is argued to be accurate, not proved (D.5). The law has no cancellation (D.7). | Thm D.5, Lemma D.7 |
| S7 | Aiming a ferry at a third port when (1 − q)/(\|P_f\| − 1) > q minimizes the expected number of SAIL attempts to reach a port the ferry is not at, among all ways of choosing SAIL targets. A ferry whose best success chance is 0 (or below 10⁻¹²) is not used by plans. The statement is about a hypothetical rule that keeps sailing until the ferry arrives; the controller itself may stop earlier. | **Proved** | Lemma D.4 |
| S8 | The value table `V0` is well defined, non-negative and non-decreasing. | **Proved** (non-decreasing is now enforced by the code) | Lemmas E.2, E.3 |
| S9 | Deterministic case (every s = 1, d = 0, q = 1): W_C(ℓ) − ℓ·ε ≤ `V0[ℓ]` ≤ W_C(ℓ), where W_C is the best expected reward of a "cycle policy" over the candidate plans and ε = 10⁻⁹·2⁻ᵏ is the tie tolerance (10⁻⁹ in the problem's units, §1.1). | **Proved** in exact arithmetic (assumption A-FP) | Thm E.4 |
| S10 | Deterministic case: the controller's expected reward is at least `V0[H]` − (H+1)·ε. | **Proved** (assumptions A-EXC, A-FP). The first version needed a hypothesis (H1); this one does not. | Thm E.6 |
| S11 | Stochastic estimates in the cycle planner | **Approximation.** The failure law is exact under A-FP. For a fixed law each option value is non-decreasing in the horizon, including in floating point. Under A-RNG and A-FP the delivery and goal rewards credited to an option are bounded by those of recovery policy ψ. The controller can use a different recovery route. Its own return has no such guarantee. Goal completions use the distribution of their charged completion turns. Goal options compare waiting with a fixed RESET deadline. Partial stops use the nominal mean. | D.6–D.8, E.1–E.3, F.3 |
| S12 | Merging search nodes by canonical form never merges two nodes with different cheapest remaining costs. | **Proved** (the first version's claim was false; the proof now uses forced unload chains, because unloads go by reward; see C.3) | Lemma C.3 |
| S13 | For any mix of trucks: the pruning bound `hlow` and the bounds of `lower_bound` are true lower bounds, and the replan skip test never skips an option that has at least one delivery, stops at or before the plan's first goal step, and beats RESET. | **Proved in exact arithmetic** (A-FP). The second version proved it only for equal trucks, and the code was wrong for mixed trucks (0.2). In floating point the skip test keeps a margin of 10⁻⁹ relative to the largest value involved; that this margin covers the rounding is argued, not proved (F.2). | Lemmas F.1, F.2, Cor. F.2 |
| S14 | The plans have minimal cost, and the candidate set contains the best subset of packages. | **Not claimed.** Weighted A\* with an inadmissible heuristic, search restrictions, and a heuristic candidate set. | F.1, F.3 |
| S15 | For a fixed route graph, the backward recurrence maximizes expected stored reward over its actions, with RESET as the only action at unexpanded endpoints. | **Proved** under A-RNG and A-FP. The search selects a limited set of actions and the controller can replan outside it. | E.9 |
| S16 | A local table prices a return to the initial state using the original graph. A new local route is selected only when it strictly beats an immediate RESET under that comparison. | **Proved** under A-RNG and A-FP for the two fixed tables. Actual returns also depend on subsequent decisions. | E.10 |

Safety (S1) uses only Section 1 and Part A. Parts B to E are about time and reward, not legality.

### 0.1 Changes after the first review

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

### 0.2 Changes after the second review

A second review of the previous version (commit 091accd) found four code problems and six places where the text
claimed too much. All four code problems were reproduced with small problems before anything was changed (my script
`repro2.py`, not the course checker). Their status is in F.4. In short:

- **A delivery that cannot fit got positive probability.** The normal approximation gave a delivery that needs 5
  plan steps, with 4 steps left, probability 0.14, so the controller chose it (reward 10) over a sure delivery
  (reward 1) and earned 0. Now a delivery that needs more plan steps than the steps left gets probability 0, in
  `_eval` and in the re-pick test (D.6).
- **`hlow` and `lower_bound` were not lower bounds when trucks differ.** A package in a slow truck can be handed to a
  fast one; the old bounds charged the whole journey at the slow truck's costs (bound 12, real cost 9), so the search
  could prune, and the replan skip test did skip, a plan worth 12. Both bounds now charge every move of a package the least
  that any live truck pays for it, and are proved for every mix of trucks (Lemmas F.1, F.2).
- **The order of forced unloads lost reward.** Unloads went by package class, so a cheap package could be unloaded
  before a valuable one when the horizon cut the plan short (18 instead of 20). They now go by reward (targets first,
  then higher mean reward). Canonical merging stays exact, with a new proof through forced unload chains (Lemma C.3).
- **Delivered packages stayed in later targets.** A plan that delivered a package on the way left it among the targets
  of the next part, and `plan` then grouped it by `ucomp[-1]`. Delivered packages are now dropped (C.4, C.5).
- **Text fixes.** C.2 holds only for successors of finite cost; D.4 and D.5 now define the virtual "keep following
  the plan" run they describe, without a horizon; (A-EXC) now covers all of `choose_next_action` and the constructor;
  Part E now states that it assumes exact arithmetic (A-FP); and δ in Part B now includes all the work between
  clock checks.

### 0.3 Changes after the third review

A third review of the previous version (commit d93d876) found three code problems and four places where the text was
wrong or incomplete. I checked each code problem with a small problem of my own (my script `repro3.py`; none of the
problems is built from the Assignment 1 maps) before changing anything. Their status is in F.4. In short:

- **A failure could lead to a needless RESET.** The end-of-horizon re-pick ran only once per plan. In the reviewer's
  example (H = 6, a 6-step delivery worth 10 over a ferry with q = 0.5, and an independent 3-step delivery worth 1), a
  failed SAIL left 3 steps, the first plan could no longer deliver, and the controller reset instead of delivering the
  other package: mean reward 4.98 over 2,000 runs, against 5.5 for switching. The plan is now checked again after
  every failed attempt, and the controller picks again when the plan's outlook got worse: it is now worth less than a
  RESET, it has just become unlikely to finish, its best option stops at an earlier delivery, or it lost more than 10%
  of its value since the last pick (F.3 item 6). The mean reward is now 5.48. Picking again at every failure would
  also fix it, but made some long runs up to 2.4 times slower.
- **The skip test could lose an option to rounding.** With a reward of 2⁵³, `_replan` and `_eval` add the same
  numbers in different orders, and the skip test rounded a better option down to the RESET value. The test now skips
  only when its bound is below the RESET value by a margin (F.2), and (A-FP) now names every result that assumes exact
  arithmetic.
- **A tiny success probability disabled the controller.** For s = 10⁻²⁰⁰, s·s underflows to 0 and the variance
  divided by zero, so the constructor failed and the controller only reset. Success probabilities below
  PMIN = 10⁻¹² are now planned as 0 (Part D, after D.2; F.1 item 1).
- **Text fixes.** δ in Part B is now the longest stretch between two clock readings, and the deadline bounds are
  recounted with it; C.4 excludes RESET and the reset that follows the last delivery; D.4 states its boundary
  conditions; Cor. F.2 is about options with at least one delivery.

### 0.4 Changes after the fourth review

A fourth review of the previous version (commit 19c8485) found one logic problem, two places where the proof claimed
too much, and one large scoring improvement. I reproduced each with a small problem of my own (`repro4.py`; none is
built from the Assignment 1 maps) before changing anything. Their status is in F.4. In short:

- **A ferry drift hid the failure from the re-pick.** The drift patch builds a new plan object, and the re-pick took
  it for a new plan. It now carries the re-pick state over. With the exact probabilities below, the reviewer's
  example no longer crossed the third version's 10% trigger either, so a check after a failure now always picks
  again, and switches when the best candidate is worth more than 3% more (F.3 item 6). Both versions of the example
  now switch to the better delivery.
- **Remaining variances could vanish.** A difference of prefix sums loses the small terms after a huge one (a SAIL
  with q = 2⁻³⁰). `_Plan.mv` now sums directly in that case, and D.5 states that its claims are in exact arithmetic.
- **PMIN in the proof.** The planned probabilities s̃, q̃ now have their own notation, and the cost of the cutoff has a
  qualified bound instead of "nothing useful is lost" (note after D.2).
- **Exact chance with few spare steps.** With at most 8 spare steps, the chance that a delivery is in time is now
  computed exactly (new Lemma D.7) instead of by the normal approximation. In the reviewer's H = 5 example the
  controller now takes the sure delivery and earns 1 instead of 0.075.

### 0.5 Changes after the fifth review

A fifth review of the previous version (commit b687650) found two problems in decisions, two in the time
accounting, and two places where the proof claimed too much. I reproduced the first two with small problems of my own
(`repro5.py`), and the time problems with synthetic plans and slowed-down candidate builds (`mvcost.py`,
`budget.py`); none is built from the Assignment 1 maps. Their status is in F.4. In short:

- **More time could lower the estimated chance.** With 8 spare steps the chance was exact, with 9 it came from the
  normal approximation, which can be lower (61.3% then 52.1% for a ferry with q = 0.1). So Lemma E.3 item 1 was false
  in the stochastic case, and the controller took a sure 56 over a delivery worth 65.1 in expectation. Beyond 8 spare
  steps the chance now comes from a negative binomial with the same mean and variance (exact for one geometric step,
  and for equal steps), and never below the exact chance with 8 spare steps. It is non-decreasing in the steps left
  (Lemma D.6), even in floating point, and E.3 holds again. The largest error I measured fell from 0.13 to 0.04.
- **A failed first SAIL with a drift skipped the re-pick.** The re-pick learned of failures from its own history,
  which is empty at the first action of a cycle. The plan follower now records every failed attempt directly (the key
  did not change, or the ferry drifted), and the re-pick runs after each one. A failure at K0 in the middle of a plan
  now starts a new cycle choice too.
- **Quadratic work in `_eval`.** When a direct re-sum was needed, `_eval` re-summed the whole prefix for each
  delivery. It now sums the moments between consecutive deliveries, so each step is re-summed at most once per call.
- **The re-pick time share was not a hard cap.** A pick could start with almost the whole share used and still get
  1.5 s. Each after-failure pick now gets only what is left of the share (and builds nothing with less than 0.1 s);
  candidates built with a reduced budget are used once and not cached.
- **Text fixes.** Part C and the appendix now use the planned probabilities s̃, q̃; S11 now says that the exact part
  is the timing, and that the survival weight is a heuristic.

### 0.6 Changes after the sixth review

A sixth review of the previous version (commit 2f8d55d) found one large scoring problem, two places where the time
accounting was still wrong or understated, and two places where the proof claimed too much. I reproduced them with
small problems and synthetic plans of my own (`repro6.py`, `v0cost.py`, `ptimecheck3.py`); none is built from the
Assignment 1 maps. Their status is in F.4. In short:

- **The approximation could be wildly too optimistic.** The negative binomial law with the same mean and variance
  gave a chain of ten steps with p = 0.1 followed by a SAIL with q = 0.001 a chance of 0.0043 to finish in 24 steps,
  instead of 7.7·10⁻⁹, so with a goal reward of 1000 the controller chased the goal instead of resetting. The chance
  is now computed exactly for every number of spare steps, by convolving the geometric failure counts step by step
  (new Lemma D.7). The law is computed once per plan and start, and cached; the value table needs it only once per
  candidate. There is no approximation of the timing left; in the example the controller now resets (mean reward 4,
  the optimum).
- **One after-failure pick was not counted in the time share.** When the first check of a plan's use and a failure
  fell on the same decision, the pick took the untimed path. Every pick at a decision after a failure is now timed
  and capped (Lemma B.7).
- **The cost of the value table was understated.** `_compute_V0` re-summed segment means for every L. The means are
  now stored with the law, and B.4 states the cost O(H·(Σ|c| + P²)).
- **Monotonicity in floating point.** The interpolation of `V0` is now V0[i] + f·(V0[i+1] − V0[i]), capped at V0[i+1],
  which is exact where `V0` is flat and non-decreasing in floating point, so Lemma E.3 item 1 holds for the computed
  values; items 2 and 3 now say that they assume (A-FP).
- **Exactness near 1.** The cutoff that treated an expected failure count below 10⁻¹² as none is gone with the
  approximation; the law has no cutoff. (In the reviewer's example the exact value rounds to 1 anyway, so only the
  claim was wrong, not the number.)

### 0.7 Changes after the seventh review

A seventh review of the previous version (commit 5f38bdc) found one remaining gap in the time accounting, one
memory bound that assumed too few deliveries, one understated cost, a floating-point claim that ignored underflow,
and a step of Theorem E.4 that was false at negative horizons; it also pointed out two weaknesses that the code had
from the start. I reproduced them with small problems and synthetic plans of my own (`repro7.py`, `rewardcheck.py`,
`lawmem.py`); none is built from the Assignment 1 maps. Their status is in F.4. In short:

- **One more uncounted pick after a failure.** A failure at K0 after which no plan of the cycle choice can finish
  leaves no plan, and `_replan` picked without a cap. It now gets the failure flag and the same timed, capped call
  (Lemma B.7).
- **Plans can deliver a package twice.** A plan built away from K0 can reach the goal and go on from K0, so it can
  deliver more than P packages (at most P², B.6). The law cache is now also limited by memory (LAW_WORDS), and B.6
  states the bound.
- **The cost of a law.** It found the first delivery at or after its start by scanning all earlier ones; it now uses
  binary search, and D.7 states the cost O(log D + min(n − a, L)·L).
- **Underflow.** D.7 and (A-FP) now say that the relative error bound holds only above 2⁻¹⁰²², and that a chance
  below about 10⁻³⁰⁰ can be computed as 0.
- **Theorem E.4.** The induction now uses V0[x] ≥ W_C(x) − max(0, x)·ε, which also holds at negative points.
- **Survival credit.** The heuristic credit PSI·(1 − sv) for a delivery that a death would stop now needs 2 spare
  plan steps; before, a delivery worth 100 by a truck with d = 0.99 and no time to recover scored 50.5 and beat a
  sure delivery worth 40. It is still a heuristic (F.3).
- **Huge rewards.** The mean reward is computed exactly, and all rewards are scaled by a power of 2 so that no value
  overflows (§1.1, Lemma E.2a); before, a reward list [10³⁰⁸, 10³⁰⁸] made the constructor fail and the controller only
  reset.

### 0.8 Changes after the eighth review

An eighth review of the previous version (commit 7d8c91d) found that the reward scaling of the seventh review left
the absolute margins unscaled, that the survival credit applied when no other truck could rescue a delivery, one more
way for a capped pick to start a build below its time floor, a wrong number in the underflow claim of D.7, a ranking
error with infinite rewards, and a missing constant in Lemma E.2a. I reproduced them with small problems and
synthetic plans of my own (`repro8.py`); none is built from the Assignment 1 maps. Their status is in F.4. In short:

- **Margins scale with the rewards.** The tie tolerance, the switch margin and the first term of the skip margin are
  multiplied by 2⁻ᵏ, so they are 10⁻⁹, 10⁻⁶ and 10⁻⁹ of the problem's reward at every scale. A positive mean reward
  that the scaling would push below the smallest normal double is raised to it. §1.1 states the two extreme cases
  where the scaled problem differs from the original one.
- **Survival credit.** The credit PSI·(1 − sv) now also needs another truck that could carry the package to its
  destination (`helper`); without one, a delivery is weighted by its survival chance alone. It is still a heuristic,
  and it does not check that the other truck is alive or can arrive in time: a version that checked "alive" lowered
  rewards on my random problems (D.6, F.3).
- **The 0.1 s floor of a capped pick.** `_pick` reads the clock once, and on a cache miss returns before building
  whenever the cap is below 0.1 s (Lemma B.7).
- **Underflow.** D.7 now uses the threshold 2⁻¹⁰²² throughout; the old text mixed 10⁻³⁰⁰ and 2⁻²².
- **Infinite rewards.** A reward of +∞ is replaced by a finite value that is more than 2⁶⁴ times any finite total of
  a run; results about reward with +∞ rewards are about this modified objective (§1.1).
- **Lemma E.2a** has the additive constant of the skip margin.

### 0.9 Changes after the ninth review

A ninth review of the previous version (commit cc924dc) found two more places where the survival credit applied
without a possible rescue, a false exactness condition in D.6, value lost to underflow that can be large in the
problem's units, wrong underflow thresholds for two margins, an overstated time bound in F.3, and an exception path
in the constructor. I reproduced them with small problems and synthetic plans of my own (`repro9.py`); none is built
from the Assignment 1 maps. Their status is in F.4. In short:

- **Credit for the goal.** The goal reward gets the credit only if every delivery up to the goal could be rescued
  (D.6); before, the flag of the last delivery decided.
- **Credit in the greedy candidates.** The greedy order by reward per step weights a package as `_eval` does, with
  the helper flag (F.3 items 2 and 5).
- **D.6** states the exactness condition for every delivery in the running sum.
- **Underflow.** The law is computed times 2¹⁰⁰⁰, and `_eval` multiplies reward, chance and weight by significands and
  exponents, so a term is lost only if it is below 2⁻¹⁰²² in scaled units (D.7).
- **§1.1** gives the thresholds of each margin separately.
- **F.3** keeps the qualification of Lemma B.7 for the time of the re-picks.
- **The constructor** builds everything that depends on the problem inside its `try` (A.5).

### 0.10 Changes after the tenth review

A tenth review of the previous version (commit 5dff90d) found that the ninth review's goal condition was too strict,
that a truck that cannot move counted as a possible rescuer, that the greedy candidate score still lost tiny survival
chances, a floating-point claim in C.3, a rounding bound in D.7 that ignored a second rounding, and a symbol in §1.1
used for two different quantities. I reproduced them with small problems of my own (`repro10.py`); none is built
from the Assignment 1 maps. Their status is in F.4. In short:

- **Rescue flag.** A delivery needs a possible rescuer for the survival credit only if some step before it can kill
  its truck or a truck with its package inside; the goal needs this for every delivery up to it (D.6). Before, the
  goal needed a rescuer even for deliveries by trucks that cannot die.
- **`helper`** also needs the other truck to be able to drive (D.6).
- **Greedy score.** It is formed like the terms of `_eval`, from significands and exponents, and uses the same
  rescue flag (F.3 item 5).
- **C.3** states that `h` is invariant only in exact arithmetic (A-FP).
- **D.7** bounds the error of a subnormal term by about 1.5 units of the last place, not 0.5.
- **§1.1** names the unscaled sum R and uses it in every bound in the problem's units.

### 0.11 Changes after the eleventh review

An eleventh review of the previous version (commit 904f173) found that the survival credit ignored the rescuer's own
chance to survive, a false claim in D.6 that a truck cannot die at its package's destination, a cost bound in D.7 and
B.4 that left out the new bookkeeping, and a bound in Lemma E.2a that ignored the rounding of the stored rewards. I
reproduced them with small problems of my own (`repro11.py`); none is built from the Assignment 1 maps. Their status
is in F.4. In short:

- **Rescue chance.** The credit of a delivery that a death could stop is PSI·η·(1 − sv), where η is the chance that
  the best possible rescuer survives one move (`helper` now returns it); before, it was PSI·(1 − sv) whenever a
  rescuer existed (D.6). It is still a heuristic. On my random problems the mean rewards did not change beyond noise
  (F.3 item 2, Part G item 6).
- **D.6** no longer claims that a truck cannot die at its package's destination: a DRIVE macro can pass through it,
  and then a rescuer that cannot move can still deliver. The rescue chance 0 is too low in that case.
- **D.7 and B.4** state the law's cost as O(log D + min(n − a, L)·(L + P)).
- **Lemma E.2a** bounds the stored sum with its rounding: 2(H + 1)·S < 2¹⁰⁰¹, not ≤ 2¹⁰⁰⁰.
- **E.1, E.3 (item 1), F.3 and the appendix** use the rescue chance η (ρ already names the ferry ports of a key).

### 0.12 Changes after the twelfth review

A twelfth review of the previous version (commit 664a1a3) found that a possible rescuer that moves only with
s = 0.01 got the full rescue chance 1, that the goal weight used the least rescue chance of all deliveries for every
death, that the rounded survival decided which steps can kill, and a false statement in D.6. I reproduced them with
small problems of my own (`repro12.py`); none is built from the Assignment 1 maps. Their status is in F.4. In short:

- **Credit record.** `_Plan.law` now stores, with each delivery and each goal reward, a credit record (D.6): per
  truck, its chance to survive, its chance to die first where it cannot stop the reward, and, for each death that can
  stop it, the chance of that death and its rescue chance. The weight is sv + PSI·(Λ − sv), where Λ is the product
  over the trucks of their chances to survive, to die where it does not matter, or to die and be rescued.
- **Rescue chance in time.** The rescue chance of a death is the exact chance that the best possible rescuer does
  RESCUE, the moves that the rescue needs and UNLOAD within the plan steps from the death to the delivery plus the
  spare steps (`rlaw`). The moves are the dead truck's moves with the package inside, or the road distance from
  where it died to the destination if that is shorter. Before, it was the rescuer's chance to survive one move.
- **Per death.** The goal weight gives each death the rescue chances of the deliveries that this death can stop,
  not the least rescue chance of all deliveries.
- **Lethal steps.** A step can kill exactly when d > 0 (`_Step.kill`); before, the code tested whether the rounded
  survival was below 1.
- **D.6** no longer says that a positive rescue chance implies another truck: deaths that cannot stop the reward are
  now kept apart from rescue chances.
- **Memory count.** While rechecking, I found that my tracemalloc measurement of laws (Part G item 14) was too low
  for laws with records: it misses objects that a law takes from CPython's free lists. Counted object by object, the
  first constants for records held up to 0.91 of the count. The word constants (WORDS_ROW and the record words) are
  now set so that each covers the sizes of its objects on 64-bit CPython 3.13 (B.6).
- **D.7, B.4, B.6, E.1, E.3 (item 1), F.2, F.3, F.5 and the appendix** describe the records, their cost and memory,
  and the new constants.

### 0.13 Changes after the thirteenth review

A thirteenth review of the previous version (commit 80406d4) found five more cases where the heuristic credit valued
a plan above what any policy earns (a death before the pickup, the same spare steps spent on two packages, the dead
truck counted as its own rescuer, a death that prevents the automatic reset, and a credit lost to the 10⁻³⁰⁰
cutoff), a wrong value in D.6 (103.37 for 103.3637) and a duplicate distance matrix. I reproduced each with small
problems of my own (`repro13.py`); none is built from the Assignment 1 maps. Status in F.4. Instead of patching the
credit again, I replaced it:

- **A lower bound by construction.** The weights are now defined by a recovery policy ψ (D.6.2): follow the plan,
  skip the steps that a death makes impossible, and when a truck dies at a step where another truck can take over
  the deliveries it stops (packages inside the dead truck, or lying where it would have picked them up), walk on to
  the last delivery that the death does not stop, let one idle truck take those packages over and deliver them by
  roads, and stop.
  Lemma D.6a shows that ψ only sends legal actions, and Theorem D.6b that, in exact arithmetic, `_eval`'s reward
  part of every option is at most ψ's expected reward. Each of the five cases is now valued at or below its true
  value.
- **No tuned constants.** PSI, RESCUE_STEPS, the rescue tables (`rlaw`, `_Rescue`, RES_REL, RES_MAX), `helper`,
  `hop` and the credit records are gone. The weights are kept as logarithms and turned into a significand and an
  exponent, so there is no cutoff (R13-5).
- **Not a bound for the controller.** ψ is a rule on paper; the controller replans after a death. A lower bound
  favours short cycles over long plans whose real value includes that replanning: on two of my 80 random problems
  the mean reward fell by 10% and 20%, and on one of my 60 rescue-focused problems by 15% (F.3 item 2, Part G
  item 6).
- **Packages lying at a pickup are taken over too.** A version of ψ that rescued only the packages inside the dead
  truck gives lower bounds; against it, this one earned 37.4 ± 15.2 points more in total on 16 of my random problems
  but 18.7 ± 4.1 less on one rescue-focused problem (F.3 item 2). I kept the takeover; this is a heuristic choice,
  and both versions satisfy Theorem D.6b.
- **Memory.** WORDS_ROW is now 72 and CRED_WORDS 28 words, from the sizes of the new objects (B.6).
- **Cost (found before pushing).** An independent check of this commit found that valuing every rescue of every
  possible rescuer made laws slow on long plans with many trucks (O(R·T·S·L)): a run with 10 trucks and H = 600
  overran its time limit. A rescuer that cannot finish in time is now skipped, and the work of a law on rescues is
  limited by a budget, `RES_WORK` (D.6.1, D.7, F.4 C13-1); on my random problems no law changed for horizons up
  to H (Part G item 22).
- **D.6, D.7, B.4, B.6, E.1, E.3 (item 1), F.2, F.3, F.4, F.5, Part G and the appendix** describe the new weights.
  E.3 item 1 now holds for a fixed law: the credits depend on the horizon for which the law is computed (D.6).

### 0.14 Changes after the fourteenth review

A fourteenth review of the previous version (commit 2c7b7c8) found six problems, reproduced with small problems of
my own (`repro14.py`); status in F.4. None of them affected the safety of the actions.

- **ψ's rescuer is the code's (R14-1).** D.6.1 now defines the chosen rescuer as the one `_rescue` picks, by its
  computed score, instead of "the largest expected rescue reward", which the code does not compute. Theorem D.6b's
  proof was unchanged by this: it uses only that the items come from the chosen rescuer.
- **The free reset after a goal counts with the goal's chance (R14-2).** A goal option's continuation was V(L − μ),
  as if the goal were certain. It is now (1 − p)·V(L − μ − 5) + p·V(L − μ), with p the goal chance of D.6 (E.1,
  `_mix`). This changes decisions: Part G item 6 has the rewards.
- **No underflow in the rescuer ranking (R14-3).** The scores are added as logarithms. In the review's example
  (a reward of 2¹⁰⁷⁸ as a Python `int`, so the rewards are scaled) the old ranking took the worse backup and changed
  the decision. My first reproduction wrote that reward as a float, which overflows, and I wrongly concluded that
  the case could not arise; I found the mistake while rechecking, before pushing (F.4).
- **Costs (R14-4, R14-5).** `_combine` visits an item only from its first index, and the array of segment ends over
  the whole plan is gone, so D.7's count is now what the code does.
- **Memory (R14-6).** B.6 counts the credits and `fin` in the candidates' laws.
- **Cost of the R14-2 fix.** p is (a lower bound of) ψ's goal chance, which can be well below the controller's own
  (the controller replans after a death), so goal plans are now valued lower. On two of my 80 random problems the mean reward fell by 8% and
  5% (108.0 → 99.2 and 214.0 → 202.4 over 130 paired seeds); 72 of the 80 problems and 56 of my 60 rescue-focused
  problems gave identical rewards, and the other changes were within noise (F.3 item 2, Part G item 6). I kept the
  fix: the old continuation valued plans above what they earn (R14-2), which is the kind of error the thirteenth
  round set out to remove.
- **The F.4 table of the thirteenth review** had no header, so it did not render as a table; it has one now.
- **An independent check before pushing.** A fresh reviewer, with its own simulation of ψ on the engine (8,129 plan,
  start and horizon settings, no violation of Theorem D.6b), found a scan in `rescue_at` that the budget did not
  count, four places where the text still disagreed with the code, and a slower `_compute_V0` (F.4 C14-1 to C14-3).

### 0.15 Changes after the fifteenth review

The review of `3b15c44` led to the following analytical examples and proof changes in `b6d903f`.
The examples describe the intended routes. Section 0.16 records a problem with the test fixtures.

1. Each successful goal contributes the value of the turns left at its charged completion time. In the 11-turn
   example, A takes three turns and pays 40. B pays 1 plus G = 59 and needs two drives. Both trucks at B's pickup
   survive each drive with probability 1/2. The direct success mass is 1/4 on turn 7. A rescue after the first or
   second drive fails adds 1/8 on turn 9 or 1/16 on turn 10. Only the direct branch can repeat A. The full option
   scores 40 + 60·7/16 + 40/4 = 76.25, below 80 for A, RESET, A. The previous estimate was 83.75.
2. A six-step plan can deliver by rescue in four steps. The truck dies on its first approach with probability 1/8,
   and a backup at pickup succeeds on LOAD, DRIVE and UNLOAD with probability (1/4)³. This branch contributes
   512·(1/8)·(1/4)³ = 1 with either a four-turn law or a cached six-turn law.
3. With 30 roads and 34 turns, the first death can leave 32 actions to a slow backup with success 2⁻³⁹.
   Its time factor is 2⁻¹²⁴⁸. A second-drive death can instead use a fast backup one road ahead. That branch
   has weight 2⁻⁴⁵·(1 − 2⁻⁴⁵)·2⁻¹⁰⁴⁴ and fits exactly. For reward 2¹⁰⁸⁹ it contributes 1 − 2⁻⁴⁵.
   D.7 keeps the exponents until timing and survival have been multiplied.
4. Prior rescue eligibility requires the full survival prefix through the last eligible step (D.6.3).
5. The rescue starts at the idle truck's actual position even when the nominal plan has already reset (D.6a).
6. E.1 defines the last accepted improvement. E.2a bounds the capped terms segment by segment. B.4, B.6, D.7
   and F.2 account for the new distributions, extra rows and earlier completion times.

### 0.16 Changes after the sixteenth review

The review of `b6d903f` found that a backup that almost always finishes late could erase the value of
a paid RESET. The former residual subtracted the chance of eventual success even when very little
of that probability landed within the horizon. E.1 now compares two rules chosen before the attempt.

Consider H = 40, roads 0–1 and 2–3–4, and two packages. A sure truck delivers A from 0 to 1 in
three turns for 10. B pays zero from 2 to 4, with G = 30. Its truck acts with probability 1 and
survives each drive with probability 1/2. A backup waits at 2 with action success 0.05 and no deaths.
The nominal route finishes on turn 7. Each of the two drives must survive for B to finish by then.
Even with immediate successes the two rescues are charged no earlier than turns 9 and 10.

The rule that stops on turn 7 thus scores **10 + 30/4 + V0[33]/4 + 3·V0[28]/4**. For a given
continuation table this expression is the same with or without the backup. Waiting through turn 40
can still win if the rescue is useful. In the 11-turn example of §0.15 a turn-7 RESET leaves no
time, so waiting dominates that rule and the earlier comparison with 80 is unchanged. These are
calculations for fixed plans. They do not measure the reward of the replanning controller.

The regression script introduced in `b6d903f` used (pickup, destination, weight). The engine reads
(pickup, weight, destination). The script has been removed from the PR. The route descriptions above
remain available for independent checks. The change to fixed deadlines was originally reviewed statically.

### 0.17 Decisions after a truck dies or a ferry drifts

The stochastic cycle scorer can reject a useful goal. Its recovery policy uses at most one road
rescue per segment. It also prices a paid RESET at a fixed deadline even when the truck could
die much earlier. On a synthetic 200-turn example a sure three-turn delivery pays 5. Repeating
that delivery with RESET earns 125. A second package pays 1 and completes a goal worth 24.
The roads are 0–1, 2–3–4 and 5–6–7. A ferry at 4 connects 4 and 5 with sailing probability 0.8.
All capacities and weights are one. The sure truck starts at 0 and delivers from 0 to 1. Two
trucks at 2 can deliver from 2 to 7 with four road moves and one BOARD. The fast truck succeeds on every
ordinary attempt but dies with probability 0.28 on each departure. It survives the five departures
with probability 0.72⁵. A slower truck succeeds with probability 0.5 and never dies. Every original
candidate for this delivery used the fast truck. The safer route can earn the goal repeatedly.

The new code uses candidate routes to supply individual actions for a finite-horizon decision
problem. It also searches with the safer trucks and from selected death and drift outcomes. A
truck death changes the available actions on the very next turn. A ferry that drifts to a nearby
port can let its truck finish by road. For example, with three turns left, a sure DISEMBARK,
a DRIVE with survival 0.99 and certain success given survival, and a sure UNLOAD give a 0.99
delivery probability. Sailing to the intended port with probability 0.4 before disembarking and
unloading would give only 0.4.

E.9 proves the recurrence for the selected actions. B.5 and B.6 bound the extra work and storage.
The cycle planner remains available where the graph has no action besides RESET. In the deterministic
case no truck can die, so the graph is disabled and E.4–E.7 apply unchanged.

### 0.18 More than one route per carrier and delivery

Even an exact comparison of the graph actions can miss the best departure. Consider roads
0–1–2–3, a two-port ferry at 0 serving 0 and 3 with sailing success 0.36, one truck at 0 with
s = 1 and d = 0.2, and one package from 0 to 3. All weights and capacities are one. The
package pays 1 and the goal pays 35. After LOAD the nominal movement costs are 3·1.8 = 5.4
by road and 1.8 + 1/0.36 + 1 ≈ 5.58 by ferry. The old graph offered only the road. There is
no other truck to try, and a road attempt always resolves, so no retry opens another search.

The road requires surviving three departures (0.8³). The ferry needs only one (0.8). With
four turns remaining the road is better. Its delivery probability is 0.512 against 0.8·0.36
for boarding, sailing, disembarking and unloading without a retry. With 299 turns remaining
the ferry is better. Applying E.9 from the initial state at H = 300 gives 861.85 with only
the road and 1,256.96 with both options, rounded to two decimals.

The second search pass offers routes with fewer risky departures and lets different trucks
handle successive deliveries. A final scan looks for ways to finish when a recovery has left
one or two packages. A higher death cost helps propose routes. Only the physical
one-attempt probabilities and stored rewards enter the comparison in E.9. The original graph
edges remain available. B.5 and B.6 give the limits and F.3 explains the scope of the comparison.

### 0.19 Recovery after observing the outcome

The initial graph covers a limited set of routes. After a truck dies it can offer only RESET
or a road trip that scores less than RESET. In either case there may be a faster way to finish
by repositioning a ferry. The controller now searches from the actual state when the initial
table would reset or when a graph route ends outside its coverage. It can also start a search at
an uncovered key with no active plan. The new graph only has to plan to the next return to K0.

The distinction between a free and a paid return matters. With L turns left, completing the goal
on this attempt gives the goal and package rewards plus the original start value at L − 1.
Paying RESET now gives the original start value at max(0, L − 5). A recovery started after an
observed death cannot collect the value of a reset on an earlier turn. E.10 proves the comparison.
The new graph is optional, and the deterministic case is unchanged.

**Synthetic example.** With 37 turns left, the last live truck stands at 4, a ferry is at 5,
and the remaining package must travel from 9 to 4. The initial graph offered RESET or a
drive from 4 to 1 and selected RESET. A search from that state also offered sending the
empty ferry from 5 to 1. An independent enumeration of the engine outcomes in the local
graph gave the following expected values, rounded to three decimals.

| Turns left | RESET | Drive to 1 | Send ferry to 1 | Selected |
|---:|---:|---:|---:|---|
| 37 | 2.011 | 1.852 | 2.034 | Send ferry |
| 12 | 0 | 0 | 0 | RESET |

These are values for the actions with the local continuations of E.10. The shorter horizon
illustrates the strict comparison on a tie. Graph coverage can vary with the time available.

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
- Rewards are Python `int`s or `float`s (`number` in `validate_problem`), so they can be far beyond the range of a
  double (10⁴⁰⁰), and a float reward can be +∞.

**Rewards in the controller** (ex2.py:72–90, 111–126).

- **Exact means.** The controller computes each r̄_p, and G, exactly, as rational numbers.
- **Infinite rewards: a modified objective.** The problem check allows a float reward of +∞. Then every policy that
  delivers such a package with positive probability has expected reward +∞, so the expected reward no longer ranks
  policies. The controller replaces every +∞ (in a list or as G) by the finite rational
  TOP = (F + 1)·2⁶⁵·(H + 1)·max_p |R_p|, where F is the sum over the packages of the largest finite entry of R_p (0 if
  there is none), plus G if G is finite. A run collects at most one delivery and one goal per step, so its finite
  rewards total at most H·F, while a mean with a +∞ entry is at least TOP/|R_p| ≥ 2⁶⁵·(H + 1)·(F + 1), more than 2⁶⁴
  times that. **Every result of this document about reward is about finite rewards, or, when some reward is +∞, about
  this modified problem**, not about the original one. Before the eighth review +∞ counted as the largest double,
  which could reverse a ranking: A with rewards [0, +∞] (true mean +∞) against B with [1.5·10³⁰⁸] got means
  0.9·10³⁰⁸ < 1.5·10³⁰⁸, and the controller went for B (review finding R8-5); it now goes for A.
- **Scaling.** Let R = Σ_p r̄_p + G, the exact sum of the mean rewards and the goal reward in the problem's units
  (with +∞ replaced by TOP, above). The controller scales every r̄_p and G by 2⁻ᵏ, where k ≥ 0 is chosen so that
  2(H + 1)·R·2⁻ᵏ ≤ 2¹⁰⁰⁰ = VAL_MAX (k = 0 unless 2(H + 1)·R is larger; then 2⁹⁹⁸ < 2(H + 1)·R·2⁻ᵏ < 2¹⁰⁰⁰,
  ex2.py:118–121), and rounds each to a
  double once. A positive result below 2⁻¹⁰²² (the smallest normal double, TINY, ex2.py:64) is raised to 2⁻¹⁰²².
  From here on r̄_p and G denote these stored values, while R keeps its meaning in the problem's units, and every
  value of Parts D to F (option values, V0 and the margins) is in units of 2ᵏ of the problem's reward. (The ninth
  version used Σ_p r̄_p + G for both, which made its bounds below false when read with the stored values: in R9-4,
  2⁻¹⁰²²·2¹⁰⁶ = 2⁻⁹¹⁶ is not below 2⁻²⁰¹⁹·31·2⁹⁹⁴; review finding R10-6.) Lemma E.2a shows that no value computed from them overflows.
- **Margins.** Every absolute margin on values is multiplied by unit = 2⁻ᵏ (`self.unit`, a double): the tie tolerance
  ε = 10⁻⁹·unit of `_eval` (E.1), the switch margin 10⁻⁶·unit of the re-pick (F.3 item 6), and the first term of the
  skip margin 10⁻⁹·(unit + …) (Cor. F.2). In the problem's own units they are 10⁻⁹, 10⁻⁶ and 10⁻⁹, as before the
  scaling. Every value the controller compares is built from rewards and margins by sums, products with numbers that
  do not depend on rewards (chances, weights, interpolation fractions) and maxima, so in exact arithmetic (A-FP)
  multiplying all rewards and margins by 2⁻ᵏ multiplies every value by 2⁻ᵏ and changes no comparison: the controller
  decides as it would on the unscaled problem. In floating point, multiplying by a power of 2 commutes with rounding as
  long as no result falls below 2⁻¹⁰²², so scaling adds rounding only where a value falls below 2⁻¹⁰²² (D.7). Before
  the eighth review the margins stayed absolute: with H = 3, two independent sure 3-step deliveries worth 0.125 and
  G = 2¹⁰²³, k = 27, each delivery was worth 9.3·10⁻¹⁰ < ε = 10⁻⁹ in scaled units, and the controller earned 0
  instead of 0.125 (review finding R8-1).
- **Limits of the scaling.** Two cases are not the unscaled problem. (1) The raise to 2⁻¹⁰²² changes a mean whose
  scaled value is below it, so two such means become equal. With k > 0 this happens only to a mean below
  2⁻²⁰¹⁹·(H + 1)·R (in the problem's units), since 2(H + 1)·R·2⁻ᵏ ≥ 2⁹⁹⁸; for example a reward of 10⁻³⁰⁰ next to
  G = 10³⁰⁸ (for every H), or a reward of 1 next to an int G of 10⁶¹⁰. With k = 0 it needs a subnormal mean such as 5·10⁻³²⁴.
  Example (my R8-1b): the problem of R8-1 with rewards 1 and 2 and G = 10⁷⁰⁰ (an int); both rewards are stored as
  2⁻¹⁰²², and the controller delivers the one worth 1 although 2 was possible. Without the raise both were 0 and it
  earned 0. (2) For large k the margins fall below 2⁻¹⁰²² (subnormal numbers, which lose precision) and then
  round to 0, at different k:

  | Quantity | subnormal for | 0 for |
  |---|---|---|
  | unit = 2⁻ᵏ (first term of the skip margin) | k ≥ 1023 (still exact) | k ≥ 1075 |
  | tie tolerance ε = 10⁻⁹·unit | k ≥ 993 | k ≥ 1046 |
  | switch margin 10⁻⁶·unit | k ≥ 1003 | k ≥ 1056 |

  A margin of 0 means that ties are decided by rounding. k ≥ 993 needs (H + 1)·R ≥ 2¹⁹⁹⁰ ≈ 10⁵⁹⁹, so
  an int reward or G of about that size. The results of Parts D to F hold for the stored values and for any ε ≥ 0,
  so they still hold in these cases, but for the changed means. (The eighth version put all margins at the
  thresholds of unit, which is wrong for ε and the switch margin; review finding R9-5.)
- **History.** Before the seventh review the code computed `float(sum(r)) / len(r)`, which raises `OverflowError` for
  the valid list [10³⁰⁸, 10³⁰⁸] (mean 10³⁰⁸, a double); the constructor caught it and the controller only reset (review
  finding P7-2).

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
- **(A-RNG)** In Part D and E.9–E.10 the engine's random draws are independent. Each is either a uniform
  number in [0,1) or a uniform index.
- **(A-EXC)** Used only in Theorem E.6: no exception is raised anywhere in the controller's own code during the
  run (for example no `MemoryError`). This covers the whole constructor (`_Model`, `key_of`, `_prepare` with
  `_compute_V0`) and the whole decision procedure `choose_next_action`, that is `_legal` as well as `_choose`.
  Exceptions in the first stage of the constructor or in the decision procedure lead to RESET
  (Theorem A.5). The optional graph has a separate exception handler and can be skipped. Safety
  therefore does not need (A-EXC). The reward bound of E.6 does. An unplanned RESET can lose
  reward. A constructor that fails inside `_compute_V0` leaves a partially filled `V0` and the
  controller only resets. The historical fuzz runs in Part G found no such exceptions.
- **(A-FP)** Used for the statements about `h` in Lemma C.3 (items 2 and 4), Theorem D.5, Corollary D.6 and Theorem D.6b, Lemma D.7,
  Lemma E.3 items 2 and 3, Theorems E.4 and E.6, Corollary E.7, Theorems E.9 and E.10, Lemmas F.1 and F.2 and Corollary F.2: the arithmetic
  of the costs and means (`cdrive`, `mdrive`, `cact`, `mact`, `csail`, `_travel`, the rows, `h`, `lower_bound`),
  of `rmean`, `_Plan` (its prefix sums, `mean` and `law`), `_eval`, `_V`, `_compute_V0`, `_RouteGraph._solve` and the skip test is exact
  real arithmetic. The code uses IEEE
  double precision, where each operation has a relative error of at most 2⁻⁵³ as long as its result is not below
  2⁻¹⁰²² (below it the error is absolute, at most 2⁻¹⁰⁷⁴; D.7) and does not overflow (Lemma E.2a), and these results
  then hold only up to rounding that I do not bound. The means r̄_p are exact rationals rounded once (§1.1). Examples from the reviews: a reward of 2⁵³ + 3 is stored as 2⁵³ + 4, so even one
  delivery's expected reward is not exact; and 1 + (1 + 2⁵³) rounds to 2⁵³ while (1 + 1) + 2⁵³ does not, so two
  orders of the same sum can compare differently. The anytime search and skip test use margins
  (10⁻⁶ in F.1 item 3 and a relative 10⁻⁹ in F.2). The graph compares its rounded values directly.
  When a difference of prefix sums is small, `mean` sums the terms directly (D.5). The error estimates
  for these measures remain informal. Lemmas E.2, D.6a, D.8, E.3 item 1 and the legality results do
  not use (A-FP); they argue about the rounded numbers directly.

### 1.6 Indexing

- The controller numbers trucks, ferries and packages 0, 1, … in sorted ID order (`tids`, `fids`, `pids`, ex2.py:99–101).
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

**Lemma A.2 (the key determines the state).** `key_of` (ex2.py:337) maps S to κ(S) = (τ, ρ, π, α):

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

**Lemma A.4 (`_legal` is exactly the legal set).** For every reachable S, `Controller._legal(S)` (ex2.py:1821) = Legal(S).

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

**Theorem A.5 (safety).** Assume (A-ID) and (A-PY), and that the constructor returns (case 3). For every reachable
state S that the engine passes,
`choose_next_action(S)` (ex2.py:1802–1819) returns a `str` in Legal(S).

*Proof.* There are three cases.

1. **`_legal(S)` raises.** The method returns `"RESET"` ∈ Legal(S).
2. **Otherwise `legal` = Legal(S)** by Lemma A.4.
   - **Return types.** An exception in `_choose` sets `a = None`. Otherwise the result is a string.
     It can be `"RESET"`, a plan action, or a lookup in the graph's tuple of action strings.
     Those strings come from `_Model.expand`, `sail_action`, `_patch_drift` or `_RouteGraph._sails`.
   - **The membership test.** So `a` is a `str` or `None`. Both are hashable, so the test `a in legal` cannot raise.
   - **The result.** If a ∈ legal, the method returns a. Otherwise it returns `"RESET"`. In both cases the result lies in Legal(S).
3. **The constructor.** Before the first `try` it reads the clock and initializes fixed-size attributes,
   including an empty policy. The first stage builds the model, K0, candidate plans and V0. On an
   exception the code sets `self.m = None` and returns, so every decision returns RESET. The second
   stage attempts a graph only if candidates exist and at least one modeled kill probability is
   positive. It installs a policy only after construction and solution return successfully. On a
   resource limit or exception the empty policy leaves the first stage usable. The theorem assumes
   the fixed-size setup succeeds. The large-horizon example of R9-7 is covered by the first stage. ∎

The membership check is independent of either planner. C.8 and C.9 give their legality arguments.

---

## Part B. Termination and resources

**B.1 Search nodes.**

- **Node form.** A node of `search` (ex2.py:396) is s = (φ, τ, ρ, π):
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
count too), the loop (ex2.py:707–712) returns `None` if any of these holds:

- the clock is past `deadline`;
- the number of expansions is past `max_exp` (512 for recovery and safer-truck searches in the graph, 2·10⁶ otherwise);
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

**Clock readings and δ.** For the cycle planner, count `time.perf_counter()` in `search` at every 128th
pop, in `robust_search`, `plan`, `_candidates`, `_prepare`, `_pick` (through `_left`) and around the re-picks
after failures in `_choose`. B.5 accounts separately for the initial graph and local searches. The start and end of
every call of `_prepare` and of `_pick` also count as readings. Let δ be the longest time between two consecutive
readings. All the planner's work lies between two consecutive readings, and one such stretch contains at most:

- the setup of one search (the class tables, `canon`, the matrix Dm of `dmin` if it is not in the memo yet, h of the
  start node) and its first 128 pops with their expansions;
- or up to 128 pops with their expansions, then the reconstruction of a returned path from `par`, the release of the
  search's structures, the bookkeeping of `robust_search` and `plan`, `Model.expand` and `_Plan` for the plan, and the
  candidate work of `_candidates` or `_prepare` up to its next reading (concatenating two plans, sorting singles by
  `_rate`, scoring one round of a greedy chain, evaluating a cached candidate list).

A search reads the clock at least every 128 pops, and every loop of `robust_search`, `plan`, `_candidates` and
`_prepare` reads it once per round, so no stretch contains two searches. Each item is bounded in terms of the
problem's size and the caps of B.3, so δ is a constant for a given problem; its value depends on the machine.

The previous version defined δ as the longest time of any *one* of these pieces of work and then used it as if it
bounded several consecutive pieces (third review). The bounds below count readings instead.

**Lemma B.4 (planner budgets).** Let y be the last reading before a call. Then the first reading after the call
returns happens:

1. **`search` with deadline dl:** by max(dl, y) + 2δ;
2. **`robust_search` (ex2.py:831) with deadline D:** by max(D, y) + 0.08 s + 8δ;
3. **`plan` (ex2.py:798) and `_make_plan` with deadline D:** by max(D, y) + Ω, where Ω = δ + K·(0.08 s + 8δ) and K is
   the largest number of components that one call of `plan` plans (K ≤ n).

Moreover:

4. **`_prepare` (ex2.py:1666)** ends its candidate work by max(t_end, t₀ + T_model) + Ω + 9δ, where
   t_end = t₀ + min(20 s, 0.35·SAFETY·limit) = t₀ + min(20 s, 0.1575·limit), t₀ is the start of the constructor
   (ex2.py:1539, 1671), and T_model is the time of model construction (`_Model.__init__`). So model construction
   counts against this budget. `_compute_V0` runs after that, without a budget (B.5).
5. **`_pick` (ex2.py:2006)**, in a call that computes candidates, ends by t₀ + 0.45·limit − 0.4 s + Ω + 10δ, and
   if it is given a time allowance `cap`, also by e + cap + Ω + 10δ, where e is its first clock reading. A call that
   finds its candidates in the cache runs no search, and neither does a call with `cap` < 0.1 s.
6. **Work that is not budgeted.** All of it is polynomial and runs over finite collections:
   - model construction: breadth-first search from every location, the components, and n runs of Dijkstra for
     every distinct (`cdrive`, `cact`) pair and every distinct (`mdrive`, `mact`) pair, so at most 2T sets;
   - the matrices Dm of `dmin` (F.1): n runs of Dijkstra the first time a pair of least costs occurs, at most
     2(T+1)² times in a run (each least cost is one truck's cost, or ∞ for an empty set of trucks); they are built
     inside the setup of a search or in `lower_bound`;
   - `_prepare` builds the candidate laws once at H. For each plan of length n with D deliveries the
     construction cost is O(log(D+1) + min(n,H)·(H+T) + RES_WORK + T·P²), by D.7. Let J be the number of
     nominal goal rows in a plan and B the total length of the stored goal distributions. A cached evaluation
     costs O(1 + D + B), with B ≤ J·H. Each constructor candidate has D ≤ P and J ≤ 1 (E.5), so the table
     takes O(H·|C|·(P + H)) in the worst case. A deterministic finish has one time entry. The cutoff
     income and cumulative bonuses are computed once per law. Each goal may require two sums over
     completion turns, each at most the stored length. The quadratic dependence on H remains.
   - Per decision, `_legal` costs O(T·(Δ + F + P) + Σ_f m_f). The key, feasibility and bounds cost
     O(T²·P + F) plus missing aboard rows (O(m_f·n)) and matrices. A cached `_eval` costs O(1 + D + B)
     per plan, including when called from `_start_cycle` or a cached pick. Building a missing law has the
     construction cost above with n replaced by the remaining length and H by the requested horizon.
     `_pfin` reads a cached law in O(1). A drift patch costs O(length of the plan).

   The drive-expansion loop in `Model.expand` ends by Lemma C.1.

*Proof.* (items 1–5)

- **Item 1.** Every reading inside the search that finds the clock at most dl (and the caps not exceeded) lets it
  continue, and the first reading past dl makes it return. Let z be the last reading before the search returns
  (z = y if the search made none), and z′ the reading before z. If z made the search return, then z′ ≤ max(dl, y)
  (z′ is y or a reading that let the search continue), so z ≤ max(dl, y) + δ, and the next reading comes within δ
  more. Otherwise z ≤ max(dl, y) and the next reading comes within δ.
- **Item 2.** *The weight loop.* Each round reads r and stops if r ≥ D; otherwise its search has deadline
  dl = r + (a share of D − r) ≤ D, so by item 1 the next reading is by D + 2δ. So the first reading u after the loop
  is by max(D + 2δ, y + δ) + δ ≤ max(D, y) + 3δ (one more reading if the loop stopped at r ≥ D). *The greedy
  fallback* runs only if no plan was found: it may read the clock in `perf() < deadline`, then reads r₁ ≤ u + δ; the
  weight-5 search has deadline ≤ max(D, r₁) + 0.03 s, so the next reading r₂ is by max(D, r₁) + 0.03 s + 2δ
  ≤ max(D, y) + 0.03 s + 6δ; the weight-20 search reads r₂ and has deadline max(D, r₂ + 0.05 s), so the next reading
  is by max(D, r₂ + 0.05 s) + 2δ ≤ max(D, y) + 0.08 s + 8δ.
- **Item 3.** Component i reads now_i and gets deadline D_i = now_i + (D − now_i)/(parts left), so
  max(D_i, now_i) ≤ max(D, now_i). By item 2, now_{i+1} ≤ max(D, now_i) + 0.08 s + 8δ, and now_0 ≤ y + δ. After the
  last component, the next reading is after `Model.expand` and `_Plan`, within the same stretch.
- **Item 4.** The first call of `_candidates` (the full plan) reads c₁ and then c₂ and gets deadline
  c₁ + 0.5·max(0, t_end − c₂) ≤ max(c₁, t_end); c₂ ≤ s₀ + 2δ, where s₀ = t₀ + T_model is the start of `_prepare`
  (up to `key_of` of the start state). Every later `_make_plan` call is made after a reading a ≤ t_end and then
  reads b ≤ a + δ and gets deadline ≤ t_end. By item 3, every reading after a `_make_plan` call is by
  max(t_end, s₀ + 2δ) + δ + Ω. Once a reading finds the clock past t_end, each remaining loop (the singles, "p first",
  the two greedy chains, the greedy growth of `_prepare`) stops at its next reading; there are at most five of them,
  and `_prepare`'s end is one more reading. So the candidate work ends by max(t_end, s₀ + 2δ) + Ω + 7δ, which is at
  most the stated bound.
- **Item 5.** `_pick` reads e once in `_left()` and computes candidates only if 0.45·limit − (e − t₀) ≥ 0.5 s and,
  when it has a `cap`, `cap` ≥ 0.1 s. From the same reading, budget = min(1.5 s, 0.2·(0.45·limit − (e − t₀))), or
  `cap` if that is smaller, and it reads e″ ≤ e + 2δ to set t_end = e″ + budget. As in item 4 (with at most four loops), `_candidates` ends by e″ + budget + 2δ + Ω + 5δ, and
  `_pick`'s end is within δ more. With E = e − t₀ ≤ 0.45·limit − 0.5 s, this is
  t₀ + E + 0.2·(0.45·limit − E) + Ω + 10δ ≤ t₀ + 0.45·limit − 0.4 s + Ω + 10δ. With `cap`, `_pick` returns
  before any search if `cap` < 0.1 s, and otherwise budget ≤ `cap`, so the same count gives an end by
  e + 2δ + cap + Ω + 8δ. Before the eighth review `_pick` read the clock twice and tested `cap` < 0.1 s only when
  `cap` was below the budget of the second reading; with an allowance of 0.09 s, a first reading leaving 0.51 s and
  a second leaving 0.44 s, the budget was 0.088 s, the test was skipped and candidates were built (review finding
  R8-3).
- **Consequence.** No cycle-planner search started during play ends later than t₀ + 0.45·limit + Ω + 10δ. ∎

**Corollary B.5 (time).** Let W_t be the non-search work of decision t (item 6), T_V0 the time to build
the initial candidate laws and run `_compute_V0`, and T_graph the extra graph pass including its searches
and cleanup. Let T_local be the total time charged to `_Recovery.spent`. Measured from the start
of the constructor, the last action is returned by

0.45·limit + Ω + 10δ + T_model + T_V0 + T_graph + T_local + Σ_t W_t.

- **Why.** The constructor finishes the cycle planner by max(0.1575·limit, T_model) + Ω + 9δ + T_V0
  (B.4 item 4), then spends T_graph. After that, every `_pick` that builds candidates finishes by
  t₀ + 0.45·limit + Ω + 10δ (B.4 item 5). Local searches are charged separately. Key lookups,
  cache updates and evictions outside the timed calls are part of W_t.
- **Graph construction.** The graph gets a nominal budget b = min(2 s, 0.02·limit, 0.2·`_left()`).
  For b ≤ 0 it is skipped. The code checks the first deadline at b before adding each step and
  before each extra search. The first pass has at most four safer-truck sets and 128 distinct
  queued starts, each with at most four searches. The second pass shares the first deadline.
  It takes at most 128 distinct starts. Each can start two joint searches and up to
  5·4·2 single-target searches (E.9). A final scan makes up to 512 more searches under the
  same deadline and visits each node at most once, including new nodes. Their total number
  is bounded by B.6. Each search has a nominal 0.018 s cap within the time left and a
  512-expansion threshold, subject to B.3. Every call to `_add` walks finite steps.
  A sail group can call it on a single DISEMBARK, which cannot create another sail group. Queue
  entries come from those finite walks and the second pass's initial entry for K0.
  The second deadline at 2b is checked before each
  horizon row of the recurrence. A graph that cannot fit the initial routes or finish its table
  is discarded. Reaching a limit during optional expansion keeps already completed edges.
  Search setup, the gap between checks, allocations and cleanup can overrun either deadline.
- **Local recovery.** At most one new graph can be built per decision. On a cache miss the
  nominal budget b′ is min(0.4 s, 0.04·limit − spent, 0.25·`_left()`). A budget below 0.01 s
  skips the search. The route deadline is b′/4 and the table deadline is b′, measured from
  the start of `from_state`. The root has up to four ordinary searches and one with raised
  departure costs. At most 36 queued states each start one search. The finishing scan has the
  same 512-search cap as the initial graph. B.3 and the checks before each step and row apply.
  Feasibility, setup, work between checks and cleanup can overrun b′. Since each timed call
  debits its actual duration, T_local ≤ 0.04·limit plus the largest single positive excess over
  b′, up to clock and summation rounding. Once a call exhausts the allowance no further call
  starts. Each scan terminates by B.6. A table interrupted before completion is discarded.
- **Decisions.** There are at most H decisions. Each uses at least one turn.
- **Margin.** With limit = 0.5·H + 20 s, 0.55·limit leaves at least 0.275·H + 11 s for T_model,
  T_V0, T_graph, T_local, Ω, 10δ and the W_t. This depends on machine speed (S3).
- **Time the controller does not see.** The grader's clock also counts importing `ex2.py`, building `Game`, and the pipe round trip of every decision (engine:433–540).
- **Measured.** See Part G.

**B.6 Memory.**

- **Route graph.** Write N for its number of nodes, A for non-RESET actions, and K for the key
  length 2T + F + P. Initially the allowance for N + A is min(24,000, ⌊6,000,000/H⌋, ⌊3,000,000/K⌋).
  The second pass adds min(16,000, ⌊4,000,000/H⌋, ⌊1,500,000/K⌋) to the unused allowance.
  Consequently N + A ≤ min(40,000, ⌊10,000,000/H⌋, ⌊4,500,000/K⌋). Clearing the search queue
  preserves every previously allocated node and action and releases no allowance.
  A truck edge needs at most three nodes and one action. A ferry with m ports needs at most
  m nodes and m(m − 1) commands per group. The prechecks reserve enough room in both cases.
  There are at most 255 non-RESET actions at each node. The table uses N·(H + 1) bytes of
  entries, one per state and horizon including zero. The solver also stores two value rows,
  H + 1 initial-state values and O(N + A) graph records besides the keys and strings. Its
  time is O(H·(N + A)). Each sail sum and its following updates visit the same source list,
  with one entry per command. The temporary search frontier may contain stale priorities,
  at most one entry per scheduling call. Search storage is subject to B.3. After construction
  the initial graph retains the keyed action lists, decision bytes and H + 1 initial-state values.
- **Local tables.** A local graph starts with one node already charged for K0. Its remaining
  allowance is reduced to at most min(3,200, ⌊1,000,000/H⌋, ⌊300,000/K⌋) before the observed
  root is added. Thus N + A is at most one plus that minimum. The table and frontier bounds
  above apply separately. The cache retains up to eight tables keyed by observed roots, shared
  by all horizons. The active table references a cached entry. During insertion there can be
  one additional table before eviction. All use the same H + 1 restart values.
- **Per search.** All four structures are capped (B.3), and `closed` ⊆ dom(`gbest`).
- **Travel matrices.** The memo holds at most 2T per-truck matrices and at most 2(T+1)² matrices Dm, each n × n.
- **The aboard rows.** `_rows` holds one row of n numbers per (matrix, disembark cost, ferry, port), so at most
  (2T + 2(T+1)²)·T·Σ_f m_f rows.
- **The `_pick` cache.** It holds at most one candidate list per decision that computed candidates.
- **Deliveries per plan.** Every plan the controller holds has at most P² deliveries. A single `_make_plan` stops at
  the goal step (ex2.py:894–898), and before it no package is delivered twice, since a delivered package stays
  delivered until the goal. A plan of `_candidates` (ex2.py:1602–1664) is one such plan, two in a row, or at most
  |feas| ≤ P in a row (the greedy orders); a drift patch and a kept rest are suffixes of a plan. After a goal step the
  world is back at K0, so a later part can deliver a package again: from a key where a truck carries A at A's
  destination, a plan for B unloads A first, reaches the goal with B, and then delivers A again (A, B, A with P = 2;
  Part G item 14). For the candidates in C the bound is P, by Lemma E.5.
- **Plan laws.** There are at most D rows per law, including rows for rescues that beat the nominal route.
  Each row can store one nominal cdf, two arrays for cumulative rescue probabilities, and up to three
  arrays for goal completion probabilities and cumulative bonuses. The exponent array is omitted for
  goal masses that all fit exactly as normal doubles or zero (D.7). Each array has at most L + 1 entries.
  Including `fin` separately gives at most (6D + 1)·(L + 1) entries per law, or |C|·(6P + 1)·(H + 1)
  entries across the initial laws kept by the constructor (E.5).
- **Cache accounting.** `_law` retains at most LAW_CACHE = 256 other laws and at most LAW_WORDS = 2,000,000
  counted 8-byte words besides the newest. It charges two words per array entry, WORDS_ROW = 72 per row,
  twice WORDS_ROW per law and CRED_WORDS = 56 per distribution. A goal distribution adds BONUS_WORDS = 20
  and a stored cutoff adds CUTOFF_WORDS = 24. The newest law can add O(P²·H) entries.
  On 64-bit CPython, allowing 32 bytes per small numeric object, a 112-byte row tuple, one weight pair
  with its numbers (128 bytes), the index, mean and a list slot use about 312 bytes before the nominal
  cdf. Allowing 152 + 8.5·length bytes for an array including spare capacity gives less than 8·(72 + 2·length)
  for the row. A distribution's triple and first turn use about 96 bytes. With two arrays of length m
  this is about 400 + 17m bytes, within 8·(56 + 4m). The extra 20 words cover a third array header and
  one tuple slot, and 24 words cover a triple with its numbers. The per-law allowance covers the law
  tuple, list header and cache bookkeeping. This is a size estimate. Allocator overhead,
  fragmentation and build-specific differences are outside the count.
- **Temporary storage.** Pending rescues hold snapshots and candidate routes. The time masses in `items`
  are temporary. The work charges of D.7 cover their allocation, including the plain goal mass arrays.
  The model retains no separate rescue tables.

**Lemma B.7 (the re-pick share).** Let R be the total measured time of the picks made after failed attempts (`rp_time`,
the clock read just before and just after each such call of `_pick`). Each such call gets `cap` = 0.05·limit − R.
Then R, counted up to the end of the last such call that computes candidates, is at most 0.05·limit + Ω + 12δ.
After R > 0.05·limit − 0.1 s, these calls compute no candidates; they only evaluate cached ones, which is part of
the W_t. Every call made at the decision right after a failed attempt is such a call: also when the first check of
the plan's use (F.3 item 6) takes place at the same decision, and also when the failure left no plan to follow and
`_replan` picks (at K0 when no plan of the cycle choice can finish in the steps left).

*Proof.* Let the last such call that computes candidates start when the total is R_k. It computes candidates only if
`cap` = 0.05·limit − R_k ≥ 0.1 s, and by B.4 item 5 it ends within cap + Ω + 10δ of its first reading, which is within
δ of the reading that starts its measurement; the closing reading comes within δ more. So the total after it is at most
R_k + (0.05·limit − R_k) + Ω + 12δ. A call made when R > 0.05·limit − 0.1 s has `cap` < 0.1 s and computes no
candidates (on a cache miss `_pick` returns at `cap` < 0.1 whatever the clock says, B.4 item 5; with `cap` = 0.1
exactly it may build). In the code, a decision with a
recorded failure (ex2.py:1869–1881) calls `_pick` in two places only: the re-pick of the current plan
(ex2.py:1902–1927), and `_replan`, which `_choose` calls with the failure flag when no plan is left to follow
(ex2.py:1898, 1974–2004). Both go through the timed call with `cap`. ∎

The fourth version only checked R < 0.05·limit before a call and then gave the call the full budget (up to 1.5 s),
so the total could pass the share by almost 1.5 s (review finding R5-4). The fifth gave the cap, but a decision that
was both the first check of a use and right after a failure took the untimed path without a cap (review finding
R6-2). The sixth timed that path, but not the pick of `_replan` after a failure that left no plan: with H = 3, one
truck with s = 0.5 and a LOAD, DRIVE, UNLOAD delivery, a failed LOAD leaves 2 steps at K0, no candidate can finish,
and `_replan` picked without a cap (review finding R7-1).

---

## Part C. Plans are executable

**Notation.**

- **Keys.** For a search node s = (φ, τ, ρ, π) with fixed alive vector α, let key(s) = (τ, ρ, π, α).
- **Matching.** A reachable state S matches s if κ(S) = key(s).
- **Successors.** `expand(s)` (ex2.py:528–691) returns triples (a, s′, c), where a is a macro action and c its cost.
- **Primitive steps.** `Model.expand` (ex2.py:855) turns macros into primitive steps `_Step(action, before, after, …)`.
- **Planned probabilities.** The code plans with s̃_t = s_t if s_t ≥ PMIN = 10⁻¹² and s̃_t = 0 otherwise, and with
  q̃_f = q̂_f if q̂_f ≥ PMIN and q̃_f = 0 otherwise (q̂_f below; the note after D.2 discusses the cutoff). Every cost
  below uses s̃ and q̃. Where s̃_t > 0 (q̃_f > 0) they equal the physical s_t (q̂_f).
- **Live trucks.** `live` is the set of trucks of the search that are alive and have s̃_t > 0 (`cact` < ∞).
- **Usable ferries.** `act_ferries` are the ferries of the search with `csail` < ∞.
- **Plan costs.** The cost of a primitive step is:
  - `cdrive[t]` for DRIVE and BOARD;
  - `csail[f]` for SAIL;
  - `cact[t]` for the other actions of truck t.
- **Alternative costs.** In C.1–C.3, `cdrive` means the local cost vector in the search.
  E.9 sometimes adds RISK_EXTRA·`kdrive[t]` to the nominal cost of each DRIVE and BOARD.
  This preserves precisely the finite entries and multiplies the surcharge by the number of
  edges in a macro drive. The stored travel matrices and the cycle planner always use nominal costs.
- **Aimed ferries.** Ferry f is *aimed* (`aim[f]`, ex2.py:215–225) if m_f ≥ 3 and (1 − q_f)/(m_f − 1) > q_f. Its
  effective success probability is q̂_f = (1 − q_f)/(m_f − 1) if it is aimed and q̂_f = q_f otherwise, and
  `csail[f]` = 1/q̃_f (∞ if q̃_f = 0, that is, if q̂_f < PMIN).
- **`sail_action(f, a, b)`** (ex2.py:285) is SAIL{f, a, b} for a ferry that is not aimed, and SAIL{f, a, x} for an
  aimed ferry, where x is the first port of P_f outside {a, b}. It exists because m_f ≥ 3.

**Lemma C.1 (next hop).** For every x and every v ≠ x with rd(v,x) < ∞, u = `toward[x][v]` satisfies u ∈ N(v)
and rd(u,x) = rd(v,x) − 1.

*Proof.*

- **What `toward[x]` is.** It is the parent array of a breadth-first search from x on `adj`, which is built from the symmetric `game.neighbors` (ex2.py:130–152).
- **The parent.** hop[v] = u is set when v is discovered from u. So v ∈ adj[u], hence u ∈ adj[v], and dist[v] = dist[u] + 1.
- **Symmetry.** rd is symmetric because the graph is undirected. ∎

**Lemma C.2 (successor soundness).** Let S be reachable and match s, and let (a, s′, c) ∈ expand(s) with c < ∞,
where a expands to primitive actions a₁, …, a_m. Then:

- a₁ is legal in S;
- each a_i has an outcome of positive probability, its *success*, and if a₁, …, a_i all succeed, a_{i+1} is legal in the resulting state;
- if all succeed, the result matches s′ (focus ignored). The exception is an UNLOAD that delivers the last package: its result is S0.

For every successor, also those with c = ∞, c equals the sum of the primitive step costs.

**Successors of infinite cost.** `expand` can return successors with c = ∞, and for them the second item is false.
Example from the review: a truck with s_t = 1 and d_t = 1 is in `live` (its `cact` is 1), but `cdrive[t]` = ∞, and
its DRIVE and BOARD successors have planned success probability (1 − d_t)·s̃_t = 0. The search drops every such successor
before it is stored, by the test `g2 >= ub` (ex2.py:736), because g2 = ∞ ≥ ub always holds. So no node reached
through one is ever stored, expanded or returned, and every macro in a returned plan has finite cost. The previous
version stated the lemma for all successors, which was false as written.

*Proof.* Let l = τ_t when truck t stands. Each case below names the macro, checks legality (§1.3, Lemma A.1) and
checks the effect. For truck actions, success is the engine's success. For LOAD, UNLOAD, RESCUE and DISEMBARK its
probability is s_t ≥ s̃_t > 0 (t ∈ `live`). For DRIVE and BOARD it is (1 − d_t)·s_t, and c < ∞ means
`cdrive[t]` < ∞, which by its definition (ex2.py:199–212) means (1 − d_t)·s̃_t > 0, so s̃_t = s_t and
(1 − d_t)·s_t > 0.

- **Forced UNLOAD (ex2.py:555–567).**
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
- **Relay UNLOAD (ex2.py:619–625).**
  - *Condition.* t ∈ live stands at l, l ∈ `relay` or `cdrive[t]` = ∞, and p is a target inside t.
  - *Legal.* Yes.
  - *Effect.* The forced-unload rule returns first whenever some package inside a live truck has its goal at that truck's location. So here g_p ≠ l, success leaves p lying at l, and π_p = l.
- **BOARD ("B", t, f).**
  - *Condition.* f ∈ `act_ferries`, ρ_f = l, and occ_f < k_f. Here occ_f = |{i : τ_i = n+f}| = aboard_f by A.1(2).
  - *Legal.* Yes.
  - *Effect.* τ_t = n+f.
- **DRIVE macro ("D", t, x) (ex2.py:640–666).**
  - *Condition.* x ≠ l and rd(l,x) < ∞.
  - *Primitive steps.* `Model.expand` emits DRIVE{t, v, toward[x][v]} until v = x (ex2.py:865–875).
  - *Legal.* By Lemma C.1, each step is legal once the earlier ones succeeded.
  - *Effect.* The loop ends after exactly rd(l,x) steps, at x. The cost rd(l,x)·cdrive[t] is the sum of the step costs.
- **SAIL ("S", f, b) (ex2.py:667–691).**
  - *Condition.* φ = −1, f ∈ `act_ferries`, b ∈ P_f and b ≠ a := ρ_f.
  - *Primitive step.* `sail_action(f, a, b)` (ex2.py:918–924).
  - *Legal.* The ferry is at a. The target is b, or a port x ∈ P_f ∖ {a, b}. Either way it is a port of f other than a.
  - *Success.* The ferry ends at b, which is s′. For a ferry that is not aimed, this is the engine's success, with probability q_f = q̂_f. For an aimed ferry, it is an engine *failure* that lands on b: the failure draws uniformly from P_f ∖ {x}, which has m_f − 1 ports and contains b, so the probability is (1 − q_f)/(m_f − 1) = q̂_f. In both cases q̂_f = q̃_f > 0 because `csail[f]` < ∞.

`Model.expand` applies each macro to a running key `cur` that starts at the plan's start key. By induction, `cur` is
the key of the state reached when all earlier steps succeed. So each step's `before` and `after` are the keys before
and after its success. ∎

**Lemma C.3 (canonical forms).** A *class* is a maximal set of packages with equal (w_p, g_p, [p is a target]). Let
σ be a permutation of packages that maps every class to itself. It acts on nodes by moving π values:
(σs)_{π, σ(p)} = s_{π, p}.

*Definitions.*

- **Search paths and c\*.** The search tests for the goal when it pops a node and never expands a goal node
  (ex2.py:718–731). So call a path in the successor graph a *search path* if no node before its last one is a goal
  node, and let c\*(s) be the least cost of a search path from s to a goal node (∞ if there is none).
- **Forced pairs.** F(s) is the set of pairs (p, t) with t ∈ `live`, t standing at l = τ_t < n, π_p = n+t and
  g_p = l. The node s is *forced* if F(s) ≠ ∅.
- **The forced rule (ex2.py:555–567).** If s is forced, expand(s) returns exactly one successor: for the first truck t
  in the order of `live` that appears in F(s), it unloads the package p with (p, t) ∈ F(s) that has the smallest
  `uorder[p]` = ([p is not a target], −r̄_p, p) (ex2.py:426–427), sets π_p = −1 and φ = −1, at cost `cact[t]`. So
  the order is: trucks in `live` order; inside a truck, targets first, then higher mean reward, then lower index.

Then:

1. for every node s that is not forced and every (a, s′, c) ∈ expand(s), there is (a″, σs′, c) ∈ expand(σs), and the
   same holds with s and σs exchanged;
2. F(σs) = {(σ(p), t) : (p, t) ∈ F(s)}, the goal test is invariant under σ, and so is h in exact arithmetic (A-FP);
3. c\*(σs) = c\*(s) for every node s.

`canon` (ex2.py:432–451) maps a node to one member of its σ-orbit: it sorts the π values inside every class with at
least 2 members. Two nodes with the same canonical form have equal φ, τ and ρ, and the same multiset of π values in
every class, so one is σ of the other for such a σ. Therefore:

4. keying `closed`, `gbest` and `hcache` by canonical form merges only nodes with the same c\*, and, in exact
   arithmetic, the same h;
5. every returned action sequence is a real path.

*Proof.*

- **What `expand` and `h` read.** They use a package only through π_p, w_p, g_p and target membership, with one
  exception: the forced rule also reads r̄_p and the index p, through `uorder`. The tables `carriers` and `hl` depend
  only on w_p.
- **(1).** In a node that is not forced, every successor is generated from a package, a truck, a ferry or a location
  by conditions on these class properties, or on sets that a class-preserving renaming leaves unchanged (for example
  the set of locations where a target lies). `uorder` is not read. Renaming packages inside classes therefore renames
  the successors: σs′ is a successor of σs, by the same kind of action, at the same cost.
- **(2).** (σs)_{π,σ(p)} = s_{π,p}, g_{σ(p)} = g_p, and τ is unchanged, which gives F(σs). The goal test asks that
  every target has π = −1, and σ maps targets to targets. `h` sums and maximizes over the targets terms that depend on
  a package only through π_p, w_p and g_p (F.1), and a renaming only reorders them. In exact arithmetic that does not
  change h. In floating point it can: `h` adds the terms in the order of the targets, and addition is not
  associative. With three identical targets at one pickup, one road from their common destination, and two trucks
  with s = 0.5 and 0.7 and no death, the slower truck loading the first or the last of them gives two nodes with one
  canonical form whose handling sums are 2 + 2/0.7 + 2/0.7 and 2/0.7 + 2/0.7 + 2, and hlow = 9.142857142857144 and
  9.142857142857142 (review finding R10-4; the ninth version claimed invariance without (A-FP)). `hcache` then gives
  both nodes the value of the first one computed. This touches only the search's order and pruning, whose
  guarantees (F.1) already assume (A-FP); items 1, 3 and 5 are about the successor graph and the real costs of its
  edges (c\* is a sum of edge costs, a real number, whatever order the search adds them in), and do not need it.
- **The forced chain.** Let s be forced. A forced unload removes one pair from F and adds none: no truck moves and no
  package enters a truck. So from s the successor graph is a single chain x₀ = s, x₁, …, x_N with N = |F(s)|, in which
  every node before x_N has exactly one successor and every pair of F(s) is unloaded once. Its end e(s) = x_N is s
  with π_p = −1 for every (p, t) ∈ F(s) and φ = −1. Its cost is Σ_{(p,t)∈F(s)} `cact[t]`, whatever the order. By (2),
  e(σs) = σ e(s), and the chain of σs has the same cost.
- **Goal nodes on the chain.** If some target with π ≥ 0 in s is not in a pair of F(s), no node of the chain is a
  goal node, and by (2) the same holds for σs. Otherwise the first goal node of the chain is reached when the last
  target of the chain is unloaded. In the chain's order (trucks in `live` order, targets first inside each truck),
  that happens right after the targets of the last truck t′ (in `live` order) that carries a target of F(s). Its cost
  is the cost of all pairs of the trucks before t′, plus `cact[t′]` times the number of targets of t′ in F(s). This
  depends only on how many targets and how many non-targets each truck carries in F(s), and by (2) these numbers are
  the same for σs. So the cost to the first goal node of the chain is the same for s and σs.
- **(3).** I show c\*(σs) ≤ c\*(s) by induction on the number of edges of a search path from s to a goal node; the
  reverse follows with σ⁻¹, which also maps every class to itself.
  - *No edges.* s is a goal node, so σs is one by (2).
  - *s not forced.* The path is s → s′ followed by a shorter search path from s′. By (1), σs → σs′ is an edge of the
    same cost, and by induction σs′ has a search path at most as costly as the rest.
  - *s forced (and not a goal node).* The path must follow the chain. If the chain contains a goal node, the path
    ends at the first one, and σs reaches a goal node at the same cost (previous item). Otherwise the path runs
    through the whole chain to e(s) and continues with a shorter search path from e(s). The chain of σs reaches
    e(σs) = σ e(s) at the same cost and with no goal node on the way, and by induction σ e(s) has a search path at
    most as costly as the rest.
- **(4).** By (2) and (3).
- **(5): par entries.** `par` is keyed by real nodes, and par[x] = (y, a) records a real successor x of y.
- **(5): par entries stay fixed.** After x is expanded, canon(x) is in `closed`. Every later child whose canonical form is closed is skipped before `par` is written. So par[x] never changes after x is expanded.
- **(5): following par.** From the returned node, the chain visits nodes in strictly decreasing order of expansion, so it ends, and it ends at the start node, the only node with par = `None`. ∎

*Why the step-by-step claim was dropped.* The previous version claimed (1) for forced nodes too, with an order of
forced unloads that was the same for every member of a class. Ordering by reward breaks that: say truck t stands at
l and carries p₁ (reward 10) and p₃ (reward 5, another class), both with goal l, and p₂ (same class as p₁, reward 1)
lies elsewhere. The node unloads p₁ first; after swapping p₁ and p₂ it unloads p₃ first. The two successors are not
renamings of each other, but the ends of the two forced chains are, at equal cost, and that is all (3) needs.

*Why unloads go by reward* (review finding R2-3). Inside one forced chain the order of a truck's targets does not
change any cost, but `_eval` counts deliveries in plan order, and when the horizon cuts a plan short the first ones
are the ones collected. In the reviewer's example (H = 8, one truck brings packages worth 10, 10 and 8 to the same
place, and only two of the three unloads fit before the horizon ends), the previous order (targets first, then by
class) unloaded the package worth 8 first, and the controller earned 18. With the reward order it earns 20, the
optimum.

*The first version was wrong here too* (review finding 2). It picked the forced unload with the smallest package
index across all classes, without putting targets first. Example: one truck at location 1 carries packages 20 and 21
(state A) or 21 and 22 (state B), the other package is delivered, all three weigh 1 and have goal 1, and the targets
are 20 and 22. A and B have the same canonical form. Under that rule, A unloads 20 and is done (cost 1), while B
unloads the non-target 21 first (cost 2). With targets first inside each truck, both cost 1, as (3) requires.

**Lemma C.4 (independent components).** Let u(l) = `ucomp[l]` (ex2.py:165–179) be the connected component of l in the
graph whose edges are the roads and, for each ferry, the pairs of its ports. Give each object a component:

- a truck: the component of its position (its ferry's port if it is aboard);
- a ferry: the component of its ports (one component, because its ports are joined);
- an undelivered package: the component of its location, or of its truck's position.

Call DRIVE, BOARD, DISEMBARK, LOAD, UNLOAD, RESCUE and SAIL the *local* actions. RESET, and the free reset that the
engine adds after the goal (§1.3), are not local: they move every object of every component back to S0. Then:

- no local action changes the component of any object;
- the precondition and the effect of a local action involve objects of one component only, except for the free reset
  that may follow it.

So macros planned separately for different components from the same key can be run one after the other. This is what
`plan` (ex2.py:798) does. The two resets do not break this: a plan never contains RESET (its steps are the edges of
`Model.expand`, which generates local actions only), and the free reset can follow only the step that delivers the last
undelivered package, and that is the last step of the plan (Theorem C.5, proof of item 4), so no later macro is run from the state the free
reset produced.

*Proof.*

- **Components never change.** Trucks move along roads or with a ferry between that ferry's ports. Packages move only inside trucks. Ferries move among their own ports, also when a SAIL fails.
- **Resets keep components too.** By the previous item and induction from S0, every object's component in a reachable
  state equals its component in S0. A reset puts every object back at its S0 position, so the components stay the
  same across resets as well (a delivered package has no component, and gets its S0 one back). This is not needed for
  plans, but it lets the components be computed once, in the constructor.
- **Local actions stay inside one component.** Each precondition in §1.3 involves:
  - one truck and the objects at its location;
  - or one ferry and its ports;
  - or one ferry and the trucks aboard it.
  The same holds for each effect, apart from the free reset after the goal. A RESCUE involves two trucks and a package
  at one location, so one component.
- **The search of component u.** It receives only u's trucks and ferries, and its targets are u's packages. A forced unload delivers only a package inside a truck of u.
- **Delivered targets.** `plan` skips every target that is already delivered (π = −1) in its key (ex2.py:804–805). The
  previous version did not, and grouped such a package under `ucomp[−1]`, the component of location n − 1 (review
  finding R2-4). That did not make plans unsound, since a search treats π = −1 as delivered, but it could start a
  needless search and counted the delivered package's reward when ordering components. ∎

**Theorem C.5 (plan soundness).** Let Π = (σ₀, …, σ_{m−1}) be any plan the controller can hold. It may be built by:

- `_make_plan` (ex2.py:1592);
- a concatenation in `_candidates` (ex2.py:1602–1664): "p first, then the rest", and the prefixes of the two greedy chains;
- `_patch_drift` (ex2.py:1951).

Write β_i = σ_i.before and α_i = σ_i.after. Then:

1. β₀ is the key Π was built from (for a patched plan, the current key), and β_{i+1} = α_i;
2. for every reachable S with κ(S) = β_i, σ_i.action ∈ Legal(S), and its success (Lemma C.2) has positive probability and leads to a state with key α_i;
3. σ_i.goal is true exactly when σ_i delivers the last package that is undelivered in β_i, and then α_i = K0 := κ(S0);
4. m ≥ 1, and σ_{m−1} is an UNLOAD that delivers a target package.

*Proof.*

- **Single `_make_plan`.** Items 1–3 follow from Lemmas C.2 and C.4, macro by macro. `Model.expand` stops right after the goal step (ex2.py:894–898).
- **Concatenations.** Each later part was planned from the `after` key of the earlier part's last step, with only the
  packages that are still undelivered in that key as targets (ex2.py:1626–1632, 1655–1664). An earlier part can deliver
  a package that is not its target, by a forced unload of a package that was already inside a truck.
- **Patched plans.** See Theorem C.7(c).
- **Item 4: the last macro.** A search returns only when every target has π = −1 (ex2.py:718–731), and only an UNLOAD at the goal sets π to −1. A node on the returned path before its end was expanded, so it was not a goal node. So the last macro is a delivery of a target, and a goal step can only be the last step of one search. Components are planned for disjoint sets of undelivered packages, so the goal cannot be reached before the last component's last macro either.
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

**Theorem C.7 (plan tracking).** Suppose the cycle planner returned σ_i with `last` = i in state S,
κ(S) = β_i. Let S′ be the next state. If the graph covers κ(S′), C.9 applies and tracking is cleared.
Otherwise exactly one of these cases holds and the code (ex2.py:1867–1882) reacts as stated.

- **(a) Success.** κ(S′) = α_i. It sets `pi = i+1`, and κ(S′) = β_{i+1} by C.5(1). If σ_i was a goal step, it also sets `goal_done`, and `_start_cycle` then runs with the rest of the plan as one of its options (ex2.py:1884–1889).
- **(b) No effect.** κ(S′) = β_i. This happens after a failed truck action, or a SAIL whose ferry landed on its start port a. It sets `pi = i` and records a failed attempt (`failed`, used by F.3 item 6). By Lemma A.2, S′ = S, so σ_i is legal again.
- **(c) SAIL to b landed on a port c ∉ {a, b}.** κ(S′) differs from β_i only in ρ_f = c. For a ferry that is not aimed this is a drift; for an aimed ferry it includes the engine's success, which lands on x.
  - `_patch_drift` builds σ′ with action `sail_action(f, c, b)`, before = κ(S′) and after = α_i, followed by σ_{i+1}, … (ex2.py:1966), and the tracking code records a failed attempt: the step did not reach α_i.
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
- **The order of the code.** The code tests (a), then (b), then `_patch_drift`. `_patch_drift` returns `True` exactly when the step is a SAIL, the key differs from β_i only at ρ_f, and the new port is ≠ b (ex2.py:1953–1972). Everything else is (d). ∎

**Corollary C.8 (plan steps are always legal).** Assume (A-PY). Whenever `_choose` returns `self.plan.steps[self.pi].action`, the current key equals that step's `before`, so the action is legal by C.5(2).

*Proof.* Every assignment of (`plan`, `pi`) keeps κ(S) = β_pi:

- `_start_cycle` (ex2.py:1937): it runs only at key K0. It takes a candidate built at K0 with `pi = 0`, or the kept rest (Π, `pi`) of the current plan with 0 < `pi` < |Π|, where β_pi = κ(S) = K0 by tracking (Theorem C.7): after a goal step i, `pi` = i+1 and β_{i+1} = α_i = K0; after a failed attempt, β_pi is the key itself;
- `_replan` and `_pick`: plans built from the current key, or taken from the cache entry for that key, with `pi = 0`;
- the re-pick (F.3 item 6): the same;
- tracking: by Theorem C.7.

Returning an action from either graph clears the old plan. If neither graph supplies the next
action, the cycle planner must therefore start from the observed key. ∎

**Lemma C.9 (graph actions).** Every stored choice is legal when looked up by the current world key
(ex2.py:1861–1865).

*Proof.* Equal keys determine equal states (A.2). The graph never merges states using the search
canonicalization. The initial truck actions come from C.5. Additional searches use the same legal
successors of C.2. Restricting truck actions to a subset at any search start removes choices.
All trucks remain in the state for loads and ferry occupancy, including those carried by a SAIL.
The alternative costs change no successor condition or effect. The predecessor chain of a
successful search consists of actual generated successors (C.3), so `_Model.expand` yields legal
steps from the new start key. A DRIVE or BOARD death changes only the acting truck's alive flag.
This gives the exact key from which to plan a recovery.

For a SAIL, the group fixes every field except that ferry's port. The aboard trucks remain aboard,
including all their cargo. Each command goes to a distinct allowed port. At an alternate port every
aboard truck may DISEMBARK. This is also the transition used for the additional landing routes.
Thus these edges are legal even when the original route would have kept sailing. Each node assigns
index zero to RESET and a distinct byte index to every added action in insertion order. Reading
the tuple in the same order returns that action. An entry with no route action is omitted.
The argument also holds for a graph started from an observed state (E.10). Both active and
cached local tables use the full observed key for each decision and index it by the current
turns remaining. Reusing a table cannot continue a route from an unmatched key. The final
check in A.5 applies in all cases. ∎

---

## Part D. Probability bookkeeping (exact)

**D.1 One attempt** (from §1.3 and (A-RNG)):

- **LOAD, UNLOAD, RESCUE, DISEMBARK by truck t.** The attempt succeeds w.p. s_t; otherwise nothing happens.
- **DRIVE and BOARD by truck t.** The truck dies w.p. d_t, succeeds w.p. (1−d_t)·s_t, and otherwise nothing happens.
  Let π_t = d_t + (1−d_t)·s_t be the probability that an attempt *resolves*.
- **A planned SAIL of ferry f to b, from a port c ≠ b.** The engine action is `sail_action(f, c, b)`. The ferry reaches b w.p. q̂_f (Lemma C.2); otherwise it stays at c or lands on another port ≠ b.

**Lemma D.2 (geometric attempts).** Suppose each attempt succeeds independently w.p. p > 0, and failures change nothing. Then the number N of
attempts up to and including the success has P(N = k) = (1−p)^{k−1}·p, E[N] = 1/p, and Var[N] = (1−p)/p².

This is the standard geometric law. These are `mact` and `vact` (ex2.py:191–197).

**Physical and planned probabilities (PMIN).** Lemmas D.2–D.4 are about the problem's own probabilities s_t, d_t
and q_f, and about q̂_f, the chance per attempt that a SAIL reaches its target (D.4). The code plans with

- s̃_t = s_t if s_t ≥ PMIN = 10⁻¹², and s̃_t = 0 otherwise (ex2.py:187–188);
- q̃_f = q̂_f if q̂_f ≥ PMIN, and q̃_f = 0 otherwise (ex2.py:221–222),

and computes every cost and moment from s̃ and q̃. So when s̃_t > 0 (q̃_f > 0) the code's numbers are the physical
moments of D.2–D.4, and when s̃_t = 0 < s_t (q̃_f = 0 < q̂_f) the code sets them to ∞, although the physical mean
1/s_t (1/q̂_f) is finite, if larger than 10¹². Such a truck or ferry is never used by a plan. The rule keeps the
moments finite: for s = 10⁻²⁰⁰ the product s·s underflows to 0, and (1−s)/(s·s) raised `ZeroDivisionError` in the
constructor (review finding R3-3). For s_t ≥ PMIN, 1/s_t ≤ 10¹², (1−s_t)/s_t² ≤ 10²⁴, and
π_t = d_t·1 + (1−d_t)·s_t ≥ s_t ≥ 10⁻¹², so π_t² does not underflow either.

*What the cutoff can cost.* Let M̃ be the problem in which every attempt of a truck with s_t < PMIN fails (its death
chance unchanged), and every SAIL of a ferry with q̂_f < PMIN fails. For a ferry with 2 ports a failed SAIL stays
where it is, in M as in M̃; a ferry with 3 or more ports has q̂_f ≥ (1−q_f)/(m_f−1), so q̂_f < PMIN would need more
than 10¹² ports, and I leave that case out. Couple M and M̃ by using the same random draws. The two runs of any
policy agree until an attempt that succeeds in M but fails in M̃. A run makes at most H attempts, each of these
succeeds with probability below PMIN, so the runs differ with probability at most H·PMIN (union bound). Let R_max be
the largest total reward of a run (R_max ≤ H·(max_p max R_p + G)). Then every policy's expected reward differs between
M and M̃ by at most H·PMIN·R_max, and a policy that is optimal in M̃ loses at most 2·H·PMIN·R_max in M against the
optimum of M. This is small compared with R_max, but not compared with the optimal value itself: if the only truck
that can deliver a package has s < PMIN, and the package's reward is large enough, the optimum of M is far above 0
while the controller earns nothing from it. The rewards in the problem format have no bound, so the cutoff is a
practical choice, not a lossless one.
The previous version said "nothing useful is lost", which does not follow (fourth review).

**Lemma D.3 (DRIVE and BOARD).** Repeat a DRIVE or BOARD of truck t until it resolves, with (1−d_t)·s_t > 0. Let N
be the number of attempts and O ∈ {success, death} the outcome. Then:

- N ~ Geometric(π_t);
- P(O = success) = (1−d_t)·s_t / π_t;
- N and O are independent.

*Proof.* P(N = k, O = success) = (1−π_t)^{k−1}·(1−d_t)·s_t = [(1−π_t)^{k−1}·π_t] · [(1−d_t)·s_t/π_t], and in the same way
P(N = k, O = death) = [(1−π_t)^{k−1}·π_t] · [d_t/π_t]. The joint law is a product. ∎

These are `mdrive` = 1/π, `vdrive` = (1−π)/π² and `sdrive` = (1−d)·s/π (ex2.py:199–212).

**Lemma D.4 (SAIL: aiming, and why it is optimal).** Let f be a ferry with m = m_f ports and success probability q,
let b ∈ P_f, and let the ferry start at a port c ≠ b. Since b and c are two different ports of f, m ≥ 2. (A ferry with
one port has no legal SAIL at all, and the planner gives it no sail edges.) Let q̂_f = (1−q)/(m−1) if `aim[f]`, which
holds iff m ≥ 3 and (1−q)/(m−1) > q, and q̂_f = q otherwise (ex2.py:215–225). The code plans with q̃_f (q̂_f, or 0 if
q̂_f < PMIN; see the note after D.2).

1. **The keep-trying rule.** Define the hypothetical rule *keep-sailing*: while the ferry is not at b, send
   `sail_action(f, c, b)` from its current port c. This is what tracking does when the controller keeps following
   the plan: C.7 (b) leaves the step in place and C.7 (c) patches it to start from c. The controller itself need not
   keep trying (C.7: it may RESET or switch plans), so item 1 describes this rule, not the controller's run. Under
   keep-sailing every attempt reaches b w.p. q̂_f, whatever the current port. If q̂_f > 0, the number of attempts is
   Geometric(q̂_f). If moreover q̂_f ≥ PMIN (so q̃_f = q̂_f), its mean and variance are `csail` and `vsail`
   (ex2.py:215–225). If q̂_f < PMIN, the code has q̃_f = 0 and `csail` = ∞, although for 0 < q̂_f < PMIN the true
   mean 1/q̂_f is finite; then no plan contains a SAIL of f (the search drops every ferry with `csail` = ∞,
   ex2.py:409). If q̂_f = 0 the ferry never reaches b.
2. **Optimality.** Consider any rule that, while the ferry is not at b, picks the next SAIL target as any function of
   the history. Its number of attempts τ until the ferry is at b satisfies E[τ] ≥ 1/p*, where
   p* = max(q, (1−q)/(m−1)) for m ≥ 3 and p* = q for m = 2 (with 1/0 = ∞). The controller's rule has q̂_f = p*, so
   it attains the minimum. If p* = 0 the claim is that τ = ∞ almost surely, which holds because every attempt reaches b
   w.p. 0.

*Proof.*

- **One attempt from c ≠ b.** SAIL{f, c, y} with y = b reaches b w.p. q. With y ∉ {c, b} (possible only if m ≥ 3), the engine succeeds and goes to y w.p. q, and otherwise lands uniformly on P_f ∖ {y} (§1.3), a set of m − 1 ports that contains b. So it reaches b w.p. (1−q)/(m−1).
- **Item 2.** So every attempt, whatever the history, reaches b with conditional probability ≤ p*. By (A-RNG), P(τ > k) ≥ (1 − p*)^k, and E[τ] = Σ_{k≥0} P(τ > k) ≥ 1/p*.
- **Item 1.** Keep-sailing always uses the same kind of target (y = b, or the first port outside {c, b}), so each attempt reaches b w.p. q̂_f independently of the past, and τ is geometric. q̂_f = p* by the definition of `aim`. ∎

Item 2 is about one ferry trip under rules that keep sailing until the ferry is at b. It does not say that the plan
chose the best ports or the best ferry, nor that stopping early is worse. The previous version said that "a planned
SAIL is repeated" by the controller, which contradicted C.7 (review).

Before this version every ferry used SAIL{f, c, b}. With m = 3 and q = 0.01, that needs 100 attempts on average, while
aiming at the third port needs 2.02 (review finding 9). A ferry with q = 0 and 3 or more ports was also treated as
unusable, although aiming reaches b w.p. 1/(m−1). A ferry with q = 0 and 2 ports really is unusable: its failure lands
on its start port.

**Theorem D.5 (plan statistics).**

- **The rule follow(i, j).** From a state with key β_i, send the current plan step; on outcome C.7 (a) move to the
  next step, on (b) send the same step again, on (c) send the patched SAIL; stop when step j has succeeded or a truck
  has died. It never RESETs, re-picks or replans. This is a hypothetical rule: the controller's own run may leave it
  at any decision (C.7).
- **The virtual run.** Run follow(i, j) on the engine with no horizon (no limit on the steps).
- **The attempt counts.** By (A-RNG), we may couple the run with independent families of draws, one family per
  step k, so that the attempts of step k use its own family. Let N_k be the number of attempts that step k needs to
  resolve with its own draws, as in D.2 to D.4 (with the keep-sailing rule of D.4 for a SAIL), and O_k its outcome.
  N_k and O_k are defined even if the run never reaches step k (for example after a death); then they are virtual
  quantities.
- **Notation.** Let T_{i,j} = Σ_{k=i}^{j} N_k, and let E_{i,j} be the event that O_k = success for every k in i..j.
- **Claims.** With m and ls the prefix sums of `_Plan` (ex2.py:1067–1087), in exact arithmetic (A-FP), and for the
  planned probabilities of D.2–D.4 (all positive, since a plan has only steps of finite cost):
  1. E[T_{i,j}] = m[j+1] − m[i];
  2. Var[T_{i,j}] = Σ_{k=i}^{j} var_k, the sum of the step variances of D.2–D.4 (`_Step.var`; since the sixth review
     the plan no longer adds them up, because the exact law of D.7 does not need them);
  3. P(E_{i,j}) = exp(ls[j+1] − ls[i]);
  4. T_{i,j} is independent of E_{i,j}, so E[T_{i,j} | E_{i,j}] = E[T_{i,j}] and Var[T_{i,j} | E_{i,j}] = Var[T_{i,j}];
  5. in the virtual run, step j is completed iff E_{i,j} holds, and then exactly T_{i,j} steps after the start;
  6. **with a horizon:** run follow(i, j) on the real engine with L ≥ 1 steps left, with the same draws. Then step j is
     completed before the run ends iff E_{i,j} holds and T_{i,j} ≤ L, and then at time T_{i,j}.

*Proof.*

- **Independence across steps.** The pairs (N_k, O_k) use disjoint families of draws, so they are independent.
- **Each step.** Each N_k has the law of D.2, D.3 or D.4, and it is independent of its own outcome (D.3; trivial for actions without death).
- **Means and variances.** These add over independent terms.
- **Survival.** P(E_{i,j}) = ∏_k P(O_k = success) = ∏ `sdrive`.
- **Independence of T and E.** The joint law of all (N_k, O_k) is a product of the laws of the N_k and of the O_k, by D.3 and the independence across steps.
- **Item 5.** On E_{i,j} every step i..j succeeds after its N_k attempts, and every attempt uses one step, so step j
  succeeds at attempt T_{i,j}. If O_k = death for some k ≤ j, the run stops at that death and step j is not completed.
- **Item 6.** The real run makes the same attempts as the virtual run, in the same order, until its steps run out
  after its L-th attempt (every attempt uses one step, §1.4). So it completes step j iff the virtual run does so by
  attempt L, which by item 5 is E_{i,j} and T_{i,j} ≤ L. ∎

The previous version stated item 5 for "the run", without saying that it has no horizon; with a horizon it fails
when T_{i,j} > L (review). Item 6 is the statement with the horizon.

**Item 1 in floating point.** The fourth review showed that a difference of prefix sums can lose all of its value:
with a SAIL of q = 2⁻³⁰ (variance about 1.15·10¹⁸) early in a plan, adding a later variance of 2 did not change the
stored prefix sum, so the remaining variance came out as 0 instead of 4 (review finding R4-2). The variances are no
longer used. For the means, `_Plan.mean(a, b)` (ex2.py:1089–1095) returns m[b] − m[a] unless it is below 10⁻⁶ of m[b],
and then sums the step means of a..b−1 directly with `math.fsum`, which rounds the exact sum once. *Why this is enough
(argued, not proved):* the prefix sums add b non-negative numbers, so each is within (b−1)·2⁻⁵³ of its exact value
relative to its size, and a difference of at least 10⁻⁶ of that size is therefore within about 2.2·10⁻¹⁰·b of its
exact value, relatively; below that, the direct sum is used. The step means themselves (1/s and so on) are rounded
once.

*Cost.* `_Plan.law` (ex2.py:1311–1438) asks `mean` for the segments between consecutive deliveries, i..j₁+1,
j₁+1..j₂+1, …, and adds them up; the segments are disjoint, so each step is re-summed at most once per law, and a law
can be reused until eviction at that start and horizon (D.7). The running sums add non-negative numbers, so they add a
relative rounding error of at most D·2⁻⁵³. Before the fifth review `_eval` re-summed the whole prefix for every
delivery (review finding R5-3), and before the sixth it re-summed the segments in every call, so `_compute_V0`
repeated them for every L (review finding R6-3).

**What the stored numbers are not.** They are not the moments of the time until completion or death. Example from
the review (finding 4): LOAD, DRIVE, UNLOAD with s = 1 and d = 0.5. The stored mean is 3. The run ends the plan at
time 3 if the truck survives and stops at time 2 if it dies, so the expected "time until completion or death" is 2.5.
The first version's wording suggested the latter.

The value `-50.0` that `_Plan` uses for a step with survival 0 is never used. A truck with (1−d)·s = 0 has
`cdrive` = ∞, and every macro of cost ∞ is dropped (Lemma C.2).

**Corollary D.6 (what `_eval` uses: the plan's timing, and a lower bound under a recovery policy).** Fix a plan
Π = (σ_a, …, σ_{n−1}) from position a, and the horizon L̂ ≥ 1 for which `_Plan.law(a, L̂)` (ex2.py:1311) computes the
law that `_eval(Π, a, L)` reads for L ≤ L̂ (D.7). Let last = min(n, a + L̂) − 1. Following the nominal
plan cannot reach a step beyond last in time. A rescue can deliver a package assigned to a later step.

- **Probability of a delivery under follow.** For delivery j ≥ a of package p under follow(a, j) on the real engine
  (D.5), the delivery happens before the run ends with probability P(E_{a,j} and T_{a,j} ≤ L) = P(T_{a,j} ≤ L)·sv_j,
  where sv_j = P(E_{a,j}), and its expected reward is r̄_p·P(T_{a,j} ≤ L)·sv_j, because the reward index is uniform.
  For a goal step, G is collected with the same probability. The weights below replace sv_j by a larger number that
  counts the deliveries that a policy that does not stop at the first death still makes.
- **What `_eval` uses for P(T_{a,j} ≤ L).** `_eval` (ex2.py:1768) and the re-pick test `_pfin` (ex2.py:1760) read the
  law of the plan from start a that `_Plan.law` computes. Let n_j = j − a + 1 and r = L − n_j, the spare steps.
  1. **r < 0.** Every N_k ≥ 1, so T_{a,j} ≥ n_j > L and P(T_{a,j} ≤ L) = 0. This zeros the nominal term.
     `_pfin` returns 0 when the nominal end is too far away. Rescue times have their own origins (D.6.3).
  2. **r ≥ 0.** The value is cdf_j[r] of Lemma D.7, exact in exact arithmetic for every r (since the sixth review).
     Earlier versions approximated it beyond 8 spare steps: the normal approximation (to the fourth review), which
     could fall when r grew (R5-1), and then a negative binomial law with the same mean and variance, which put far
     too much weight on a fast finish of a chain of steps with very different chances: 0.0043 instead of 7.7·10⁻⁹
     for ten steps with p = 0.1 followed by a SAIL with q = 0.001, 9 spare steps (review finding R6-1).

Since the thirteenth review the weights are defined by a policy ψ = ψ(Π, a, L̂), the *recovery policy*, and
Theorem D.6b proves that, in exact arithmetic, what `_eval` adds for the deliveries is at most the expected reward
that ψ itself collects from them. The bound applies to ψ. After an observed death the controller
can choose an action from E.9 or replan from the new key (F.3).

**D.6.1 Definitions.** All of them are read off the plan's keys β_k (the key before step k, C.5) and do not depend on
the run.

- *Lethal steps.* A step k is *lethal* if it is a DRIVE or BOARD of a truck u with d_u > 0 (only these can kill, and
  only their own truck, D.1). Its kill chance θ_k = d_u/π_u (`kdrive`, stored in `_Step.kill`) is P(O_k = death),
  and its survival chance is `sdrive` = 1 − θ_k (`_Step.surv`). So the steps that can kill are decided by d > 0
  exactly, not by a rounded survival (R12-3).
- *Segments.* A segment starts at a or immediately after a goal step. It ends at the next goal step or the
  plan's end. Write end(k) for the last step of k's segment.
- *Movers.* A *move* of package q is a LOAD, UNLOAD or RESCUE of q (`_Step.mv` = q). For delivery j of q by truck t,
  the *movers* of q are the trucks with a move of q in j's segment before j.
- *Needs.* For a truck z and a step x, write [z < x] for the event that z survives all its lethal steps of the
  segment that come before x. The *needs* of delivery j of q by t are [t < j] and, for each mover z ≠ t, [z < x_z]
  with x_z its last move of q before j. Their intersection is 𝒜⁰_j. The needs of the segment's *goal* are the needs
  of all its deliveries. Let 𝒜_j = ℬ_j ∩ 𝒜⁰_j, where ℬ_j, the event of *reaching* j's segment, is the intersection of
  the goal needs of all earlier segments from a (ℬ_j is sure in the first segment).
- *Stopped deliveries and the scan.* A death of u at lethal step k stops a later delivery of q in the same
  segment if u delivers it or moves q after k and before that delivery. Let b be the remaining work budget
  before examining k. Scan through at most min(end(k), last + ⌊b/2⌋). Stop just before the first delivery
  beyond last that the death would leave unaffected. Let e_k be the last included step. The code counts
  the stopping probe as work. Packages disappear on delivery until the next segment, so recording the moves
  of u in order detects exactly this condition. Let k⁺ be the last unaffected delivery in (k, e_k], or k
  if none exists. Thus k⁺ ≤ last even when e_k > last.
- *The rescue list* 𝒬_k. `rescue_at` (ex2.py:1114) first collects the recoverable stopped deliveries
  through e_k in plan order as (q, j, place). Eligible packages are those inside u in β_k and those
  at a location ℓ in β_k that no truck other than u moves in (k, k⁺]. Other stopped deliveries are *lost*.
  After charging the steps through k⁺, at most ⌊(L̂ − (k⁺ − a + 1))/2⌋ more deliveries fit. Each needs
  one RESCUE or LOAD and one UNLOAD even without drives or retries. `rescue_at` keeps at most this many entries
  for 𝒬_k. This choice can change which packages a rescuer loads up front. The goal index g_k is e_k
  only if e_k is a goal step, no stopped delivery was lost and the list was never shortened.
- *Possible rescuers* (`rescuers`, ex2.py:1168): the trucks v ≠ u that are alive and on land in β_k, have a finite
  action cost (s̃_v > 0), and have no step in (k, k⁺]. Its *list* is a prefix of 𝒬_k (below). The *rescue* of v:
  if its list has packages inside u, v drives d₀ roads along a shortest road route to u's place (`toward`, C.1)
  and RESCUEs those of them; then, for each package of its list in plan order, if it lies at ℓ, v drives to ℓ
  along a shortest road route and LOADs it, and then v drives to its destination along a shortest road route and
  UNLOADs it. Its list is the longest prefix of 𝒬_k for which v's load (its packages in β_k, the packages rescued
  first, and the one picked up) never exceeds its capacity and every leg has a road route; a truck that cannot drive
  (s̃_v(1 − d_v) = 0) qualifies only if every leg has length 0. The list must not be empty.
- *Rescue steps.* A lethal step k needs room for at least two more actions (a pickup and an UNLOAD).
  The code examines these steps in order while work remains in `RES_WORK` + W, where
  W = n_L·L̂ − n_L(n_L − 1)/2 and n_L = last − a + 1. Step k is a rescue step when 𝒬_k is nonempty,
  a rescuer is possible and the budget admits the rescue after the examination (D.7). These choices use
  only the plan, its start and the law horizon.
- *Chosen rescuer.* Among trucks with a rescue UNLOAD that fits the time law, `_rescue` (ex2.py:1220)
  picks the first in truck order attaining the greatest computed score. With no such truck the rescue has
  no chosen rescuer. The score is the logarithm of the sum of r̄·exp(lf)·P(time ≤ L̂) over its items,
  including a goal item with reward G when eligible. Here lf omits the common log factor `lbase` of D.6.3.
  A zero sum scores −∞. The code adds the logarithms of the factors and uses log-sum-exp across items.
  A very small relative summand can still round away. Ranking includes items whose nominal row lies
  beyond last. The time law charges even steps ψ can skip, so this ranks lower estimates of rescue reward.
  D.6b needs only a fixed choice and that all items for k come from that choice.

**D.6.2 The recovery policy ψ.** From a state with key β_a, ψ walks the plan's steps k = a, a+1, …, last in order.

1. *Skip.* Step k is skipped if its truck is dead, or if it is a move of a package that is not where β_k puts it.
   Otherwise ψ *performs* it as follow does (D.5): it sends the step's action until it resolves (for a SAIL, the
   keep-sailing rule of D.4, with the patched SAIL after a drift).
2. *At a nominal goal.* With no pending rescue, continue from S0 only if the goal was completed, and
   otherwise stop. With a pending rescue, stop if the goal actually completed. On a miss continue to the
   rescue without resetting. A goal step during a pending rescue can only be k⁺.
3. *A rescue.* When u dies at a rescue step k with no rescue pending, walk the plan through k⁺ using
   rules 1 and 2. Run the chosen rescue, if any, and stop. Skip a package action when its package is
   elsewhere. Carry out the prescribed drives even after a skip. Retry each performed rescue action until
   resolution. Stop if the rescuer is dead, a DRIVE kills it, or a rescue UNLOAD completes the goal.
4. *The end.* After last, finish any pending rescue, including when k⁺ = last, and stop. To stop is to
   send RESET until the run ends. No action is sent once the turn budget runs out.

**Lemma D.6a (ψ is well defined).** Every action that ψ sends is legal. More precisely, while ψ walks the plan
(rules 1 to 3), the state S before step k satisfies, with β_k the plan's key:

1. every live truck is where β_k puts it (at the same location, or aboard the same ferry); every dead truck is on
   land, where it died;
2. every ferry is at the port β_k gives;
3. the packages inside each live truck are among those that β_k puts in it, and every truck aboard a ferry in S is
   aboard it in β_k;
4. a truck that is dead in β_k is dead in S.

*Proof.* By induction over k. At k = a, S has key β_a. Let k be a step that ψ reaches.

- *A performed step is legal.* A DRIVE, BOARD or DISEMBARK is performed only for a live truck, which is where β_k
  puts it (1), with the ferry where β_k puts it (2); a BOARD finds room, since the trucks aboard in S are among
  those in β_k (3). A SAIL has no truck and is always legal. A LOAD or UNLOAD of q by t is performed only if t is
  alive and q is where β_k puts it, so at t's place or inside t; a LOAD fits, because t's load in S is part of its
  load in β_k (3). A RESCUE of q from z by t needs z dead at t's place with q inside: β_k has z dead, so z is dead
  in S (4), on land where it died (1); z died before the segment's start or was dead at a, and no step moves a dead
  truck, so that place is z's place in β_k, which is t's place. The step is legal because C.5 makes it legal in β_k.
- *The invariants survive the step.* A performed step that succeeds changes S as it changes β (C.5). A death leaves
  its truck where it was, on land (a DRIVE or BOARD starts on land, §1.3), and it is no longer live, so 1 to 3 hold;
  4 holds because β never kills a truck. A skipped step changes nothing in S: for a dead truck's step, its effect
  in β concerns only that truck and its packages, which 1 and 3 do not constrain; for a skipped LOAD or RESCUE, q
  is not added to t in S, and for a skipped UNLOAD, q is not inside t in S, so 3 holds. A delivery that ψ performs
  is the plan's own delivery at the same step, so ψ's set of delivered packages is part of the plan's at every
  step; the goal (and the automatic reset to S0) can therefore come only at a goal step, and then the state is S0,
  which is β after that step.
- *The rescue.* Apply invariants 1 and 3 **before k**. A live rescuer v is then on land at its place
  in β_k and its actual load is a subset of its nominal load there. It has no step in (k, k⁺]. A SAIL
  cannot move it on land. No actual reset intervenes on a path that starts the rescue, by rule 2.
  These facts preserve its location and load directly. In particular, when k⁺ is a missed goal, the
  nominal state after k⁺ is K0 and need not agree about v. Truck u remains dead where it died.
  A package inside u in the actual state stays there. Only u's steps (skipped) and RESCUEs from
  u could move it, and the plan has no RESCUE from u, which is alive in β. A package q of 𝒬_k that lies at ℓ in S
  at step k stays there: the only moves of q in (k, k⁺] are u's, and they are skipped. The rescue's DRIVEs follow
  roads from v's place; its RESCUE (u dead, same place, q inside u), LOAD (v at ℓ, q at ℓ) and UNLOAD (q inside v)
  are sent only when their package is where the rescue expects, and the RESCUEs and LOADs fit by the choice of the
  list. ∎

**D.6.3 The weights** (`_Keep`, ex2.py:950; `_Plan.law`, ex2.py:1311; `_rescue`, ex2.py:1220). In exact arithmetic:

- *Plain weight.* wd_j = P(𝒜_j): `_Keep` adds the logarithms of the survival chances of the lethal steps in each
  need (ls), and the needs of the goal are, per truck, the longest of its needs (`gcut`). lw0, the logarithm of
  P(ℬ_j), adds the goal needs of the earlier segments. At a goal step, wg = P(ℬ ∩ goal needs).
- *Independence.* The virtual outcome draws of D.5 are independent across steps, including the rescue
  stages. For each truck, intersecting survival prefixes retains the longest prefix. A rescue item also
  requires one specified death after that truck's prefix. Multiply the distinct required outcomes once.
- *Rescue items.* For a rescue step k of u with chosen rescuer v and list entry (q, j) handled as the i-th stage
  of the rescue (stages: each DRIVE, RESCUE, LOAD and UNLOAD of the rescue, in order), let ℱ_{k,q} be the
  intersection of ℬ_k, [u < k], death of u at k (chance θ_k), the prefixes below and survival of the
  rescue DRIVEs through q's UNLOAD. The first three factors have log sum `lbase`. For every z ≠ u with an
  earlier rescue step in this segment, let h_z be its last such step before k. Require **[z < h_z + 1]**,
  including every lethal step through h_z. This is the prefix saved in `_Keep.elig`. A BOARD and subsequent
  rescue-eligible DRIVE with survival 1/2 each give a prefix factor of 1/4 even if the BOARD itself cannot
  trigger a rescue. Also require [v < k] and [z < x_z] for every mover z ≠ u of q before k, where x_z is
  the last such move. The resulting probability is exp(lf) for the full log factor stored by `_rescue`.
  A *goal item* requires g_k to exist and the entire list 𝒬_k to fit. It requires the common events,
  survival of v through the whole rescue, the mover prefixes for all packages in 𝒬_k, the needs of
  all deliveries before k in this segment and those of all unaffected deliveries in (k, k⁺].
- *Time.* Let N′_1, N′_2, … be the attempt counts of the rescue's stages (a DRIVE resolves with chance π_v per
  attempt, a RESCUE, LOAD or UNLOAD with s̃_v), each geometric and drawn from a family of its own. The item's
  *time law* is that of T_{a,k⁺} + N′_1 + … + N′_i: `_rescue` continues the plan's recursion of D.7 after step k⁺
  with one stage per rescue action. Its earliest charged turn is b_i = k⁺ − a + 1 + i. Its time mass at
  t ≥ b_i is the probability of t − b_i failures. Its mass is zero before b_i. This expression is
  independent of the original row's turn n_j.
- *Delivery credit.* Sum exp(lf) times each item's time masses through L, giving cr_j(L). The delivery
  term is min(r̄, r̄·(wd_j·pf_j + cr_j(L))). The nominal part is zero when n_j > L.
- *Goal distribution.* For a goal row j let h_j(t) be the sum of the goal items' weighted time masses
  at turn t, plus wg_j·P(T_{a,j} = t) for the nominal goal. A nominal term beyond L̂ is omitted.
  Its reward term is min(G, G·Σ_{t≤L} h_j(t)). A charged time can exceed the actual time because ψ
  skips actions. E.1 uses the same h_j(t) for continuation.

**Theorem D.6b (the lower bound).** Assume (A-RNG) and exact arithmetic (A-FP). For every L ≤ L̂ and every option
k ≥ 1 of `_eval(Π, a, L)`, the sum of the reward terms of its deliveries (E.1, without the continuation) is at most
the expected reward that ψ collects from those deliveries and their goal rewards within L steps. In particular it is
at most the expected total reward of ψ with L steps left.

*Proof.* Fix a row j for delivery of q by t, with n_j = j − a + 1. The nominal event contributes only
when n_j ≤ L. A rescue can still contribute for n_j > L. The *delivery of row j* is the successful
UNLOAD of q at j or in a rescue that lists (q, j). Different rows pay for different actions
because a package is delivered at most once in a segment, and each earns a
uniform reward with mean r̄ that is independent of everything else. So it suffices to show that the chance that ψ
makes a delivery of row j within L steps is at least wd_j·P(T_{a,j} ≤ L) plus the sum of the item chances (and the
same for the goal reward).

- *Plain part.* If n_j > L the required bound for this part is zero. Otherwise, on 𝒜_j every earlier
  segment's goal needs hold, so every delivery there is performed (by the
  argument below), the goal is completed, and rule 2 never stops ψ. No rescue that ends ψ before j becomes pending:
  a rescue at a step k′ < j of a truck u′ needs u′ to die at k′; if k′ is in j's segment and j > k′⁺, then j is
  stopped by that death (every delivery in (k′⁺, e_{k′}] is), so [u′ survives k′] is one of j's needs; if k′ is in an
  earlier segment, 𝒬_{k′} is not empty and its deliveries' needs, which contain u′'s survival at k′, are among that
  segment's goal needs. If j ≤ k′⁺, ψ still walks to j. Now t is alive at j ([t < j]), and q is where β_j puts it:
  by induction along q's moves in the segment, each mover is alive at its move ([z < x_z]) and finds q where β puts
  it, so it performs the move. (At the segment's start q is where β puts it: the state is β_a or S0.) So ψ performs
  step j, after at most the attempts T_{a,j} (a skipped step makes no attempt). By D.5 the attempt counts are
  independent of the outcomes, so the chance is at least P(𝒜_j)·P(T_{a,j} ≤ L) = wd_j·pf_j.
- *Rescue part.* On ℱ_{k,q}, ψ reaches k with no rescue pending (no truck died at a rescue step of the segment
  before k, and earlier segments are reached as above), u dies at k, and k is a rescue step, so the rescue becomes
  pending. The earlier moves of q have been made, so q is inside u or at ℓ at k and stays there through
  k⁺ (D.6a). Since that package remains undelivered, no actual goal can end the walk before the rescue
  or interrupt it before q is delivered. Truck v is alive at its start. Every DRIVE up to q's UNLOAD
  survives. Earlier stages that find their package elsewhere are skipped. So the delivery comes after at most
  T_{a,k⁺} + N′_1 + … + N′_i attempts, which are independent of the outcomes, and the chance is at least
  P(ℱ_{k,q})·P(T_{a,k⁺} + N′_1 + … + N′_i ≤ L), the item's term.
- *Disjoint.* 𝒜_j and ℱ_{k,q} are disjoint: (q, j) ∈ 𝒬_k means j is stopped by u's death at k, so one of j's needs
  is that u survives k. Two items of row j with steps k₁ < k₂ are disjoint: if they are in the same segment,
  ℱ_{k₂,q} needs the truck of k₁ to survive its rescue step k₁ (or, if it is u itself, all its lethal steps before
  k₂); if k₁ is in an earlier segment, ℬ_{k₂} contains the needs of 𝒬_{k₁}, so again that truck survives k₁. Each
  rescue step has one chosen rescuer, so one item per (k, q).
- *The goal.* On the goal item's event for k: the deliveries of the segment before k and those in (k, k⁺] that are
  unaffected are performed by their needs as in the plain part. At least one package remains for the rescue.
  Every stopped delivery is in
  𝒬_k (g_k exists) and v's list is all of 𝒬_k, so its last UNLOAD delivers the last missing package of the segment:
  the goal is completed then, and G is collected. The other goal items and the plain goal event are disjoint from it
  as above.

Summing over the rows of the option gives the claim. The caps only lower these sums. The same proof
applies at a shorter deadline D ≤ L with the same ψ. Stopping at D cannot remove a delivery already
made by D. Thus each of the two reward sums in E.1 has this bound separately. ∎

*What the bound does not count.* ψ makes at most one rescue per segment and then stops; its rescuer must have no step
between the death and k⁺. Rescues use roads only. A missed goal without a pending rescue ends ψ.
The actual controller may earn more or less through a graph decision or a new search. With no
lethal step from a, every weight is 1 and no rescue credit is needed. In that case ψ agrees with
follow (D.5) and the reward terms are exact for the corresponding deadline.

*The horizon.* ψ depends on L̂: the cut at last, and the chosen rescuer, are computed for the law's horizon. A law is
computed once per (Π, a) for the largest horizon asked so far, and a law that the LRU cache dropped is computed again
for the horizon asked then (`_law`, ex2.py:1744), so `_eval(Π, a, L)` can use laws of different L̂ at different times.
Each reward sum is a lower bound for its own ψ. For a fixed law, option values are non-decreasing in L (E.3). The
candidate plans keep the one law of L̂ = H from step 0 that `_compute_V0` uses for every L (D.7).

*Historical measurements.* The examples below report the previous revision's checks (`repro13.py`,
Part G). The twelfth version's weight was not a bound for any policy. The earlier checks gave these results.

- R13-1 (death before pickup). Two identical trucks one road from the pickup, the destination 4 roads beyond, each
  DRIVE surviving with 0.5, 9 steps, reward 100. The twelfth version scored the plan 18.75 against a sure 12, though
  it is worth at most 4.6875. Now the plan is scored 4.6875 = 100·(0.5⁵ + 0.5·0.5⁵): the first truck survives its
  five drives, or it dies on its first drive, before the pickup, and under ψ the second truck takes the package over
  and survives its own five drives (a death after the pickup leaves too little time). This equals the review's upper
  bound, so here the bound is tight. The sure 12 is chosen, and the controller earns 12.00.
- R13-2 (the same spare steps for two packages). 11 steps; A worth 40 in 3 sure actions, then two packages worth 0
  carried together across two roads (DRIVE survival 0.5), G = 128. The twelfth version scored A, then the goal at 88
  (true 72) against 80 for A, RESET, A. Now the goal plan is scored by ψ, which rescues at most once, A, RESET, A wins
  with 80, and the controller earns 80.00.
- R13-3 (the dead truck as its own rescuer). After a handoff, A dies with 0.99 on its DRIVE to the junction, and a
  sure B at the junction, one road from the destination, would take it over: the twelfth version gave the weight
  0.01495 (true 1, since B can rescue the package in time), because it counted A as the rescuer of its own death. Now
  A's death on that DRIVE stops the delivery, B is the rescuer (it drives to A, RESCUEs, and drives two roads to the
  destination within the 7 steps), and the weight is 0.01 + 0.99 = 1.
- R13-4 (a death that prevents the automatic reset). One truck, 9 steps; A ready to UNLOAD, then B one road away to
  complete the goal, then the reset, then A's delivery again; DRIVEs survive with 0.01. The twelfth version weighted
  the second A at 0.4951 (true 0.0001). Now the second A is in the next segment, and reaching it needs the goal needs
  of the first: its weight is 0.0001.
- R13-5 (the 10⁻³⁰⁰ cutoff). 20 DRIVEs surviving with 2⁻⁵¹, an identical backup at the pickup, 2 spare steps, reward
  2¹⁰²⁰. The twelfth version scored it 1 (true about 2) and chose a guaranteed 1.5. The credit is now formed from its
  logarithm with a power-of-2 exponent (`_combine`), with no cutoff: the plan is scored 2.0 and chosen.
- R13-6 (D.6's arithmetic). The R12-2 goal chance is 0.99·0.4375 + 0.01·0.01·0.25 = 0.43315, so the plan is worth
  40 + 0.9901 + 144·0.43315 = 103.3637, which rounds to 103.36; the twelfth version of this text said 103.37. It is
  now scored 103.36 = 40 + 0.99 + 144·0.433125 by ψ, a little below the exact value: in the order B, A, C, ψ
  rescues C's truck (chance 0.25) at once, but B's only after C's delivery, which is too late, so it misses B's
  rescue: 0.0001 of B's own reward (0.99 against 0.9901) and 144·0.01·0.01·0.25 = 0.0036 of the goal. The controller chooses it and earns 103.85 on average over 4,000 seeds.
- R13-7 (two distance matrices). `_Model.hop` is gone; rescues use the road distances `rd`.

The earlier reviews' examples, with the new weights (`repro8.py` to `repro12.py`): R8-2 (a delivery worth 100 by a
truck with d = 0.99 and nobody to rescue it, against a sure 40) is scored 1 and the controller earns 40; R9-2 (A worth
1 by a truck that survives with 0.0625 and nobody else to carry it, then B and G = 200) gets no goal credit and the
controller earns 80; R10-1 (A, B, C with C's two trucks at d = 0.75) is scored 104.0 (exact 104.0: the other truck
rescues C in its 2 spare steps with 0.25) and earns 104.36 over 4,000 seeds; R10-2 (a truck with d = 1 at the
destination) is no rescuer, since it cannot reach a package that is not where it stands, and the sure 40 is chosen;
R11-1 (d = 0.99) is scored 43.87 against 80 for A, RESET, A, which the controller earns; R11-2 (a truck that cannot
move rescues at the destination) is credited when the dead truck stands there; R12-1 (a third, nearly stuck rescuer)
is scored 43.87 and the controller earns 80; R12-3 (d = 2⁻⁵⁴ and 2⁻⁵²) gives 104.0 for both. The far rescuer of my
check D6 (11 roads away, 3 or 5 steps left) gets no credit, and the plan is scored 50.00 of 100, its exact value.

- **The zero-variance case.** When every step resolves at its first attempt, T = n surely; every x_k = 0, the law
  stays [1, 0, 0, …], and the chance is [n ≤ L], which is exact also in floating point.

The rest of `_eval` is approximate (F.3).

**Lemma D.7 (the exact law of the failures).** Let steps a, a+1, … have attempt counts N_k that are independent and
Geometric(p_k) with p_k > 0 (D.2–D.4; p_k = 1/mean_k), let x_k = 1 − p_k, and let F_c = Σ_{k=a}^{a+c−1} (N_k − 1) be
the failures of the first c steps. Define f₀ = (1, 0, 0, …) and, for c ≥ 1,

f_c[0] = p·f_{c−1}[0],  f_c[t] = p·f_{c−1}[t] + x·f_c[t−1] (t ≥ 1),  with p = p_{a+c−1}, x = x_{a+c−1}.

Then P(F_c = t) = f_c[t] for every t ≥ 0, so P(T_{a,a+c−1} ≤ L) = P(F_c ≤ L − c) = Σ_{t ≤ L−c} f_c[t]. Moreover
f_c[t] depends only on f_{c−1}[0..t], so computing the arrays only for t ≤ M gives exact values there, for any M.

*Proof.* F_c = F_{c−1} + G with G = N_{a+c−1} − 1 independent of F_{c−1} and P(G = g) = p·x^g. So
P(F_c = t) = Σ_{u=0}^{t} P(F_{c−1} = u)·p·x^{t−u}. Call this g[t]. Then g[0] = p·f_{c−1}[0], and for t ≥ 1,
g[t] = p·f_{c−1}[t] + x·Σ_{u=0}^{t−1} P(F_{c−1} = u)·p·x^{t−1−u} = p·f_{c−1}[t] + x·g[t−1]. Induction on c gives
P(F_c = t) = f_c[t]. The recursion for index t reads only indices ≤ t. ∎

*In the code* (`_Plan.law(a, L)`, ex2.py:1311–1438). It runs the recursion over the steps a, a+1, … of the plan, keeping
after the c-th step only the indices t ≤ L − c (no more failures fit), and stops after the step that is L steps away.
A step with x = 0 leaves the array unchanged. Since the ninth review it starts from f₀ = (2¹⁰⁰⁰, 0, 0, …)
(LAW_SHIFT = 1000), so every stored number is 2¹⁰⁰⁰ times the chance; multiplying by a power of 2 is exact, so this
changes no value that is a normal double either way, and it keeps chances down to 2⁻²⁰²² normal. After each
delivery j (and after the last step) it stores the running sums cdf[r] = Σ_{t≤r} f_c[t] for r = 0..L − c, up to the
first value ≥ 2¹⁰⁰⁰ (capped by `_cdf`, ex2.py:1441). The nominal row also stores μ_j and wd_j as
described in D.5 and D.6.3. At k⁺, `_rescue` continues the recursion on the stages of each possible
rescuer. Each item stores its first possible turn, log event weight and time masses in units of 2⁻¹⁰⁰⁰.
The nominal goal contributes an item beginning at n_j with the log goal weight from `_Keep.goal`.
A time array stops at the horizon or when its running sum first reaches the stored unit.

*Combining items.* If the survival weight is m·2ᵉ and a nonzero scaled time mass is x·2ᵈ, their product
in probability units is (m·x)·2^(e+d−1000). `_combine` forms and normalizes this product **before**
aligning exponents for addition. `_add_weight` shifts only the smaller term and normalizes the sum.
Each turn stores its own significand and exponent. A small contribution can still round away relative
to a larger contribution to the same sum. A large survival factor with negligible time mass can no longer
force an unrelated term to zero merely by choosing the exponent for an entire row.

Delivery items are summed by turn and then cumulatively, giving cr_j(L). `_rescue_reward` reads zero
before the first turn and the final sum past the last stored turn. Goal items are summed by turn,
giving h_j(t). `_goal_law` stores the capped cumulative bonuses in turn order. For each nonzero
mass with exponent ≥ −1021, scaling by its power of two is exact in the normal range. The code
stores this probability directly. Smaller masses keep their own exponents and use `_term` for
rewards and continuations. `_goal_terms` reads the bonus at the selected
deadline and weights V0[L − t] by each mass through that deadline.
Rows are in delivery order through the later of the nominal cutoff and the last delivery with an item.
A later nominal delivery has no cdf or ordinary weight and has zero paid continuation. This lets a rescue
contribute even in a law built for a short deadline. A credited goal beyond the cutoff is itself a stopped
delivery, so its package item ensures that the row exists.

The cache keeps the largest requested horizon for a plan and start until eviction (B.6). Constructor
candidates retain their initial laws at H. The nominal cdf, μ and wd are unchanged at common nominal
indices. Rescue items depend on the law's horizon through ψ.

*Rounding (argued, not proved).* Every term of the recursion is ≥ 0, so there is no cancellation. While a stored
value is at least 2⁻¹⁰²², the smallest normal double, the rounding error of each operation is relative, at most
2⁻⁵³; with the factor 2¹⁰⁰⁰ this holds for every chance of at least 2⁻²⁰²². Below that (subnormal numbers) the error
of an operation is absolute instead, at most 2⁻¹⁰⁷⁵ times 2⁻¹⁰⁰⁰. The recursion only multiplies by p, x ∈ [0, 1] and
adds non-negative numbers, so it never magnifies an absolute error; I expect the error of a chance after N operations
to stay within its relative bound plus about N·2⁻²⁰⁷⁴, but I have not proved it.

*From chance to value.* For a term r·pf·w, `_term` takes the significands and exponents of its
factors. For a very small weight `_wt` splits the logarithm into a multiple of ln 2 and a remainder.
A combined probability enters as w with pf = 1 in probability units. Here r may be a reward or an entry
in V0. The code multiplies the nonzero significands in [1/2, 1) and scales the
result by the sum of the exponents with one final rounding (`_term`, ex2.py:1527). So each term adds a
relative error of at most about 2·2⁻⁵³ to the errors of r, pf and w, unless it is itself below 2⁻¹⁰²² in scaled
units. Then the final scaling rounds a second time: the significand product already carries a relative error of at
most 2·2⁻⁵³ + 2⁻¹⁰⁶, which is less than 2⁻¹⁰⁷⁴·(1 + 2⁻⁵³) in absolute terms for a term below 2⁻¹⁰²², and the
scaling adds at most 2⁻¹⁰⁷⁵. So the absolute error of such a term is less than 3·2⁻¹⁰⁷⁵·(1 + 2⁻⁵³), about 1.5
units of the last subnormal place u = 2⁻¹⁰⁷⁴ (it can be 0). The eighth and ninth versions said 2⁻¹⁰⁷⁵, which
ignores the first rounding: r = (2⁵² + 3)·u, a chance of 7/8 and weight 1 give the exact term
(7·2⁴⁹ + 2.625)·u; the significand product rounds the fraction to 2.5, the scaling to 2, an error of 0.625·u
(review finding R10-5). When the three numbers and the result are normal doubles, this is bit for bit the old
computation fl(fl(r·pf)·w), because rounding of normal numbers does not depend on their exponent. In the problem's
units a lost term is below 2⁻¹⁰²²·2ᵏ, which for k > 0 is below 2⁻²⁰¹⁹·(H + 1)·R, with R the sum of the mean rewards
and G in the problem's units (§1.1), and for k = 0 below 2⁻¹⁰²².

- 27 steps with p = 10⁻¹² and no spare step have the chance 10⁻³²⁴; the seventh version computed 0 (review finding
  R7-4), this one 2¹⁰⁰⁰·10⁻³²⁴ in the stored scale, a normal double.
- 28 steps with p = 2⁻³⁶ and no spare step have the chance 2⁻¹⁰⁰⁸, computed exactly (my check R8-4).
- 30 steps with p = 2⁻³⁶ and a reward of 2¹¹⁰⁰ (an int, so k = 106) have the chance 2⁻¹⁰⁸⁰ and the expected reward
  2²⁰ = 1,048,576. The eighth version computed the chance as 0, valued the plan at 0 and reset (review finding R9-4);
  this one values it at 2²⁰ in the problem's units and loads. The same holds for survival: 31 DRIVEs that each
  survive with 2⁻³⁶ and a reward of 2¹¹⁵⁰ (expected 2³⁴) are now valued at 2³⁴ (my check R9-4b).

The seventh version said "below about 10⁻³⁰⁰" and "below 2⁻²²" together, which is wrong: 10⁻³⁰⁰ ≈ 2⁻⁹⁹⁷ times
2¹⁰⁰⁰ is about 10, and 2⁻¹⁰⁰⁸ (below 10⁻³⁰⁰, but computed exactly) times a reward of 2⁹⁹⁴ is 2⁻¹⁴ (review finding R8-4).
The eighth version bounded the lost value in scaled units only, which can be large in the problem's units (R9-4).
In my check against a brute-force convolution on 91,500 cases with 0 to 60 spare steps, the largest difference was
8.9·10⁻¹⁶ (Part G), and the sixth review's chain gave 7.705·10⁻⁹, as the review computed.

*Cost.* Find the first delivery in O(log(D+1)) by binary search. The nominal recursion on
n_L = min(n − a, L) steps processes at most W = n_L·L − n_L(n_L − 1)/2 entries. Forming nominal
cdfs, copying goal masses and combining the direct goal items cost O(W). The needs cost O(1) per
move or lethal step and O(T) per delivery and goal, assuming constant average dictionary costs.

- Examining a lethal step k charges the number of steps inspected, including k and any stopping probe.
  `rescue_at` scans no more than n_L + ⌊b/2⌋ steps when b units remain. Building the set of other
  movers and finding busy trucks each scan part of that interval. Testing rescuers and computing
  prefix lengths cost O(T·(P + |𝒬_k|²)). The code charges that amount before admitting the rescue.
- A snapshot costs O(T·(|𝒬_k| + 2)). For each possible rescuer the charge covers its S_v stages
  and O(T·(|𝒬_k| + k⁺ − k + 3)) work on needs. Write m⁺ = L − (k⁺ − a). The recursion through
  the last fitting UNLOAD i_v costs at most Σ_{i=1..i_v}(m⁺ − i) updates. With no fitting UNLOAD
  it does no updates. Each delivery item and the possible goal item are charged m⁺ positions.
- `_combine` reads each supplied mass once. The span of a combined array, including gaps between
  items, is at most L minus its earliest turn plus one. For a rescue item starting earliest this is
  m⁺ − i, already charged to that item. For a direct goal starting earliest it is covered by W.
  This covers allocation, cumulative bonuses and the residual sum in `_cutoff`. A cutoff requires
  a nominal goal row. There are at most n_L such rows, each with at most n_L preceding or current
  rows to reprice at its deadline in O(1) per row. This costs O(n_L²) ⊆ O(W). The scan that reaches
  the last credited delivery beyond the nominal horizon covers the extra row count, including
  intervening empty rows.

Examinations start only with b > 0. A rescue is admitted only if its complete charge fits. The last
examination can overrun by O(n_L + T·P²) because its extra lookahead uses at most half of b.
The total construction cost is O(log(D+1) + n_L·(L + T) + RES_WORK + T·P²), up to constant factors.
Retained arrays have O(L) entries per row (B.6). For comparison, the older implementation without
the work budget used O(R·T·S·L) for R rescues with S the largest number of
actions of a rescue (S ≤ (2P + 1)·|𝓛|): on a road chain of 100 locations with 10 trucks and H = 600, one decision
of the version without it took 26 s and the run did not finish in its time limit (F.4, C13-1). The thirteenth
version undercounted two things (review findings R14-4 and R14-5): `_combine` visited every item at every index
from 0, so with L = 104, j = 2, k⁺ = 100 and i = 3 it visited an item 102 times that the budget counted as 4; and
the first call of `rescue_at` built an array of the segment ends of the whole plan, Θ(n) time and memory even for a
law with L = 1 (a plan of 300,000 steps: 7.7 ms for `law(1, 1)`, now 0.03 ms; `repro14.py`).
Before the seventh review the code scanned all deliveries before a, which the stated bound O((n − a)·L) did not count
(review finding R7-3); the tenth version added an O(P) term without stating it (review finding R11-3). Until the
thirteenth review the rescue chances came from tables that the model shared between laws (`rlaw`); the rescues of ψ
depend on the plan and are computed in the law.

Up to the fifth review the code computed this law exactly only for at most 8 spare steps, by Newton's identities for
the complete homogeneous symmetric polynomials of the x_k, and approximated it beyond (D.6).

**Lemma D.8 (more time never lowers the chance).** For a fixed plan, start i and delivery j (or the last step), the
chance that `_eval` and `_pfin` use is non-decreasing in L and lies in [0, 1] (in `_eval` it is kept as 2¹⁰⁰⁰ times
the chance, D.7, and the statement is about that number divided by 2¹⁰⁰⁰). This holds for the computed
floating-point values, not only in exact arithmetic.

*Proof.* Write 1 for the stored scale 2¹⁰⁰⁰ (D.7); `_pfin` divides by it exactly or rounds once, monotonically.
For n = j − i + 1 > L the chance is 0. For n ≤ L it is min(1, cdf[L − n]) from a stored law, or 1 past the
stored part. A law computed for a horizon L′ ≥ L has the same values at the indices that both compute, because the
recursion for index t reads only indices ≤ t and runs the same operations in the same order (D.7). The stored values
are running sums of computed f_c[t] ≥ 0 (products and sums of non-negative numbers), and rounding is monotone, so
cdf[r] is non-decreasing in r; storage stops at the first value ≥ 1, after which the capped value is 1. So the chance
is 0 up to L = n − 1 and then non-decreasing, with values in [0, 1]. ∎

In the version before the fifth review, the value for 8 spare steps was exact and the value for 9 came from the
normal approximation. For a 5-step delivery across a ferry with q = 0.1 these were 61.3% and 52.1% (true: 61.3% and
65.1%), so a sure delivery worth 56 was chosen over one worth 65.1 in expectation (review finding R5-1).

---

## Part E. The value table and the RESET decision

**E.1 Definitions.** E.1–E.7 concern the cycle planner and its V0 table. E.9 and E.10 describe
the initial route graph and local recovery graphs.

- **Candidates.** Let C = `self.cands`, the candidate plans that `_prepare` builds at K0: the full plan, single
  packages, "p first, then the rest", every prefix of a greedy chain by reward per step and of a greedy chain by fewest
  steps, and a greedy growth of subsets. |C| ≤ 5P.
- **`_V(x)` (ex2.py:1728–1742).** It is 0 for x ≤ 0 and `V0[H]` for x ≥ H. For 0 < x < H, with i = ⌊x⌋ and
  f = x − i, it is V0[i] if f = 0, and min(V0[i+1], V0[i] + f·(V0[i+1] − V0[i])) otherwise: the linear
  interpolation, written so that it is exact where `V0` is flat and non-decreasing in x also in floating point (E.3).
  Before the sixth review it was V0[i]·(1 − f) + V0[i+1]·f, which is neither (review finding R6-4).
- **`_eval(Π, i, L)` (ex2.py:1768).** Option 0 pays for RESET immediately and scores V(L − 5).
  Option k ≥ 1 considers the first k remaining deliveries in nominal order. Write n_m = j_m − i + 1
  and μ_m for the nominal number of steps and sum of step means through delivery m.
  - Let R_k(d) count rewards through elapsed turn d. Sum over rows m ≤ k, adding
    min(r̄_m, r̄_m·(wd_m·P(T_{i,j_m} ≤ d) + cr_m(d))) for the package and, at each goal row,
    min(G, Σ_{t≤d} G·h_m(t)) for its bonus. D.6.3 defines these weights and charged times.
    By D.6b the caps have no effect in exact arithmetic.
  - At a non-goal row, Q_k = R_k(L) + B_k. Here B_k = V(L − μ_k − 5) if n_k ≤ L, and zero otherwise.
  - At a goal row define F_k(d) = Σ_{1≤t≤d} h_k(t)·V0[L − t]. This uses the actual horizon L to
    price the next cycle, even for d < L. The first rule waits through L and scores R_k(L) + F_k(L).
  - The second rule uses the **fixed deadline D = max(n_k, ⌈μ_k⌉)**. It scores
    **R_k(D) + F_k(D) + miss·V0[L − D − 5]**, where miss = max(0, 1 − Σ_{t≤D} h_k(t)).
    It pays for RESET if the goal is unfinished at D. `_cutoff` recomputes **every** reward through
    D, including earlier packages and rescues, using the same law. It sums 1 and the negative time
    masses with `fsum`. Rounding of those masses can affect a tiny residual. The rule is considered
    only if D + 5 < L, miss > 0 and V0[L − D − 5] > 0. Otherwise it either cannot fit or is dominated
    by waiting. The law can omit its data whenever this holds for all L ≤ L̂.
  - Q_k is the larger of these two complete scores. The running sum used by longer options always
    stays at R_k(L). In case D the sole goal mass is 1 at n_k whenever the goal fits, so this gives
    the deterministic recurrence.

  **Why the deadline needs no foresight.** Fix the law and choose a rule before observing outcomes.
  Follow ψ through the target goal or the chosen deadline, whichever comes first. A target goal
  starts a new cycle immediately. If ψ would stop early without completing the target, a paid RESET
  can start then. Otherwise, at the shorter deadline pay for RESET if still unfinished. These choices
  use only the elapsed time and observed state. A charged success by t occurs by t under ψ (D.6b),
  so the next cycle has at least L − t turns. Every other outcome of the shorter rule leaves at least
  L − D − 5 turns after a paid RESET or an earlier free reset. Thus an uncredited early success can
  also receive the conservative paid value because V0 is non-decreasing. The two rules never combine
  a late rescue with an earlier RESET. D.6b bounds reward terms only. V0 remains an estimate for a
  new cycle, and the controller can replan after the first action.
- **The tolerance.** Starting with (best, k⋆) = (V(L − 5), 0), visit the rows in order. Replace both
  whenever Q_k > best + ε for ε = 10⁻⁹·unit (§1.1). Thus k⋆ is the **last accepted improvement**,
  or zero if none was accepted. Exact ties keep the earlier choice. In exact arithmetic every option
  is at most best + ε because the running best never decreases.
- **Deliveries beyond L.** For n_k > L the nominal term vanishes and there is no paid continuation. A rescue can still pay a
  delivery or goal and leave time for another cycle. The code visits all rows of the law, including
  rescues discovered past its nominal cutoff. After the final stored row all further terms and
  continuations vanish by construction, so no omitted option can improve the running best.
- **`_compute_V0` (ex2.py:1717).** V0[0] = 0, and for L = 1..H, V0[L] = max(0, max_{c∈C} best(c, 0, L), V0[L − 1]).
- **Exact option values.** Write true(Π, i, L) for the largest option value (no tolerance). So
  true − ε ≤ best ≤ true.

In the first version, the goal reward was added only to the option that stops at the goal, and `V0` had no
max with V0[L − 1]. Now G stays in the running sum, so an option that continues past a goal in the middle of a plan
keeps it.

**Lemma E.2 (well defined).** V0[L] reads only V0[0..L−1] with non-zero weight.

*Proof.*

- **Step means.** Every step mean of a plan is ≥ 1 (1/s̃, 1/π̃ or 1/q̃, each a finite reciprocal of a number ≤ 1), so μ_k ≥ 1.
- **Floating point.** `_compute_V0` evaluates at i = 0. The first segment is `mean(0, j₁+1)` = m[j₁+1] − m[0] = m[j₁+1] (the test of `mean` fails, since the difference equals m[b]), a floating-point sum of numbers each ≥ 1.0, so it is ≥ 1.0, because rounding is monotone. The later segments are ≥ 0 (a difference of non-decreasing prefix sums, or an `fsum` of non-negative numbers), so μ_k ≥ 1.0 too.
- **Continuations.** Partial stops use V(L − μ_k − 5) only for nominal rows. At x ≤ L − 1,
  interpolation reads at most V0[L − 1] because it reads just V0[x] for integer x. A deadline
  reads V0[L − D − 5] only for a positive index with D ≥ n_k ≥ 1. Each term of `_goal_terms`
  uses V0[L − t] for an integer 1 ≤ t ≤ L. No row reads the entry being computed.
- **RESET.** V(L − 5) reads indices ≤ L − 5. ∎

**Lemma E.2a (no overflow).** Let S = Σ_p r̄_p + G with the stored values (§1.1), so S ≈ 2⁻ᵏ·R. In exact arithmetic every option value of
`_eval` with L steps left, and V0[L], are at most L·S for L ≥ 0. With the rounding of a computation of N operations,
the bound grows by a factor of about 1 + N·2⁻⁵³ (argued, not proved), so every value the controller computes from
rewards (also ub, and the skip margin of F.2, which adds unit = 2⁻ᵏ ≤ 1 even when S = 0) stays below about
(H + 2)·S + 1 < 2¹⁰⁰¹ + 1 and is finite. (Before the eighth review the bound had no "+ 1", which fails for S = 0,
where the skip margin is 10⁻⁹·unit > 0; review finding R8-6.)

*Proof (exact arithmetic).* Induct on L starting at V0[0] = 0. Option 0 is bounded by (L − 1)·S
for L ≥ 1. Consider a delivery option in segment b, numbering from 1 at the current start.
Each segment delivers each package at most once in nominal order and has at most one goal row.
The caps bound each package term, including its rescue credit, by r̄ and each goal term by G.
Hence each segment contributes at most S to the reward sum.

Every positive term in segment b needs at least b turns. The direct path contains the b − 1 previous
goal steps and a current step. A charged rescue also includes those previous goals and a current
step before its own stages. Thus if b > L only the first L segments can contribute and continuation
is zero. Otherwise the reward sum for either deadline is at most b·S. The nominal mean, D and
every charged goal time t are at least b. The continuation uses entries through L − b. At a goal
the nonnegative weights for waiting sum to at most one by disjointness (D.6b). For the earlier
deadline they sum to Σ_{t≤D} h_k(t) + miss = 1. Thus each continuation is at most (L − b)·S by
induction. Each score and hence the larger is at most L·S, including for rescue-only rows.
The max with 0 and with V0[L − 1] preserves this bound. The skip test's ub is at most
S + V0[H] ≤ (H + 1)·S, and its margin tol = 10⁻⁹·(unit + Σ_{feas} r̄ + G + V0[H]) is at most 10⁻⁹·(1 + (H + 1)·S). So
every one of these is at most about (H + 2)·S + 1 ≤ 2(H + 1)·S + 1, and it remains to bound S. Each of the P + 1
stored values is the exactly scaled mean 2⁻ᵏ·r̄ rounded once to a double, with relative error at most 2⁻⁵³, or raised
from below 2⁻¹⁰²² to 2⁻¹⁰²² (§1.1). So S ≤ (1 + 2⁻⁵³)·2⁻ᵏ·R + (P + 1)·2⁻¹⁰²², and by the choice of k,
2(H + 1)·2⁻ᵏ·R ≤ 2¹⁰⁰⁰ (§1.1), so 2(H + 1)·S ≤ (1 + 2⁻⁵³)·2¹⁰⁰⁰ + 2(H + 1)(P + 1)·2⁻¹⁰²² < 2¹⁰⁰¹ for any H and P
below 2¹⁰⁰⁰. The bound 2(H + 1)·S ≤ 2¹⁰⁰⁰ itself can fail: with H = 3, one package worth 1 and G = 2⁹⁹⁷ − 1 (an
int), R = 2⁹⁹⁷ and k = 0, but G is stored as 2⁹⁹⁷, so 2(H + 1)·S = 2¹⁰⁰⁰ + 8 (review finding R11-4; the tenth
version claimed it). ∎

**Lemma E.3 (sign and monotonicity).** 0 ≤ V0[L] ≤ V0[L+1] for 0 ≤ L < H, in every case and in floating point.
Moreover:

1. for a fixed law of Π from i (D.7, computed for a horizon L̂), every option value of `_eval(Π, i, L)` computed
   from it is non-decreasing in L ≤ L̂, and so is true(Π, i, L), the largest of them (in floating point, no (A-FP)).
   If no step of Π from i is lethal, the values the law gives do not depend on L̂, so this holds for `_eval(Π, i, L)`
   whatever law the cache holds. Otherwise the rescue credits depend on L̂ (D.6, "The horizon"), and a law computed
   again for another horizon can give other values;
2. assuming (A-FP): if C ≠ ∅, then max_{c∈C} best(c, 0, L) ≥ V0[L] − ε for 1 ≤ L ≤ H;
3. assuming (A-FP): with ε = 0, the max with V0[L − 1] never changes the value.

*Proof.*

- **Sign and order.** Both follow from the max with 0 and with V0[L − 1] (a max of floating-point numbers is exact).
- **V is non-decreasing in x, as computed.** x is L − μ − 5 or L − 5, computed with one or two roundings,
  so it is non-decreasing in L for fixed μ, because rounding is monotone. For 0 < x < H, i = ⌊x⌋ and f = x − i are
  exact (a float minus its integer part is a float). Inside [i, i+1): V(i) = V0[i], and for f > 0 the value is
  min(b, a + fl(f·(b − a))) with a = V0[i] ≤ b = V0[i+1], so fl(b − a) ≥ 0 and fl(f·(b − a)) is non-decreasing in f,
  hence so is the value, which lies in [a, b]. At x = i + 1 the value is b. With V = 0 for x ≤ 0, values in [0, V0[H]]
  and V0[H] for x ≥ H, V is non-decreasing on the whole line.
- **Item 1.** Fix a law and the nonnegative table V0. The nominal contribution uses a constant
  weight and a non-decreasing cdf (D.8), starting at zero before the nominal turn.
  - For nonzero inputs, `_term` multiplies normalized significands. Equivalently it rounds each
    product to 53 significant bits with unbounded exponent, then rounds once to a double. These
    roundings are monotone and a zero input gives zero. This applies also when V0 is the multiplier.
  - The cumulative rescue probabilities start at zero. Each `_add_weight` aligns a nonnegative
    addend to the larger exponent and rounds the sum. The larger input is exactly representable
    in that scale, so adding cannot reduce it. Renormalization is exact. The final value is held
    constant beyond the array. Thus the cumulative credit and the capped delivery term cannot fall.
  - Each goal distribution is fixed. Its cached bonus is a non-decreasing capped prefix sum.
    For the waiting rule, `_goal_terms` visits the same times in the same order before any new
    ones. Every previous summand uses a weakly larger V0[L − t], and new terms are nonnegative.
  - For the deadline rule D, R_k(D), miss and the set of times t ≤ D are fixed. Only V0[L − t]
    and V0[L − D − 5] change, both non-decreasing. Once the rule is considered, it remains
    available at larger L. Adding a choice cannot lower the maximum. At non-goal rows the paid
    continuation is non-decreasing from zero. This proves the assertion for each option and for
    their maximum true before the tolerance rule.
  - With no lethal step, the nominal distributions agree on common turns across law horizons.
    Scaling of a goal mass is determined by its own exponent. Any usable deadline is smaller than
    L and is computed from those same turns. Thus cache reuse cannot change these scores.

The version before the fifth review had no D.8: its pf was exact up to 8 spare steps and normal from 9 on, which can
be lower, so item 1 was false in the stochastic case and items 2 and 3 with it (review finding R5-1). Before the sixth
review, item 1 also needed (A-FP), because the interpolation V0[i]·(1 − f) + V0[i+1]·f is not monotone in floating
point: on a flat stretch of `V0` at M = 2⁵³ − 2⁴⁷ − 1 it gave M + 1 at one point and M − 1 at a later one (review
finding R6-4). `V0` itself stayed non-decreasing, because of the max with V0[L − 1].
- **Item 2.** `_compute_V0` evaluates every candidate with its one law from step 0 for L̂ = H, which `_prepare`
  computes and keeps (D.7), so item 1 applies to it for every L ≤ H. Under (A-FP), best and true are exact real numbers with true − ε ≤ best ≤ true. By induction, V0[L] = max(0, max over 1 ≤ x ≤ L and c ∈ C of best(c, 0, x)). For x ≤ L, best(c, 0, x) ≤ true(c, 0, x) ≤ true(c, 0, L) ≤ best(c, 0, L) + ε by item 1, and 0 ≤ V(L − 5) ≤ best(c, 0, L).
- **Item 3.** With ε = 0, best = true, which is non-decreasing in L by item 1, with the same laws as in item 2. ∎

Until the twelfth version the weights did not depend on L̂, and item 1 held for every law. Since the thirteenth
review the credits are those of the recovery policy ψ, which is cut at the horizon and picks its rescuer for it. I
kept this choice. Only the reward sum is a lower bound for its own ψ (Theorem D.6b), and
the value table, which items 2 and 3 are about, uses one law per candidate.

*Why the max is needed* (review finding 3). With ε > 0, best(c, 0, L) can be smaller than best(c, 0, L − 1) by up
to ε. At L − 1 a later option beats an earlier one by more than ε and is taken. At L the earlier option has grown, so
the later one no longer beats it by more than ε, and best falls back to the earlier option, whose value can be almost ε
below the later option's. My reproduction found a small problem with V0[8] = 1.0000000005
and V0[9] = 1.0. Without monotonicity, Lemma E.3's induction (and everything that uses it) fails.

**The deterministic case.** The problem is *deterministic* (case D) if s_t = 1 and d_t = 0 for every truck and
q_f = 1 for every ferry. Rewards may still be random. In case D:

- every attempt succeeds, because `rng.random() < 1` always holds and `< 0` never does;
- no ferry is aimed, and every step mean is 1, every variance is 0, and every sv is 1;
- so pf_m = [μ_m ≤ L] (the rule "0 if more than L plan steps away" agrees, because μ_m = j_m − i + 1), wd = wg = 1 with no rescue credit (no step is lethal, D.6.3; the cap at r̄ changes nothing), and V(x) = V0[x] for every integer x ≤ H (with V = 0 for x ≤ 0);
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

**Theorem E.4 (V0 and the best cycle policy in case D).** Assume (A-FP). In case D, W_C(ℓ) − ℓ·ε ≤ V0[ℓ] ≤ W_C(ℓ) for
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

*Step 3 (match with the code).* In case D, μ_k = n_k, pf_m = [n_m ≤ ℓ] and every weight is 1. So the option values of
`_eval(c, 0, ℓ)` are exactly Q̃_k and W_C(ℓ − 5) with V0 in place of W_C. (By Lemma E.5 the G term appears only in the
option that stops at the goal, as in Q̃.)

*Step 4 (induction).* V0[0] = 0 = W_C(0). Suppose the claim holds below ℓ. If C = ∅, V0 ≡ 0 ≡ W_C. Otherwise:

- **Upper bound.** best(c, 0, ℓ) is one option value computed with V0 at points < ℓ. Since V0 ≤ W_C there, it is ≤ the same option with W_C, which is ≤ W_C(ℓ) by Step 2. Also V0[ℓ − 1] ≤ W_C(ℓ − 1) ≤ W_C(ℓ), and 0 ≤ W_C(ℓ).
- **Lower bound.** Every option with V0 is at least the same option with W_C minus (ℓ − 1)·ε, because its continuation is at a point x ≤ ℓ − 1 and V0[x] ≥ W_C(x) − max(0, x)·ε: for x ≥ 1 by the induction hypothesis, and for x ≤ 0 because V = 0 = W_C there (the continuation can be at a negative point, for example ℓ − n − 5 < 0, where x·ε would be negative). So V0[ℓ] ≥ max_c best(c, 0, ℓ) ≥ max_c true(c, 0, ℓ) − ε ≥ W_C(ℓ) − (ℓ − 1)·ε − ε.

Lemma E.2 makes the induction well founded. With ε = 0 both bounds are equal. ∎

**Theorem E.6 (in case D the controller earns at least V0[H] − (H+1)·ε).** Assume case D, (A-PY), (A-EXC) and (A-FP). Then
the controller's expected total reward is ≥ V0[H] − (H+1)·ε ≥ W_C(H) − (2H+1)·ε.
Every kill probability is zero in case D, so `self.policy` is empty and the graph cannot affect the proof.

*Proof.*

- **Decisions.** Number the decisions t = 0, 1, …. Let L_t be the steps left at decision t, and R_t the expected reward collected before it.
- **The commitment Γ_t.**
  - If decision t returns RESET, Γ_t = V(L_t − 5).
  - If it returns step i of plan Π, Γ_t = best(Π, i, L_t), from the final `_eval` call (ex2.py:1929), and then k⋆ ≥ 1.
  - At the end of the run, Γ = 0.
- **Two claims.**
  - **(I)** Γ₀ ≥ V0[H] − ε.
  - **(II)** R_{t+1} + Γ_{t+1} ≥ R_t + Γ_t − ε for every t, where t+1 means "the end of the run" after the last decision.
- **Conclusion.** There are at most H decisions, since each uses at least 1 step. So R_end ≥ R₀ + Γ₀ − H·ε ≥ V0[H] − (H+1)·ε, since R₀ = 0. The second inequality of the theorem is Theorem E.4.
- **The constructor.** By (A-EXC) it does not fail, so `self.m` is set and `V0` is the full table of E.1. (The previous version argued that a failed constructor leaves V0 all zeros. That is false when `_compute_V0` itself fails part way, which is one reason (A-EXC) now covers the constructor.)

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
  - The plan is finished and not `full`. If V(L_t − 6) > 0, the controller returns RESET (ex2.py:1891–1895), so Γ_{t+1} = V(L_t − 6).
  - Otherwise `_replan` runs. Every later branch ends with some Γ_{t+1} ≥ V(L_{t+1} − 5) = V(L_t − 6) by (F0).
  - Either way R_{t+1} + Γ_{t+1} ≥ R_t + r̄ + V(L_t − 6) = R_t + Γ_t.
  - If L_t = 1, Γ_t = r̄ and the run ends with R_end = R_t + r̄.
- **Case 4: decision t returned a step i that is not the last step of Π and not a goal step.**
  - At t+1, `pi` = i+1, `goal_done` is false, and no attempt failed (case D). `_start_cycle` is not called even if the key is K0, because `pi` ≠ 0 and `pi` < |Π|.
  - The re-pick block (F.3 item 6) either keeps Π or replaces it with a plan whose `_eval` value is larger by more
    than 10⁻⁶·unit ≥ 0. The argument does not depend on when the block runs. Since the fifth review it checks a plan at its
    first decision away from K0 in each use and after every failed attempt, which in case D, where no step fails,
    means once per use of a plan; but even if it picked again at every decision, each switch could only raise the value.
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
2. **RESET is always available.** V*(S, L) ≥ V*₀(L − 5) in every state. The cycle planner uses
   V(L − 5) and the route graph uses its own initial-state value for the remaining time.
3. **Monotonicity.** V*₀ is non-decreasing, because rewards are ≥ 0.

**E.9 Finite-horizon decisions on a route graph.**

**Construction.** With a nonempty candidate set and some positive modeled kill probability,
`_RouteGraph` (ex2.py:2036–2278) first adds the initial routes. Nodes are world keys including the alive flags.
Only identical keys share actions. K0 has index zero. Every node allows RESET. Repeated
traversals of a truck action at the same key add no extra choice. At a sail step, the graph
includes every legal command on that ferry for each possible dock with the other fields fixed.

The next searches add choices. They cannot change the transition law of a stored action.

- To offer safer carriers, `build` considers up to four lowest distinct kill probabilities below
  the maximum. For each, it searches from K0 with just trucks at or below that threshold.
- A DRIVE or BOARD schedules the state after death if its kill probability is positive. A loaded
  truck departing a ferry port by road can also schedule the unchanged state after a failed attempt
  when a ferry is docked there. A search from this state can consider boarding before risking more
  road moves. A sail group with a possible drift to a third port offers an exit for each aboard truck
  at the alternate ports and schedules the resulting land states.
- The queue favors likely outcomes. Within a route, `reach` is the starting priority times the
  product of earlier survival factors. A death uses `reach` times the conditional kill probability
  at resolution. A retry uses the one-attempt probability (1 − d)(1 − s) instead. A landing uses
  the drift factor (1 − q)/(m − 1) for m ports. This is a search priority, including for an aimed
  ferry. Only the largest priority seen before expanding a key matters. None of these estimates
  enters the Bellman recurrence.
- `_routes` tries the feasible set and, for more than one package, up to three individual targets
  by mean reward. It uses weighted search with weight 4 and the limits of B.5. This need not find
  all routes or any globally optimal one.

**Second pass** (ex2.py:2193–2234). `_alternatives` keeps the graph, clears the pending and
expanded sets and seeds a new queue at K0. Death, retry and landing searches use the priorities
above. In addition, a single-target route ending without a goal schedules its actual final key.
Its priority is the starting priority multiplied by the survival factors along the route. The
key records all deliveries made on the way. A later search can select a different truck, even
when the first truck is still alive. A goal already leads back to K0.

- If the feasible set contains at least two packages, the pass tries the whole set with all
  trucks, once at nominal cost with weight 4 and once at the higher departure cost with weight 2.
- For up to five feasible packages in decreasing order of mean reward, it tries individual
  carriers. If the package is in a live truck, only that truck can deliver it acting alone.
  Otherwise let x be the pickup or rescue location. Rank live trucks of sufficient capacity by
  travel to x plus two handling costs plus travel from x to the destination, using the nominal
  travel rows of F.1. Try up to four with finite estimates. This ranking ignores some constraints,
  including cargo already occupying capacity. The search checks the actual constraints.
- Single-carrier searches use weight 1.2. They try nominal costs, then the higher costs if the
  truck has a positive kill probability and there is a ferry. With a ferry even a single truck
  can trade extra sailing time for fewer road departures (§0.18).
- The higher cost is `cdrive[t] + RISK_EXTRA·kdrive[t]` per road edge or BOARD. This is a
  heuristic to generate alternatives, with the nominal guide unchanged. No cost or search
  priority is added to a reward, a probability or a continuation value.

**Finishing routes** (ex2.py:2236–2251). A death may leave a package in a truck very close
to its destination. If the queues miss that state, the graph would assign it only RESET
even if another truck could finish the goal. The final scan visits nodes in insertion order.
At a noninitial node with only RESET and at most two packages still undelivered, it tries one nominal
search with weight 4 for the nonempty feasible subset using all trucks. Any new endpoints
join the same scan, subject to B.5 and B.6. The zero scheduling priority suppresses more
queue entries. It leaves the probabilities of the resulting actions unchanged.

**Theorem E.9.** Fix the constructed graph. Assume A-RNG and A-FP. Let U_L(i) be the best expected
sum of stored rewards achievable from node i in L turns using only its graph actions, including
RESET at nodes with no other action. Then `_solve` (ex2.py:2309–2339) computes U_L(i) and a maximizing action for
each positive L ≤ H.

*Proof.* U₀(i) = 0. At positive L initialize the row with the RESET value
U_{max(0,L−5)}(0). Write U for the preceding row U_{L−1}. C.9 gives legality of each other action.

- For a truck action at i let s be its ordinary success probability. Let d be its per-attempt
  death probability on DRIVE or BOARD and zero otherwise. A death goes to node k, an ordinary
  failure stays at i, and success goes to j. The expected immediate reward on success is r,
  zero except for a delivery, when it is the package mean plus G if the goal was reached.
  On that goal j is already node zero. The action value is
  **(1 − d)s·(r + U(j)) + (1 − d)(1 − s)·U(i) + d·U(k)**.
  This uses one attempt. The truck can take another action after any observed result.
- For a ferry with m ports commanded to j, its destination occurs with probability q. Every
  other port, including the source, occurs with probability (1 − q)/(m − 1). The source list
  for this command consists of exactly those other ports. The common value at every legal
  source is **q·U(j) + ((1 − q)/(m − 1))·Σ_{i≠j} U(i)**, with the sum over the group.
  Aiming indirectly is available because each legal command is included.

By independence the expected future reward in each outcome uses only the new node and remaining
turns. By induction the stored preceding rows give these optimal future values. Comparing the
expectations and storing the index of a maximizing action proves the claim. A choice can depend
on a death or drift only after it is observed. Every action consumes at least one turn. Therefore
0 ≤ U_L(i) ≤ L·S with S from E.2a. The unweighted ferry sum uses at most 255 such entries by B.6,
within the exponent headroom of E.2a. Rounding may change close decisions. ∎

**Corollary (adding actions).** Fix the first pass and assume the table finishes. The second
pass and final scan preserve every old policy as an available option. Old actions keep their
outcomes and RESET remains possible even at an endpoint with new actions. Hence under the same
assumptions the optimum at any old node and horizon can only stay the same or increase. This
comparison fixes the first graph, which can vary across runs because searches have deadlines.

**Scope.** The graph optimum concerns its own restricted actions. A bounded graph can omit an
action a fresh search would find. Its U table is separate from V0. Neither table guarantees the
return of the combined controller in a stochastic game.

**E.10 Local recovery and returns to K0.**

Let B[L] = U_L(0) from the completed initial graph in E.9. Store these H + 1 values once.
For a local graph rooted at the observed key, node zero again denotes K0. It is a boundary
with prescribed value B[L]. The observed key is distinct from K0.

**Theorem E.10.** Fix both graphs. Assume A-RNG and A-FP. Among policies using the local
actions until the first return to K0 and receiving B for the remaining turns there,
`_solve(restart)` computes the optimal expected stored return. A local non-RESET choice
strictly beats paying RESET immediately in this comparison.

*Proof.* At L = 0 all values vanish, including B[0]. At positive L, RESET has value
B[max(0, L − 5)] everywhere outside node zero. Each other action uses exactly the truck
or ferry probabilities of E.9 and the preceding row of local values. Whenever an outcome
returns to K0, that row already contains B[L − 1] at zero. In particular, a successful
last UNLOAD adds the package mean and G to B[L − 1] with no paid delay. The assignment
`values[0] = restart[L]` establishes the same condition for the next row. Any computed
action for zero is discarded. By induction, maximizing the conditional expectations thus
solves the stated problem. The row starts at the paid RESET value and a nonzero index is
written only for a strict improvement. Since B[L] ≤ L·S, the arithmetic bound of E.9
also holds by the same induction. ∎

**Execution** (ex2.py:2280–2307, 2342–2389). The controller uses the following rule.

1. On return to K0, clear the active recovery and use the initial graph. Otherwise,
   continue an active local route while it supplies a non-RESET action for the observed
   key and L. A missing action or local RESET ends that route.
2. Prefer a non-RESET action of the initial graph before starting another local search.
   Away from K0, try local recovery when the initial graph selects RESET or when it has
   no entry and there is no tracked plan. The latter condition avoids interrupting the
   plan follower on each uncovered step.
3. Reuse a table for that root if available. Otherwise, subject to B.5 and B.6, try the
   ordinary routes of E.9 and an alternative joint search with weight 1.6 when there are
   multiple trucks or a ferry. Search for the feasible set at selected outcomes, then
   run the finishing scan. Start following the table only for a non-RESET choice at the
   root. If none is available, keep the original RESET or let the cycle planner act at
   an uncovered key.

The table compares two choices given the observed outcome. It cannot reset retroactively.
The theorem makes no comparison to an unexamined route or the continuation value that an
unrestricted policy could achieve. The controller can also switch tables at a later gap.
Rounding, search limits and the cycle planner can all affect measured rewards.

---

## Part F. What is not proved

### F.1 Planner (affects plan quality only; plans are still sound by Part C)

1. **Determinization.** Each random action is replaced by its expected number of attempts (Part D), plus a penalty of KAPPA·d/π per DRIVE or BOARD for the chance of death (`cdrive`, ex2.py:206). A cheapest plan in this deterministic model is not an optimal policy of the MDP in general. Success probabilities below PMIN = 10⁻¹² are planned as 0 (Part D, after D.2), so a truck or ferry that is only that unlikely to succeed is not used.
2. **Weighted A\*.** The search uses weights > 1 and is guided by h = hand + mx′ + BETA·(sm′ − mx′) (ex2.py:466–526). Here mx′ and sm′ are the largest and the sum of per-package travel terms in which a package is charged as if one truck carried it all the way, at that truck's own costs, and a truck aboard a ferry is charged as if it stood at the ferry's port. The BETA term can count travel that packages share, and these terms can be too high (a hand-over to a cheaper truck, a truck already aboard) or too low, so h is not admissible. No bound on plan cost relative to the optimum is claimed.
   - *Why the guide is not the exact bound.* Using the exact aboard rows of Lemma F.1 in the guide as well made the weighted search find a worse plan on one of my test maps (a full plan of 67.0 expected steps instead of 63.2, which cost one goal in a run of 200 steps). The guide only steers the search, so it was kept as before. It was also kept when hlow changed to least costs over trucks (Lemma F.1).
3. **Pruning against the best plan so far** uses hlow = hand + mx, the second value of `h` (`g2 + hlow >= ub`, ex2.py:749). In the anytime loop, ub is the best cost found so far minus 10⁻⁶ (ex2.py:843), so a later search must find a strictly cheaper plan; without the margin, a later search could stop at the same plan, summed in another order. By Lemma F.1, hlow is admissible for every mix of trucks, so the pruning never removes a node from which a plan cheaper than ub can be reached. (The previous version proved this only for equal trucks; with different trucks its hlow could exceed the cheapest remaining cost, so the pruning could remove such nodes: review finding R2-2, Part G item 4.)
4. **Search-space restrictions.** Completeness is not claimed for any of these:
   - the focus rule;
   - purposeful drive destinations only;
   - hand-over unloads only at ports and road junctions, or by trucks that cannot drive;
   - empty sails only toward components with a live standing truck;
   - dominance among identical ferries;
   - the node cap and the deadlines.
   If these remove every plan, `plan` returns `None`, and those packages are not served. This loses reward but is never unsafe.
5. **Component order.** Components are planned one after another, ordered by reward per cost.

**Own rows.** For truck t with travel matrix D_t (`DT[t]`, or `DT0[t]` without the death penalty), the row of t
in a node is (`row`, ex2.py:307):

- D_t[l] if t stands at l;
- if t is aboard ferry f at port a: row_t[x] = min( cact_t + D_t[a][x], min over b ∈ P_f ∖ {a} of csail_f + cact_t + D_t[b][x] ),
  with `mact` in place of `cact` for `DT0`. The truck may disembark where it is, or sail first; it does not board again.

D_t is the shortest-path matrix over road edges of cost `cdrive[t]` and, for every ferry f with `csail[f]` < ∞ and
ports a ≠ b, an edge a → b of cost `cdrive[t]` + `csail[f]` + `cact[t]` (board, sail, disembark; `_travel`,
ex2.py:251). So row_t[x] is the least cost, at t's own costs, of moving t from where it is to stand at x.

The first version used D_t from the ferry's port. That charges a BOARD (and its death penalty) the truck does not
need, so hlow was not a lower bound for a truck already aboard (review finding 1).

**Least-cost travel.** For a set U of trucks, let c_d = min_{t∈U} `cdrive[t]` and c_a = min_{t∈U} `cact[t]`, and let
Dm be the matrix built like D_t but with c_d and c_a in place of the truck's own costs (`dmin`, ex2.py:293–305). In a
search U = `live`. For a truck t aboard ferry f at port a, the aboard row over Dm is
arow_t[x] = min( cact_t + Dm[a][x], min over b ∈ P_f ∖ {a} of csail_f + cact_t + Dm[b][x] ) (`arow`, ex2.py:317–333):
the carrying truck itself must disembark, at its own cost, before anything else can happen to the package.

**Lemma F.1 (hlow is admissible, for any trucks).** For every node s of a search, hlow(s) ≤ c\*(s), the least cost of
a search path from s to a goal node (C.3). The trucks may differ in s_t and d_t.

It suffices to prove this for the nominal costs used to compute hlow. The alternative searches
of E.9 preserve the same successors and raise or preserve each step cost. Their least path cost
is therefore at least the nominal one for the same targets and active trucks.

*What hlow is* (ex2.py:466–526). hlow(s) = hand(s) + max over undelivered targets p of J_p(s), with:

- hand(s) = Σ_p H_p, where H_p = `cact[t]` if p is inside an alive truck t, and H_p = `hl[p]` = 2·min over
  t ∈ carriers[p] of `cact[t]` otherwise (p lies at a location, or is inside a dead truck); carriers[p] is the set of
  trucks of `live` with cap_t ≥ w_p;
- J_p(s) = Dm[y][g_p] if p is inside an alive truck t that stands at y;
- J_p(s) = arow_t[g_p] if p is inside an alive truck t aboard a ferry;
- J_p(s) = min over t ∈ carriers[p] of (row_t[x] + Dm[x][g_p]) if p lies at x or is inside a dead truck that stands at x.

If some J_p(s) = ∞, `h` returns (∞, ∞) and the node is dropped.

*Proof.* Fix a search path from s to a goal node. Its cost is the sum of the costs of its primitive steps (C.2). Only
trucks of `live` act in a search (`movers` and the forced rule range over `live`), and their steps cost: `cdrive[t]` ≥
c_d for DRIVE and BOARD, `cact[t]` ≥ c_a for DISEMBARK, LOAD, UNLOAD and RESCUE, and `csail[f]` for a SAIL of f.

- **(a) Handling.** Every undelivered target p is delivered on the path, by an UNLOAD at g_p.
  - If p is inside an alive truck t, it can leave t only by an UNLOAD of t: RESCUE takes packages only out of dead
    trucks, and alive flags do not change in a search. That UNLOAD costs `cact[t]` = H_p. (If t is not in `live`, it
    never acts, p is never delivered, and there is no such path.)
  - Otherwise p must first enter a truck, by a LOAD or RESCUE of some t₁ ∈ carriers[p] (both need room for w_p), and
    later be unloaded at g_p by some t₂ ∈ carriers[p]. These are two different steps, of total cost ≥ `hl[p]` = H_p.
  - Each of these steps names p, so the steps counted for different packages are different. In total ≥ hand(s).
- **(b) A package's journey.** Fix an undelivered target p. Call p's *position* its location while it lies or its
  truck stands, and the ferry's port while its truck is aboard a ferry. On the path, p's position starts at y (the
  location of p or of its truck, or the port of the ferry its truck is on) and ends at g_p, where p is unloaded from a
  standing truck. While p is in a truck, its position changes only by a DRIVE of that truck (one road edge, cost ≥ c_d)
  or by a SAIL of the ferry that truck is on. p changes trucks only by an UNLOAD and a later LOAD, and an UNLOAD needs
  a standing truck. So every stay of p's truck on a ferry f (while p is inside) ends with a DISEMBARK of that truck
  (cost ≥ c_a) and, unless the truck was already aboard at s, starts with its BOARD (cost ≥ c_d). If the stay moves p
  from port a to a port b ≠ a, it has at least one SAIL, so its steps cost ≥ c_d + csail_f + c_a, the cost of the edge
  a → b of Dm. The steps of different moves of p are different. So the DRIVE, BOARD, SAIL and DISEMBARK steps that
  move p (from the time p is first inside a truck) cost at least the Dm-length of the walk of its positions:
  - p inside an alive truck that stands at y: ≥ Dm[y][g_p] = J_p;
  - p inside an alive truck t aboard f at port a: the first stay has no BOARD and ends with the DISEMBARK of t
    (`cact[t]`) at some port b, after at least one SAIL if b ≠ a; with the rest of the walk from b, the cost is
    ≥ cact_t + Dm[a][g_p] (b = a) or ≥ csail_f + cact_t + Dm[b][g_p] (b ≠ a), so ≥ arow_t[g_p] = J_p;
  - p lying at x, or inside a dead truck standing at x: let t₁ ∈ carriers[p] be the truck that takes p first (LOAD or
    RESCUE, both with t₁ standing at x). Before that step, t₁'s own moves bring it from where it is in s to stand at
    x; by the same walk argument with t₁'s own costs, they cost ≥ row_{t₁}[x]. After that step, the moves of p cost
    ≥ Dm[x][g_p]. The two groups of steps are different (before and after p is taken), so together they cost
    ≥ row_{t₁}[x] + Dm[x][g_p] ≥ J_p.
- **(c) No double counting.** The steps of (a) are LOAD, UNLOAD and RESCUE; those of (b) are DRIVE, BOARD, SAIL and
  DISEMBARK. Applying (b) to the single target p with the largest J_p, the path costs ≥ hand(s) + J_p = hlow(s).
- **Dropped nodes.** If J_p(s) = ∞ for some p, (b) shows that every search path from s that delivers p has infinite
  cost, so c\*(s) = ∞ and dropping s loses nothing. ∎

So the pruning `g2 + hlow >= ub` never removes a node from which a plan cheaper than ub could be reached.

- *Review finding 7 (first review).* A road 0–2–3–4–1 (6 steps with LOAD and UNLOAD) against a ferry {0, 1} (5
  steps), with H = 5. After LOAD and BOARD (cost 2), the first version's hlow was 4 instead of 3, so 2 + 4 ≥ 6 pruned
  the ferry route, and the only plan found took 6 > H steps. The controller earned 0; it now earns the optimum 1.
- *Review finding R2-2 (second review).* A package inside a slow truck (s = 0.5) at a junction where a fast truck
  (s = 1) also stands, with the goal 5 road edges away. The previous version charged the whole journey at the slow
  truck's costs, 12 (2 for the unload, 10 for five drives), while handing the package to the fast truck costs 9 (2 to
  unload, 1 to load, 5 to drive, 1 to unload). Now hand = 2 and J = 5, so the bound is 7.

**Lemma F.2 (`lower_bound` and the replan skip test, for any trucks).** `lower_bound(key, tgt)` (ex2.py:757)
returns (lb_all, lb_one), where lb_all = Σ_p H⁰_p + max_p J⁰_p and lb_one = min_p (H⁰_p + J⁰_p) over the undelivered
p ∈ tgt. H⁰ and J⁰ are defined like H and J in Lemma F.1, with these changes: `mdrive` and `mact` in place of `cdrive`
and `cact` (no death penalty), the trucks U⁰ = the trucks alive in `key` with `mact` < ∞ in place of `live`, the
matrix Dm⁰ built from U⁰ with `dmin(U⁰, zero=True)`, and own rows over `DT0`. Take any plan built from `key` (any of
the plans of C.5), and measure stored means from its start (the prefix sums m of D.5). Then:

1. if the plan delivers every package of tgt, the stored mean up to the step that delivers the last of them is ≥ lb_all;
2. the stored mean up to its first delivery of a package of tgt is ≥ lb_one.

*Proof.* The argument of Lemma F.1 uses only the preconditions of §1.3, so it applies to any sequence of primitive
steps from `key`, with step means in place of costs: DRIVE and BOARD of t have mean `mdrive[t]`, SAIL of f has mean
`csail[f]`, and the other steps of t have mean `mact[t]`; a plan's stored mean is their sum (D.5). Every step of a
plan has a finite mean (C.2: steps of infinite cost are never in a plan, and `cdrive` is infinite exactly when `mdrive`
is), so every truck that acts in a plan has s_t > 0 and is in U⁰. Item 1 is (a)–(c) of Lemma F.1 for the steps up to
the last delivery of tgt. For item 2, let q be the first package of tgt that the plan delivers: before that delivery
the plan contains q's handling and q's journey, which have mean ≥ H⁰_q + J⁰_q ≥ lb_one. ∎

**Corollary F.2 (the skip test loses nothing).** Assume (A-FP). `_replan` (ex2.py:1974–2004) computes

ub = Σ_{p∈feas} r̄_p + max( V(L − lb_one − 5), [allp]·(G + V(L − |feas|)) ),

where allp says that every undelivered package is in `feas`, and (lb_all, lb_one) = `lower_bound(key, feas)`. It skips
planning when ub < V(L − 5) − tol, with tol = 10⁻⁹·(unit + Σ_{p∈feas} r̄_p + G + V0[H]) ≥ 0 (unit = 2⁻ᵏ, §1.1). For any trucks, and in every
case (stochastic or not), every option k ≥ 1 of every plan that `_pick` could build here, if the option stops at or
before the plan's first goal step, has an `_eval` value ≤ ub. So when the test skips, every such option is worth less
than option 0, and `_pick` would have returned no plan with k⋆ ≥ 1 on their account.

The bound is only for options k ≥ 1, the ones that deliver at least one package. Option 0 of a plan, a RESET right
away, has value V(L − 5), which can be larger than ub; the test compares ub with exactly that value.

*Proof.*

- **Rewards.** A plan from here delivers only its targets (⊆ `feas`) and packages that are already inside live trucks
  and are unloaded by those trucks at their goals. Such a truck reaches the goal with steps of finite cost, so its own
  row to the goal is finite, and `feasible` counts the package. Each package is delivered at most once before the
  first goal step. The cap on each package term includes any rescue credit (E.1), so package rewards
  contribute at most Σ_{feas} r̄. The first goal term is capped separately at G.
- **A non-goal stop.** Its paid continuation is zero or V(L − μ_k − 5), bounded by V(L − lb_one − 5)
  by Lemma F.2 item 2 and monotonicity of V.
- **A goal stop.** Every remaining package is in `feas`, so allp holds. Every goal path needs at least
  |feas| successful UNLOADs. In a rescue item the charged path includes all unaffected deliveries plus
  the rescue UNLOADs for every stopped delivery. Each charged time t and the fixed deadline
  D ≥ n_k are therefore at least |feas|. Under either rule in E.1 the continuation combines
  values at most V(L − |feas|) with nonnegative weights totaling at most one. Their maximum has
  the same bound. The mean bound lb_all alone would fail for paths faster than their mean.
- **The test.** If ub < V(L − 5) − tol, every option k ≥ 1 above has value ≤ ub < V(L − 5), the value of option 0. ∎

*Rounding (argued, not proved).* In double precision both the upper bound and the timed sums
can round. Before the third review the test was ub ≤ V(L − 5). Review finding R3-2 showed that this could
skip a plan that was better. Its problem has a package worth M = 2⁵³ that takes 3 steps and one worth 1 that takes
6, and G = 1; the first package is already delivered and 9 steps are left. Then ub = 1 + (1 + M) rounds to
M = V(L − 5), while `_eval` computes (1 + 1) + M = M + 2 for the plan that delivers the second package. The
margin tol is meant to cover such differences. Let scale = unit + Σ_{feas} r̄ + G + V0[H]. Every term in ub and in an
option's value is ≥ 0, and each of the two sums is ≤ scale. A sum of N non-negative doubles is within about
N·2⁻⁵³ times its size of the exact sum, so the sums themselves differ from their exact values by about N·10⁻¹⁶·scale.
The paid continuation depends on rounded means, including the ceiling in the fixed deadline.
The goal continuation also uses rounded time masses and the residual in E.1. The margin reduces
the risk of an incorrect skip but no general floating-point error bound is claimed. The earlier
example and measurements are recorded in Part G.

Options that continue past a goal step in the middle of a plan are not covered: after the goal the plan continues from
S0 with a suffix that need not be in C, and V0 does not bound its value. In the review's example R2-2, with 16 steps
left, the previous version skipped planning (my reproduction: `_replan` made no plan) although a plan with `_eval`
value 12 existed, against 6 for RESET; it now plans, and the plan it picks has value 12.

### F.3 Value estimates in the stochastic case

The numbered items below describe the cycle planner when there is no graph choice. E.10 gives
the order of local and initial graph decisions, including on retries. Each graph is limited by its
source plans, new searches and budgets. It can omit a profitable detour. Decisions at unexpanded
endpoints can differ from the RESET used to price them. An increase in the graph optimum alone
therefore gives no comparison of the actual rewards of two controller versions.

1. **Timing (exact since the sixth review).** The chance that a delivery's attempts resolve within the steps left is exact (Lemma D.7) in exact arithmetic, for every number of spare steps. Earlier versions approximated it with more than 8 spare steps, first by a normal law (largest error 0.13 on my random step sets, and not monotone in the steps left, R5-1), then by a negative binomial law with the same mean and variance (largest error 0.04 on the same sets, but a relative error of more than 10⁵ in the lower tail of mixed chains, R6-1).
2. **The weights: a lower bound for the recovery policy ψ (since the thirteenth review).** In exact arithmetic the
   weights wd, wg and the rescue credits of D.6 bound from below the chances that ψ makes each delivery and collects
   each goal reward in time (Theorem D.6b), so the reward part of every option is at most ψ's expected reward. They
   are not the chances of the controller's own run: after a death the controller can replan with all live trucks,
   may rescue several times, and can use ferries, which ψ does not; and it can also do worse than ψ. Proved: the
   bound for ψ. Not proved, and not claimed: that the controller earns it.
   - *Cost of being conservative.* A lower bound favours short cycles, whose bound is nearly their value, over long
     plans whose real value includes the replanning after a death. On my random problem `randsuite.py` 4 (four
     trucks, each DRIVE killing with 5% to 9%, G = 50, H = 120) the plan to the goal is valued 102.36, against 102.40
     for delivering one package and resetting; the controller now does the latter and earns 109.1 on average over 30
     paired seeds, against 121.4 for the twelfth commit, whose heuristic credit (110.0 for the goal plan) went for the
     goal. On `randsuite.py` 34 (one truck with a 9% kill chance per drive does all 8 deliveries, the last across a
     ferry; a slow second truck of capacity 3) the goal plan is valued 85.5 (twelfth commit: 126.8): ψ rescues by
     roads only, so the last delivery has no rescue and the goal no credit, while the controller itself would replan
     with the second truck and the ferry. It now repeats a cycle of 3 deliveries and earns 107.1 against 133.4
     (Part G item 6). These are the largest losses I found on `randsuite.py`; on `rsfocus.py` 9 the controller earns
     108.9 against 127.7 (130 paired seeds), from the takeover below. In the fourteenth commit the free
     reset used a single goal probability at the nominal mean. That probability could be well below the
     controller's own chance to reach the goal. On `randsuite.py` 4 that version earned 99.2 against
     108.0 for the thirteenth commit, and on problem 45 it earned 202.4 against 214.0 (Part G item 6). It
     preferred shorter cycles to plans that reached the goal (on 30 of those seeds of problem 45, 0.10 goals per run
     against 0.47). On the other hand the bound never values a
     delivery that no policy can make, which every heuristic credit from the seventh to the twelfth version did in
     some review example (F.4: P7-1, R8-2, R9-1, R9-2, R10-1, R11-1, R12-1, R12-2, R13-1 to R13-5).
   - *Heuristic choices inside ψ.* Any rescuer choice and any rule for when to rescue keep the bound valid, but they
     change its size, so they were chosen by their rewards on my random problems (paired seeds, Part G item 6). A
     first version rescued only when every remaining delivery of the segment was stopped; it lost 12.96 ± 2.82
     points on one `rsfocus.py` problem (200 seeds), where the dead truck's packages waited for an unrelated delivery.
     ψ now walks to k⁺ first, and that problem gave +1.97 ± 1.30. ψ also takes over the packages that lie where the
     dead truck would have picked them up (a LOAD there by the rescuer). Against a version without this takeover it
     raises some bounds (the goal plan of `randsuite.py` 4 from 101.22 to 102.36) and earned 37.4 ± 15.2 points more
     in total on the 16 `randsuite.py` problems of Part G item 6 over 30 paired seeds (problem 4 +9.27 ± 3.60, 5
     +11.20 ± 4.71, 34 +8.80 ± 6.56), but on the same `rsfocus.py` problem it lost 18.7 ± 4.1 points over 100 paired
     seeds (107.6 against 126.3), and on all 60 `rsfocus.py` and 80 `randsuite.py` problems (30 and 6 paired seeds)
     the totals were within noise (−8.9 ± 11.2 and +4.2 ± 43.7 points). I kept the takeover because it did better on
     the general random problems; this is a heuristic choice. The rescuer is the one that `_rescue` picks by its
     computed score (D.6.1), a lower bound of its expected rescue reward.
   - *Before the thirteenth review* the weight was a tuned heuristic, sv + PSI·(…) with PSI = 0.5, which kept part
     of the reward of a delivery that a death could stop: from the seventh review on it needed 2 spare steps, from
     the eighth a possible rescuer, from the tenth only for deliveries that a death could stop, from the eleventh the
     rescuer's chance to survive one move, and from the twelfth a per-death rescue chance in time from shared tables
     (`rlaw`), combined over the trucks as if independent. Each review found a problem where it valued a plan above
     what any policy earns (F.4), and each fix was checked against the rewards on my random problems; the record of
     those checks is in Part G item 6 and in the twelfth version of this document.

3. **Continuation after a goal.** The direct path and eligible rescues contribute at the completion
   turns charged by the law (E.1). A rescue can actually be faster because the time model includes
   nominal steps that ψ skips. The same initial-state table values the next cycle in all cases.
4. **Paid RESETs and deaths.** A partial stop still uses V(L − μ − 5). Goal options compare
   waiting and paying for RESET at a fixed deadline if unfinished. An earlier or later deadline
   might do better. The law chooses its rescuer for L̂ and reuses it for both rules. The controller
   itself can take a graph action or replan after a death. D.6b bounds the reward terms of each rule for ψ. Neither the
   full score nor the controller's own return has that guarantee.
5. **The candidate set C** is a heuristic choice. Choosing which packages to deliver before a RESET is like a knapsack problem, and C contains only some subsets and orders: the full plan, single packages, "p first, then the rest", greedy orders by expected reward per step (weighted with the plain weight wd of the package's first delivery in its plan, without rescue credits, since the steps left are not known there and a rescue's chance depends on them; formed by `_term` so that a weight below 2⁻¹⁰²² does not make the score 0; `_gscore`, ex2.py:1710; item 2) and by fewest steps, and a greedy growth of subsets. There is no guarantee that C contains the best one, even in case D. Example from the review (finding 8): three separate parts A, B and C with (steps, reward) = (4, 4), (4, 4) and (5, 6), and H = 8. A and B together are worth 8, but every candidate of the first version took C (6). The fewest-steps order now finds A then B; other examples can still defeat both greedy orders.
6. **Other rules.** The re-pick rule with its constants 0.8, SWITCH_GAIN = 0.03 and REPICK_SHARE = 0.05, and the
   feasibility filter (F.4 (b)). The re-pick rule (ex2.py:1902–1927) *checks* a plan at a decision whose key is not K0
   in two cases: at the first such decision of the plan's current use, and at every decision right after a failed
   attempt. A use starts when `_start_cycle` or `_replan` sets the plan (they clear the flag `checked`); a switch made
   by the re-pick, and a drift patch, continue the use. A *failed attempt* is recorded by the plan follower itself
   (ex2.py:1869–1881), whatever the plan object or the earlier checks: the key equals the step's `before` (C.7 (b)), or
   the ferry drifted and the step was patched (C.7 (c)).
   - **First check of a use.** It picks again only if the plan's best option is RESET (k⋆ = 0) or pfin < 0.8, where
     pfin = `_pfin` is the chance that the rest of the plan finishes in time (D.6). It switches to the best
     candidate if that is worth more by 10⁻⁶·unit (10⁻⁶ in the problem's units, §1.1).
   - **Check after a failure.** It always picks again, and switches only if the best candidate's `_eval` value is
     larger than the plan's value v by more than 10⁻⁶·unit + 0.03·v (if the decision is also the first check and that
     check's condition holds, the switch needs only 10⁻⁶·unit, but the pick is still the timed one with `cap`). Without this margin (the first version of the
     fourth-review fix), one of my random problems lost 23 ± 7 points of reward over 30 paired seeds: the best of
     many estimated values tends to be too high, and switching at every small estimated gain gave up plans that were
     in fact better. With the margin the loss was 6 ± 4 (within noise), and the fourth review's example still
     switches (a gain of 5%). The 3% is a tuned value.
   - **Failures at K0.** A decision at K0 never runs this check; instead, if the last attempt failed there (which
     happens when the step that failed starts at K0, as the first step of a cycle or of the rest of a plan after a
     goal), `_start_cycle` chooses the next cycle again, with the rest of the current plan as one of the options
     (ex2.py:1884–1889). Before the fifth review this happened only at `pi` = 0.
   - **Time.** Building candidates for a key that has none in the cache costs up to min(1.5 s, 0.2·left). The picks
     at a decision after a failure (also when it is the first check of the use) get only what is left of a share of
     5% of the time limit (`cap`), build nothing with less than 0.1 s, and do not cache candidates built with a
     reduced budget (they would be weaker for later picks at that key). By Lemma B.7 their time, counted up to the
     end of the last of them that builds candidates, stays within the share plus one deadline overrun. Later picks
     only evaluate cached candidates; their time is not bounded by the share but is part of the per-decision work
     W_t of B.5. (The eighth version said "their total time", which B.7 does not prove; review finding R9-6.)
   - **History.** The second version checked only once per plan (review finding R3-1). The third picked again on
     four triggers (worth less than a RESET, fewer deliveries, newly unlikely to finish, a 10% drop in value), which
     the fourth review's example escaped once the probabilities became exact (a drop of 9.5%). The fourth detected
     failures from its own history, a pair (plan, `pi` + L) recorded at the last check, and carried it over a drift
     patch; at the first action of a cycle there was no history, so a failed first SAIL that drifted the ferry was
     not seen as a failure (review finding R5-2: H = 8, a 6-step delivery worth 100 over two SAILs with q = 0.8
     against independent deliveries worth 94 and 92; after the failed first SAIL the plan was worth 89.6 and a sure
     94 was available, and the controller kept the plan only when the ferry drifted).

   A switch can only raise the `_eval` value; how well that value predicts the reward is the subject of items 1–4.
   The rule is a heuristic: a gain below 3% is not taken, and after the time share is used, only cached candidates
   are compared. The skip test is not on this list: it is lossless for any trucks, for options up to the first goal
   step (Cor. F.2).
7. **Time constants.** SAFETY = 0.45, the 0.35 share for the constructor, and the `_pick` budget of 0.2·left capped at 1.5 s.

### F.4 Review history

The status entries and measured results below describe the revisions in which the findings were addressed.
Sections 0.15 and 0.16 record the change from `_mix` to timed completions and fixed deadlines.
Sections 0.17–0.19 describe the rules of E.9 and E.10 and their route searches.
D.6, D.7 and E.1 define the cycle planner.

The first version listed five gaps of its own, (a) to (e). A review of that version found nine problems, R1 to R9.
Each was reproduced with a small problem before anything was changed (my own script, not the course checker). None of
them affected safety (S1).

| # | Problem | Status now |
|---|---|---|
| (a) | The replan skip test was not an upper bound on every option. | **Fixed.** New test, lossless for any trucks, for options up to the first goal step (Cor. F.2). The second version was lossless only for equal trucks (R2-2 below). |
| (b) | `feasible` could wrongly drop packages: one inside a truck that cannot drive, and packages that need a ferry with q = 0 and ≥ 3 ports. | **Fixed for both.** A package in a truck that cannot reach its goal counts if another truck can take it on from where that truck stands, and such a truck may unload anywhere. Aiming gives the ferry q̂ = 1/(m−1). **Still open:** a truck that is aboard a ferry and cannot reach the goal from any of its ports; its package is not considered for a hand-over. |
| (c) | A goal in the middle of a plan did not start a new cycle, and E.6 needed (H1). | **Fixed.** G stays in `_eval`'s sum, and a goal step starts a new cycle choice with the rest of the plan as one option. E.6 no longer needs (H1). |
| (d) | `lower_bound` included the death penalty KAPPA. | **Fixed.** It uses `DT0`, without the penalty. |
| (e) | The total time is not a hard guarantee. | **Unchanged** (it depends on the machine). Part B now lists every piece of unbudgeted work. |
| R1 | hlow was not a lower bound for a truck already aboard a ferry. | **Fixed** with aboard rows (Lemma F.1). |
| R2 | Canonical merging could merge nodes with different costs, because forced unloads went by package index. | **Fixed.** Targets go first inside each truck; Lemma C.3 proves merging exact, now also with the reward order of R2-3. |
| R3 | `V0` was not monotone, because of the tolerance ε. | **Fixed.** V0[L] is at least V0[L−1] by construction (Lemma E.3). |
| R4 | D.5 described the stored statistics wrongly. | **Fixed in the text** (D.5). |
| R5 | C.7 said a failed action is retried, which is not always so. | **Fixed in the text** (C.7). The behaviour (RESET when the plan can no longer pay off) is intended. |
| R6 | Part B overstated the bounds: checks per 128 expansions skipped closed pops, only `gbest` was capped, and model construction and `V0` were outside the budget. | **Fixed.** Checks per 128 pops, caps on all four structures, and the unbudgeted work is listed (B.3–B.5). |
| R7 | A deterministic ferry shortcut earned 0 instead of 1. | **Fixed** (it was caused by R1, see after Lemma F.1). |
| R8 | The candidates missed a better subset (A + B). | **Partly fixed.** The fewest-steps order finds this case; the candidate set stays heuristic (F.3 item 5). |
| R9 | A ferry with low q and ≥ 3 ports should aim at a third port. | **Implemented.** Proved optimal per trip (Lemma D.4). In the reviewer's example (ports {0, 1, 2}, q = 0.01, H = 5), the mean reward went from 0.0075 to about 0.49 over 400 seeds. |

A second review of the next version (commit 091accd) found four code problems (R2-1 to R2-4) and six places where
the text claimed too much (T1 to T6). The code problems were reproduced before anything was changed (my script
`repro2.py`). None of them affected safety (S1).

| # | Problem | Status now |
|---|---|---|
| R2-1 | The normal approximation gave positive probability to a delivery more plan steps away than the steps left. With H = 4, a sure delivery worth 1 lost to a 5-step one worth 10 (value 1.44), and the controller earned 0. | **Fixed.** Such deliveries get probability 0 in `_eval` and in the re-pick test (D.6). The controller now earns 1, the optimum. |
| R2-2 | `hlow` and `lower_bound` were not lower bounds when trucks differ: a hand-over to a faster truck was charged at the slow truck's costs (bound 12, real cost 9). The search could prune, and the skip test skip, a better plan; in the example the skip test skipped a plan worth 12 against 6 for RESET. | **Fixed.** Every move of a package is charged the least any live truck pays (Dm); both bounds are proved for any trucks (Lemmas F.1, F.2, Cor. F.2). Bound now 7; the plan is found. |
| R2-3 | Forced unloads went by class, so a package worth 8 was unloaded before two worth 10 when only two unloads fit (reward 18 instead of 20). | **Fixed.** Targets first, then higher mean reward (C.3). Reward 20. |
| R2-4 | Packages delivered on the way stayed in the targets of later parts (`rest`, the greedy chains), and `plan` grouped them by `ucomp[−1]`. | **Fixed.** Later targets are filtered by the `after` key, and `plan` skips delivered targets (C.4, C.5). |
| T1 | C.2 claimed a successful outcome of positive probability for every successor; a truck with d = 1 has DRIVE successors of probability 0. | **Fixed in the text.** C.2 is now about successors of finite cost; the others are never stored. |
| T2 | D.4 said a planned SAIL is repeated, which contradicts C.7. | **Fixed in the text.** D.4 is about an explicit keep-sailing rule. |
| T3 | D.5 item 5 ignored the horizon. | **Fixed in the text.** D.5 now has a virtual run with no horizon, and item 6 for the real run with L steps left. |
| T4 | (A-EXC) covered only `_choose`, but an exception in `_legal` also leads to RESET. | **Fixed in the text.** (A-EXC) covers the constructor and all of `choose_next_action`. |
| T5 | E.4 and E.6 assumed exact arithmetic without saying so (a reward of 2⁵³ + 3 is stored as 2⁵³ + 4). | **Stated as assumption (A-FP).** No rounding error bound is given. |
| T6 | δ in Part B left out path reconstruction, freeing the search structures, and candidate work between searches. | **Fixed in the text** (the definition of δ after Lemma B.3). |

A third review of the next version (commit d93d876) found three code problems (R3-1 to R3-3) and four places where
the text was wrong or incomplete (T3-1 to T3-4). Each code problem was reproduced with a small problem of my own
before anything was changed (my script `repro3.py`); none of these problems is built from the Assignment 1 maps. None
of them affected safety (S1).

| # | Problem | Status now |
|---|---|---|
| R3-1 | The re-pick ran only once per plan. H = 6, two separate parts: A = a 6-step delivery worth 10 across a 2-port ferry with q = 0.5, B = a 3-step delivery worth 1. After a failed SAIL, A could no longer finish, and the controller reset instead of switching to B: mean reward 4.98, against 5.5 for switching. | **Fixed.** The plan is checked again after every failed attempt, and the controller picks again (F.3 item 6; the third version used four triggers here, which R4-1 replaced). Mean reward 5.48 over 2,000 runs, with no resets. |
| R3-2 | The skip test compared sums added in different orders. With a reward of 2⁵³, it rounded a better option down to the RESET value and skipped it. | **Fixed.** The test skips only when its bound is below the RESET value by 10⁻⁹ relative to the largest value involved (Cor. F.2). The example now plans (value 2⁵³ + 2 against 2⁵³). That the margin covers all rounding is argued, not proved. |
| R3-3 | For s = 10⁻²⁰⁰, s·s underflowed to 0 and the variance divided by zero; the constructor failed and the controller only reset. The same could happen for a ferry. | **Fixed.** Success probabilities below PMIN = 10⁻¹² are planned as 0 (Part D, after D.2). The example's model is built, and the controller delivers with its other truck. |
| T3-1 | B.4 defined δ as the longest single piece of work but added it for several pieces in a row. | **Fixed in the text.** δ is the longest stretch between two clock readings, and B.4 counts the stretches. |
| T3-2 | C.4 said no action involves two components, but RESET and the free reset after the goal move every component. | **Fixed in the text.** C.4 is about the local actions, and says why the resets do not matter for plans. |
| T3-3 | D.4 did not state its boundary conditions. | **Fixed in the text.** The ferry starts at c ≠ b, so m ≥ 2; q̂ = 0 means `csail` = ∞ and no SAIL of f is planned; p* = 0 is covered. |
| T3-4 | Cor. F.2 said "every option", but option 0 (RESET right away) can exceed ub. | **Fixed in the text.** Cor. F.2 is about options k ≥ 1, and it assumes (A-FP). |

A fourth review of the next version (commit 19c8485) found one logic problem (R4-1), two places where the proof
still claimed too much (R4-2, R4-3) and one large scoring improvement (R4-4). Each was reproduced with a small problem
of my own before anything was changed (my script `repro4.py`); none is built from the Assignment 1 maps. None of them
affected safety (S1).

| # | Problem | Status now |
|---|---|---|
| R4-1 | `_patch_drift` makes a new `_Plan`, so after a ferry drift the re-pick treated the plan as new and skipped the after-failure triggers. H = 7, A = a 5-step delivery worth 10 across a 3-port ferry with q = 0.62, B = a 4-step delivery worth 9: after a failed SAIL with 4 steps left, the controller switched to B when the ferry stayed, but kept A (worth 8.556) when it drifted to the third port. | **Fixed.** The patch carries the check state over (F.3 item 6). With the exact probabilities of R4-4 the value drop in this example is only 9.5%, below the third version's 10% trigger, so the rule was also changed: a check after a failure always picks again, and switches for a gain of more than 3%. Both cases now switch to B. A drift at the first action of a cycle was still missed (R5-2); failures are now recorded directly. |
| R4-2 | Prefix-sum differences can lose small terms: after a SAIL with q = 2⁻³⁰, the remaining variance of a later DISEMBARK and UNLOAD (s = 0.5) came out as 0 instead of 4, so a 25% chance was computed as 0. D.5 claimed exactness without (A-FP). | **Fixed.** `mv` summed directly when a difference was below 10⁻⁶ of its prefix sum. Since the sixth review no variance is used: `mean` keeps the direct sum for the means (D.5), and the chance comes from the exact law (D.7), which uses no prefix sums. D.5 and D.7 are under (A-FP), and the accuracy of `mean` is argued, not proved (D.5). In my 10-step version of the example the chance with 19 steps left is now 0.5, exact (it was 0). |
| R4-3 | D.4 used one symbol for the physical chance and for the one the planner uses after PMIN; with q = 5·10⁻¹³, D.4 said the mean attempts are `csail`, which is ∞, while the true mean is 2·10¹². "Nothing useful is lost" did not follow, since rewards have no bound. | **Fixed in the text.** s̃_t and q̃_f are the planned values (note after D.2), D.4 separates the cases, and the cost of the cutoff is bounded by 2·H·PMIN·R_max, with an explicit remark that this is not small relative to the optimal value in general. |
| R4-4 | With no spare step, the normal approximation gave a 5-step delivery across a ferry with q = 0.01 a chance of 16.1% instead of 1%, so with H = 5 the controller chose it (value 1.61) over a sure delivery worth 1 and earned 0.075 on average. | **Implemented.** In the fifth commit the chance was exact with at most 8 spare steps; since the sixth review it is exact with any number (Lemma D.7). The example now earns 1, the optimum. |

A fifth review of the next version (commit b687650) found two problems in decisions (R5-1, R5-2), two in the time
accounting (R5-3, R5-4) and two places where the proof still claimed too much (T5-1, T5-2). I reproduced R5-1 and R5-2
with small problems of my own (`repro5.py`), R5-3 with a synthetic plan (`mvcost.py`) and R5-4 with candidate builds
slowed down to use their whole budget (`budget.py`); none is built from the Assignment 1 maps. None of them affected
safety (S1).

| # | Problem | Status now |
|---|---|---|
| R5-1 | The chance of finishing was exact up to 8 spare steps and normal from 9 on, which can be lower: for a 5-step delivery across a 2-port ferry with q = 0.1, 61.3% with 13 steps left and 52.1% with 14 (true 65.1%). So E.3 item 1 (and items 2, 3) were false in the stochastic case, and with H = 14 the controller chose an independent sure 14-step delivery worth 56 over this one worth 65.1 in expectation. | **Fixed.** In the fifth commit by a moment-matched negative binomial beyond 8 spare steps, never below the exact value for 8; since the sixth review (R6-1) the chance is exact for every number of spare steps (D.7). Either way it is non-decreasing in the steps left (Lemma D.8), so E.3 holds again. In the example it is 65.1% and the controller takes the ferry delivery. |
| R5-2 | The re-pick learned of failures from its own history, which is empty at the first action of a cycle. H = 8, A = 6 steps worth 100 with two SAILs of q = 0.8, the ferry starting at a third port; B and C worth 94 and 92 share a truck and a 5-edge road (7 steps alone). After a failed first SAIL, A is worth 89.6 and B a sure 94; the controller switched when the ferry stayed (a new cycle at K0) and kept A when it drifted. | **Fixed.** The plan follower records every failed attempt (no key change, or a drift), and the check after a failure runs on that record (F.3 item 6). Both cases now switch to B. A failure at K0 in the middle of a plan now also starts a new cycle choice. |
| R5-3 | When `mv` had to re-sum (a huge step before position i), `_eval` re-summed i..j for every delivery j: O(D·n) per call, outside every deadline, while B.4 claimed O(D). | **Fixed.** `_eval` sums the segments between deliveries, so each step is re-summed at most once per call: O(D + n) (B.4 item 6). On a plan with one SAIL of q = 2⁻³⁰ and 800 one-step deliveries, the steps re-summed fell from 640,800 to 1,600 (800 since the sixth review, which sums no variances). |
| R5-4 | The 5% share for the after-failure picks was checked only before a pick, which then got the full budget, so the total could pass the share by almost 1.5 s. | **Fixed.** Each such pick gets what is left of the share as a cap, builds nothing below 0.1 s, and does not cache candidates built with less than the usual budget (Lemma B.7). With every build slowed to its full budget, the total on my test problem was 3.0 s against a share of 2.5 s before, and 2.5 s now. |
| T5-1 | Part C and the appendix still used the physical s and q̂ for live trucks and SAIL costs, so for q = 5·10⁻¹³ Part C gave a cost of 2·10¹² where the code has ∞. | **Fixed in the text.** Part C defines and uses the planned s̃, q̃. |
| T5-2 | S11 said the probability of a delivery is exact with few spare steps; only the timing is. With s = 1, d = 0.5, LOAD, DRIVE, UNLOAD and 3 steps left, the delivery happens with probability 0.5 and `_eval` credits 0.75. | **Fixed in the text.** S11 and D.6 say that only the timing factor is exact and that the survival weight with PSI is a heuristic. Since the seventh review this example (no spare step) credits 0.5, the true chance; with 5 steps left it still credits 0.75 (D.6). |

A sixth review of the next version (commit 2f8d55d) found one large scoring problem (R6-1), two problems in the time
accounting (R6-2, R6-3) and two places where the proof claimed too much (R6-4, T6-1). I reproduced them with small
problems and synthetic plans of my own (`repro6.py`, `v0cost.py`, `ptimecheck3.py`); none is built from the Assignment 1
maps. None of them affected safety (S1).

| # | Problem | Status now |
|---|---|---|
| R6-1 | The negative binomial approximation can be far too high in the lower tail of a chain of steps with very different chances: 10 truck steps with p = 0.1, then 4 sure steps and a SAIL with q = 0.001, 24 steps left: 0.0043 instead of 7.7·10⁻⁹. With A and B worth 0, G = 1000 and a separate 3-step delivery C worth 1, H = 27: after delivering C, the controller valued going for the goal at 4.29 against 3 for resetting and repeating C, and chased the goal. | **Fixed.** The chance is exact for every number of spare steps (Lemma D.7), by a step-by-step convolution cached per plan and start. In the example it is 7.705·10⁻⁹; after C the controller resets, and its mean reward over 200 seeds is 4.0, the optimum (3.0 before). |
| R6-2 | When the first check of a use and a failure fell on the same decision, the pick took the untimed path without a cap, so Lemma B.7 was false; also B.7 said "R ≥ share − 0.1 s" where the code still builds at exactly 0.1 s. | **Fixed.** Every pick at a decision after a failure is timed and capped (F.3 item 6); B.7 says "R > share − 0.1 s". In the fifth review's R5-2 problem with q = 0.5 and A worth 200, the pick after the drift now gets a cap of 1.2 s and is counted (it got none before). |
| R6-3 | `_compute_V0` re-summed segment means in every one of its H·|C| calls of `_eval`, which B.4 did not count. On a plan with a SAIL of q = 10⁻⁹ before a 120-edge road, 292,800 step means were re-summed for H = 400. | **Fixed.** The means are stored with the law (D.7), computed once per candidate; the same problem re-sums 366. B.4 states the cost O(H·(Σ|c| + P²)) (O((H + P)·Σ|c| + H·P²) with the rescue bookkeeping added in the tenth review; R11-3). |
| R6-4 | The interpolation V0[i]·(1 − f) + V0[i+1]·f is not monotone in floating point, so E.3 item 1 needed (A-FP): on a flat stretch at M = 2⁵³ − 2⁴⁷ − 1 an option value fell from M + 1 to M − 1 when one more step was left. | **Fixed.** `_V` now computes V0[i] + f·(V0[i+1] − V0[i]) capped at V0[i+1] (exact on flat stretches, non-decreasing in floating point), and E.3 item 1 is proved for the computed values; items 2 and 3 state (A-FP). |
| T6-1 | D.6 called the chance exact, but an expected failure count below 10⁻¹² was treated as 0 (for p = 1 − 2⁻⁴¹ and 9 spare steps the code gave 1 instead of 1 − 2⁻⁴¹⁰). | **Fixed with the code.** The exact law has no such cutoff. In this example the true value 1 − 2⁻⁴¹⁰ is 1 in double precision, so the code still returns 1, now as the rounded exact value. |

A seventh review of the next version (commit 5f38bdc) found one problem in the time accounting (R7-1), one memory
bound that assumed too few deliveries (R7-2), an understated cost (R7-3), and two places where the proof claimed too
much (R7-4, R7-5). It also pointed out two weaknesses that the code had from the start (P7-1, P7-2). I reproduced them
with small problems and synthetic keys and plans of my own (`repro7.py`, `rewardcheck.py`, `lawmem.py`); none is built
from the Assignment 1 maps. None of them affected safety (S1).

| # | Problem | Status now |
|---|---|---|
| R7-1 | After a failure at K0 with no plan of the cycle choice able to finish, `_replan` picked without a cap and without counting the time, so Lemma B.7 was false. H = 3, one truck with s = 0.5, LOAD, DRIVE, UNLOAD: after a failed LOAD, the pick had no cap. | **Fixed.** `_replan` gets the failure flag and makes the same timed, capped call (B.7). In the example the pick gets a cap of 1.075 s (5% of 21.5 s) and is counted. |
| R7-2 | B.6 assumed at most P deliveries per plan. A plan built away from K0 can reach the goal and continue from K0: from a key where a truck carries A at A's destination, a plan for B unloads A, delivers B (the goal), and then delivers A again. | **Fixed.** B.6 proves at most P² deliveries per plan, and the cache of laws is now also limited by memory (LAW_WORDS = 2,000,000 counted words besides the newest law). My example gives a candidate with deliveries A, B, A. |
| R7-3 | `law` scanned all deliveries before its start, so its cost was O(D + (n − a)·L), not O((n − a)·L). | **Fixed.** Binary search; D.7 states O(log D + min(n − a, L)·L). From the last of 800 deliveries a law took 60 µs before and 2 µs now. |
| R7-4 | D.7 said the rounding error is relative, about 2⁻⁵³ per operation, which fails under underflow: 27 steps with p = 10⁻¹² and no spare step have the chance 10⁻³²⁴, computed as 0. | **Fixed in the text**, and since the ninth review in the code: the law is stored times 2¹⁰⁰⁰, so this chance is kept (D.7, R9-4). D.7 and (A-FP) state the remaining underflow case. |
| R7-5 | The induction of Theorem E.4 used V0[x] ≥ W_C(x) − x·ε at negative x, where it says 0 ≥ ε. | **Fixed in the text.** It uses max(0, x)·ε. The theorem is unchanged. |
| P7-1 | The survival credit PSI·(1 − sv) did not depend on the time left: with 3 steps left, a delivery worth 100 by a truck with d = 0.99 scored 50.5 (true value 1) and beat a sure independent delivery worth 40; mean reward 0.75 over 400 seeds. | **Changed, still a heuristic.** The credit needs RESCUE_STEPS = 2 spare plan steps (D.6, F.3). The example now scores 1 against 40, and earns 40. On my random problems the change did not lower rewards (Part G item 6); a broader first version did, and was dropped (F.3). Since the eighth review the credit also needs a helper (R8-2). |
| P7-2 | `float(sum(r)) / len(r)` raised `OverflowError` for the valid list [10³⁰⁸, 10³⁰⁸]; the constructor failed and the controller only reset. Rewards of +∞ or 10³⁰⁸ with G = 10³⁰⁸ made values infinite, and the controller reset too. | **Fixed.** Exact rational means, scaled by a power of 2 (§1.1), and no overflow (Lemma E.2a). With H = 20 and a sure 3-step delivery, all six cases of my check (including 10⁴⁰⁰, +∞ and G = 10⁵⁰⁰) now reach the goal 6 times, the optimum. |

An eighth review of the next version (commit 7d8c91d) found two places where the seventh review's fixes were
incomplete (R8-1, R8-3), a heuristic credit that applied where no rescue is possible (R8-2), two claims that were wrong
or too broad (R8-4, R8-5) and a missing constant (R8-6). I reproduced them with small problems and synthetic plans of
my own (`repro8.py`); none is built from the Assignment 1 maps. None of them affected safety (S1).

| # | Problem | Status now |
|---|---|---|
| R8-1 | The reward scaling (§1.1) kept the absolute margins 10⁻⁹ and 10⁻⁶. H = 3, two independent sure 3-step deliveries worth 0.125, G = 2¹⁰²³: k = 27, a delivery was worth 9.3·10⁻¹⁰ in scaled units, below ε, and the controller earned 0 instead of 0.125. With rewards 1 and 2 and G = 10⁷⁰⁰, the scaled rewards were 0. | **Fixed.** The margins are multiplied by 2⁻ᵏ (§1.1); the example earns 0.125. A positive scaled mean is at least 2⁻¹⁰²²; in the second example both rewards become 2⁻¹⁰²² and the controller earns 1 of the possible 2, a limit that §1.1 states. |
| R8-2 | The survival credit applied with 2 spare steps even when no other truck could rescue the package. Two separate road pieces, one truck each; A: LOAD, DRIVE (d = 0.99), UNLOAD, worth 100; B: 4 sure steps, worth 40. With H = 5, A scored 50.5 against 40, and the controller earned about 1. | **Fixed for this case, still a heuristic.** The credit needs another truck that could carry the package to its destination (D.6). A scores 1 at H = 4 and 5, and the controller earns 40. The check ignores whether that truck is alive or can arrive in time, so the credit can still be too high (D.6 gives an example). |
| R8-3 | In `_pick` the 0.1 s floor of a capped build was checked only when the cap was below the budget, and `_left()` was read twice: with a cap of 0.09 s and readings of 0.51 s and then 0.44 s, a build started. | **Fixed.** One reading, and on a cache miss the floor is checked whatever the clock says (B.4 item 5, B.7). The example starts no build. |
| R8-4 | D.7 said a chance below about 10⁻³⁰⁰ may be lost and then carries below 2⁻²² of value; but 10⁻³⁰⁰·2¹⁰⁰⁰ ≈ 10, and 2⁻¹⁰⁰⁸ (computed exactly) times a reward of 2⁹⁹⁴ is 2⁻¹⁴. | **Fixed in the text.** D.7 uses 2⁻¹⁰²²: a chance below it may be lost, and it carries less than 2⁻¹⁰²² of its reward, so less than 2⁻²² in scaled units. 2⁻¹⁰⁰⁸ is computed exactly. |
| R8-5 | +∞ counted as the largest double, which can reverse rankings: A with rewards [0, +∞] (true mean +∞) against B with [1.5·10³⁰⁸], time for one; A got 0.9·10³⁰⁸ and the controller went for B. | **Fixed by a stated modified objective.** +∞ is replaced by TOP, more than 2⁶⁴ times any finite total of a run, and the results about reward hold for finite rewards or for this modified problem (§1.1). The example goes for A. |
| R8-6 | Lemma E.2a's bound (H + 2)·S leaves no room for the skip margin's constant term, which is positive when S = 0. | **Fixed in the text.** The bound is (H + 2)·S + 1 (E.2a). |

A ninth review of the next version (commit cc924dc) found two places where the eighth review's survival fix was
incomplete (R9-1, R9-2), a false condition in D.6 (R9-3), value lost to underflow (R9-4), wrong thresholds and an
overstated bound in the text (R9-5, R9-6), and an exception path in the constructor (R9-7). I reproduced them with
small problems and synthetic plans of my own (`repro9.py`); none is built from the Assignment 1 maps. Only R9-7
affected safety, and only by making the constructor fail (no action was returned at all).

| # | Problem | Status now |
|---|---|---|
| R9-1 | The greedy order of `_candidates` weighted every package with sv + PSI·(1 − sv), without the helper condition. Three separate road pieces, H = 8: A by a truck with d = 0.99 (3 steps, worth 100), B and C by sure trucks (4 steps, worth 40 each). Every candidate with more than one delivery took A first or second; the controller earned 41 instead of 80. | **Fixed, still a heuristic.** The greedy score uses the helper flag of the package's delivery (F.3 items 2 and 5). The example gets the candidate B, C and earns 80. |
| R9-2 | The goal reward got the credit by the flag of its own delivery. H = 11, G = 200: A (worth 1, 4 DRIVEs with d = 0.5, nobody else can carry it) then B (worth 40, two sure trucks) was valued 127.56 (true 52.56) and beat B, RESET, B (80); mean reward 53.5. | **Fixed, still a heuristic.** The goal gets the credit only if every delivery up to it has the flag (D.6). The plan is valued 33.8, and the controller earns 80. |
| R9-3 | D.6 said `acc` is exact when the last delivery gets no credit; an earlier delivery may have it: 95 against the exact 70. | **Fixed in the text.** The condition is on every delivery in the sum (D.6). |
| R9-4 | A chance below 2⁻¹⁰²² was lost before it multiplied the reward: 30 steps with s = 2⁻³⁶ and a reward of 2¹¹⁰⁰ (chance 2⁻¹⁰⁸⁰, expected reward 2²⁰) were valued at 0, and the controller reset. | **Fixed.** The law is computed times 2¹⁰⁰⁰ and each term is formed from significands and exponents (D.7); also survival below 10⁻³⁰⁴. The example is valued at 2²⁰ and the controller loads. A term below 2⁻¹⁰²² in scaled units can still be lost (D.7). |
| R9-5 | §1.1 gave the thresholds of unit for all margins; ε and the switch margin become subnormal and 0 earlier. | **Fixed in the text** (a table in §1.1). |
| R9-6 | F.3 said Lemma B.7 bounds the total time of the re-picks; B.7 bounds it only up to the last one that builds candidates. | **Fixed in the text** (F.3 item 6). |
| R9-7 | `V0` (H + 2 numbers) and the time limit were built before the constructor's `try`: a valid horizon of 10²⁰ made the constructor raise `OverflowError`. | **Fixed.** Everything that depends on the problem is built inside the `try` (A.5 case 3); for H = 10²⁰ the constructor returns and the controller resets. |

A tenth review of the next version (commit 5dff90d) found that the ninth review's goal condition was too strict
(R10-1), that a truck that cannot move counted as a helper (R10-2), that the greedy score still lost tiny survival
chances (R10-3), and three statements of the proof that were wrong in floating point or mixed units (R10-4 to
R10-6). I reproduced all six with small problems or numbers of my own (`repro10.py`); none is built from the
Assignment 1 maps. None of them affected safety.

| # | Problem | Status now |
|---|---|---|
| R10-1 | The goal got the credit only if every delivery up to it had the `helper` flag, also a delivery that no death could stop. Three separate road pieces, s = 1, H = 11, G = 144: A (40) and B (1) by sure trucks alone on their pieces, C (0) by one of two trucks with d = 0.75. After A, B then C was valued 1 + 144·0.25 = 37 < 40, and the controller earned 80 (A, RESET, A) instead of 104. | **Fixed, still a heuristic.** A delivery needs the `helper` flag only if some step before it can kill its truck or a truck with its package inside (the rescue flag, D.6); the same flag now decides the weight of each delivery and the greedy score. The example earns 104.4 over 4,000 seeds. |
| R10-2 | `helper` accepted a truck that cannot drive: with d = 1 it stands at the destination at travel cost 0. H = 5: A (3 steps, worth 100, d = 0.99) with such a truck at its destination scored 50.5 against B (4 sure steps, worth 40); mean reward 0.75. | **Fixed, still a heuristic.** `helper` needs a finite DRIVE cost, (1 − d)·s > 0 (D.6). A scores 1; the controller earns 40. |
| R10-3 | The greedy score computed exp(ls) as a double: the R9-4b package (survival 2⁻¹¹¹⁶, expected reward 2³⁴) scored 0. | **Fixed.** `_gscore` forms the score with `_term` and `_weight` (F.3 item 5); it is now 2³⁴/33 per step in the problem's units (it was 0). |
| R10-4 | C.3 said `h` is invariant under renaming within classes; in floating point the order of its sums can change it (hlow 9.142857142857144 against 9.142857142857142). | **Fixed in the text.** The statements about `h` assume (A-FP); the cost statements do not need it (C.3). |
| R10-5 | D.7 bounded the error of a subnormal term by 2⁻¹⁰⁷⁵, but the term is rounded twice: (2⁵² + 3)·u with chance 7/8 has error 0.625·u. | **Fixed in the text.** The bound is 3·2⁻¹⁰⁷⁵·(1 + 2⁻⁵³) (D.7); my `repro10.py` gives the error 0.625·u. |
| R10-6 | §1.1 renamed r̄_p and G to the stored values, and later bounds in the problem's units used them: in R9-4, 2⁻⁹¹⁶ < 2⁻²⁰¹⁹·31·2⁹⁹⁴ is false. | **Fixed in the text.** R = Σ_p r̄_p + G in the problem's units is a separate symbol, used in §1.1 and D.7 (2⁻⁹¹⁶ < 2⁻²⁰¹⁹·31·2¹¹⁰⁰ ≈ 2⁻⁹¹⁴). |

An eleventh review of the next version (commit 904f173) found that the credit did not depend on the rescuer's chance
to survive (R11-1), a false claim in D.6 (R11-2), an incomplete cost bound (R11-3) and an incomplete overflow bound
(R11-4). I reproduced them with small problems of my own (`repro11.py`); none is built from the Assignment 1 maps.
None of them affected safety.

| # | Problem | Status now |
|---|---|---|
| R11-1 | The credit was PSI·(1 − sv) whenever a rescuer existed, however likely it was to die. R10-1 with d = 0.99 for C's two trucks: the goal weight was 0.505 (true chance 0.0199), A, B, C was valued 113.72, and the controller earned 44.2 instead of 80. | **Fixed, still a heuristic.** The credit was PSI·η·(1 − sv), with η the best rescuer's chance to survive one move (replaced by the credit record since R12-1, D.6). The example is valued 80 for A, RESET, A and earns 80; with d = 0.75 it still earns 104.4. |
| R11-2 | D.6 said a truck carrying p cannot die at g_p, so a rescue always needs a move. A DRIVE macro can pass through g_p: on road 0 – 1 – 2, the plan for Q alone drives 0→1→2 with P (for 1) inside, and if the truck dies on the second DRIVE, a truck with d = 1 at 1 can RESCUE and UNLOAD P. | **Fixed in the text.** D.6 states this exception, in which the rescue chance 0 is too low; `repro11.py` plays it in the engine (reward 5). |
| R11-3 | D.7 and B.4 gave the law's cost as O(log D + min(n − a, L)·L), but the tenth version's bookkeeping adds O(P) per step that can kill. | **Fixed in the text** (and in the docstring): O(log D + min(n − a, L)·(L + P)); since the twelfth review O(log D + n_L·(L + n_L + T·P)) with the credit records, and since the thirteenth O(log D + n_L·(L + T) + `RES_WORK` + T·P²) with the rescues of ψ under their work budget (D.7). |
| R11-4 | Lemma E.2a used 2(H + 1)·S ≤ 2¹⁰⁰⁰ for the stored sum S, but rounding can exceed it: H = 3, a reward of 1 and G = 2⁹⁹⁷ − 1 give 2(H + 1)·S = 2¹⁰⁰⁰ + 8. | **Fixed in the text.** E.2a bounds S with the rounding of each stored value: 2(H + 1)·S < 2¹⁰⁰¹, still far from overflow. |

A twelfth review of the next version (commit 664a1a3) found that the rescue chance ignored time and the number of
moves a rescue needs (R12-1), that the goal gave every death the least rescue chance of all deliveries (R12-2), that
the rounded survival decided which steps can kill (R12-3), and a false statement in D.6 (R12-4). I reproduced them
with small problems of my own (`repro12.py`); none is built from the Assignment 1 maps. None of them affected safety.

| # | Problem | Status now |
|---|---|---|
| R12-1 | η was the best rescuer's chance to survive one move. R11-1 plus a truck at C's pickup with d = 0 and s = 0.01: η = 1, although with 2 spare steps it must RESCUE, DRIVE and UNLOAD in 3 attempts (10⁻⁶). A, B, C was valued 113.72 (true 43.87), chosen, and earned 44.17 instead of 80. | **Fixed, still a heuristic.** The rescue chance is the exact chance that the best possible rescuer completes RESCUE, the needed moves and UNLOAD within the plan steps after the death plus the spare steps (`rlaw`, D.6): 0.01 here. A, B, C is valued 43.15; the controller chooses A, RESET, A and earns 80.00 over 4,000 seeds. |
| R12-2 | The goal weight used the least η of all deliveries up to it. A (40, no death possible), B (1, truck d = 0.01, backup d = 0.99), C (0, two trucks with d = 0.75), H = 11, G = 144: the goal got η = 0.01 for C's deaths too, A, B, C was valued 77.17 (worth 103.3637; the twelfth version of this table said 103.37, R13-6), and the controller chose A, RESET, A (80). | **Fixed, still a heuristic.** Each death gets the rescue chances of the deliveries it can stop, and the trucks are combined per truck (D.6): A, B, C is valued 89.998, chosen, and earns 103.85 over 4,000 seeds (exact 103.3637). Since the thirteenth review it is valued 103.36 (D.6). |
| R12-3 | A step counted as lethal when its rounded survival was below 1. With d = 2⁻⁵⁴ for B's truck in R12-2 the survival is 1.0, B counted as safe and A, B, C was valued 90.5; with d = 2⁻⁵² it was valued 77.5 and lost to 80. | **Fixed.** A step is lethal exactly when d > 0 (`_Step.kill`, D.6): both give 90.5 and earn 104.36. |
| R12-4 | D.6 said that a positive rescue chance implies another truck, but a single sure truck got η = 1 (no death could stop its delivery). | **Fixed in the text.** D.6 now keeps deaths that cannot stop the reward (counted fully in Λ) apart from rescue chances, which are positive only with a possible rescuer; `repro12.py` shows the single truck's record (no truck with a death that can stop it, weight 1). |

A thirteenth review of the next version (commit 80406d4) found five more cases where the heuristic credit valued a
plan above what any policy earns (R13-1 to R13-5), a wrong value in D.6 (R13-6) and a duplicate distance matrix
(R13-7); an independent check found a slowdown before the fix was pushed (C13-1). I reproduced them with small
problems of my own (`repro13.py`); none is built from the Assignment 1 maps.

| # | Problem | Status now |
|---|---|---|
| R13-1 | A death before the pickup was counted as harmless. Two identical trucks one road from the pickup, the destination 4 roads beyond, each DRIVE surviving with 0.5, H = 9, reward 100: the plan was scored 18.75 against a sure 12, though it is worth at most 4.6875, and the controller earned 4.75. | **Fixed by the redesign.** The weights are a lower bound for the recovery policy ψ (D.6, Theorem D.6b), under which the second truck takes the package over when the first dies before the pickup: the plan is scored 4.6875, the review's upper bound, the sure 12 is chosen, and the controller earns 12.00 over 2,000 seeds. |
| R13-2 | The goal spent the same spare steps on two packages. H = 11; A worth 40 in 3 sure actions, then two packages worth 0 carried together across two roads (DRIVE survival 0.5), G = 128: A, then the goal, was scored 88 (true 72), above A, RESET, A (80). | **Fixed by the redesign.** ψ makes one rescue per segment, with its own time law (D.6): A, RESET, A (80) is the best option, and the controller earns 80.00 over 400 seeds. |
| R13-3 | After a handoff, the dead truck was counted as its own rescuer (`helper` excluded only the delivering truck). H = 7, A hands the package to a sure B at the junction and dies there with 0.99: the weight was 0.01495 (true 1). | **Fixed by the redesign.** A's death on that DRIVE stops the delivery (A moves the package after it), and the rescuer is B, never the dead truck (`rescuers` skips it): B drives to A, RESCUEs, and drives the two roads to the destination within the 7 steps, so the weight is 0.01 + 0.99 = 1. |
| R13-4 | A death that prevents the automatic reset was counted as harmless for the next segment. One truck, H = 9: A ready to UNLOAD, then B one road away to complete the goal, the reset, and A again; DRIVEs survive with 0.01. The second A was weighted 0.4951 (true 0.0001). | **Fixed by the redesign.** Reaching a segment needs the goal needs of every earlier one (ℬ, D.6.1): the second A's weight is 0.0001. |
| R13-5 | The 10⁻³⁰⁰ cutoff discarded a representable credit. 20 DRIVEs surviving with 2⁻⁵¹ each, an identical backup at the pickup, 2 spare steps, reward 2¹⁰²⁰: scored 1 (true about 2), and a guaranteed 1.5 won. | **Fixed by the redesign.** Credits are formed from logarithms with a power-of-2 exponent (`_combine`), with no cutoff: the plan is scored 2.0 and chosen. |
| R13-6 | D.6 gave the R12-2 value as 103.37; it is 40 + 0.9901 + 144·0.43315 = 103.3637, which rounds to 103.36. | **Fixed in the text** (D.6, F.4 R12-2). The plan is now scored 103.36 by ψ. |
| R13-7 | The constructor computed road distances twice (`rd` and `hop`). | **Fixed.** `hop` is gone; rescues use `rd`. |
| C13-1 | Found by an independent check of this commit before it was pushed: `_rescue` ran the recursion for every possible rescuer at every rescue step, O(R·T·S·L) per law, also for rescues that cannot finish in time. On a road chain of 100 locations with 10 trucks and 10 packages (d = 0.001, H = 600) the constructor took 38 s (twelfth commit 3.5 s), one decision 26 s, and the run did not finish in its 320 s limit. | **Fixed.** A rescuer whose rescue cannot finish a delivery in time is not computed, and the work of a law on rescues is limited to `RES_WORK` beyond its own recursion (D.6.1, D.7). The run takes 20.4 s (twelfth commit 9.9 s), and on my random problems the laws are unchanged for horizons up to H (Part G item 22). |

A fourteenth review of the next version (commit 2c7b7c8) found that D.6.1 defined ψ's rescuer differently from the
code (R14-1), that a goal option's continuation assumed the goal certain (R14-2), an underflow in the rescuer ranking
(R14-3), two costs that D.7 did not count (R14-4, R14-5) and a memory bound that left out the credits (R14-6). I
reproduced them with small problems of my own (`repro14.py`, Part G item 23); none is built from the Assignment 1
maps. An independent check of this commit before it was pushed found one more uncounted cost, four places where the
text still disagreed with the code, and a slower `_compute_V0` (C14-1 to C14-3).

| # | Problem | Status now |
|---|---|---|
| R14-1 | D.6.1 defined ψ's rescuer as the one with the largest expected rescue reward, but `_rescue` ranks by a lower bound whose time law also counts the steps that ψ skips after the death, so Theorem D.6b was stated for another policy. H = 12: a truck with d = 0.1 carries P1 (10) and P2 (9) across one road, then a sure truck on another road piece makes a 3-step delivery worth 0; backups S (capacity 1, sure) and Lg (capacity 2, d = 0.25) wait at the pickup. The code picks S (score 10 against 7.5); the stated ψ would pick Lg (14.25 against 10), under which P1 is worth 9.75, but its term was 10. | **Fixed in the text.** D.6.1 defines the choice as `_rescue`'s: the first possible rescuer with the largest computed score, a fixed function of Π, a and L̂. Under this ψ, P1's chance is 0.9 + 0.1·1 = 1, which is what the law gives (`repro14.py`); the proof of Theorem D.6b uses only that the items come from the chosen rescuer. |
| R14-2 | At a goal step `_eval` added the whole continuation V(L − μ), as if the goal and its free reset were certain. H = 11, A (40, sure) and B (1, d = 0.99) on separate road pieces, G = 1: after A, completing B and A again was valued 80.02 against 80 for RESET and A, chosen, and the controller earned 40.42. | **Historical.** Round 14 used `_mix` with a shared nominal mean and earned 80 over 400 seeds on this example. R15-1 replaced that calculation with timed completions. R16-H1 added the fixed deadline. |
| R14-3 | The rescuer score used exp(lf), which underflows below 2⁻¹⁰⁷⁴: two backups whose chances are 2⁻¹⁰⁷⁸ and 2⁻¹¹⁴⁴ tie at 0, and the first in truck order, the worse one, is taken. | **Fixed** (scores are log-sum-exps). The review's example: P worth 2¹⁰⁷⁸ (a Python `int`, so the rewards are scaled by 2⁻⁸⁴, §1.1) carried 22 roads with survival 2⁻⁴⁹ per drive, backups with 2⁻⁵² (first in truck order) and 2⁻⁴⁹, H = 26, and Q worth 1.5 on another road piece. The thirteenth commit took the worse backup (credit 2⁻¹¹⁴⁴), valued P at 1.0 and chose Q; this one takes the better backup (credit 2⁻¹⁰⁷⁸), values P at 2.0 and chooses it (`repro14.py`). Without scaling (k = 0) an underflowed term is below 2¹⁰²⁴·2⁻¹⁰⁷⁴ = 2⁻⁵⁰, under the tie tolerance 10⁻⁹, but the tolerance is 10⁻⁹·2⁻ᵏ in stored units, so with scaled rewards it could change a decision. (My first reproduction wrote the reward as a float, which overflows, and wrongly concluded that the case could not arise; the independent check before pushing did not catch this, and I found it while writing Part G.) |
| R14-4 | D.7 counted at most m⁺ visits per item for `_combine`, which visited every item at every index from 0: with L = 104, j = 2, k⁺ = 100 and i = 3, 102 visits for an item counted as 4. | **Fixed.** `_combine` visits an item only from its first index (D.7); the same example makes 2 visits. |
| R14-5 | The first `rescue_at` call built an array of segment ends over the whole plan, Θ(n) time and memory, which D.7's bound in n_L = min(n − a, L) did not count. | **Fixed.** The array is gone; `seg_end` scans from k to e_k, which the budget already counted. A plan of 300,000 steps: `law(1, 1)` took 7.7 ms, now 0.03 ms. |
| R14-6 | B.6 bounded the numbers of the kept candidate laws by |C|·P·(H + 1), but a row can hold three arrays (its time law and two credits): one 3-step delivery with H = 10 and a backup holds 24 numbers against 11. | **Fixed in the text.** B.6 gives |C|·(3P + 1)·(H + 1), which also counts `fin`. |
| C14-1 | Found by an independent check before pushing: `rescue_at` tested whether a stopped package is inside the dead truck by scanning the step's tuple of carried packages, up to P comparisons per stopped delivery, which the budget did not count. A truck that carries p packages delivered after the cut and takes p more by a handoff: with P = 600 and the handoff 50 steps away, 4,680,000 comparisons against 46,626 counted. | **Fixed.** The test reads the package's place in the key, O(1), and the per-step tuples of carried packages are gone. The laws are identical to those of the version before this fix on 26,844 laws of my random problems. |
| C14-2 | Found by the same check: F.3 item 2 still defined the rescuer by its expected reward; D.6.2 did not say that a pending rescue runs when k⁺ = last (rule 4 said that ψ stops after step last, and the theorem needs the rescue); D.6.1's score did not say that the code leaves out the part that all rescuers of k share; F.3 item 4 named only one direction of the continuation's error. | **Fixed in the text.** |
| C14-3 | Found by the same check: `_mix` with `Fraction` cost 3 to 6 µs per call, so `_compute_V0` took up to 45% longer (my random problems with H = 500: 65 → 95 ms). | **Historical.** Round 14 used integers to speed up `_mix`. Round 15 removed it. |

The next two reviews addressed the scoring and proof in `3b15c44` and `b6d903f` respectively.
Section 0.15 gives the analytical examples for R15. Section 0.16 gives the slow-backup calculation.

| # | Finding | Change |
|---|---|---|
| R15-1 | A late rescue could fund a cycle starting at the earlier nominal finish. | Each free continuation starts at its charged completion turn (E.1). |
| R15-2 | A rescue could deliver before the nominal route reached its delivery row. | A bounded scan admits later rows and keeps their rescue credit (D.6.1, D.7). |
| R15-3 | A shared exponent could erase a rare fast rescue. | Combine timing and survival first and retain an exponent per turn when needed (D.7). |
| R15-4 | The proof omitted part of the survival requirement for earlier rescue steps. | D.6.3 requires the full prefix through the last eligible step. |
| R15-5 | A missed nominal goal could put the idle rescuer at the wrong place in the proof. | D.6a tracks its position through the actual walk. |
| R15-6 | The tolerance rule and several bounds needed updating. | E.1 states the last accepted improvement. B.4, B.6, D.7, E.2a and F.2 account for timed credits. |
| R16-H1 | A slow backup could eliminate the paid continuation. | E.1 compares waiting with a fixed deadline and truncates all rewards consistently. |
| R16-M1, P2 | The new script reversed package weight and destination and was outside the requested scope. | Removed the script. Section 0.16 records the engine's tuple order. |
| R16-L1 | Long horizons require repeated integration. | Cache cumulative bonuses and multiply ordinary probabilities directly. The worst-case order remains quadratic in H (B.4). |
| R16-L2 | A short horizon could still trigger expensive rescue planning for a long list. | Bound its length by the number of pickups and unloads that can fit (D.6.1). |
| R16-D1 | This table ended at review 14. | Added the two later reviews and marked the superseded calculations. |
| R16-P1 | The AI-use disclosure changed. | The header credits the original controller and the subsequent revisions separately. |
| R17 | A fixed route can miss profitable recoveries and safer departures. | Combine routes by observed key, add alternatives from selected outcomes and compare actions turn by turn (C.9, E.9). |
| R18 | A useful departure can be absent even when the truck is fixed. A delivery or a death can leave no route for a different truck to continue. | Keep the first graph, try higher departure costs and individual carriers, and search for ways to finish at endpoints with up to two packages left (§0.18, E.9). Search coverage remains limited. |
| R19 | The initial graph can miss a useful recovery and prefer a paid RESET. | Search again from the observed state and price both kinds of return using the same initial graph (§0.19, E.10). |

Since the thirteenth review, the rows above from P7-1 to R12-4 that end "still a heuristic" are superseded: the
weights are no longer a heuristic credit but the lower bound of D.6 for ψ, and each of those examples is listed with
the new weights at the end of D.6. The bound is about ψ, not about the controller's own run (F.3 item 2).

While rechecking I found one more problem myself: Part G item 14 measured the memory of laws with tracemalloc, which
misses objects that a law takes from CPython's free lists (`lawmem2.py` computed each law twice, so the second
computation reused freed tuples and floats). Counted object by object (`memwalk.py`), laws with records held up to
0.91 of the counted words with the round's first constants. The constants now cover each object's size (B.6), and the
same laws hold at most 0.77 of the count.

### F.5 Tuned constants

None of these is derived. Most were chosen with test runs on my own problems built from the Assignment 1 maps, before
the third review. Of those added later, PMIN, the skip margin and the threshold of `mean` were chosen by the
reasoning in Part D and Cor. F.2. LAW_CACHE, LAW_WORDS, WORDS_ROW, CRED_WORDS, CUTOFF_WORDS and
BONUS_WORDS bound the cache size using estimates of CPython object sizes (B.6). RES_WORK limits
the cost of a law. It admitted every rescue on the historical random problems (D.7, Part G item 22).
VAL_MAX leaves room below the largest double (Lemma E.2a), and LAW_SHIFT covers chances down to
2⁻²⁰²² (D.7). Section 1.1 defines TINY and TOP. The margins are in the problem's units, so they are multiplied by
unit = 2⁻ᵏ (§1.1). Since the thirteenth review the weights have no tuned constant (PSI, RESCUE_STEPS, RES_REL and
RES_MAX are gone): they are the lower bound of D.6, and only the heuristic choices inside ψ (F.3 item 2) were
checked on my random problems; SWITCH_GAIN was tuned on one random problem of my own where switching without a
margin lost reward, and then checked on my other random problems (Part G item 6); REPICK_SHARE was chosen to keep the
slowest runs close to the previous version's times, and the 0.1 s floor for a capped build is a guess at the least
time in which a build is useful.

| Constant | Value | Used for |
|---|---|---|
| KAPPA | 4.0 | death penalty in plan costs |
| RISK_EXTRA | 20.0 | additional penalty per expected death in selected graph searches only (E.9) |
| BETA | 0.35 | the heuristic's share of the other packages' travel |
| SAFETY | 0.45 | share of the time limit the controller allows itself |
| MAX_NODES | 250,000 | canonical nodes per search; heap, `par` and `hcache` get 3·MAX_NODES |
| check interval | 128 pops | how often a search checks its limits |
| weights | (2.0, 1.3, 1.1) for the constructor's full plan; (2.0, 1.5) otherwise; fallback (5, 20) | anytime search |
| re-pick threshold | P(finish) < 0.8 | the first check of a plan's use picks again below this (F.3 item 6) |
| tie tolerance ε | 10⁻⁹·unit | `_eval` takes a later option only if it is worth more by this much (E.1; unit = 2⁻ᵏ, §1.1) |
| switch margin | 10⁻⁶·unit | a re-pick switches only to a plan worth more by this much |
| SWITCH_GAIN | 0.03 | after a failure, a re-pick switches only for a relative gain above this |
| REPICK_SHARE | 0.05 | share of the time limit for the re-picks after failures, given to each as a cap (Lemma B.7) |
| capped build floor | 0.1 s | a re-pick after a failure builds no candidates with a smaller cap |
| LAW_CACHE | 256 | laws kept in the LRU cache besides those of the constructor's candidates from step 0 (B.6) |
| LAW_WORDS | 2,000,000 | counted 8-byte words of those laws, besides the newest (B.6) |
| WORDS_ROW | 72 | words counted per row of a law besides its numbers (2 per number), and twice that per law (B.6; 40 before the twelfth review, 52 before the thirteenth) |
| CRED_WORDS | 56 | allowance for a distribution and two array headers (B.6) |
| BONUS_WORDS | 20 | extra allowance for the goal bonus array (B.6) |
| CUTOFF_WORDS | 24 | fixed deadline, prefix income and residual (B.6) |
| RES_WORK | 500,000 | work a law may spend on rescues besides its own recursion (D.6.1, D.7; new in the thirteenth commit). Chosen so that it never refused a rescue step on my random problems for horizons up to H (Part G item 22), while bounding the cost of a law |
| VAL_MAX | 2¹⁰⁰⁰ | rewards are scaled so that 2(H + 1)·R·2⁻ᵏ stays below this, R in the problem's units (§1.1) |
| TINY | 2⁻¹⁰²² | a positive scaled mean reward is raised to at least this (§1.1) |
| LAW_SHIFT | 1000 | laws are computed times 2^LAW_SHIFT, so chances down to 2⁻²⁰²² stay normal (D.7) |
| TOP | (F + 1)·2⁶⁵·(H + 1)·max_p \|R_p\| | replaces a reward of +∞ (§1.1, a modified objective) |
| `mean` threshold | 10⁻⁶ | a difference of prefix sums below this share of the prefix sum is summed directly (D.5) |
| PMIN | 10⁻¹² | success probabilities below this are planned as 0 |
| skip margin | 10⁻⁹·(unit + Σ r̄ + G + V0[H]) | the replan skip test (Cor. F.2) |
| `_pick` budget | min(1.5 s, 0.2·left), only if left ≥ 0.5 s | searches during the run |
| Graph construction | b = min(2 s, 0.02·limit, 0.2·left) | first deadline at b, second at 2b (B.5) |
| Graph searches | 4 safer-truck sets, up to 128 queued starts per pass | up to 4 searches per start on the first pass and 42 on the second, 512 expansion threshold, nominal 0.018 s per search (B.3, B.5, E.9) |
| Finishing routes | up to 512 searches at endpoints with at most two packages left | same time and storage limits (B.5, B.6, E.9) |
| Local recovery | up to 36 queued starts, 8 cached tables and 0.4 s per new table | nominal total 4% of the limit, also bounded by remaining time (B.5, B.6, E.10) |
| Graph storage | up to 40,000 nodes plus route actions combined, 10,000,000 positive-horizon entries and 4,500,000 key slots | two allowances applied as in B.6 |

---

## Part G. Historical empirical checks through commit 3b15c44

These results were reported for the earlier revisions. The most recent runs here used `3b15c44`.
They used the author's generators and hand-built examples in-process against `ext_logistics.py`.
They did not use the course checker or Assignment 1 maps. Timing, memory and reward measurements
below have not been repeated for the changes in §§0.15–0.19.

1. **Lemma A.4.** On 2,402 states, `_legal(S)` was compared with two references:
   - the course's `ex2_random.legal_actions`;
   - the set of every syntactically valid action over the problem's IDs that `ext_logistics.step` accepts.

   The states came from random problems, played with a mix of the controller's own actions and random legal actions. There were 0 mismatches.
2. **Theorem C.5, Lemma C.6 and Lemma E.5.** On the 600 problems of item 3, every candidate plan in C was checked. Each starts at K0, each step's `before` equals the previous step's `after`, every step changes the key, the last step is a delivery, and no goal step comes before the last step. Defects: 0.
3. **Theorem E.6.** 600 random problems from my fuzz generator (item 5, H capped at 200) were made deterministic (s = 1, d = 0, q = 1) with one reward per package, so a run's reward equals its expectation. Runs with reward below V0[H] − 10⁻⁶: 0. The smallest slack was 0, so in some runs the bound is reached exactly.
4. **Lemmas F.1 and F.2** (my script `hcheck.py`). Small random problems (3 to 9 locations, 2 or 3 trucks with different s and d, up to 2 ferries, 1 to 3 packages), from 1,800 seeds. In each, states were taken from the controller's own play and from random keys (packages inside random trucks with room, trucks aboard ferries, some trucks dead). For each state, the cheapest plan was found by the same search with h = 0 and weight 1 (a uniform-cost search over the same restricted moves), and compared with hlow; in the problems without death (d = 0, so plan costs equal stored means), also with lb_all and with lb_one (against the cheapest single-package plan). On 12,602 states: hlow above the cheapest plan 0 times, lb_all 0 times, lb_one 0 times. The same check on the second version (commit 091accd) found 19, 15 and 13 violations on the first 4,008 states.
5. **Fuzzing.** 1,800 random odd problems (seeds 0–599, 1000–1599 and 2000–2599 of my generator: zero probabilities, dead-end maps, tiny horizons, heavy packages, ferries with many ports, H up to 500) produced 0 illegal actions, 0 exceptions and 0 fallback RESETs. The slowest run used 30% of its time limit while 3 other test processes shared the same 4 cores. The fuzz runs do not record each problem's time, so I timed alone the 23 largest of these problems (by locations × trucks × packages): the six slowest used 21–24% of their limits (the slowest: 47 locations, 5 trucks, 11 packages, 2 ferries, H = 100, 16.7 s of its 70 s, 5.3 s of them in the constructor); in the thirteenth round the thirteenth commit used 21–24% on the same six (16.6 s on the slowest) and the twelfth commit 21–27% (19.1 s). That problem was also the slowest in earlier rounds, which timed the six slowest problems of the full runs: 16–32% for the twelfth commit (22.1 s on it then), and from 12–30% to 17–34% for the commits before. The searches stop on time budgets, so these shares vary by a few points from run to run. In the constructor, the laws of the candidates took at most 0.07 s and `_compute_V0` at most 0.03 s, on these six and on six more of the largest with H from 100 to 500 (my script `lawprep.py`).
6. **Reward on random problems** (my scripts `randsuite.py`, `rspair.py` and `rsfocus.py`). 80 random problems with 8 to 30 locations, 2 to 4 trucks, 1 or 2 ferries where there are ports, 3 to 8 packages, three levels of noise and H ∈ {30, 60, 120}; 6 seeds each. The fourteenth commit against the thirteenth (2c7b7c8): geometric-mean ratio of mean rewards 0.9977; 72 of the 80 problems gave identical mean rewards, 3 moved by less than 3%, and 5 by 3% or more (in total −17.00 ± 23.74 points per seed). Rerun with 30 paired seeds (seeds 6 to 35), the 8 that moved gave in total −29.67 ± 9.26 points: −10.83 ± 3.93 of 109.1 (`randsuite.py` 4), −14.80 ± 6.68 of 212.4 (45), −2.27 ± 1.49 of 106.7 (57), and the other five within 0.9 standard errors (from −1.53 ± 2.44 to +1.07 ± 1.24). On 100 more paired seeds, problems 4 and 45 are real losses (all 130 seeds: −8.81 ± 1.82, 108.0 → 99.2, and −11.60 ± 3.04, 214.0 → 202.4), and problem 57 is not (−0.52 ± 0.81). Both come from the goal chance in the continuation after a goal (E.1, F.3 item 2). On `rsfocus.py` (30 paired seeds) 56 of the 60 gave identical rewards, and the other four were within 1 standard error (from −0.27 ± 7.08 to +7.73 ± 7.73; in total +12.73 ± 14.26 points). The thirteenth commit against the twelfth (80406d4): geometric-mean ratio of mean rewards 0.981; 33 of the 80 problems gave identical mean rewards, 18 moved by less than 3%, and 29 by 3% or more (from −48% to +30%; in total −144.3 ± 83.8 points, the sum over problems, per seed). Rerun with 30 paired seeds (seeds 6 to 35, both versions at the same time with two processes each), the 12 that looked worst and the 4 that looked best gave in total −52.0 ± 22.1 points. Three losses are real or close to it: −26.30 ± 8.47 of 133.4 (`randsuite.py` 34), −12.33 ± 7.23 of 121.4 (problem 4) and −4.93 ± 2.72 of 158.0 (problem 19); the other 13 were within 1.7 standard errors (from −10.23 ± 10.51 of 222.7 to +2.93 ± 1.82 of 334.4), so 9 of the 12 that looked worst in the screen were within noise. Problems 34 and 4 are the cost of the conservative bound described in F.3 item 2: the controller prefers short cycles to a long goal plan that it would have finished by replanning. The twelfth commit against the eleventh (664a1a3): geometric-mean ratio of mean rewards 1.0025; 63 of the 80 problems gave identical mean rewards, 7 moved by less than 3%, and 10 by 3% or more (from −7.7% to +14.6%). Rerun with 30 paired seeds, the four of those 10 that were worse gave −2.77 ± 2.46 of 40, −9.23 ± 8.03 of 235, −3.77 ± 2.34 of 109 and +2.40 ± 4.31 of 303; on more paired seeds the first three gave −1.56 ± 1.37 (130 seeds), −2.57 ± 4.24 (130) and −1.01 ± 0.80 (230), each within 1.3 standard errors (I did not rerun the six that were better). The eleventh commit against the tenth (904f173): geometric-mean ratio of mean rewards 1.0035; 68 of the 80 problems gave identical mean rewards, 5 moved by less than 3%, and 7 by 3% or more (from −4.1% to +10.8%). Rerun with 30 paired seeds (the same seeds for both versions, both versions running at the same time), those 7 gave +0.00 (identical on all 30), +4.07 ± 3.88 of 125, +1.83 ± 1.30 of 74, −0.70 ± 1.07 of 41, +0.47 ± 0.88 of 61, −2.40 ± 4.31 of 305 and +0.20 ± 0.20 of 26, in total +3.5 ± 6.1 points, all within 1.5 standard errors. The tenth commit against the ninth (5dff90d): geometric-mean ratio 1.000; 77 of the 80 problems gave identical mean rewards, and 3 moved by less than 3% (+2.1%, −0.3% and −1.8%). Rerun with 30 paired seeds, the −1.8% one gave identical rewards on all 30, the +2.1% one on 29 (one seed +8, so +0.27 ± 0.27), and the −0.3% one differed on 4 seeds (−2.1 ± 1.3 of 131), all 4 lower, while two other test processes had started on the machine; rerun with only the two versions running, those 4 seeds gave identical rewards. The searches stop on time budgets, so the machine's load can change a plan; I read that difference as load, not as a change of the controller. Since few of these problems have a delivery that no other truck could rescue, I added in the ninth round a second generator (`rsfocus.py`): 60 random problems with 2 or 3 separate road pieces of 3 to 7 locations, each with one or two trucks of capacity 1 to 4 and one to three packages inside the piece, success chances from 0.6 to 1, death chances in {0, 0.05, 0.2, 0.5, 0.9}, G ∈ {0, 50, 200} and H ∈ {8, 15, 30, 60}; 30 paired seeds each. The thirteenth commit against the twelfth: 36 of the 60 identical, in total −20.4 ± 36.7 points. The four losses largest relative to their standard errors, −12.17 ± 7.04 of 125.5 (`rsfocus.py` 9), −7.30 ± 6.14 of 24.0 (15), −23.67 ± 23.25 of 316.4 (50) and −4.50 ± 4.50 of 61.4 (17), gave −20.73 ± 4.07, −4.24 ± 3.30, +17.09 ± 13.64 and +0.22 ± 2.21 on 100 more paired seeds: problem 9 is a real loss (all 130 seeds: −18.75 ± 3.53, 127.7 → 108.9), which comes from the takeover of lying packages in ψ (F.3 item 2), and the others are within 1.8 standard errors (problem 15 over 130 seeds: −4.95 ± 2.90). The largest gains were +6.87 ± 2.21 of 39.8 and +15.40 ± 8.93 of 228.6. The twelfth commit against the eleventh: 48 of the 60 identical, in total −1.23 ± 16.75 points; the largest loss was −11.57 ± 12.24 of 229 and the next −2.93 ± 3.11 of 226 and −2.33 ± 2.09 of 42, which gave +6.73 ± 7.10, −0.72 ± 0.83 and −0.48 ± 0.90 on 100 more paired seeds; the largest gain was +12.07 ± 6.61 (113.5 → 125.5). The eleventh commit against the tenth: 44 of the 60 identical, in total +27.5 ± 17.9 points (the sum over problems, per seed); the largest gains were +15.0 ± 12.5 (213.9 → 228.9) and +8.1 ± 3.2 (22.8 → 30.9), and the seven losses were each within 1.5 standard errors (from −2.80 ± 2.60 of 229 to −0.20 ± 2.63). The three losses largest relative to their standard errors, −2.10 ± 1.51, −0.70 ± 0.49 and −2.80 ± 2.60, gave +0.28 ± 1.56, +0.24 ± 0.29 and −0.10 ± 0.45 on 100 more paired seeds. The tenth commit against the ninth: 59 of the 60 identical, and the other −11.9 ± 14.0 of 226 (+2.6 ± 5.0 on 200 more paired seeds). The goal-only version of the tenth review's fix (F.3 item 2) gave the same: 59 identical on `rsfocus.py`, and the same moved problem. The ninth commit against the eighth (cc924dc): on the 80 problems geometric-mean ratio 0.9997, 79 identical, and the other moved by 2% (63.5 → 62.2) but was identical on all 30 paired seeds; on `rsfocus.py` 48 of the 60 identical; in total +114.1 ± 37.4 points (the sum over problems, per seed). The largest gains were +76.1 ± 10.3 (34.5 → 110.6) and +25.0 ± 8.2 (168.5 → 193.5). The largest loss was −24.7 ± 14.1 of 253.3, on a problem where the goal needs two deliveries by one truck with d = 0.2 and no rescuer; on 100 more paired seeds it gave −4.1 ± 6.8 (all 130: −8.9 ± 6.2, within 1.5 standard errors). The other five losses were each below 4 points and within 1.1 standard errors. The eighth commit against the seventh (7d8c91d): geometric-mean ratio 0.998; 75 of the 80 identical, 4 differed by less than 3%, and one was worse by more than 3% (26.5 → 21.7); rerun with 30 paired seeds: −1.4 ± 2.5, within 1 standard error (9 of the 30 seeds identical). The two problems that the first version of the eighth review's survival rule had lowered (F.3 item 2) gave identical rewards on all 30 paired seeds; that first version, on the 11 problems it moved, gave −15.8 ± 14.0 points in total. The seventh commit against the sixth gave a ratio of 0.9996 (62 identical, 4 better and 6 worse by more than 3%; these 10 and one more within 2 standard errors in the paired rerun, from −1.2 ± 2.8 to +3.3 ± 4.5, in total +0.04). The sixth commit against the fifth gave a ratio of 1.003 (77 identical, 2 better, both within 2 standard errors in the paired rerun), and the fifth against the fourth 1.001 (4 better, 7 worse, all 11 within 2 standard errors). After the fourth review, the same paired check showed why the switch margin is needed: on one problem, picking again after every failure without a margin lost 23.2 ± 6.6 points (307 → 284), and the 3% margin brought it to −5.6 ± 4.2. The slowest run of the 80 problems used 24.9% of its time limit, with 4 runs in parallel on the 4 cores.
7. **Lemmas D.7 and D.8** (my script `ptimecheck3.py`). 1,500 random sets of 1 to 12 steps, each step's success chance drawn from {1, 0.99, 0.9, 0.5, 0.3, 0.1, 0.05} or uniform on [0.01, 0.99], compared with a brute-force convolution of the geometric failure counts. On 91,500 cases with 0 to 60 spare steps the largest difference was 8.9·10⁻¹⁶. For each set the chance was evaluated for every L from 0 to 60 spare steps: it fell somewhere as L grew in 0 sets. On the sixth review's mixed chain (item 13) the chance is 7.705·10⁻⁹, as by the brute force. For comparison, on my earlier random step sets (`ptimecheck.py`, `ptimecheck2.py`) the fifth commit's negative binomial approximation was off by at most 0.041 with 9 to 60 spare steps, and the fourth commit's normal approximation by up to 0.134; the latter fell as L grew in 477 of 1,500 sets.
8. **The first review's counterexamples** (my script `repro.py`, small problems built for each finding). Rerun on this version; the results did not change:

   | Finding | First version | This version |
   |---|---|---|
   | R1: an aboard truck, search cost vs. `lower_bound` | cost 3, bound 4 (not a lower bound) | cost 3, bound 3 |
   | R2: states A and B of C.3 | costs 1 and 2 | both 1 |
   | R3: 400 small problems with tiny rewards | V0[8] = 1.0000000005 > V0[9] = 1.0 | V0 monotone in all |
   | R5: H = 3, the first LOAD fails | RESET with 2 steps left | the same (intended) |
   | R7: ferry shortcut, H = 5 | reward 0 | reward 1 (optimal) |
   | R8: parts A, B, C, H = 8 | V0[8] = 6, reward 6 | V0[8] = 8, reward 8 (optimal) |
   | R9: ports {0, 1, 2}, q = 0.01, H = 5, 400 seeds | mean reward 0.0075 | 0.485 (exact value of aiming: 0.495) |

9. **The second review's counterexamples** (my script `repro2.py`):

   | Finding | Second version (091accd) | This version |
   |---|---|---|
   | R2-1: H = 4, sure delivery worth 1 against a 5-step one worth 10 | V0[4] = 1.444, first action loads the 10, mean reward 0 over 50 seeds | V0[4] = 1, first action loads the 1, mean reward 1 (optimal) |
   | R2-2: package in a slow truck (s = 0.5) next to a fast one, goal 5 edges away | `lower_bound` 12 (cheapest plan 9); with 16 steps left the skip test skipped planning | `lower_bound` 7; a plan is made, with `_eval` value 11.98 against 6 for RESET |
   | R2-3: H = 8, packages worth 10, 10 and 8 to one place, two unloads fit | V0[8] = 18, reward 18 | V0[8] = 20, reward 20 (optimal) |
   | R2-4: a truck carries a package for a place on its way; later parts of candidates are planned after that place | the package delivered on the way was passed to `plan` as a target | none passed |

10. **The third review's counterexamples** (my script `repro3.py`):

   | Finding | Third version (d93d876) | This version |
   |---|---|---|
   | R3-1: H = 6, A = 6-step delivery worth 10 across a 2-port ferry with q = 0.5, B = separate 3-step delivery worth 1 | mean reward 4.98 over 2,000 seeds, 0.50 RESETs per run | mean reward 5.48, no RESETs (switching after a failed SAIL is worth 5.5 in expectation) |
   | R3-2: rewards 2⁵³ (3 steps, already delivered) and 1 (6 steps), G = 1, 9 steps left | `_replan` made no plan | a plan with value 2⁵³ + 2, against 2⁵³ for RESET |
   | R3-3: H = 10, a truck and a ferry with success probability 10⁻²⁰⁰, and a second truck with s = 1 next to a 3-step delivery worth 5 | the constructor failed; the controller only reset, reward 0 | the model is built; reward 15 on each of 5 seeds (three deliveries, the optimum) |

   A further problem of my own checks picking again after failures (my script `repro3b.py`, which follows the
   controller and makes chosen attempts fail while all others succeed). Truck A (s = 0.8) must make 5 steps for a
   package worth 20, and a separate truck B can deliver one worth 9 in 3 sure steps; H = 7, so only one fits. After
   the LOAD and one failed DRIVE, A is still worth 0.8⁴·1.8·20 ≈ 14.7 and the controller keeps it. After a second
   failed DRIVE, all 4 remaining steps must succeed (0.8⁴·20 ≈ 8.2), and the controller switches to B (9, a gain of
   10%). The version before the third review kept A there, and after a third failure reset and earned 0.
11. **The fourth review's counterexamples** (my script `repro4.py`):

   | Finding | Fourth version (19c8485) | This version |
   |---|---|---|
   | R4-1: H = 7, A = 5-step delivery worth 10 across a 3-port ferry with q = 0.62 (third port without roads), B = separate 4-step delivery worth 9; LOAD, BOARD and a failed SAIL | switches to B when the ferry stays, keeps A (worth 8.556) when it drifts to the third port | switches to B in both cases |
   | R4-2: s = 0.5, a 2-port ferry with q = 2⁻³⁰, then DISEMBARK, 8 DRIVEs and UNLOAD; after the SAIL | remaining variance 0 (exact 20); with 19 steps left the chance of finishing was 0 (exact 0.5) | no variance is used; chance 0.5 with 19 steps left and 0.000977 with 10, both exact (D.7); the fifth version gave the same by its negative binomial, exact for this chain, and the fourth 0.455 by the normal approximation |
   | R4-3: a 2-port ferry with q = 5·10⁻¹³ | `csail` = ∞ while D.4 said it is the mean, 2·10¹² | the same code; D.4 now separates q̂ and q̃ |
   | R4-4: H = 5, A = 5 steps across a ferry with q = 0.01, worth 10; B = 5 sure steps, worth 1 | V0[5] = 1.61, A chosen, mean reward 0.075 over 400 seeds | V0[5] = 1, B chosen, mean reward 1 (the optimum) |

12. **The fifth review's counterexamples** (my scripts `repro5.py`, `mvcost.py` and `budget.py`):

   | Finding | Fourth version (b687650) | This version |
   |---|---|---|
   | R5-1: H = 14, A = 5 steps across a 2-port ferry with q = 0.1, worth 100 (true value 65.13); B = a separate sure 14-step delivery worth 56 | chance of A 61.3% with 13 steps left and 52.1% with 14; B chosen, mean reward 56.0 over 400 seeds | chance 65.1% (exact), non-decreasing in the steps left; A chosen, mean reward 63.0 over 400 seeds (standard error 2.4) |
   | R5-2: H = 8, A = 6 steps worth 100 with two SAILs of q = 0.8 (the ferry starts at a third port), B and C worth 94 and 92 on one truck; the first SAIL fails | switches to B when the ferry stays, keeps A when it drifts | switches to B in both cases (reward 94 in both scripted runs) |
   | R5-3: a SAIL with q = 2⁻³⁰ before position i, then 800 one-step deliveries | 640,800 step values re-summed in one `_eval` call (quadratic) | 800 (each step's mean once; the fifth version re-summed 1,600, means and variances) |
   | R5-4: my problem with two unreliable trucks, H = 60 (share 2.5 s), every candidate build in an after-failure pick slowed to its full budget, 6 seeds | after-failure picks took 3.0 s in all | 2.5 s (at most 0.01 s over the share) |

13. **The sixth review's counterexamples** (my scripts `repro6.py`, `v0cost.py`, `vcheck.py` and `ptimecheck3.py`):

   | Finding | Fifth version (2f8d55d) | This version |
   |---|---|---|
   | R6-1: H = 27, G = 1000. A: a truck with s = 0.1 does LOAD, 8 DRIVEs and UNLOAD; B: a sure truck crosses a 2-port ferry with q = 0.001 (5 steps); both worth 0. C: a separate sure 3-step delivery worth 1. Every attempt succeeds until C is delivered | with 24 steps left, LOAD for A: chance 0.00429 to finish the 15 steps of A and B (true 7.7·10⁻⁹), value 4.29 against 3 for RESET; mean reward 3.0 over 200 seeds | RESET (chance 7.705·10⁻⁹); mean reward 4.0 over 200 seeds, the optimum |
   | R6-2: the R5-2 problem with q = 0.5 and A worth 200; the first SAIL fails and the ferry drifts, so the next decision is both after a failure and the first check of the use | that pick had no cap and was not counted (`rp_time` 0) | cap 1.2 s (5% of the 24 s limit), counted (`rp_time` 0.002 s) |
   | R6-3: a SAIL with q = 10⁻⁹ and then a 120-edge road (7 candidates, the longest 253 steps); step means re-summed while the constructor builds V0, for H = 100, 200 and 400 | 73,200, 146,400 and 292,800 | 0, 366 and 366 |
   | R6-4: V0 = (0, M, M, M, M + 2) with M = 2⁵³ − 2⁴⁷ − 1, x from 1 to 2 in steps of 1/64; and 3,000 random non-decreasing tables with flat stretches, at scales from 1 to 10³⁰⁰ | 30 of the 65 values off M (the lowest M − 1); on the random tables 10,035 falls among 650,549 neighbouring pairs, and 10,451 values off a flat stretch | none off M; no falls, no values off a flat stretch |
   | T6-1: one step with p = 1 − 2⁻⁴¹ and 9 spare steps | 1, by the cutoff | 1, the exact value 1 − 2⁻⁴¹⁰ rounded |

   The exact law costs O(log D + n_L·(L + T) + `RES_WORK` + T·P²) to compute (D.7). On my synthetic plan with a SAIL of q = 2⁻³⁰ and then 800 one-step
   deliveries, where no cdf reaches 1 early, the law from step 0 with 801 steps left took 20 to 50 ms in my runs (the time varies with the machine's state) and holds 320,400
   numbers (my script `lawcost.py`); a real plan has at most P² deliveries (B.6).

14. **The seventh review's findings** (my scripts `repro7.py`, `rewardcheck.py`, `lawmem.py`, `lawmem4.py` and
    `lawmem5.py`):

   | Finding | Sixth version (5f38bdc) | This version |
   |---|---|---|
   | R7-1: H = 3, one truck with s = 0.5, a LOAD, DRIVE, UNLOAD delivery worth 5; the first LOAD fails | the pick of `_replan` at the next decision had no cap and was not counted | cap 1.075 s (5% of 21.5 s), counted |
   | R7-2: one truck (capacity 2), A from 0 to 1 and B from 1 to 0; from the key where the truck stands at 1 with A inside | a candidate delivers A, B, A (3 deliveries, P = 2) | the same plan; B.6 now allows it, and the cache is limited by memory |
   | R7-3: a plan of 800 one-step deliveries, law from the last one with 1 step left | 60 µs per call (a scan of 799 deliveries) | 1.5 to 3 µs per call (binary search; the time varies between runs) |
   | R7-4: 27 steps with p = 10⁻¹², no spare step | 0 (exact 10⁻³²⁴) | 10⁻³²⁴, stored as 2¹⁰⁰⁰·10⁻³²⁴ (since the ninth review; the seventh and eighth commits gave 0) |
   | P7-1: H = 3; truck 10 (d = 0.99) delivers A, worth 100, by LOAD, DRIVE, UNLOAD; truck 11 (sure) delivers B, worth 40, the same way | option values 50.5 and 40; LOAD for A; mean reward 0.75 over 400 seeds | 1 and 40; LOAD for B; mean reward 40 |
   | P7-2: a sure 3-step delivery, H = 20 (6 goals fit), with rewards [10³⁰⁸, 10³⁰⁸], [10⁴⁰⁰], [+∞], [1] with G = 10⁵⁰⁰, [10³⁰⁸] with G = 10³⁰⁸, and [1, 2] | the first two and the fourth: constructor failed, 0 goals; the third and fifth: infinite values, 1 goal; [1, 2]: 6 goals | all six: 6 goals (scales 2⁰ to 2⁶⁶⁷) |

   The memory that `law` counts (B.6) was compared with what the laws hold, counted object by object (`memwalk.py`:
   `sys.getsizeof` of each object reachable from the law that the model does not hold, rounded up to 16-byte
   blocks). With the fourteenth commit's laws: on 300 laws of my own synthetic plans (a SAIL, then 0 to 400
   deliveries with various chances, horizons 5 to 500; `lawmem.py`) the laws held at most 0.57 of 8·words for one
   law and 0.53 in total; on 14,264 laws of the candidate plans of my random problems (`lawmem4.py`: the problems of
   `randsuite.py`, `rsfocus.py` and `rhocheck.py`, starts 0 and random, horizons H, H/2, 10 and 3H, 15,988 rescue
   credits in all) at most 0.60 for one law and 0.48 in total; and on 267 laws of long plans made by repeating a
   full candidate plan of those problems 5 to 60 times (up to 1,200 steps, many rescue steps and short cdfs,
   horizons 3 to the plan's length; `lawmem5.py`, 2,851 credits) at most 0.79 and 0.55 in total. The thirteenth
   commit's laws gave at most 0.61 and 0.81 on the last two sets (the thirteenth version of this item said 4,052
   credits for the last set; rerun, that commit gives 2,851 there too). The twelfth
   commit's laws gave at most 0.65, 0.76 and 0.77 on the comparable sets (its record constants of that round's first
   version gave 0.90 and 0.91). Earlier rounds measured with tracemalloc: it counts
   objects that CPython's free lists keep after the law's temporary bookkeeping is freed, and misses objects that a
   law takes from those lists, so `lawmem2.py`, which computes each law twice, reported only 0.45 there. With
   tracemalloc the 300 synthetic laws give at most 0.61 for one law (without the float free list).

15. **The eighth review's findings** (my script `repro8.py`):

   | Finding | Seventh version (7d8c91d) | This version |
   |---|---|---|
   | R8-1: H = 3, two independent sure 3-step deliveries worth 0.125, G = 2¹⁰²³ | scale 2²⁷, reward 0 | scale 2²⁷, reward 0.125 (the optimum) |
   | R8-1b: the same with rewards 1 and 2 and G = 10⁷⁰⁰ (an int) | scale 2¹³²⁹, scaled rewards 0, reward 0 | both rewards stored as 2⁻¹⁰²², reward 1 (optimum 2; the limit of §1.1) |
   | R8-2: separate road pieces; A by a truck with d = 0.99 (3 steps, worth 100), B by a sure truck (4 steps, worth 40) | H = 5: option values 50.5 and 40, LOAD for A, mean reward 0.75 over 400 seeds | H = 4 and 5: option values 1 and 40, LOAD for B, mean reward 40 |
   | R8-3: a capped pick with cap 0.09 s; `_left()` reads 0.51 s, then 0.44 s | 1 candidate build started | none |
   | R8-4: 28 steps with p = 2⁻³⁶, no spare step | 2⁻¹⁰⁰⁸ exactly | the same (only the text was wrong) |
   | R8-5: A with rewards [0, +∞] and B with [1.5·10³⁰⁸], separate sure 3-step deliveries, H = 3 | LOAD for B | scaled means 1.1·10³⁰⁰ and 7.6·10²⁷⁹, LOAD for A |
   | R8-6: all rewards 0 | V0[H] = 0, reward 0 | the same (only the text was wrong) |
   | D6 (my example for D.6): t with d = 0.5 delivers by LOAD, DRIVE, UNLOAD, worth 100; a sure truck stands 11 roads away | — | `_eval` 50 with 3 and with 5 steps left (true value 50: the rescuer cannot arrive in time; the twelfth version gave 75 with 5) |

16. **The ninth review's findings** (my script `repro9.py`):

   | Finding | Eighth version (cc924dc) | This version |
   |---|---|---|
   | R9-1: three separate road pieces, H = 8; A by a truck with d = 0.99 (3 steps, worth 100), B and C by sure trucks (4 steps, worth 40 each) | V0[8] = 41, mean reward 41.25 over 400 seeds | V0[8] = 80, mean reward 80 (the optimum) |
   | R9-2: H = 11, G = 200; A (6 actions, 4 DRIVEs with d = 0.5, worth 1, no other truck can carry it), B (3 actions, worth 40, two sure trucks) | value 127.56 for A then B (true value 52.56), first action LOAD for A, mean reward 53.47 over 2,000 seeds | value 80 for B, RESET, B; first action LOAD for B, mean reward 80 |
   | R9-3: two deliveries with 6 steps left (A worth 100 with sv = 0.5, a helper and 3 spare steps; B worth 40 with sv = 0.5 and none spare) | `_eval` 95 (exact under the follower: 70), and D.6 called it exact | as a real problem (A by a truck with d = 0.5, then B by a sure truck on another road piece): `_eval` 90, ψ's exact value (ψ goes on after A's truck dies, follow stops: 70) |
   | R9-4: 30 actions with s = 2⁻³⁶, H = 30, reward 2¹¹⁰⁰ (scale 2¹⁰⁶) | value 0, RESET | value 2²⁰ = 1,048,576 in the problem's units, LOAD |
   | R9-4b: the same plan behind a survival of 2⁻¹¹¹⁶ (scale 2¹⁵⁷) | value 0, RESET | value 2³⁴ in the problem's units, LOAD |
   | R9-5, R9-6 | text only | §1.1 and F.3 corrected |
   | R9-7: H = 10²⁰ | the constructor raised OverflowError | it returns without a model; the controller resets |

17. **The tenth review's findings** (my script `repro10.py`):

   | Finding | Ninth version (5dff90d) | This version |
   |---|---|---|
   | R10-1: three separate road pieces, s = 1, H = 11, G = 144; A (40) and B (1) by sure trucks alone on their pieces, C (0) by one of two trucks with d = 0.75 | best option value 80, A then RESET; mean reward 80 over 4,000 seeds | option value 104.0 for A, B, C, its exact value (90.5 on the twelfth commit, 131 on the tenth); mean reward 104.36 |
   | R10-2: H = 5; A (3 steps, worth 100, d = 0.99) with a truck with d = 1 at its destination; B (4 sure steps, worth 40) on another piece | `helper` true, value 50.5, LOAD for A, mean reward 0.75 over 400 seeds | no possible rescuer at A's DRIVE (the truck with d = 1 cannot drive), value 40, LOAD for B, mean reward 40 |
   | R10-3: the R9-4b package (survival 2⁻¹¹¹⁶, reward 2¹¹⁵⁰, scale 2¹⁵⁷) next to a sure delivery worth 1, H = 40 | greedy score 0 | 2.85·10⁻³⁹ scaled, which is 2³⁴/33 |
   | R10-4: hlow's sums in two orders | 9.142857142857144 and 9.142857142857142 | the same; C.3 now assumes (A-FP) for `h` |
   | R10-5: `_term` with r = (2⁵² + 3)·u, chance 7/8, weight 1 | error 0.625·u, while D.7 claimed at most 0.5·u | the same code; D.7 now bounds it by about 1.5·u |
   | R10-6: R9-4 in §1.1's bound | 2⁻⁹¹⁶ against 2⁻¹⁰²⁰·⁰⁵ with the stored sum (false) | 2⁻⁹¹⁶ against 2⁻⁹¹⁴·⁰⁵ with R (true) |

18. **The eleventh review's findings** (my script `repro11.py`):

   | Finding | Tenth version (904f173) | This version |
   |---|---|---|
   | R11-1: R10-1 with d = 0.99 for C's two trucks (H = 11, G = 144) | goal weight 0.505, option value 113.72 for A, B, C (true value 43.87); mean reward 44.17 over 4,000 seeds | best option value 80 (A, RESET, A); mean reward 80.00 |
   | R11-1 with d = 0.75 (the R10-1 problem) | option value 131 for A, B, C; mean reward 104.36 | option value 104.0 (exact value 104); mean reward 104.36 |
   | R11-2: road 0 – 1 – 2; truck 10 (capacity 2, d = 0.5) at 0 with P (for 1) and Q (for 2) inside; truck 11 (s = 1, d = 1) at 1 | the plan for Q alone drives 0 → 1 → 2 with P inside; D.6 said that truck 10 cannot die at P's destination | the same plan; in the engine truck 10 dies at 1 with P inside (seed 3), RESCUE by truck 11 is legal, and RESCUE then UNLOAD earn 5; ψ allows such a rescuer when every leg of its rescue has length 0 (D.6.1) |
   | R11-3 | text only | D.7, B.4 and the `_Plan.law` docstring state the cost (since the thirteenth review with the rescues of ψ) |
   | R11-4: H = 3, one package worth 1, G = 2⁹⁹⁷ − 1 (an int) | k = 0, G stored as 2⁹⁹⁷, 2(H + 1)·S − 2¹⁰⁰⁰ = 8 | the same code; E.2a bounds 2(H + 1)·S < 2¹⁰⁰¹ |

19. **The twelfth review's findings** (my script `repro12.py`; three separate road pieces, s = 1 unless stated,
    H = 11, G = 144; A worth 40 by a sure truck alone, B worth 1, C worth 0 by one of two trucks at its pickup):

   | Finding | Eleventh version (664a1a3) | This version |
   |---|---|---|
   | R12-1: C's trucks with d = 0.99, B's truck alone and sure, and a third truck at C's pickup with d = 0 and s = 0.01 | η = 1; option value 113.72 for A, B, C (exact 43.87), first action LOAD for A, mean reward 44.17 over 4,000 seeds | A, B, C valued 43.866; best option 80 (A, RESET, A); mean reward 80.00 over 4,000 seeds |
   | R12-2: B's truck d = 0.01 with a backup d = 0.99 at B's pickup; C's trucks d = 0.75 | goal η = 0.01; A, B, C valued 77.17 (worth 103.3637; the best full order, B, A, C, 76.97); best option 80 (A, RESET, A); mean reward 80.00 | the goal plan valued 103.36 and chosen; mean reward 103.85 over 4,000 seeds |
   | R12-3: R12-2 with d = 2⁻⁵⁴ (survival 1.0) or d = 2⁻⁵² for B's truck | 90.5 and 80 (A, RESET, A): mean rewards 104.36 and 80 | 104.0 for both; mean rewards 104.36 and 104.36 |
   | R12-4: one sure truck, no other truck | η = 1 for its delivery, called a rescue chance | weight wd = 1, no rescue credit (no step can kill) |


20. **The thirteenth review's findings** (my script `repro13.py`; each problem built for its finding):

   | Finding | Twelfth version (80406d4) | This version |
   |---|---|---|
   | R13-1: two identical trucks one road from the pickup, the destination 4 roads beyond, DRIVE survival 0.5, H = 9, reward 100; a sure delivery worth 12 elsewhere | the plan scored 18.75 (at most 4.6875), chosen; mean reward 4.75 over 400 seeds | the plan scored 4.6875 (the review's upper bound), the sure 12 chosen; mean reward 12.000 over 2,000 seeds |
   | R13-2: H = 11; A worth 40 in 3 sure actions; two packages worth 0 carried together across two roads (survival 0.5); G = 128 | A then the goal scored 88 (true 72), chosen; mean reward 67.52 over 400 seeds | A, RESET, A (80) chosen; mean reward 80.00 |
   | R13-3: a handoff at a junction; A dies with 0.99 on its DRIVE there; sure B at the junction; 7 steps left from that DRIVE | weight 0.01495 (true 1) | weight 1.0 |
   | R13-4: one truck, H = 9; A ready to UNLOAD, B one road away completes the goal, then A again; DRIVE survival 0.01 | second A weighted 0.4951 (true 0.0001) | 0.0001 |
   | R13-5: 20 DRIVEs surviving with 2⁻⁵¹, an identical backup at the pickup, 2 spare steps, reward 2¹⁰²⁰ (scale 2²⁶); a guaranteed 1.5 elsewhere | scored 1, the 1.5 chosen | scored 2.0, chosen |
   | R13-6: the R12-2 problem | D.6 said 103.37 | 103.3637 in D.6; the plan scored 103.36 |
   | R13-7 | `rd` and `hop` | `rd` only |

21. **The recovery policy against its bound** (my script `rhocheck.py`). For every candidate plan from the start with
    L = H, the reward part that `_eval` adds (the sum over its deliveries and goal rewards) must be at most the mean
    reward that ψ itself earns. `rhocheck.py` plays ψ step by step on the engine: it follows the plan, skips the steps
    of dead trucks and of packages that are not where the plan expects them, stops after a missed goal, and at the
    first death at a rescue step walks on to k⁺ and runs the rescue of the rescuer that `_rescue` chose (the copy of
    `ex2.py` it uses only records that choice; the script finds the rescue steps with `rescue_at` and `rescuers`,
    which is the rule of D.6.1 when the work budget refuses no step, as on these sets, Part G item 22). On 80 problems of a generator with
    backup trucks near the pickups (`gen_b`: 4 to 9 locations, 2 to 4 trucks with d ∈ {0, 0.1, 0.3, 0.5, 0.75}, 1 to
    4 packages, H from 6 to 24), 824 plans (456 with a rescue), 1,500 runs each: no plan above its simulated mean by
    more than 3.26 standard errors. On the 60 `rsfocus.py` problems (H capped at 30), 1,039 plans (316 with a
    rescue): one plan at 4.21 standard errors (computed 0.3584 against 0.1320 ± 0.0538); on 40,000 runs of that plan
    ψ earned 0.3745 ± 0.0172, above the computed value. A plan whose runs all earned the same has no standard error;
    it would count as a violation only if the computed value exceeded that mean by more than 5/N of all the plan's
    rewards, N the number of runs (what 5 more runs earning everything would add). None did. The version without the
    takeover of lying packages (F.3 item 2) gave the same on these sets (largest 2.76 standard errors on `gen_b`, and
    the same plan on `rsfocus.py`). An independent check of the thirteenth commit (F.4, C13-1) simulated its ψ with its own
    code on about 1,500 more random problems (about 12,000 checks, also from random starts and after an automatic
    reset) and found no violation. Rerun on the fourteenth commit (ψ's rescuer as `_rescue` picks it, D.6.1), both
    sets gave the same numbers. The independent check of the fourteenth commit (F.4, C14-1) simulated ψ with its own
    code in 8,129 settings (plans, starts and horizons of its own random problems): the largest excess was 3.4
    standard errors, and it reported no violation.
22. **The work budget of the laws** (my scripts `lawcmp.py`, `lawwork.py` and `perf13.py`). On the candidate plans
    of my random problems (`randsuite.py`, `rsfocus.py` and `gen_b` of `rhocheck.py`; starts 0 and random, horizons
    H, H/2, 10 and 3H), 26,844 laws: without the budget they equal those of the version before it in all 26,844
    (skipping the recursion of rescuers that cannot finish in time changes nothing), and the budget changed 12, all
    with horizon 3H on two `randsuite.py` problems. For horizons up to H the counted rescue work of a law was at most
    267,030, below `RES_WORK` = 500,000. On the stress problem of the independent check (a road chain of 100
    locations, 10 trucks of capacity 3 at random places, 10 packages, s = 0.95, d = 0.001, G = 300), timed alone:
    with H = 600, 20.4 s of the 320 s limit (worst decision 1.8 s; the twelfth commit 9.9 s; this commit without the
    budget 38 s in the constructor and only 134 of the 600 steps in 200 s, with one decision of 26 s); with
    H = 1000, 43.6 s of 520 s (twelfth commit 20.1 s); with d = 0.05 and H = 600, 34.6 s of 320 s (16.5 s); and on a
    chain of 50 locations with d = 0.01 and H = 300, 10.9 s of 170 s (3.8 s). Rerun on the fourteenth commit: the
    budget changes the same 12 laws, and the counted rescue work for horizons up to H is again at most 267,030; on
    the stress problems, each run alone and the thirteenth commit right after it, H = 600 took 20.7 s (thirteenth
    commit 20.8 s), H = 1000 47.9 s (44.7 s; the two runs took different paths, 990 and 985 decisions), d = 0.05
    35.1 s (34.8 s), and the chain of 50 locations 11.4 s (11.3 s).

23. **The fourteenth review's findings** (my script `repro14.py`; each problem built for its finding):

   | Finding | Thirteenth version (2c7b7c8) | This version |
   |---|---|---|
   | R14-1: H = 12; X (d = 0.1, capacity 2) carries P1 (10) and P2 (9) across one road; backups S (capacity 1, sure) and Lg (capacity 2, d = 0.25) at the pickup; a sure 3-step delivery worth 0 elsewhere | `_rescue` picks S, but D.6.1 defined ψ's rescuer as Lg (largest expected rescue reward) | the same choice, now ψ's by definition (D.6.1); rows with 12 steps left: P1 1.0 (ψ with S: 0.9 + 0.1·1), P2 0.9 |
   | R14-2: H = 11; A (40, sure) and B (1, d = 0.99) on separate road pieces, G = 1, no backups | A, B, A (after the goal's free reset) valued 80.02 against 80 for A, RESET, A, chosen; mean reward 40.42 over 400 seeds | A, B, A valued 40.42; A, RESET, A chosen; mean reward 80.00 over 2,000 seeds |
   | R14-3: P worth 2¹⁰⁷⁸ (an `int`; scale 2⁸⁴) across 22 roads with survival 2⁻⁴⁹ per drive, backups with 2⁻⁵² and 2⁻⁴⁹, H = 26; Q worth 1.5 elsewhere | the worse backup (credit 2⁻¹¹⁴⁴); P valued 1.0, Q chosen | the better backup (credit 2⁻¹⁰⁷⁸); P valued 2.0 and chosen |
   | R14-4: a 101-step plan, a rescue item at step 2 with a credit of 102 values, L = 104 | `_combine` visited the item 106 times (D.7 counted 4) | 2 visits |
   | R14-5: `law(1, 1)` on plans of 3,000, 30,000 and 300,000 steps | 0.12, 0.79 and 7.73 ms (an array of segment ends over the whole plan) | 0.01, 0.01 and 0.03 ms, no array |
   | R14-6: one 3-step delivery with a backup, H = 10 | the candidate's law holds 24 numbers; B.6 counted 11 | the same 24; B.6 now counts (3P + 1)·(H + 1) = 44 |

   The independent check before pushing (F.4 C14-1 to C14-3) found an uncounted scan in `rescue_at` (a plan with
   P = 600 and a handoff 50 steps away: 4,680,000 comparisons against 46,626 counted; now O(1) per package, and the
   laws are unchanged on 26,844 laws of my random problems), text that still disagreed with the code, and a slower
   `_compute_V0` (65 → 95 ms on my random problems with H = 500, now 77 ms). Against the thirteenth commit, the
   laws of the candidate plans of my random problems (the 26,844 of item 22) differ by more than 10⁻¹² relative in
   one: two rescuers have the same score, and the thirteenth commit's rounding (41.624999999999744 against
   41.624999999999915) picked the second, while the log-sum-exp gives both the same value and picks the first.

---

## Appendix. Notation and code

| Here | Code |
|---|---|
| κ(S), K0 | `_Model.key_of`, `Controller.K0` |
| τ, ρ, π, α | the key's parts: truck codes, ferry ports, package codes, alive flags |
| Legal(S) | `Controller._legal` |
| s = (φ, τ, ρ, π) | search node; φ = `s[0]` (focus) |
| `live`, `act_ferries` | trucks and ferries a search may use |
| q̂_f, aimed | `aim[f]`, `sail_action` (effective SAIL success chance, physical) |
| s̃_t, q̃_f | planned chances (0 below PMIN): `cact[t]` = 1/s̃_t, `csail[f]` = 1/q̃_f (∞ for 0) |
| DT, DT0 | `_Model.DT` (with the death penalty) and `_Model.DT0` (without), per-truck travel costs over roads and ferry edges |
| row_t | `_Model.row`, `_Model.trow`: travel costs of a truck from where it is, also when aboard |
| Dm, Dm⁰, arow_t | `_Model.dmin` (least costs over a set of trucks, with or without the death penalty), `_Model.arow` (aboard row over a given matrix) |
| F(s), forced chain, c\* | forced pairs of a node, the chain of forced unloads, least cost of a search path to a goal node (C.3) |
| follow(i, j), virtual run | the keep-following rule of D.5 and its run with no horizon |
| h, hlow | the two values returned by `h(s)` in `search`: the guide, and the pruning bound |
| lb_all, lb_one | `_Model.lower_bound` |
| β_i, α_i | `_Step.before`, `_Step.after` |
| m, ls | `_Plan.m`, `_Plan.ls` (prefix sums of mean and log survival) |
| f_c, cdf, law | D.7 failure masses and cumulative probabilities scaled by 2¹⁰⁰⁰. Each row of `_Plan.law` contains the delivery index, reward, goal flag, μ, wd, cdf, cumulative rescue distribution, optional cutoff data and goal time distribution with cumulative bonuses. |
| `_term`, `_wt` | a term r·pf·w formed from significands and exponents, and a weight exp(lw) as a significand and exponent (D.7) |
| ψ, L̂ | the recovery policy of D.6.2 (`_Plan.law` values it), and the horizon of the law that defines it |
| lethal step, θ_k | a DRIVE or BOARD of a truck with d > 0; its kill chance (`kdrive`, `_Step.kill`) (D.6.1) |
| segment, end(k), e_k | through the next goal or plan end, with e_k the final step included by the bounded scan in `_Plan.rescue_at` (D.6.1) |
| [z < x], needs, 𝒜_j, ℬ_j | truck z survives its lethal steps of the segment before step x; the needs of a delivery and of a goal; the plain event of row j and of reaching its segment (`_Keep`: `ls`, `mov`, `gcut`, `dreq`, `lw0`) (D.6.1) |
| stopped, k⁺, 𝒬_k, g_k | deliveries stopped by a death at k, last unaffected delivery or k, recoverable prefix with its places, and goal step when all stopped packages are included (`_Plan.rescue_at`, `_Plan.law`, D.6.1) |
| possible rescuers, rescue step, v_k | `_Plan.rescuers`; a lethal step with 𝒬_k ≠ ∅ and a possible rescuer that the work budget admits (`used`, `budget` and `RES_WORK` in `_Plan.law`; `_Keep.elig`); the chosen rescuer (`_Plan._rescue`) (D.6.1) |
| ℱ_{k,q}, N′_i | the event of a rescue item; the attempt counts of the rescue's stages (D.6.3) |
| wd, wg, h_j(t) | nominal delivery and goal weights, and weighted goal mass at turn t, including rescues (`_combine`, `_goal_law`, `_goal_terms`) |
| `_gscore` | the greedy score by expected reward per step (F.3 item 5) |
| best, k⋆ | `_eval`'s return values |
| r̄_p, G, k, unit | `_Model.rmean`, `_Model.G` (exact means, +∞ replaced by TOP, scaled by 2⁻ᵏ, rounded once, positive ones at least 2⁻¹⁰²²), `_Model.rscale` = k, `_Model.unit` = 2⁻ᵏ (§1.1) |
| pf, cr, miss | nominal chance of finishing on time, cumulative rescue credit and residual after counting only goal completions through the fixed deadline (`_cutoff`, E.1) |
| R | Σ_p r̄_p + G in the problem's units, before scaling (§1.1) |
| V, V0 | `Controller._V`, `Controller.V0` |
| C | `Controller.cands` |
