# How the Lean proof differs from the written proof

The Lean proof keeps the plan of `sources/proof.md`: the function `H`, a one-dimensional equation for the switching curve, the reconstruction of `v` from a solution, a renewal limit for the constant `K`, and a study of integer points near the line `i = s j + K`. Several steps are proved another way. This file says how. The notation is that of `sources/target.md`, and Lean names are given in code.

## 1. The functions `H` and `P`

`Gain.lean` proves the facts about `H` (`gainH`, and `gainX` for its extension by zero). In `Kernel.lean` the function `P(i, j)` built from a curve `w` is not defined through random trials. It is defined by recursion on `i`:

`P(0, j) = 0` and `P(i + 1, j) = Σ_k p^k (C(i + 1 − w(j + k)) + q P(i, j + k))`,

where `C(x) = min(1, max(0, x))` (`loss`, `clip`). This conditions on the number `k` of arrivals before the first service. Monotonicity, the one-step identity and the comparison bounds follow by induction on `i`. `Trials.lean` proves that `loss` is the mean over random trials which the written proof uses as the definition (`loss_eq_trials`), and the same for the renewal function (`ren_eq_trials`).

## 2. A solution of the curve equation

The written proof iterates a monotone map from zero under a linear majorant. For `0 < p < 1/2` and an ordered pair of lower and upper solutions satisfying `IsCurve`, `exists_fixed` in `Curve.lean` constructs a solution between them. It takes the pointwise supremum of all lower solutions satisfying `IsCurve` and bounded above by the given upper solution. `Iterate.lean` also proves that the iterates of the written proof converge to the same curve (`iterate_tendsto`).

`Asymptote.lean` shows that, when `κ` is large, the curve with value `0` at `j = 0` and `s j + κ` at `j ≥ 1` is an upper solution, and `max(0, s j − κ)` is a lower solution (`aff_upper`, `low_lower`). So there is a solution at bounded distance from the line of slope `s` (`exists_fixed_near`). This replaces the iteration of bounds with improving slopes in §6 of the written proof. The facts about the slope map itself are in `Iterate.lean`.

## 3. From the curve to `v`

`Potential.lean` proves that the diagonal sums of the differences vanish. In place of the stopped population walk it uses a maximum principle for functions on the states that have a polynomial upper bound in the population (`max_principle`). The differences then come from a function on the states, and a correction depending only on `i + j` turns it into a solution of the optimality equation (`IsFixed.isSolution`).

`Value.lean` identifies this solution with `v`. It works in `[0, ∞]` and with the sequence of events. The cost of any policy until the system empties is a sum over events, because each gap has mean one and is independent of the past. The solution is a lower bound for every randomized, history-dependent policy (`IsSolution.le_emptyCost`), and the policy that always takes a minimizing action attains it (`IsSolution.emptyCost_greedy`).

`Switch.lean` concludes that every solution of the curve equation is the switching curve `W`. So the solution is unique. Every curve that is an upper solution lies above `W`, and every curve that is a lower solution lies below it (`curveW_le`, `le_curveW`). Here a curve is a nondecreasing sequence that vanishes at `0` and grows at most linearly. The later parts use this repeatedly.

## 4. The renewal limit

The written proof applies the key renewal theorem. The Lean proof does not use it. `Renewal.lean` defines the renewal sum by a recursion and `gap` as that sum minus `(1 + t²) max(x, 0)`. `Limit.lean` proves that `gap` converges to `−(s t² / 2)(1 + t²)` as follows.

- The integral of `gap` over `[x − 1, x]` times `q`, plus its integral over `[x − s, x]` times `p`, is the same number for all `x ≥ 1`.
- Along a filter on which `gap` tends to its limit superior, every shift of `gap` by a sum of steps `1` and `s` tends to the same value, because `gap` is an average of its values one step back.
- If `s` is irrational, then for each tolerance these shifts form a net of that fineness in some window, which may depend on the tolerance, and this integral is used. If `s = a / b` in lowest terms, with positive integers `a` and `b`, they contain all sufficiently late multiples of `1 / b`, and a finite sum takes the place of the integral.
- So this conserved number determines the limit superior. The limit inferior is treated by symmetry, and the two agree.

`Asymptote.lean` then inserts this limit in the curve equation and finds `W(j) − s j → K` (`fixed_tendsto`).

## 5. Long-run average cost

The written proof uses an excess cost identity. For the converse in Lemma 6 it uses positive recurrence of the empty state and reachability under a stationary policy. The Lean proof works at a finite horizon `T` in continuous time.

- `Dynkin.lean`: suppose that a measurable function of the state before an event and of the type and coin of the event lies below `F` after the event on every path, and that at every possible state its mean over type and coin is `F + G`. Then `E F(X_T) ≥ F(X_0) + E ∫_0^T G(X_u) du` for `T ≥ 0` and every possible initial state, where `X_u` is the state at time `u` (`dynkin`). All these functions may grow exponentially in the population with a base below two, because the number of events up to time `T` has thin tails.
- `LongRun.lean`: an exponential moment of the number `n` of customers grows at most linearly in time. The function `n² + n` then gives the time average of `n`, which tends to `p / (1 − 2 p)` under every policy (`expectedCost_size`). So the average cost at the rate `c i + d j` is `d p / (1 − 2 p)` plus `c − d` times the average cost at the rate `i` (`averageCost_of_level`). This proves the comparison in claim C1.
- `Optimal.lean`: the same inequality with a function built from `v` gives the least long-run average and a formula for the excess of a stationary policy. The excess vanishes if the policy takes only optimal actions. In place of positive recurrence, `Visited` says that the expected time spent at a state grows at least linearly in `T`. For `0 < p < 1/2` and any possible initial state, every stationary policy visits `(0, 0)` in this sense (`visited_nil`). If it takes only optimal actions at each visited state with `i ≥ 1`, then it visits every state with `i ≥ 1` (`visited_all`). This gives Lemma 6 of the written proof (`minimizes_iff`).

## 6. Parts (a), (b), (c) and (d)

`Lattice.lean`, `Fluid.lean` and `Affine.lean` follow the written proof. Bounds for `W` at every `j` are obtained by exhibiting upper and lower solutions.

## 7. The two loads with finite computations

At `p = 10/29` and `p = 270/829` the written proof uses exact values and tail estimates. The Lean proof uses rounded rational tables, whose inequalities the kernel checks (`Table.lean`, `decide +kernel`), and bounds by affine curves for the remaining `j`.

- At `10/29` (`LoadA.lean`) the lower solution is `0, 3/5, 13/10` for `j = 0, 1, 2` and `(3 j + 1) / 5` for `j ≥ 3`. The table has `i ≤ 4` and `j ≤ 7`, and it covers the inequality for `j = 1, 2, 3`.
- At `270/829` (`LoadB.lean`) the upper solution is `17 j / 27` plus a bump of at most `11/25`. The table has `i ≤ 15` and `j ≤ 24`, and it covers the inequality for `1 ≤ j ≤ 14`. The conclusion is `W(9) < 6`. So idle is the only optimal action at `(6, 9)`, although this state is below the only line that part (c) allows.

## 8. The lemmas and separate arguments of the written proof

Each row names the Lean declarations that prove the statement on the left. All are in the namespace `OptimalSwitchingCurveForTwoQueuePolling`. Where the last column says "another route", Lean proves the statement, or the conclusion that the argument serves, by the method of the section given.

| Written proof | Lean declarations | Remark |
|---|---|---|
| §0, identities (0.1) | `consts`, `Consts.ratios`, `load_eq` | |
| §0, law of the population, tail and mean of the emptying time | `size_next`, `alive_geometric`, `mean_emptying` | |
| §0, bounds for `P` | `loss_eq_trials`, `loss_bounds` | |
| Lemma 1 | `gainX_equation`, `gridH_step`, `gainH_convexOn`, `gainH_strictMonoOn`, `gainH_slope_ge`, `gainH_slope_lt`, `gridH_one` | |
| Lemma 2 | `dif_step`, `dif_max`, `loss_step` | |
| §2 (a), monotonicity | `upd_mono`, `next_mono` | |
| §2 (b), increments | `upd_succ`, `loss_succ_le` | |
| §2 (c), linear majorant | `upd_le_linear`, `next_isCurve` | |
| §2 (d), existence by iteration | `iterate_zero_tendsto`, `iterate_tendsto`, `loss_tendsto`, `exists_fixed` | |
| §3, diagonal sums | `diag_step`, `diag_abs_le`, `IsFixed.diag_nonpos`, `IsFixed.gain_eq`, `IsFixed.strictMono`, `IsFixed.diag_eq` | another route: section 3 |
| §3, reconstruction on diagonals and removal of the constants | `sol_sub`, `pot_defect`, `incr_step`, `sol_growth`, `IsFixed.isSolution` | the correction is a series instead of a mean over the walk |
| §3, `u = v` | `emptyCost_eq`, `IsSolution.le_emptyCost`, `IsSolution.emptyCost_greedy`, `IsSolution.value_eq` | |
| §3, conclusion and uniqueness of the fixed point | `IsFixed.gain_value`, `IsFixed.curveW_eq`, `diffD_neg_iff`, `diffD_pos_iff`, `busy_iff`, `idle_iff` | |
| Lemma 3 | `curveW_le`, `le_curveW`, `lt_curveW` | |
| §3, the first two values | `first_values`, `IsFixed.gain_two` | |
| §4, properties of `ε` and (4.1) | `excess_pos`, `excess_strictAntiOn`, `excess_convexOn`, `excess_le`, `excess_tendsto`, `excess_equation` | |
| §4, (4.2) and (4.3) | `upd_sub`, `curveW_step`, `corr_abs_le`, `corr_tendsto`, `geometric_mean`, `curveW_series` | |
| Lemma 4 | `trialMean_bounds` | proved with upper and lower solutions of the one-step equation instead of Wald's identity |
| Lemma 5 (i) | `gap_step`, `gap_nonpos`, `le_gap_half` | |
| Lemma 5 (ii) and the closing formula of §5 | `gap_tendsto`, `trialMean_tendsto`, `integral_tent`, `sum_tent` | another route: section 4 |
| §6, the slope map | `slopeMap_eq_iff`, `slopeMap_compare`, `slopeMap_strictMonoOn`, `slopeMap_concaveOn`, `slopeMap_iterate_tendsto` | |
| §6, `W(j) = s j + O(1)` | `curveW_near`, `exists_fixed_near` | another route: section 2 |
| §6, the constant | `loss_eventually`, `step_lower`, `step_upper`, `fixed_tendsto`, `curveW_tendsto` | |
| Lemma 6, the excess identity and the least average | `excess_identity`, `leastAvg_le`, `level_of_takes`, `busy_eq` | the excess is summed over the arrivals; section 5 |
| Lemma 6, moments of the population | `moments_bounded`, `mean_converges` | |
| Lemma 6, reachability and the equivalence | `visited_nil`, `visited_all`, `minimizes_iff` | another route: section 5 |
| §7, reduction from the costs `c`, `d` | `customers_policy_independent`, `expectedCost_size`, `averageCost_of_level`, `minimizesFrom_iff` | |
| Lemma 7 | `intercept_ne` | |
| Part (a) | `staircase_near`, `staircase_div_tendsto`, `staircase_eq_floor`, `periodic_iff` | |
| Part (b) | `line_lt`, `side_iff`, `fluid_iff` | |
| Part (c), non-optimality | `affine_form`, `Follows.clash`, `not_affine`, `not_uniform` | |
| Part (c), the threshold | `threshold`, `threshold_sharp` | |
| §8, (8.1) | `upd_on_line` | |
| Lemma 8 | `excess_sub_anti` | |
| Proposition 9 | `curveW_le_line` | |
| Proposition 10 | `drop_lt`, `curveW_near_line` | |
| Part (d) | `fluid_optimal`, `not_affine_two` | |
| §9.1 | `wA_le`, `loadA` | another route: section 7 |
| §9.2 | `loadB` | another route: section 7 |
| §10, the states `(i, 0)` and `(0, 0)`, the case `m = 2`, and equal costs | `idle_at_edge`, `optimal_nil`, `not_affine_two`, `expectedCost_equal`, `minimizesFrom_equal` | the remark that the population is not positive recurrent at `p = 1/2` explains why this load is excluded; it is not formalized |

Section 11 of the written proof reports numerical checks, which are not part of the proof and have no Lean counterpart.

## Section 12 of the written proof

The switching-curve theorem does not use the numerical results in §12. Here `0 < p < 1/2`, the initial state is valid, `N = i + j` and event horizons are natural numbers. For the action difference take `i ≥ 1`. For numerical approximation assume a procedure `Approx p` that answers every rational tolerance `δ > 0` with a rational number strictly within `δ` of `p`.

| Written step | Lean proof or replacement |
| --- | --- |
| Finite horizons | In `Horizon.lean`, `horizon` starts at zero. With `horizon_step`, `horizon_lower` bounds the expected stopped sum of busy counts from below for every policy. The full policy `countdown` attains that bound by `horizon_attain`. After the horizon it continues to use the greedy rule for zero remaining value. |
| Lemma 11, survival | Replaced by a direct bound on the expected busy count before emptying. For any policy, `busy_bound` gives an upper bound `(N+m) θᵐ aᴺ` at event index `m` when `a > 1` and `(1−p+pa²)/a ≤ θ`. It combines `aliveMean_exp` at a nonempty start with `size_stateAfter_le` and handles an empty start separately. For `p ≤ p₂ < 1/2`, `uniform_factor` bounds the factor by its value at `p₂`. |
| Lemma 11, truncation | With the same majorant and `0 ≤ θ < 1`, `horizon_error` uses `emptyCost_eq`, the two finite-horizon inequalities (one attained) and `remainder_sum`. For `0 < p ≤ p₂ < 1/2`, `uniform_horizon_error` takes `a = √((1−p₂)/p₂)` and `θ = 2√(p₂(1−p₂))` and proves `0 ≤ v − vₙ ≤ aᴺ θⁿ [(N+n)/(1−θ) + θ/(1−θ)²]`. The bound tends to zero by `remainder_zero`. |
| Upper load and value enclosures | In `Enclosures.lean`, `Approx.upperLoad` finds rational `p < b < 1/2`. The truncation search replaces the square roots with the rational choice `a = 1/(2b)`, `θ = (1−b+ba²)/a` in `Approx.parameters`. The proof of `Approx.busyValue` uses `cast_tailQ` and `remainder_zero` to justify the search for a tail below half the tolerance. `Approx.finiteValue` evaluates the Bellman tree to the other half using the rational operations in `Approximation.lean`. |
| Inversion and displacement | Replaced the residual estimate by strict bracketing. `Approx.gain` evaluates the interpolation at rational arguments. `Approx.curve` uses `IsFixed.gain_value` and `gainX_lt_iff` on nonnegative arguments. `Approx.crossing` searches pairs of grid indices and precisions until the neighbours of a grid point strictly bracket the root, using nonnegativity for the lower bound at grid index zero. The same search handles positive reciprocals and nonnegative square roots. `Approx.effective_enclosures` gives errors strictly below any positive rational tolerance for the outputs for `D(i,j)`, `W(j) − sj` and `W(j) − sj − K`. |
| Finite search for all three bounds | `polling_approximation` in `Main.lean` uses a second implementation of the enclosures. Each `pollingTrial` decodes a natural number and, for a valid code, uses one reply at tolerance `1/(m+1)`. In `Bounds.lean`, `Bounds.trees` bounds the finite Bellman tree with separate arrival and service weights. `Bounds.gain_mono` orders the interpolants by load at nonnegative arguments. In `Certificates.lean`, `Bounds.sound` combines these facts with `horizon_error`, brackets for t and W and monotonicity of the offset formula. `Bounds.brackets` allows the lower endpoint zero when W vanishes. `Bounds.complete` uses `Bounds.iterated` to refine the oracle precision at each fixed horizon and let the horizon tend to infinity. It produces an accepted tuple, whose natural code gives a successful trial. |
| Strict comparisons | `Bounds.certified` applies `Approx.interval_sign` to each lower endpoint and that endpoint plus the requested width. `Approx.interval_sign` separates zero from any enclosing interval narrower than the absolute value of the difference and shows inclusion at equality. For the sampled bounds, `Approx.positive` and `Approx.negative` give eventual detection of the respective strict signs. `Approx.certifies_pos` and `Approx.certifies_neg` prove soundness. `Approx.equality` covers zero. |
| Endpoint signs at (2,3) | In `Tie.lean`, `tie_left` uses `root_of_family` and `curveW_near_line` at `3/10`. At `2/5`, for a fixed point with `w(3) ≥ 2`, `second_diag` gives `2 − w(2) = 13720/20491` and bounds the two losses. `third_diag` replaces the series estimate of `P(3,3)` by the recursion and `loss_anti_right`, and obtains a contradiction from the third diagonal. Thus `tie_right` gives strict positivity. |
| First tie | In `Queries.lean`, `continuous_horizon` and uniform convergence give `continuous_value` on every closed interval inside the load range. `first_tie` uses the intermediate value theorem and compactness to find a zero of `D(2,3)` in `(3/10, 2/5)` with strict negativity from `3/10` up to that zero, excluding the zero. |
| Finite sign test | `Admissible.nearby` preserves a finite list of strict rational replies throughout a neighbourhood of the load. In `no_finite_sign_test`, a relation independent of the hidden load records possible terminating transcripts and answers. This allows adaptive queries. Even one admissible termination per load in `(0,1/2)` is impossible if all admissible terminations must give the correct three-way sign of `D(2,3)`. A transcript at the first tie also works at a smaller load where the sign is negative. |
