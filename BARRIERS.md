# Barriers and conventions

External hypotheses: 0. Parts of the 6 compared theorems left unproved: 0.

The 6 theorems listed in `comparator.json` are proved in `OptimalSwitchingCurveForTwoQueuePolling/Main.lean` from Lean and Mathlib alone. No published result is assumed. In particular, the renewal limit behind the constant `K` is proved in `OptimalSwitchingCurveForTwoQueuePolling/Limit.lean`, and the finite tables for the loads `10/29` and `270/829` are checked by the Lean kernel, without `native_decide`.

## Conventions a reader should know

- **Policies.** A policy chooses from the initial state, the current state, and the times, types and coins of all events up to the present one. It cannot see the future. A stationary policy is a probability of busy at each state, applied with the coin of the present event.
- **The value.** The infimum that defines `v` is taken in `[0, ∞]` over all policies, in continuous time. For `0 < p < 1/2` its finiteness at every possible state is a conclusion of `polling_switching_curve`.
- **Impossible states.** Pairs `(0, j)` with `j ≥ 1` are not states of the system. `customers_policy_independent`, `averageCost_definition` and `expectedCost_integrable` hold for every initial pair. The other three theorems speak of possible states only, through `IsState` or `i ≥ 1`.
- **Minimizing.** `MinimizesFrom` refers to one initial state. Positive statements in `polling_switching_curve` are from every possible initial state, and negative ones deny it for every possible initial state. The statement on `p = m / (m² + 1)` with `m ≥ 2` is given for "every" and for "at least one".
- **Taking an optimal action.** A stationary policy takes an optimal action at a state if each action that it chooses there with positive probability is optimal.
- **Decimals.** The values `p* ≈ 0.3254` and `τ ≈ 0.3699` are stated as `0.32535 < p* < 0.32545` and `0.36985 < τ < 0.36995`.

## Not covered

Unequal service rates, switching times, service disciplines other than exhaustive service, and a rate for the `o(1)` term in `W(j) = s j + K + o(1)`. `polling_switching_curve` and `averageCost_comparison` require `0 < p < 1/2` and `c > d`. For `0 < p < 1/2`, `i ≥ 1` and `j ≥ 0`, `polling_approximation` takes an oracle for the load and a positive rational tolerance. It gives no bound on the search time. The statement `averageCost_definition` holds for all real `p`, `c`, `d`. Of the other two compared theorems, `expectedCost_integrable` holds for `0 ≤ p ≤ 1` and all real `c`, `d`, and `customers_policy_independent` involves no load and holds for all real `c`, `d`. The library also proves that all policies have the same cost when `c = d` (`expectedCost_equal`).
