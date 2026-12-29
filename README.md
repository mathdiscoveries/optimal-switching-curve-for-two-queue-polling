# The optimal routing rule in two-queue exhaustive polling is a switching curve with an explicit asymptote (Lean 4)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

This package formalizes a theorem on optimal routing to two queues that share one server. For every load `0 < p < 1/2` the optimal action is given by a switching curve `W(j) = s j + K + o(1)` with explicit constants `s` and `K`. Its companion page is <https://mathdiscoveries.org/results/optimal-switching-curve-for-two-queue-polling>.

## The model

A state is a pair `(i, j)`: the queue being served, called busy, has `i` customers and the other, called idle, has `j`. The possible states are `(0, 0)` and all `(i, j)` with `i ≥ 1`. Events occur at the points of a Poisson process of rate one. Independently of the past, each event is an arrival with probability `p` and a service with probability `q = 1 − p`. A service takes `(i, j)` with `i > 1` to `(i − 1, j)` and `(1, j)` to `(j, 0)`, because the server switches at once when the busy queue empties. It leaves `(0, 0)` unchanged. At an arrival with `i ≥ 1` a policy chooses busy, which leads to `(i + 1, j)`, or idle, which leads to `(i, j + 1)`. From `(0, 0)` an arrival leads to `(1, 0)`. Policies may be randomized and may depend on the whole past, but not on the future.

The cost rate is `c i + d j` with `c > d`. Long-run average cost is the limit superior, as `T → ∞`, of the expected cost up to time `T` divided by `T`. A policy minimizes it from an initial state if no policy has a smaller value from that state. An action at a state with `i ≥ 1` is optimal if it leads to the smaller of `v(i + 1, j)` and `v(i, j + 1)`, where `v` is defined under theorem 4 below. A stationary policy takes an optimal action at a state if each action that it chooses there with positive probability is optimal.

For `0 < p < 1/2` the constants are

- `t = (1 − √(1 − 4 p²)) / (2 p)`, `s = 1 − t` and `K = t² / s² + t³ / 2`,
- `H(k) = (k − L (1 − r^k)) / h` at integers `k ≥ 0`, with `h = 1 − 2 p`, `r = p / q`, `L = p / h`, and `H` linear between consecutive integers.

An affine threshold policy is a stationary policy with real numbers `A` and `B` such that, for `i ≥ 1`, it is busy if `j > A i + B` and idle if `j < A i + B`. On its line `j = A i + B` it may do anything, also at random and separately at each state. Its tie rule is uniform if busy has one and the same probability at all states with `i ≥ 1` on the line.

## The compared theorems

`Challenge.lean` states 6 theorems, and `comparator.json` lists them. The library proves all 6, with no external hypothesis. All names are in the namespace `OptimalSwitchingCurveForTwoQueuePolling`.

1. `customers_policy_independent`. For all real `c`, `d`, any two policies, any initial pair, any sequence of events and any real time `u`, the number `i + j` of customers is the same under both policies. The two cost rates `c i + d j` differ by `c − d` times the difference of the busy queues.
2. `expectedCost_integrable`. For real `p` with `0 ≤ p ≤ 1`, all real `c`, `d`, every policy, every initial pair and every `T ≥ 0`, the cost rate is almost surely integrable on `[0, T]`, and its integral over `[0, T]` has a finite expectation.
3. `averageCost_comparison`. Let `p`, `c`, `d` be real with `0 < p < 1/2` and `d < c`, and take a possible initial state and any two policies. The expected time average of `i + j` tends to `p / (1 − 2 p)`. The two policies are ordered by long-run average cost at the rate `c i + d j` as they are at the rate `i`. A policy minimizes the one from this state if and only if it minimizes the other.
4. `polling_switching_curve`. Let `p`, `c`, `d` be real with `0 < p < 1/2` and `d < c`. The theorem is the conjunction of these statements.
   - **Value.** The least expected cost `v(i, j)` until the system first empties, at the cost rate `i` and over all randomized, history-dependent policies, is finite at every possible state. It satisfies `v(0, 0) = 0` and, for `i ≥ 1`, `v(i, j) = i + q v(S(i, j)) + p min(v(i + 1, j), v(i, j + 1))`, where `S(i, j)` is the state after a service.
   - **Constants.** `t` is the only root of `p x² − x + p = 0` in `(0, 1)`, and `p = t / (1 + t²)`. `H` is a strictly increasing bijection of `[0, ∞)` onto itself, linear between consecutive integers.
   - **Switching curve.** For every `j ≥ 0`, `v(j + 1, 0) − v(1, j) ≥ 0`, so `W(j) = H⁻¹(v(j + 1, 0) − v(1, j))` is well defined, and `0 = W(0) < W(1) < W(2) < ⋯`. At every `(i, j)` with `i ≥ 1` and `j ≥ 0`, busy is the only optimal action if `i < W(j)`, idle is the only one if `i > W(j)`, and both are optimal if `i = W(j)`.
   - **Asymptote.** `W(j) − s j → K` as `j → ∞`, for fixed `p`.
   - **(a)** For each `j` the number `N(j)` of integers `i ≥ 1` with `v(i + 1, j) < v(i, j + 1)` is finite. There are integers `u ≥ 1`, `v₀ ≥ 1` and `J ≥ 0` with `N(j + u) = N(j) + v₀` for all `j ≥ J` if and only if `s` is rational.
   - **(b)** The fluid rule is busy if `i < s j` and idle if `i > s j`, for `i ≥ 1`. With some choice of actions on the line `i = s j` it takes an optimal action at all but finitely many states if and only if `s = a / b` for coprime positive integers `a`, `b` with `b K < 1`.
   - **(c), no affine rule.** If `K > t`, then no affine threshold policy with a uniform tie rule minimizes long-run average cost, from any possible initial state. If `K > t` and either `s` is irrational, or `s = a / b` for coprime positive integers `a`, `b` with `K > t + 1 / b`, then no affine threshold policy does, whatever its actions on its line.
   - **(c), the threshold.** `K > t` if and only if `p > p* = τ / (1 + τ²)`, where `τ` is the only root of `x / (1 − x)² + x² / 2 = 1` in `(0, 1)`. Here `0.36985 < τ < 0.36995` and `0.32535 < p* < 0.32545`.
   - **(c), `p = 10/29`.** Then `s = 3/5` and `t < K < t + 1/5`. A stationary policy that, for `i ≥ 1`, is busy if `5 i < 3 j + 2`, idle if `5 i > 3 j + 2`, and takes an optimal action at each state with `5 i = 3 j + 2` exists. Every such policy is an affine threshold policy and minimizes long-run average cost from every possible initial state.
   - **(c), `p = 270/829`.** Then `s = 17/27` and `t < K < t + 1/27`, and no affine threshold policy minimizes long-run average cost, from any possible initial state and whatever its actions on its line.
   - **(d)** If `s = 1 − k / b` for positive integers `k`, `b` with `b ≥ 3 k²`, then the fluid rule with busy at every state of the line `i = s j` takes an optimal action at every possible state and minimizes long-run average cost from every possible initial state.
   - **(d), `p = m / (m² + 1)`** with an integer `m ≥ 2`. Some affine threshold policy minimizes long-run average cost from every possible initial state if and only if `m ≥ 3`. The same holds with "from at least one possible initial state".

5. `averageCost_definition`. For all real `p, c, d`, every policy and every initial pair, the long-run average cost is the limit superior of the expected cost up to time `T` divided by `T` as `T → ∞`. A policy minimizes it exactly when no policy has a smaller average cost from that pair.
6. `polling_approximation`. Let `0 < p < 1/2`, `i ≥ 1` and `j ≥ 0`. Suppose a procedure returns a rational within each requested positive rational distance of `p`. For any positive rational width, searching successive indices in `pollingTrial` terminates. Every success gives rational lower bounds for `D(i,j)`, `W(j) − s j` and `W(j) − s j − K` with errors strictly below that width. Each interval certifies a strict sign when it excludes zero. This occurs whenever the width is less than the absolute value of the quantity. At equality the interval contains zero.

## Scope

The model has equal service rates, no switching times and exhaustive service. Other service disciplines are not covered. The expansion of `W` is for fixed `p`, and no rate is stated for the `o(1)` term. [BARRIERS.md](BARRIERS.md) says what is assumed (nothing beyond Lean and Mathlib) and which conventions the statements use.

## Files

`Challenge.lean` contains the definitions and the 6 statements, with placeholders for the proofs. `Solution.lean` imports the library, which proves them. The library is in `OptimalSwitchingCurveForTwoQueuePolling/`:

- `Defs.lean` contains the model definitions of `Challenge.lean`.
- `Approximation.lean`, `Horizon.lean` and `Enclosures.lean` give rational approximations and the truncation bound. `Bounds.lean` and `Certificates.lean` implement and justify the finite search using the rational interpolation from `Table.lean`.
- `Gain.lean`, `Kernel.lean`, `Curve.lean`: the function `H`, the function built from a curve, and the equation of the switching curve.
- `Potential.lean`, `Value.lean`, `Switch.lean`: from a solution of that equation to the least expected cost `v` and to the optimal actions.
- `Renewal.lean`, `Limit.lean`, `Asymptote.lean`: the renewal function, its limit, and `W(j) − s j → K`.
- `PathLaw.lean`, `Dynkin.lean`, `Drift.lean`, `LongRun.lean`, `Optimal.lean`: the event sequence, expected costs over `[0, T]`, and long-run average cost.
- `Lattice.lean`, `Fluid.lean`, `Affine.lean`: parts (a) to (d).
- `Table.lean`, `LoadA.lean`, `LoadB.lean`, `Loads.lean`: the loads `10/29`, `270/829` and `m / (m² + 1)`. The finite tables are rational and are checked by the kernel.
- `Degenerate.lean`, `Policies.lean`: example policies and the loads 0 and 1, used in the tests.
- `Shape.lean`, `Values.lean`, `Iterate.lean`, `Trials.lean`, `Moments.lean`: supporting facts of the written proof that the main line does not use: convexity of `H`, exact first values of `W`, the iteration of the curve equation, means over trials, and the number of customers in time.
- `Main.lean`: the six compared theorems.
- `Sanity.lean`: a witness for the hypotheses of each compared theorem, and one holding and one failing test for each definition of `Challenge.lean`.
- `Verify.lean` runs `#print axioms` on 804 distinct declarations. These include the six compared theorems and 798 other declarations. Each report includes the axioms used by the named declaration and its dependencies. For example, the projections `Policy.act` and `StationaryPolicy.busyProb` have no individual reports.

## Checking

The package uses Lean `v4.35.0` and Mathlib `v4.35.0`.

```sh
lake exe cache get
lake build
lake env lean OptimalSwitchingCurveForTwoQueuePolling/Verify.lean
```

The library and `Solution.lean` contain no `sorry` and no `native_decide`. The reports for the queried declarations of the proved library list only `propext`, `Classical.choice` and `Quot.sound`.

## Prior Work and Antecedents

- I. J. B. F. Adan, V. G. Kulkarni, N. Lee, A. A. J. Lefeber, *[Optimal routing in two-queue polling systems](https://arxiv.org/abs/1608.03070)*, arXiv:1608.03070, Section 5, Theorem 6.4, Figure 2. Studies this exhaustive two-queue system. Theorem 6.4 proves that in a deterministic fluid version it is optimal to switch on a line through the origin, which is i = s j in the notation here. For the stochastic model the abstract conjectures that a linear switching curve is socially optimal, Section 5 gives numerical support, and the paper states that no structural result for the socially optimal policy could be derived. Preprint read.
- I. J. B. F. Adan, V. G. Kulkarni, N. Lee, E. Lefeber, *[Optimal routeing in two-queue polling systems](https://doi.org/10.1017/jpr.2018.59)*, J. Appl. Probab. 55(3) (2018), 944-967. Journal version of the previous entry. Its abstract reports that the socially optimal policy is numerically well approximated by a linear switching curve. Of the published version only the abstract was read. Parts of an accepted author manuscript, https://pure.tue.nl/ws/portalfiles/portal/116296297/smart_v5.pdf , were also read (the abstract, Section 5.3, equations (14)-(15), Theorem 6.5 and the conclusion). Its numbering is not attributed to the published version.
- Mike Chen, Charuhas Pandit, Sean Meyn, *[In Search of Sensitivity in Network Optimization](https://doi.org/10.1023/A:1025130105303)*, Queueing Systems 44(4) (2003), 313-363. Its abstract describes stochastic optimal policies that are closely approximated by an affine shift of the fluid solution. Only the abstract was read.
- S. H. Xu, H. Chen, *[On the asymptote of the optimal routing policy for two service stations](https://doi.org/10.1109/9.186338)*, IEEE Trans. Automat. Control 38(1) (1993), 187-189. Its abstract says when the switching curve of a two-station routing problem has a finite asymptote. Only the abstract was read, at https://api.openaire.eu/search/publications?doi=10.1109/9.186338&format=json .
- Susan H. Xu, Rhonda Righter, J. George Shanthikumar, *[Optimal Dynamic Assignment of Customers to Heterogeneous Servers in Parallel](https://doi.org/10.1287/opre.40.6.1126)*, Oper. Res. 40(6) (1992), 1126-1138. Two parallel stations and two customer classes with different eligibility. Only the abstract was read.
- M. H. Veatch, *[Fluid analysis of arrival routing](https://doi.org/10.1109/9.940928)*, IEEE Trans. Automat. Control 46(8) (2001), 1254-1257. Fluid models that give the asymptotic slopes of switching surfaces in a routing problem. Only the summary in zbMATH was read, also shown at https://api.openaire.eu/search/publications?doi=10.1109/9.940928&format=json .
- Nicole Bäuerle, *[Optimal control of queueing networks: an approach via fluid models](https://doi.org/10.1239/aap/1025131220)*, Adv. Appl. Probab. 34(2) (2002), 313-328. Asymptotic optimality under fluid scaling. Only the abstract was read.
- Alexander Gajrat, Arie Hordijk, Ad Ridder, *[Large-deviations analysis of the fluid approximation for a controllable tandem queue](https://doi.org/10.1214/aoap/1069786504)*, Ann. Appl. Probab. 13(4) (2003), 1423-1448 (Zbl 1038.60088). Control of two single-server queues in tandem, with a comparison of asymptotically optimal policies by the next term of the cost. Full text available.
- E. Altman, B. Gaujal, A. Hordijk, *[Balanced sequences and optimal routing](https://doi.org/10.1145/347476.347482)*, J. ACM 47 (2000). Balanced sequences as optimal deterministic routing in stochastic event graphs. Only the abstract was read.
- Bruno Gaujal, Emmanuel Hyon, Alain Jean-Marie, *[Optimal Routing in Two Parallel Queues with Exponential Service Times](https://doi.org/10.1007/s10626-006-6179-3)*, Discrete Event Dyn. Syst. 16(1) (2006), 71-107. A Sturmian sequence of routing decisions minimizes the expected waiting time in two parallel queues. Only the abstract was read.
- Ivo J. B. F. Adan, Onno J. Boxma, Stella Kapodistria, Vidyadhar G. Kulkarni, *[The shorter queue polling model](https://doi.org/10.1007/s10479-013-1495-0)*, Ann. Oper. Res. 241 (2016), 167-200. Analyzes two-queue polling under the fixed rule that a customer joins the shorter queue. Full text available.
- David Blackwell, *[Extension of a renewal theorem](https://doi.org/10.2140/pjm.1953.3.315)*, Pacific J. Math. 3(2) (1953), 315-320. Classical renewal theory, the background of the limit that produces the constant K. The Lean proof does not cite it and proves the limit it needs directly. Theorem 1 was read.

### Works citing the two-queue article

These comparisons concern the models and controls. None supplies a premise of the Lean proof.

- Nimrod Dvir, Refael Hassin, Uri Yechiali, *[Strategic behaviour in a tandem queue with alternating server](https://doi.org/10.1007/s11134-020-09665-9)*, Queueing Systems 96 (2020) 205-244. Abstract. The server chooses a threshold in a tandem system.
- Mark Fackrell, Peter Taylor, Jiesen Wang, *[Strategic customer behavior in an M/M/1 feedback queue](https://doi.org/10.1007/s11134-021-09693-z)*, Queueing Systems 97 (2021) 223-259. Abstract. Customers face a single queue with feedback.
- Tao Jiang, Xingzheng Lu, Lu Liu, Jun Lv, Xudong Chai, *[Strategic Behavior of Customers and Optimal Control for Batch Service Polling Systems with Priorities](https://doi.org/10.1155/2020/6015372)*, Complexity 2020 (2020) 1-19. Abstract. The model uses batch service with priorities.
- Stella Kapodistria, Mayank Saxena, Onno J. Boxma, Offer Kella, *[Workload analysis of a two-queue fluid polling model](https://doi.org/10.1017/jpr.2022.108)*, Journal of Applied Probability 60 (2023) 1003-1030. Abstract. The input is fluid and a visit can end before the queue empties.
- Junyang Ge, Liyong Bao, Hongwei Ding, Xinyu Ding, *[Performance Analysis of the First-order Characteristics of Two-level Priority Polling System Based on Parallel Gated and Exhaustive Services Mode](https://doi.org/10.1109/iceict53123.2021.9531122)*, 2021 IEEE 4th International Conference on Electronic Information and Communication Technology (ICEICT) (2021) 10-13. Abstract. The model combines gated and exhaustive service.
- Jeongsim Kim, Bara Kim, *[Comments on: Polling: past, present and perspective](https://doi.org/10.1007/s11750-018-0487-2)*, TOP 26 (2018) 379-380. Preview and bibliography only. This comment on a survey cites the two-queue article as forthcoming.
- Khushboo Agarwal, Eitan Altman, *[Games Among Selfish and Team Stations in Polling Systems](https://doi.org/10.1007/978-3-032-06818-7_2)*, Lecture Notes of the Institute for Computer Sciences, Social Informatics and Telecommunications Engineering (2026) 26-46. Abstract. The stations use cyclic Bernoulli polling.
- Yuanyuan Liu, Zhaozeng Yan, *[Strategic behavior in a time-limited Markovian polling queue with service rate regeneration](https://doi.org/10.1016/j.orl.2024.107236)*, Operations Research Letters 60 (2025) 107236. Title and indexed references only. The title specifies time-limited service with rate regeneration.
- Wei Liu, V. G. Kulkarni, *[Joint Admission and Aggregate Service Rate Control of an Unobservable Queue](https://doi.org/10.1177/10591478261471260)*, Production and Operations Management (2026) 10591478261471260. Abstract. The controls include admission and staffing.
- Zaiming Liu, Yuejiao Wang, *[Equilibrium Strategies of a Polling Network with Non-zero Switch-over Times](https://doi.org/10.1088/1742-6596/1168/6/062007)*, Journal of Physics: Conference Series 1168 (2019) 062007. Abstract. The model allows positive switchover times.
- Chunhui Liu, Whenhui Zhou, Yulin Zhou, *[Pricing strategies of differentiated services in a single server system](https://doi.org/10.1109/ICSSSM.2017.7996133)*, 2017 International Conference on Service Systems and Service Management (2017) 1-5. OpenAIRE summary. The objective concerns pricing under randomized service scheduling.

## Relation to the earlier work

Adan, Kulkarni, Lee and Lefeber proved the fluid rule with slope `s`. Their preprint conjectured linear switching in the stochastic system. The published abstract describes a numerical approximation. The theorem here treats the stochastic model. The fluid slope is correct, the curve is displaced by the positive constant `K`, and a linear rule is exactly optimal at some loads and not at others. AI systems did the reading and the searches behind this section; the human author chose the scope and operated them. Of the journal article they read only the published abstract, and separately parts of an accepted author manuscript, as its entry above states. The published body was not read. The searches logged in `sources/litsearch.md` ran on 2026-12-23 between 13:10 and 13:42 UTC and left out OpenAlex, which was in a cooldown until 19:53 UTC. A later citation search for the journal article ran the same day at 20:13 UTC, after the cooldown, and queried OpenAlex and Semantic Scholar. OpenAlex returned ten citing records and Semantic Scholar nine. Seven works appear in both, so the two searches found twelve distinct works. Eleven are listed above, each with its comparison. The twelfth is a 2020 TU/e thesis by Mayank Saxena, *Two-dimensional queueing models: exact and asymptotic methods* (OpenAlex W2990176722). It cites the article in Chapter 4, which treats a random time-limited Markov-modulated fluid queue, as does the Kapodistria, Saxena, Boxma and Kella entry above. This survey distinguishes service disciplines, observations and controls and makes no priority claim.

## License

Apache 2.0, see [LICENSE](LICENSE).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
