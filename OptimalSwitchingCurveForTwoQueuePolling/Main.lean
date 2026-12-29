/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Loads
public import OptimalSwitchingCurveForTwoQueuePolling.Certificates

/-!
# The main results

The six theorems of `Challenge.lean`, with proofs. The statements and the comments in them are
those of `Challenge.lean`.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The number `i + j` of customers in the system does not depend on the policy, path by path. The
cost rate is `c i + d j = d (i + j) + (c - d) i`, so at each time the cost rates of two policies
differ by `c - d` times the difference of their busy queues. The theorem `averageCost_comparison`
draws the conclusion for long-run average cost. -/
theorem customers_policy_independent (c d : ℝ) (π π' : Policy) (x₀ : ℕ × ℕ)
    (ω : ℕ → ℝ × Bool × ℝ) (u : ℝ) :
    (stateAt π x₀ ω u).1 + (stateAt π x₀ ω u).2 = (stateAt π' x₀ ω u).1 + (stateAt π' x₀ ω u).2 ∧
      (c * (stateAt π x₀ ω u).1 + d * (stateAt π x₀ ω u).2) -
          (c * (stateAt π' x₀ ω u).1 + d * (stateAt π' x₀ ω u).2) =
        (c - d) * ((stateAt π x₀ ω u).1 - (stateAt π' x₀ ω u).1) := by
  have h := size_stateAt π π' x₀ ω u
  refine ⟨h, ?_⟩
  have h' : ((stateAt π x₀ ω u).1 : ℝ) + (stateAt π x₀ ω u).2 =
      (stateAt π' x₀ ω u).1 + (stateAt π' x₀ ω u).2 := by exact_mod_cast h
  linear_combination d * h'

/-- For `0 ≤ p ≤ 1`, all real `c`, `d`, every policy and every horizon `T ≥ 0`, the two integrals in
`expectedCost` converge absolutely: the cost rate is integrable over `[0, T]` on almost every path,
and its integral over `[0, T]` is integrable over the paths. The long-run average cost `averageCost`
is the limit superior, as `T → ∞`, of these expected costs divided by `T`. -/
theorem expectedCost_integrable (p c d : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (π : Policy) (x₀ : ℕ × ℕ)
    (T : ℝ) (hT : 0 ≤ T) :
    (∀ᵐ ω ∂(pathLaw p), IntervalIntegrable
        (fun u : ℝ => c * (stateAt π x₀ ω u).1 + d * (stateAt π x₀ ω u).2) volume 0 T) ∧
      Integrable (fun ω => ∫ u in (0 : ℝ)..T,
        (c * (stateAt π x₀ ω u).1 + d * (stateAt π x₀ ω u).2)) (pathLaw p) := by
  have h : ∀ x : ℕ × ℕ, |c * (x.1 : ℝ) + d * x.2| ≤ (|c| + |d|) * ((size x : ℝ) + 1) ^ 1 := by
    intro x
    have h1 : (0 : ℝ) ≤ x.1 := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ x.2 := Nat.cast_nonneg _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2, size, pow_one]
    push_cast
    nlinarith [abs_nonneg c, abs_nonneg d, mul_nonneg (abs_nonneg c) h2,
      mul_nonneg (abs_nonneg d) h1]
  obtain ⟨C, hC, hG⟩ := Grows.of_poly (a := 3 / 2) (by norm_num) (by positivity) h
  obtain ⟨a1, -, a3, -⟩ := path_integrable hp₀ hp₁ (by norm_num) (by norm_num) hC hG π x₀ hT
  exact ⟨a1, a3⟩

/-- Only the busy queue matters when two policies are compared by long-run average cost. Let
`0 < p < 1/2`, let `c > d` be real, and let `x₀` be a possible initial state. Under every policy
the expected time average of the number `i + j` of customers has the finite limit `p / (1 - 2 p)`.
So two policies are ordered by long-run average cost at the cost rate `c i + d j` exactly as they
are at the rate `i`, and a policy minimizes the one from `x₀` if and only if it minimizes the
other. -/
theorem averageCost_comparison (p c d : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1 / 2) (hcd : d < c)
    (x₀ : ℕ × ℕ) (hx₀ : IsState x₀) (π π' : Policy) :
    Tendsto (fun T : ℝ => expectedCost p 1 1 π x₀ T / T) atTop (𝓝 (p / (1 - 2 * p))) ∧
      (averageCost p c d π x₀ ≤ averageCost p c d π' x₀ ↔
        averageCost p 1 0 π x₀ ≤ averageCost p 1 0 π' x₀) ∧
      (MinimizesFrom p c d π x₀ ↔ MinimizesFrom p 1 0 π x₀) :=
  ⟨expectedCost_size hp₀ hp₁ hx₀ π, averageCost_le_iff hp₀ hp₁ hcd hx₀ π π',
    minimizesFrom_iff hp₀ hp₁ hcd hx₀ π⟩

/-- **The switching curve of two-queue exhaustive polling, and its consequences.** Let
`0 < p < 1/2` and let `c > d` be real. The theorem is one conjunction, and a comment before each
part says what the part states. -/
theorem polling_switching_curve (p c d : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1 / 2) (hcd : d < c) :
    -- `v` is finite, `v(0, 0) = 0`, and `v` satisfies the optimality equation when `i ≥ 1`.
    (∀ x, IsState x → optCost p x ≠ ⊤) ∧
    value p (0, 0) = 0 ∧
    (∀ i j : ℕ, 1 ≤ i → value p (i, j) =
      i + (1 - p) * value p (serve (i, j)) + p * min (value p (i + 1, j)) (value p (i, j + 1))) ∧
    -- `t` is the only root of `p x² - x + p` in `(0, 1)`, and `p = t / (1 + t²)`.
    (∀ x : ℝ, (0 < x ∧ x < 1 ∧ p * x ^ 2 - x + p = 0) ↔ x = rootT p) ∧
    p = rootT p / (1 + rootT p ^ 2) ∧
    -- `H` is a strictly increasing bijection of `[0, ∞)` onto itself, linear between consecutive
    -- integers, with the stated values at the integers.
    StrictMonoOn (gainH p) (Ici 0) ∧
    BijOn (gainH p) (Ici 0) (Ici 0) ∧
    (∀ k : ℕ, gainH p k = gridH p k) ∧
    (∀ (k : ℕ) (y : ℝ), 0 ≤ y → y ≤ 1 →
      gainH p (k + y) = (1 - y) * gridH p k + y * gridH p (k + 1)) ∧
    -- `v(j + 1, 0) - v(1, j) ≥ 0`, so `W(j)` is a well-defined element of `[0, ∞)`.
    (∀ j : ℕ, 0 ≤ value p (j + 1, 0) - value p (1, j) ∧ 0 ≤ curveW p j ∧
      gainH p (curveW p j) = value p (j + 1, 0) - value p (1, j)) ∧
    -- `0 = W(0) < W(1) < W(2) < ⋯`.
    curveW p 0 = 0 ∧
    StrictMono (curveW p) ∧
    -- Busy is the unique optimal action if `i < W(j)`, idle is the unique optimal action if
    -- `i > W(j)`, and both are optimal if `i = W(j)`. The sign of `D(i, j)` agrees.
    (∀ i j : ℕ, 1 ≤ i →
      ((i : ℝ) < curveW p j →
        diffD p i j < 0 ∧ IsOptimalAction p (i, j) true ∧ ¬ IsOptimalAction p (i, j) false) ∧
      (curveW p j < i →
        0 < diffD p i j ∧ ¬ IsOptimalAction p (i, j) true ∧ IsOptimalAction p (i, j) false) ∧
      ((i : ℝ) = curveW p j →
        diffD p i j = 0 ∧ IsOptimalAction p (i, j) true ∧ IsOptimalAction p (i, j) false)) ∧
    -- `W(j) = s j + K + o(1)` as `j → ∞`.
    Tendsto (fun j : ℕ => curveW p j - slopeS p * j) atTop (𝓝 (interceptK p)) ∧
    -- (a) The staircase counts finite sets. It is eventually periodic up to translation if and
    -- only if `s` is rational.
    (∀ j : ℕ, {i : ℕ | 1 ≤ i ∧ diffD p i j < 0}.Finite) ∧
    (IsEventuallyPeriodic (staircase p) ↔ ∃ r : ℚ, slopeS p = r) ∧
    -- (b) The fluid rule, with some choice of actions on the line `i = s j`, takes an optimal
    -- action at all but finitely many states if and only if `s = a / b` for coprime positive
    -- integers `a`, `b` with `b K < 1`.
    ((∃ π : StationaryPolicy, IsFluidRule p π ∧
        {x : ℕ × ℕ | IsState x ∧ ¬ TakesOptimalAction p π x}.Finite) ↔
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ slopeS p = a / b ∧ b * interceptK p < 1) ∧
    -- (c) If `K > t`, no affine threshold policy with a uniform tie rule minimizes long-run
    -- average cost, from any initial state.
    (rootT p < interceptK p → ∀ (A B : ℝ) (π : StationaryPolicy), IsAffineThreshold A B π →
      HasUniformTieRule A B π → ∀ x₀, IsState x₀ → ¬ MinimizesFrom p c d π.toPolicy x₀) ∧
    -- (c) If `K > t` and `s` is irrational, or `s = a / b` in lowest terms with `K > t + 1 / b`,
    -- then no affine threshold policy does, whatever its actions on its line.
    (rootT p < interceptK p →
      (Irrational (slopeS p) ∨ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ slopeS p = a / b ∧
        rootT p + 1 / b < interceptK p) →
      ∀ (A B : ℝ) (π : StationaryPolicy), IsAffineThreshold A B π →
        ∀ x₀, IsState x₀ → ¬ MinimizesFrom p c d π.toPolicy x₀) ∧
    -- (c) `K > t` holds exactly when `p > p* = τ / (1 + τ²) ≈ 0.3254`, where `τ ≈ 0.3699` is the
    -- only root of `x / (1 - x)² + x² / 2 = 1` in `(0, 1)`.
    (∃ τ : ℝ, (∀ x : ℝ, (0 < x ∧ x < 1 ∧ x / (1 - x) ^ 2 + x ^ 2 / 2 = 1) ↔ x = τ) ∧
      0.36985 < τ ∧ τ < 0.36995 ∧ 0.32535 < τ / (1 + τ ^ 2) ∧ τ / (1 + τ ^ 2) < 0.32545 ∧
      (rootT p < interceptK p ↔ τ / (1 + τ ^ 2) < p)) ∧
    -- (c) In the remaining range `t < K < t + 1 / b` both outcomes occur. At `p = 10/29`, where
    -- `s = 3/5`, take any policy that is busy if `5 i < 3 j + 2`, idle if `5 i > 3 j + 2`, and
    -- takes an optimal action at each state with `5 i = 3 j + 2`. There is one, it is an affine
    -- threshold policy, and it minimizes long-run average cost from every initial state.
    (p = 10 / 29 →
      slopeS p = 3 / 5 ∧ rootT p < interceptK p ∧ interceptK p < rootT p + 1 / 5 ∧
      (∃ π : StationaryPolicy, ∀ i j : ℕ, 1 ≤ i →
        (5 * i < 3 * j + 2 → π.busyProb (i, j) = 1) ∧
        (3 * j + 2 < 5 * i → π.busyProb (i, j) = 0) ∧
        (5 * i = 3 * j + 2 → TakesOptimalAction p π (i, j))) ∧
      ∀ π : StationaryPolicy, (∀ i j : ℕ, 1 ≤ i →
          (5 * i < 3 * j + 2 → π.busyProb (i, j) = 1) ∧
          (3 * j + 2 < 5 * i → π.busyProb (i, j) = 0) ∧
          (5 * i = 3 * j + 2 → TakesOptimalAction p π (i, j))) →
        IsAffineThreshold (5 / 3) (-2 / 3) π ∧
          ∀ x₀, IsState x₀ → MinimizesFrom p c d π.toPolicy x₀) ∧
    -- (c) At `p = 270/829`, where `s = 17/27`, no affine threshold policy minimizes long-run
    -- average cost, whatever its actions on its line.
    (p = 270 / 829 →
      slopeS p = 17 / 27 ∧ rootT p < interceptK p ∧ interceptK p < rootT p + 1 / 27 ∧
      ∀ (A B : ℝ) (π : StationaryPolicy), IsAffineThreshold A B π →
        ∀ x₀, IsState x₀ → ¬ MinimizesFrom p c d π.toPolicy x₀) ∧
    -- (d) If `s = 1 - k / b` for positive integers `k`, `b` with `b ≥ 3 k²`, then the fluid rule
    -- with busy at every state of the line `i = s j` takes an optimal action at every state, and
    -- it minimizes long-run average cost from every initial state.
    (∀ k b : ℕ, 0 < k → 0 < b → slopeS p = 1 - k / b → 3 * k ^ 2 ≤ b →
      ∀ π : StationaryPolicy, IsFluidRule p π →
        (∀ i j : ℕ, 1 ≤ i → (i : ℝ) = slopeS p * j → π.busyProb (i, j) = 1) →
        (∀ x, IsState x → TakesOptimalAction p π x) ∧
          ∀ x₀, IsState x₀ → MinimizesFrom p c d π.toPolicy x₀) ∧
    -- (d) For `p = m / (m² + 1)` with an integer `m ≥ 2`, some affine threshold policy minimizes
    -- long-run average cost if and only if `m ≥ 3`. This holds both when "minimizes" means from
    -- every initial state and when it means from at least one initial state.
    (∀ m : ℕ, 2 ≤ m → p = m / (m ^ 2 + 1) →
      ((∃ (A B : ℝ) (π : StationaryPolicy), IsAffineThreshold A B π ∧
          ∀ x₀, IsState x₀ → MinimizesFrom p c d π.toPolicy x₀) ↔ 3 ≤ m) ∧
      ((∃ (A B : ℝ) (π : StationaryPolicy), IsAffineThreshold A B π ∧
          ∃ x₀, IsState x₀ ∧ MinimizesFrom p c d π.toPolicy x₀) ↔ 3 ≤ m)) := by
  have hw := curveW_isFixed hp₀ hp₁
  have hs := (consts hp₀ hp₁).s_pos
  have takes : ∀ {π : StationaryPolicy} {x₀}, IsState x₀ → MinimizesFrom p c d π.toPolicy x₀ →
      ∀ i j : ℕ, 1 ≤ i → TakesOptimalAction p π (i, j) := fun hx₀ h i j hi =>
    (minimizes_iff hp₀ hp₁ hcd hx₀ _).1 h _ (isState_of_pos hi)
  refine ⟨fun x hx => optCost_ne_top hp₀ hp₁ hx, (value_isSolution hp₀ hp₁).1, fun i j hi => ?_,
    rootT_iff hp₀ hp₁, load_eq hp₀ hp₁, gainH_strictMonoOn hp₀ hp₁, gainH_bijOn hp₀ hp₁,
    gainH_nat p, fun k y h0 h1 => gainH_add p k h0 h1, fun j => ?_, hw.zero,
    hw.strictMono hp₀ hp₁, fun i j hi => ?_, curveW_tendsto hp₀ hp₁, stairs_finite hp₀ hp₁,
    periodic_iff hp₀ hp₁, fluid_iff hp₀ hp₁, fun hK A B π hA hU x₀ hx₀ h =>
      not_uniform hp₀ hp₁ hK hA hU (takes hx₀ h), fun hK hc A B π hA x₀ hx₀ h =>
      not_affine hp₀ hp₁ hK hc hA (takes hx₀ h), threshold hp₀ hp₁, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact_mod_cast (value_isSolution hp₀ hp₁).2.1 i j
  · rw [hw.gain_value hp₀ hp₁, gainX_of_nonneg (hw.nonneg j)]
    refine ⟨?_, hw.nonneg j, rfl⟩
    rw [← gainX_of_nonneg (hw.nonneg j)]
    exact gainX_nonneg hp₀ hp₁ _
  · rw [busy_iff hp₀ hp₁ j hi, idle_iff hp₀ hp₁ j hi, diffD_neg_iff hp₀ hp₁ j hi,
      diffD_pos_iff hp₀ hp₁ j hi]
    refine ⟨fun h => ⟨h, h.le, not_le.2 h⟩, fun h => ⟨h, not_le.2 h, h.le⟩,
      fun h => ⟨le_antisymm ?_ ?_, h.le, h.ge⟩⟩
    · rw [← not_lt, diffD_pos_iff hp₀ hp₁ j hi]; exact h.le.not_gt
    · rw [← not_lt, diffD_neg_iff hp₀ hp₁ j hi]; exact h.ge.not_gt
  · intro hp
    obtain ⟨a1, a2, a3, a4, a5⟩ := loadA hp
    refine ⟨a1, a2, a3, a4, fun π hπ => ⟨(a5 π hπ).1, fun x₀ hx₀ => ?_⟩⟩
    exact (minimizes_iff hp₀ hp₁ hcd hx₀ π).2 (a5 π hπ).2
  · intro hp
    obtain ⟨a1, a2, a3, a4⟩ := loadB hp
    exact ⟨a1, a2, a3, fun A B π hA x₀ hx₀ h => a4 A B π hA (takes hx₀ h)⟩
  · intro k b hk hb h hkb π hπ hline
    have T := fun x (hx : IsState x) => fluid_optimal hp₀ hp₁ hk hb h hkb hπ hline hx
    exact ⟨T, fun x₀ hx₀ => (minimizes_iff hp₀ hp₁ hcd hx₀ π).2 T⟩
  · intro m hm hpm
    have yes : 3 ≤ m → ∃ (A B : ℝ) (π : StationaryPolicy), IsAffineThreshold A B π ∧
        ∀ x₀, IsState x₀ → MinimizesFrom p c d π.toPolicy x₀ := by
      intro h3
      obtain ⟨hf, hline⟩ := fluid_threshold hp₀ hp₁
      refine ⟨_, _, _, thresholdPolicy_isAffine (1 / slopeS p) 0 1 zero_le_one le_rfl,
        fun x₀ hx₀ => (minimizes_iff hp₀ hp₁ hcd hx₀ _).2 fun x hx =>
          fluid_optimal hp₀ hp₁ one_pos (by omega : 0 < m) ?_ (by omega) hf hline hx⟩
      rw [slopeS, root_of_family hp₀ hp₁ hm hpm]; push_cast; rfl
    have no : ∀ (A B : ℝ) (π : StationaryPolicy) (x₀ : ℕ × ℕ), IsAffineThreshold A B π →
        IsState x₀ → MinimizesFrom p c d π.toPolicy x₀ → 3 ≤ m := by
      intro A B π x₀ hA hx₀ h
      by_contra h3
      obtain rfl : m = 2 := by omega
      exact not_affine_two hp₀ hp₁ hpm hA (takes hx₀ h)
    refine ⟨⟨?_, yes⟩, ⟨?_, fun h3 => ?_⟩⟩
    · rintro ⟨A, B, π, hA, h⟩
      exact no A B π (0, 0) hA (isState_edge 0) (h _ (isState_edge 0))
    · rintro ⟨A, B, π, hA, x₀, hx₀, h⟩
      exact no A B π x₀ hA hx₀ h
    · obtain ⟨A, B, π, hA, h⟩ := yes h3
      exact ⟨A, B, π, hA, (0, 0), isState_edge 0, h _ (isState_edge 0)⟩

/-- The average is the limit superior of the expected cost per unit time.
Minimization from a given initial pair means that no policy has smaller average cost there. -/
theorem averageCost_definition (p c d : ℝ) (π : Policy) (x₀ : ℕ × ℕ) :
    averageCost p c d π x₀ =
      limsup (fun T : ℝ => ((expectedCost p c d π x₀ T / T : ℝ) : EReal)) atTop ∧
    (MinimizesFrom p c d π x₀ ↔
      ¬ ∃ π' : Policy, averageCost p c d π' x₀ < averageCost p c d π x₀) := by
  exact ⟨rfl, by simp [MinimizesFrom]⟩

/-- For any load oracle answering positive rational tolerances, searching successive
indices terminates at every positive rational accuracy. Every successful trial certifies
D, W(j) − s j and W(j) − s j − K, including sign separation and the equality case. -/
theorem polling_approximation (p : ℝ) (h0 : 0 < p) (h1 : p < 1/2)
    (i j : ℕ) (hi : 1 ≤ i) (oracle : ℚ → ℚ)
    (ho : ∀ ε : ℚ, 0 < ε → |p - (oracle ε : ℝ)| < (ε : ℝ)) (δ : ℚ) (hδ : 0 < δ) :
    (∃ (k : ℕ) (d y z : ℚ), pollingTrial oracle i j δ k = some (d,y,z)) ∧
    (∀ (k : ℕ) (d y z : ℚ), pollingTrial oracle i j δ k = some (d,y,z) →
      Certified (diffD p i j) d δ ∧ Certified (curveW p j - slopeS p * j) y δ ∧
      Certified (curveW p j - slopeS p * j - interceptK p) z δ) := by
  let P : Approx p := fun ε he => ⟨oracle ε, ho ε he⟩
  constructor
  · obtain ⟨m,a,θ,n,l,u,v,w,d,y,z,ht⟩ := Bounds.complete (j := j) h0 h1 P hi hδ
    refine ⟨Encodable.encode ((m,a,θ,n),(l,u,v,w),(d,y,z)),d,y,z,?_⟩
    unfold pollingTrial
    rw [Encodable.encodek]
    change (if pollingTest i j δ _ _ a θ n l u v w d y z then some (d,y,z) else none) = _
    exact ite_eq_left ht
  · intro k d y z he
    unfold pollingTrial at he
    cases h : @Encodable.decode ((ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ)) _ k with
    | none => simp [h] at he
    | some c =>
      rcases c with ⟨⟨m,a,θ,n⟩,⟨l,u,v,w⟩,d',y',z'⟩
      simp only [h, Option.bind_some] at he
      split at he
      · rename_i ht
        obtain ⟨rfl,rfl,rfl⟩ := show d' = d ∧ y' = y ∧ z' = z by simpa using he
        have e := abs_lt.mp (ho _ (Approx.tick_pos m))
        exact Bounds.sound h0 h1 hi (by push_cast; linarith) (by push_cast; linarith) ht
      · contradiction

end OptimalSwitchingCurveForTwoQueuePolling
