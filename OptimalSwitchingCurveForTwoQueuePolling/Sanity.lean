/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Degenerate
public import OptimalSwitchingCurveForTwoQueuePolling.Main
public import OptimalSwitchingCurveForTwoQueuePolling.Policies
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests of the definitions and witnesses for the hypotheses

Every definition has at least one test that holds and one that fails. The quantities that depend
on the optimal cost are tested at load `p = 0`, where every event is a service, so that they can
be computed exactly: `v(i, j) = i (i + 1) / 2 + j (j + 1) / 2`. The explicit constants are tested
at loads in the range `0 < p < 1/2` of the main theorem.
-/

public section

namespace OptimalSwitchingCurveForTwoQueuePolling.Sanity

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### The hypotheses of the theorems can be satisfied -/

theorem polling_switching_curve_witness :
    ∃ (p c d : ℝ) (_ : 0 < p) (_ : p < 1 / 2) (_ : d < c), True :=
  ⟨1 / 4, 1, 0, by norm_num, by norm_num, by norm_num, trivial⟩

theorem expectedCost_integrable_witness :
    ∃ (p _ _ : ℝ) (_ : 0 ≤ p) (_ : p ≤ 1) (_ : Policy) (_ : ℕ × ℕ) (T : ℝ) (_ : 0 ≤ T), True :=
  ⟨1 / 4, 1, 0, by norm_num, by norm_num, constPolicy true, (1, 0), 1, by norm_num, trivial⟩

theorem customers_policy_independent_witness :
    ∃ (_ _ : ℝ) (_ _ : Policy) (_ : ℕ × ℕ) (_ : ℕ → ℝ × Bool × ℝ) (_ : ℝ), True :=
  ⟨1, 0, constPolicy true, constPolicy false, (1, 0), fun _ => (1, true, 0), 1, trivial⟩

theorem averageCost_comparison_witness :
    ∃ (p c d : ℝ) (_ : 0 < p) (_ : p < 1 / 2) (_ : d < c) (x₀ : ℕ × ℕ) (_ : IsState x₀)
      (_ _ : Policy), True :=
  ⟨1 / 4, 1, 0, by norm_num, by norm_num, by norm_num, (2, 1), by simp [IsState],
    constPolicy true, constPolicy false, trivial⟩

/-! ### States and moves -/

theorem isState_holds : IsState (0, 0) ∧ IsState (1, 0) ∧ IsState (2, 5) := by simp [IsState]

theorem isState_fails : ¬ IsState (0, 1) := by simp [IsState]

theorem serve_holds :
    serve (3, 4) = (2, 4) ∧ serve (1, 4) = (4, 0) ∧ serve (1, 0) = (0, 0) ∧ serve (0, 0) = (0, 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem serve_fails : serve (1, 4) ≠ (0, 4) := by decide

theorem arrive_holds : arrive (2, 3) true = (3, 3) ∧ arrive (2, 3) false = (2, 4) ∧
    arrive (0, 0) true = (1, 0) ∧ arrive (0, 0) false = (1, 0) := ⟨rfl, rfl, rfl, rfl⟩

theorem arrive_fails : arrive (0, 0) false ≠ (0, 1) := by decide

/-! ### The randomness -/

private lemma eventLaw_flag (b : Bool) :
    eventLaw (1 / 4) (univ ×ˢ ({b} ×ˢ univ)) = flagLaw (1 / 4) {b} := by
  have := flagLaw_prob (p := 1 / 4) (by norm_num) (by norm_num)
  rw [eventLaw_eq, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul,
    mul_one]

/-- An event is an arrival with probability `p`, and the mean gap is one. -/
theorem eventLaw_holds :
    eventLaw (1 / 4) (univ ×ˢ ({true} ×ˢ univ)) = ENNReal.ofReal (1 / 4) ∧
      ∫⁻ ω, ENNReal.ofReal (ω 3).1 ∂(pathLaw (1 / 4)) = 1 := by
  refine ⟨by rw [eventLaw_flag, flagLaw_true], ?_⟩
  rw [lintegral_gap (by norm_num) (by norm_num) 3 ENNReal.measurable_ofReal, lintegral_gap_exp]

theorem eventLaw_fails :
    eventLaw (1 / 4) (univ ×ˢ ({false} ×ˢ univ)) ≠ ENNReal.ofReal (1 / 4) := by
  rw [eventLaw_flag, flagLaw_false]
  intro h
  rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at h
  norm_num at h

private lemma pathLaw_two : pathLaw (1 / 4)
    (Set.pi (({0, 1} : Finset ℕ) : Set ℕ) fun _ => univ ×ˢ ({true} ×ˢ univ)) =
      ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 / 4) := by
  have := eventLaw_prob (p := 1 / 4) (by norm_num) (by norm_num)
  rw [pathLaw, Measure.infinitePi_pi _ fun _ _ =>
    MeasurableSet.univ.prod ((measurableSet_singleton _).prod MeasurableSet.univ)]
  simp only [eventLaw_flag, flagLaw_true, Finset.prod_const]
  rw [Finset.card_pair zero_ne_one, sq]

/-- The first two events are both arrivals with probability `p²`. -/
theorem pathLaw_holds : pathLaw (1 / 4)
    (Set.pi (({0, 1} : Finset ℕ) : Set ℕ) fun _ => univ ×ˢ ({true} ×ˢ univ)) =
      ENNReal.ofReal (1 / 16) := by
  rw [pathLaw_two, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem pathLaw_fails : pathLaw (1 / 4)
    (Set.pi (({0, 1} : Finset ℕ) : Set ℕ) fun _ => univ ×ˢ ({true} ×ˢ univ)) ≠
      ENNReal.ofReal (1 / 4) := by
  rw [pathLaw_holds]
  intro h
  rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at h
  norm_num at h

private lemma time_unit (b : Bool) (n : ℕ) : eventTime (fun _ => (1, b, 0)) n = n := by
  simp [eventTime]

private lemma good_unit (b : Bool) : Good (fun _ => (1, b, 0)) :=
  ⟨fun _ => one_pos, fun M => ⟨M + 1, by rw [time_unit]; push_cast; linarith⟩⟩

private lemma mem_two (b : Bool) : (5 / 2 : ℝ) ∈
    Ico (eventTime (fun _ => (1, b, 0)) 2) (eventTime (fun _ => (1, b, 0)) (2 + 1)) := by
  rw [time_unit, time_unit]
  norm_num

/-- With gaps `1, 2, 3, …` the third event occurs at time `6`. -/
theorem eventTime_holds : eventTime (fun n => ((n : ℝ) + 1, true, 0)) 3 = 6 ∧
    eventTime (fun n => ((n : ℝ) + 1, true, 0)) 0 = 0 := by
  norm_num [eventTime, Finset.sum_range_succ]

theorem eventTime_fails : eventTime (fun n => ((n : ℝ) + 1, true, 0)) 2 ≠ 6 := by
  norm_num [eventTime, Finset.sum_range_succ]

/-- With all gaps equal to one, two events occur by time `5/2`. -/
theorem eventCount_holds : eventCount (fun _ => (1, true, 0)) (5 / 2) = 2 :=
  (good_unit true).eventCount_eq (mem_two true)

theorem eventCount_fails : eventCount (fun _ => (1, true, 0)) (5 / 2) ≠ 3 := by
  rw [eventCount_holds]; decide

/-! ### Policies -/

/-- A policy may use the number of the event and the coins of the past, here the coin of event
`0` at event `1`. -/
theorem policy_holds :
    (∃ π : Policy, ∀ x₀ x e, π.act 1 x₀ x e = true ↔ (e 0).2.2 < 1 / 2) ∧
      onceBusy.act 0 (1, 0) (1, 0) (fun _ => (1, true, 0)) = true := by
  refine ⟨⟨⟨fun n _ _ e => if (e 0).2.2 < 1 / 2 then true else false, fun n _ _ =>
    Measurable.ite (measurableSet_lt (measurable_snd.comp (measurable_snd.comp
      (measurable_pi_apply 0))) measurable_const) measurable_const measurable_const⟩, ?_⟩, rfl⟩
  intro x₀ x e
  simp

theorem policy_fails : Policy.act onceBusy 3 (1, 0) (2, 2) (fun _ => (1, true, 0)) ≠ true := by
  simp [onceBusy]

theorem stationaryPolicy_holds : ∃ π : StationaryPolicy, π.busyProb (1, 0) = 1 / 3 :=
  ⟨constStationary (1 / 3) (by norm_num) (by norm_num), rfl⟩

theorem stationaryPolicy_fails : ¬ ∃ π : StationaryPolicy, π.busyProb (1, 0) = 2 := by
  rintro ⟨π, h⟩
  have := π.le_one (1, 0)
  linarith

/-- Test `prob_toPolicy_busy` at load `1/4` with `x` as the fixed state input. -/
theorem toPolicy_holds (π : StationaryPolicy) (n : ℕ) (x₀ x : ℕ × ℕ) :
    pathLaw (1 / 4) {ω | π.toPolicy.act n x₀ x (fun k => ω k) = true} =
      ENNReal.ofReal (π.busyProb x) :=
  prob_toPolicy_busy (by norm_num) (by norm_num) π n x₀ x

theorem toPolicy_fails :
    (StationaryPolicy.toPolicy (constStationary (1 / 3) (by norm_num) (by norm_num))).act 0
      (1, 0) (1, 0) (fun _ => (1, true, 1 / 2)) ≠ true := by
  norm_num [StationaryPolicy.toPolicy, constStationary]

/-- Always idle, three arrivals lead from `(1, 0)` to `(1, 3)`. Always busy, one arrival and one
service lead from `(1, 4)` back to `(1, 4)`. -/
theorem stateAfter_holds :
    stateAfter (constPolicy false) (1, 0) (fun _ => (1, true, 0)) 3 = (1, 3) ∧
      stateAfter (constPolicy true) (1, 4) (fun n => (1, decide (n = 0), 0)) 2 = (1, 4) ∧
      stateAfter (constPolicy true) (1, 4) (fun n => (1, decide (n = 0), 0)) 3 = (4, 0) := by
  simp [stateAfter, constPolicy, arrive, serve]

theorem stateAfter_fails :
    stateAfter (constPolicy false) (1, 0) (fun _ => (1, true, 0)) 3 ≠ (2, 2) := by
  simp [stateAfter, constPolicy, arrive]

theorem stateAt_holds :
    stateAt (constPolicy false) (1, 0) (fun _ => (1, true, 0)) (5 / 2) = (1, 2) := by
  rw [(good_unit true).stateAt_eq _ _ (mem_two true)]
  exact stateAfter_idle (fun _ => rfl) 2

theorem stateAt_fails :
    stateAt (constPolicy false) (1, 0) (fun _ => (1, true, 0)) (5 / 2) ≠ (1, 0) := by
  rw [stateAt_holds]; decide

/-! ### The cost until the system empties, at load zero -/

/-- From `(2, 1)` three services empty the system, and the busy queue holds `2`, `1` and `1`
customers in turn. The expected cost is `4`. -/
theorem emptyCost_holds (π : Policy) : emptyCost 0 π (2, 1) = 4 ∧ emptyCost 0 π (0, 0) = 0 := by
  constructor
  · rw [emptyCost_zero, serviceCost_eq 3 2 1 rfl (by simp)]
    norm_num [tri, Finset.sum_range_succ]
  · rw [emptyCost_zero, serviceCost_zero]

theorem emptyCost_fails (π : Policy) : emptyCost 0 π (2, 1) ≠ 3 := by
  rw [(emptyCost_holds π).1]; norm_num

theorem optCost_holds : optCost 0 (2, 1) = 4 := by
  rw [optCost_zero (by simp)]
  norm_num [tri, Finset.sum_range_succ]

theorem optCost_fails : optCost 0 (2, 1) ≠ ⊤ := by
  rw [optCost_holds]; norm_num

theorem value_holds : value 0 (2, 1) = 4 ∧ value 0 (0, 0) = 0 := by
  rw [value_zero (by simp), value_zero (by simp)]
  norm_num [tri, Finset.sum_range_succ]

theorem value_fails : value 0 (2, 1) ≠ value 0 (1, 2) + 1 := by
  rw [value_zero (by simp), value_zero (by simp)]
  norm_num [tri, Finset.sum_range_succ]

theorem diffD_holds : diffD 0 2 5 = -3 ∧ diffD 0 3 3 = 0 := by
  rw [diffD_zero (by norm_num), diffD_zero (by norm_num)]
  norm_num

theorem diffD_fails : diffD 0 2 5 ≠ 3 := by
  rw [diffD_holds.1]; norm_num

/-- At `(3, 3)` both actions are optimal. -/
theorem isOptimalAction_holds : IsOptimalAction 0 (2, 5) true ∧ IsOptimalAction 0 (5, 2) false ∧
    IsOptimalAction 0 (3, 3) true ∧ IsOptimalAction 0 (3, 3) false := by
  simp [isOptimalAction_zero_true, isOptimalAction_zero_false]

theorem isOptimalAction_fails : ¬ IsOptimalAction 0 (2, 5) false := by
  simp [isOptimalAction_zero_false]

private noncomputable def half : StationaryPolicy :=
  constStationary (1 / 2) (by norm_num) (by norm_num)

/-- A policy that randomizes takes an optimal action where both actions are optimal, and an
always busy policy does so where busy is optimal. -/
theorem takesOptimalAction_holds :
    (∃ π : StationaryPolicy, π.busyProb (3, 3) = 1 / 2 ∧ TakesOptimalAction 0 π (3, 3)) ∧
      TakesOptimalAction 0 (constStationary 1 zero_le_one le_rfl) (2, 5) := by
  refine ⟨⟨half, rfl, fun _ => isOptimalAction_holds.2.2.1, fun _ => isOptimalAction_holds.2.2.2⟩,
    fun _ => isOptimalAction_holds.1, fun h => ?_⟩
  simp [constStationary] at h

/-- A policy that randomizes does not take an optimal action where busy alone is optimal. -/
theorem takesOptimalAction_fails (π : StationaryPolicy) (h : π.busyProb (2, 5) = 1 / 2) :
    ¬ TakesOptimalAction 0 π (2, 5) := fun H =>
  isOptimalAction_fails (H.2 (by rw [h]; norm_num))

/-! ### The explicit constants -/

private lemma sqrt_val {x y : ℝ} (hy : 0 ≤ y) (h : x = y ^ 2) : √x = y := by
  rw [h, Real.sqrt_sq hy]

theorem rootT_holds :
    rootT (2 / 5) = 1 / 2 ∧ rootT (10 / 29) = 2 / 5 ∧ rootT (270 / 829) = 10 / 27 := by
  simp only [rootT]
  rw [sqrt_val (y := 3 / 5) (by norm_num) (by norm_num),
    sqrt_val (y := 21 / 29) (by norm_num) (by norm_num),
    sqrt_val (y := 629 / 829) (by norm_num) (by norm_num)]
  norm_num

/-- The other root of `p x² - x + p` at `p = 2/5` is `2`. -/
theorem rootT_fails : rootT (2 / 5) ≠ 2 := by
  rw [rootT_holds.1]; norm_num

theorem slopeS_holds :
    slopeS (2 / 5) = 1 / 2 ∧ slopeS (10 / 29) = 3 / 5 ∧ slopeS (270 / 829) = 17 / 27 := by
  simp only [slopeS, rootT_holds]
  norm_num

theorem slopeS_fails : slopeS (10 / 29) ≠ 2 / 5 := by
  rw [slopeS_holds.2.1]; norm_num

theorem interceptK_holds : interceptK (2 / 5) = 17 / 16 := by
  simp only [interceptK, slopeS_holds, rootT_holds]
  norm_num

theorem interceptK_fails : interceptK (2 / 5) ≠ 1 := by
  rw [interceptK_holds]; norm_num

/-- The two loads of part (c) satisfy `t < K < t + 1 / b`. -/
theorem interceptK_between :
    (rootT (10 / 29) < interceptK (10 / 29) ∧ interceptK (10 / 29) < rootT (10 / 29) + 1 / 5) ∧
      rootT (270 / 829) < interceptK (270 / 829) ∧
        interceptK (270 / 829) < rootT (270 / 829) + 1 / 27 := by
  simp only [interceptK, slopeS_holds, rootT_holds]
  norm_num

/-- At `p = 1/3` the slope is irrational and `K > t`. -/
theorem slopeS_irrational : Irrational (slopeS (1 / 3)) ∧ rootT (1 / 3) < interceptK (1 / 3) := by
  have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < √(5 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 : √(5 : ℝ) < 3 := by nlinarith
  have hr : √(1 - 4 * (1 / 3 : ℝ) ^ 2) = √5 / 3 :=
    sqrt_val (by positivity) (by rw [div_pow (√5), h5]; norm_num)
  have ht : rootT (1 / 3) = (3 - √5) / 2 := by rw [rootT, hr]; ring
  have hs : slopeS (1 / 3) = (√5 - 1) / 2 := by rw [slopeS, ht]; ring
  constructor
  · rw [hs]
    have h : Irrational (√(5 : ℝ)) := by
      have := Nat.prime_five.irrational_sqrt
      simpa using this
    have := (h.sub_ratCast 1).div_ratCast (q := 2) (by norm_num)
    simpa using this
  · have hst : slopeS (1 / 3) ^ 2 = rootT (1 / 3) := by rw [hs, ht]; nlinarith
    have hpos : 0 < rootT (1 / 3) := by rw [ht]; linarith
    rw [interceptK, hst, sq, mul_div_assoc, div_self hpos.ne', mul_one]
    have : 0 < rootT (1 / 3) ^ 3 := pow_pos hpos 3
    linarith

theorem gridH_holds : gridH (2 / 5) 0 = 0 ∧ gridH (2 / 5) 1 = 5 / 3 := by
  norm_num [gridH]

theorem gridH_fails : gridH (2 / 5) 1 ≠ 1 := by
  rw [gridH_holds.2]; norm_num

/-- `H(1/2)` is the mean of `H(0)` and `H(1)`. -/
theorem gainH_holds : gainH (2 / 5) (1 / 2) = 5 / 6 ∧ gainH (2 / 5) 1 = 5 / 3 := by
  have h1 : ⌊(1 / 2 : ℝ)⌋₊ = 0 := by rw [Nat.floor_eq_zero]; norm_num
  simp only [gainH, h1, Nat.floor_one, zero_add, gridH_holds]
  norm_num

theorem gainH_fails : gainH (2 / 5) (1 / 2) ≠ 1 / 2 := by
  rw [gainH_holds.1]; norm_num

/-! ### The curve and the staircase, at load zero -/

theorem curveW_holds : curveW 0 0 = 0 ∧ curveW 0 3 = 3 := by
  rw [curveW_zero, curveW_zero]; norm_num

theorem curveW_fails : curveW 0 3 ≠ 2 := by
  rw [curveW_holds.2]; norm_num

theorem staircase_holds : staircase 0 4 = 3 ∧ staircase 0 0 = 0 := by
  rw [staircase_zero, staircase_zero]; decide

theorem staircase_fails : staircase 0 4 ≠ 4 := by
  rw [staircase_holds.1]; decide

theorem isEventuallyPeriodic_holds :
    IsEventuallyPeriodic (fun j => j / 2) ∧ IsEventuallyPeriodic (staircase 0) :=
  ⟨⟨2, 1, 0, by norm_num, le_rfl, fun j _ => by dsimp only; omega⟩,
    1, 1, 1, le_rfl, le_rfl, fun j hj => by rw [staircase_zero, staircase_zero]; omega⟩

/-- Neither a quadratic nor a constant sequence is eventually periodic up to translation. -/
theorem isEventuallyPeriodic_fails :
    ¬ (IsEventuallyPeriodic (fun j => j * j) ∨ IsEventuallyPeriodic (fun _ => 5)) := by
  rintro (⟨u, v, J, hu, hv, h⟩ | ⟨u, v, J, hu, hv, h⟩)
  · have h1 := h J le_rfl
    have h2 := h (J + 1) (by omega)
    dsimp only at h1 h2
    nlinarith
  · have h1 := h J le_rfl
    dsimp only at h1
    omega

/-! ### Affine threshold policies -/

theorem isAffineThreshold_holds : ∃ π : StationaryPolicy, IsAffineThreshold (5 / 3) (-2 / 3) π :=
  ⟨thresholdPolicy (5 / 3) (-2 / 3) 1 zero_le_one le_rfl, thresholdPolicy_isAffine _ _ _ _ _⟩

/-- A policy that is always busy is not the threshold policy of the line `j = i`. -/
theorem isAffineThreshold_fails :
    ¬ IsAffineThreshold 1 0 (constStationary 1 zero_le_one le_rfl) := by
  intro h
  have := (h 2 1 (by norm_num)).2 (by norm_num)
  simp [constStationary] at this

theorem hasUniformTieRule_holds : ∃ π : StationaryPolicy, IsAffineThreshold 1 0 π ∧
    HasUniformTieRule 1 0 π ∧ π.busyProb (2, 2) = 1 / 2 :=
  ⟨thresholdPolicy 1 0 (1 / 2) (by norm_num) (by norm_num), thresholdPolicy_isAffine _ _ _ _ _,
    thresholdPolicy_uniform _ _ _ _ _, by norm_num [thresholdPolicy]⟩

/-- The policy that is busy exactly when `i = 1` treats the ties `(1, 1)` and `(2, 2)`
differently. -/
theorem hasUniformTieRule_fails : ¬ HasUniformTieRule 1 0 busyAtOne := by
  rintro ⟨θ, h⟩
  have h1 := h 1 1 le_rfl (by norm_num)
  have h2 := h 2 2 (by norm_num) (by norm_num)
  simp only [busyAtOne] at h1 h2
  norm_num at h1 h2
  linarith

/-- At `p = 2/5` the fluid rule compares `j` with `2 i`. -/
theorem isFluidRule_holds : ∃ π : StationaryPolicy, IsFluidRule (2 / 5) π := by
  refine ⟨thresholdPolicy 2 0 1 zero_le_one le_rfl, fun i j hi => ?_⟩
  have h := thresholdPolicy_isAffine 2 0 1 zero_le_one le_rfl i j hi
  rw [slopeS_holds.1]
  exact ⟨fun h' => h.1 (by linarith), fun h' => h.2 (by linarith)⟩

theorem isFluidRule_fails :
    ¬ IsFluidRule (2 / 5) (constStationary 1 zero_le_one le_rfl) := by
  intro h
  have := (h 1 1 le_rfl).2 (by rw [slopeS_holds.1]; norm_num)
  simp [constStationary] at this

/-! ### Long-run average cost, at load one -/

/-- At load one, always idle, the state is `(1, n)` after `n` events. The cost rate `i` stays
equal to one. -/
theorem expectedCost_holds : expectedCost 1 1 0 (constPolicy false) (1, 0) 5 = 5 :=
  expectedCost_idle 5

theorem expectedCost_fails : expectedCost 1 1 0 (constPolicy false) (1, 0) 5 ≠ 6 := by
  rw [expectedCost_holds]; norm_num

theorem averageCost_holds : averageCost 1 1 0 (constPolicy false) (1, 0) = 1 := averageCost_idle

/-- One busy action at the first arrival raises the long-run average cost to at least two. -/
theorem averageCost_fails : averageCost 1 1 0 onceBusy (1, 0) ≠ 1 := by
  intro h
  have := two_le_averageCost_onceBusy
  rw [h] at this
  exact absurd this (by norm_num)

/-- At load zero no arrival occurs, and every policy minimizes long-run average cost. -/
theorem minimizesFrom_holds (π : Policy) (x₀ : ℕ × ℕ) : MinimizesFrom 0 1 0 π x₀ :=
  minimizesFrom_zero 1 0 π x₀

theorem minimizesFrom_fails : ¬ MinimizesFrom 1 1 0 onceBusy (1, 0) := not_minimizesFrom_onceBusy

/-! ### The numerical comparison -/

theorem averageCost_definition_witness :
    ∃ (_ _ _ : ℝ) (_ : Policy) (_ : ℕ × ℕ), True :=
  ⟨1/4, 1, 0, constPolicy true, (1,0), trivial⟩

theorem polling_approximation_witness :
    ∃ (p : ℝ) (_ : 0 < p) (_ : p < 1/2) (i _ : ℕ) (_ : 1 ≤ i) (oracle : ℚ → ℚ)
      (_ : ∀ ε : ℚ, 0 < ε → |p - (oracle ε : ℝ)| < (ε : ℝ)) (δ : ℚ) (_ : 0 < δ), True :=
  ⟨1/4, by norm_num, by norm_num, 1, 0, le_rfl, fun _ => 1/4,
    by intro ε h; norm_num; exact_mod_cast h, 1, one_pos, trivial⟩

theorem tick_holds : Approx.tick 1 = 1/2 := by decide +kernel
theorem tick_fails : Approx.tick 2 ≠ 1/2 := by decide +kernel

theorem tailQ_holds : Approx.tailQ 2 (1/2) 1 0 = 8 := by decide +kernel
theorem tailQ_fails : Approx.tailQ 2 (1/2) 1 0 ≠ 0 := by decide +kernel

theorem treeQ_holds : treeQ (1/4) (3/4) 1 (2,1) = 2 := by decide +kernel
theorem treeQ_fails : treeQ (1/4) (3/4) 1 (2,1) ≠ 3 := by decide +kernel

theorem gridQ_holds : gridQ (1/4) 1 = 4/3 := by decide +kernel
theorem gridQ_fails : gridQ (1/4) 1 ≠ 1 := by decide +kernel

theorem gainQ_holds : gainQ (1/4) (1/2) = 2/3 := by decide +kernel
theorem gainQ_fails : gainQ (1/4) (1/2) ≠ 1/2 := by decide +kernel

theorem offsetQ_holds : offsetQ (1/2) = 17/16 := by decide +kernel
theorem offsetQ_fails : offsetQ (1/2) ≠ 1 := by decide +kernel

theorem certified_holds : Certified 0 0 1 := Bounds.certified (by norm_num) (by norm_num)
theorem certified_fails : ¬ Certified 0 1 1 := fun h => absurd h.1 (by norm_num)

theorem pollingTest_holds :
    ∃ (L U a θ : ℚ) (n : ℕ) (l u v w d y z : ℚ),
      pollingTest 1 0 1 L U a θ n l u v w d y z = true := by
  obtain ⟨m, a, θ, n, l, u, v, w, d, y, z, ht⟩ :=
    Bounds.complete (i := 1) (j := 0) (by norm_num) (by norm_num) (Approx.rat (1/4)) le_rfl one_pos
  exact ⟨_, _, a, θ, n, l, u, v, w, d, y, z, ht⟩

theorem pollingTest_fails : pollingTest 1 0 1 0 1 2 1 0 0 1 0 1 0 0 0 ≠ true := by decide +kernel

theorem pollingTrial_holds :
    ∃ (k : ℕ) (d y z : ℚ), pollingTrial (fun _ => 1/4) 1 0 1 k = some (d,y,z) :=
  (polling_approximation (1/4) (by norm_num) (by norm_num) 1 0 le_rfl _
    (by intro ε h; norm_num; exact_mod_cast h) 1 one_pos).1

theorem pollingTrial_fails :
    pollingTrial (fun _ => 1/4) 1 0 1 0 ≠ some (0,0,0) := by decide +kernel

end OptimalSwitchingCurveForTwoQueuePolling.Sanity
