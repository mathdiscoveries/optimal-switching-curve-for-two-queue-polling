/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.PathLaw

/-!
# The two extreme loads

At load `p = 0` every event is a service and at load `p = 1` every event is an arrival, almost
surely. All quantities of the model can then be computed exactly. The tests of the definitions in
`Sanity.lean` use these values.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Load zero -/

lemma stateAfter_service (π : Policy) (x₀ : ℕ × ℕ) {ω : ℕ → ℝ × Bool × ℝ}
    (h : ∀ n, (ω n).2.1 = false) (n : ℕ) : stateAfter π x₀ ω n = serve^[n] x₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; simp [stateAfter, h n]

open scoped Classical in
/-- The cost until the system empties when only services occur. -/
noncomputable def serviceCost (x : ℕ × ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, if ∀ m ≤ n, serve^[m] x ≠ (0, 0) then ((serve^[n] x).1 : ℝ≥0∞) else 0

lemma emptyCost_zero (π : Policy) (x : ℕ × ℕ) : emptyCost 0 π x = serviceCost x := by
  classical
  rw [emptyCost, serviceCost]
  have h : ∀ᵐ ω ∂(pathLaw 0), (∫⁻ u in Ici (0 : ℝ),
      (open scoped Classical in
        if ∀ w ∈ Icc (0 : ℝ) u, stateAt π x ω w ≠ (0, 0) then ((stateAt π x ω u).1 : ℝ≥0∞)
        else 0)) = ∑' n : ℕ, ENNReal.ofReal (ω n).1 *
          (if ∀ m ≤ n, serve^[m] x ≠ (0, 0) then ((serve^[n] x).1 : ℝ≥0∞) else 0) := by
    filter_upwards [ae_good le_rfl zero_le_one, ae_service rfl] with ω hω hs
    rw [hω.emptyIntegral_eq π x]
    simp only [stateAfter_service π x hs]
  have hm : ∀ n : ℕ, Measurable fun ω : ℕ → ℝ × Bool × ℝ => ENNReal.ofReal (ω n).1 :=
    fun n => by fun_prop
  rw [lintegral_congr_ae h, lintegral_tsum (fun n => ((hm n).mul_const _).aemeasurable)]
  refine tsum_congr fun n => ?_
  rw [lintegral_mul_const _ (hm n),
    lintegral_gap le_rfl zero_le_one n ENNReal.measurable_ofReal, lintegral_gap_exp, one_mul]

lemma serviceCost_zero : serviceCost (0, 0) = 0 := by
  rw [serviceCost, ENNReal.tsum_eq_zero]
  intro n
  rw [ite_eq_right]
  intro h
  exact h 0 (Nat.zero_le n) rfl

lemma serviceCost_step {x : ℕ × ℕ} (hx : x ≠ (0, 0)) :
    serviceCost x = x.1 + serviceCost (serve x) := by
  classical
  rw [serviceCost, tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ite_eq_left]
    · rfl
    · intro m hm
      rw [Nat.le_zero.1 hm]
      exact hx
  · rw [serviceCost]
    refine tsum_congr fun n => ?_
    have : (∀ m ≤ n + 1, serve^[m] x ≠ (0, 0)) ↔ ∀ m ≤ n, serve^[m] (serve x) ≠ (0, 0) := by
      constructor
      · intro h m hm
        have := h (m + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this
      · intro h m hm
        rcases m with _ | m
        · exact hx
        · rw [Function.iterate_succ_apply]
          exact h m (by omega)
    simp only [this, Function.iterate_succ_apply]

/-- The triangular number `0 + 1 + ⋯ + n`. -/
def tri (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), k

lemma tri_zero : tri 0 = 0 := by simp [tri]

lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  rw [tri, Finset.sum_range_succ, ← tri]

lemma serviceCost_eq (n : ℕ) : ∀ i j : ℕ, i + j = n → (i = 0 → j = 0) →
    serviceCost (i, j) = ((tri i + tri j : ℕ) : ℝ≥0∞) := by
  induction n with
  | zero =>
    intro i j h _
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp [serviceCost_zero, tri_zero]
  | succ n ih =>
    intro i j h hij
    match i, h, hij with
    | 0, h, hij => have := hij rfl; omega
    | 1, h, hij =>
      rw [serviceCost_step (by simp), serve, ih j 0 (by omega) (fun _ => rfl)]
      simp [tri_succ, tri_zero]
    | i + 2, h, hij =>
      rw [serviceCost_step (by simp), serve, ih (i + 1) j (by omega) (by omega), ← Nat.cast_add,
        tri_succ (i + 1)]
      congr 1
      ring

/-- The policy that always takes the same action. -/
def constPolicy (b : Bool) : Policy where
  act := fun _ _ _ _ => b
  measurable_act := fun _ _ _ => measurable_const

instance : Nonempty Policy := ⟨constPolicy true⟩

lemma optCost_zero {i j : ℕ} (h : i = 0 → j = 0) :
    optCost 0 (i, j) = ((tri i + tri j : ℕ) : ℝ≥0∞) := by
  simp only [optCost, emptyCost_zero, iInf_const]
  exact serviceCost_eq _ i j rfl h

lemma value_zero {i j : ℕ} (h : i = 0 → j = 0) : value 0 (i, j) = tri i + tri j := by
  rw [value, optCost_zero h, ENNReal.toReal_natCast, Nat.cast_add]

lemma diffD_zero {i : ℕ} (hi : 1 ≤ i) (j : ℕ) : diffD 0 i j = i - j := by
  rw [diffD, value_zero (by omega), value_zero (by omega), tri_succ, tri_succ]
  push_cast
  ring

lemma gridH_zero (k : ℕ) : gridH 0 k = k := by simp [gridH]

lemma gainH_zero (x : ℝ) : gainH 0 x = x := by
  rw [gainH, gridH_zero, gridH_zero]
  push_cast
  ring

lemma curveW_zero (j : ℕ) : curveW 0 j = j := by
  have hv : value 0 (j + 1, 0) - value 0 (1, j) = j := by
    rw [value_zero (by omega), value_zero (by omega), tri_succ, tri_succ, tri_zero]
    push_cast
    ring
  have hex : ∃ a ∈ Ici (0 : ℝ), gainH 0 a = j := ⟨j, Nat.cast_nonneg j, gainH_zero j⟩
  have := Function.invFunOn_eq hex
  rw [gainH_zero] at this
  rw [curveW, hv, this]

lemma staircase_zero (j : ℕ) : staircase 0 j = j - 1 := by
  have : {i : ℕ | 1 ≤ i ∧ diffD 0 i j < 0} = (Finset.Ico 1 j : Set ℕ) := by
    ext i
    simp only [mem_ofPred_eq, Finset.coe_Ico, mem_Ico]
    refine and_congr_right fun hi => ?_
    rw [diffD_zero hi, sub_neg, Nat.cast_lt]
  rw [staircase, this, ncard_coe_finset, Nat.card_Ico]

lemma isOptimalAction_zero_true {i j : ℕ} (hi : 1 ≤ i) :
    IsOptimalAction 0 (i, j) true ↔ i ≤ j := by
  have h0 : i ≠ 0 := by omega
  have hd := diffD_zero hi j
  rw [diffD] at hd
  simp only [IsOptimalAction, Bool.forall_bool, arrive, h0, ite_false, ite_true, le_refl, and_true,
    Bool.false_eq_true]
  rw [← sub_nonpos, hd, sub_nonpos, Nat.cast_le]

lemma isOptimalAction_zero_false {i j : ℕ} (hi : 1 ≤ i) :
    IsOptimalAction 0 (i, j) false ↔ j ≤ i := by
  have h0 : i ≠ 0 := by omega
  have hd := diffD_zero hi j
  rw [diffD] at hd
  simp only [IsOptimalAction, Bool.forall_bool, arrive, h0, ite_false, ite_true, le_refl, true_and,
    Bool.false_eq_true]
  rw [← sub_nonneg, hd, sub_nonneg, Nat.cast_le]

lemma expectedCost_zero_congr (c d : ℝ) (π π' : Policy) (x₀ : ℕ × ℕ) (T : ℝ) :
    expectedCost 0 c d π x₀ T = expectedCost 0 c d π' x₀ T := by
  refine integral_congr_ae ?_
  filter_upwards [ae_service rfl] with ω hs
  simp only [stateAt, stateAfter_service _ x₀ hs]

lemma expectedCost_zero_empty (c d : ℝ) (π : Policy) (T : ℝ) :
    expectedCost 0 c d π (0, 0) T = 0 := by
  have h0 : ∀ n, serve^[n] (0, 0) = (0, 0) := fun n => Function.iterate_fixed rfl n
  have : ∀ᵐ ω ∂(pathLaw 0), (∫ u in (0 : ℝ)..T,
      (c * (stateAt π (0, 0) ω u).1 + d * (stateAt π (0, 0) ω u).2)) = 0 := by
    filter_upwards [ae_service rfl] with ω hs
    simp [stateAt, stateAfter_service _ _ hs, h0]
  rw [expectedCost, integral_congr_ae this, integral_zero]

/-- At load zero no arrival occurs, so all policies have the same cost. -/
lemma minimizesFrom_zero (c d : ℝ) (π : Policy) (x₀ : ℕ × ℕ) : MinimizesFrom 0 c d π x₀ := by
  intro π'
  simp only [averageCost, expectedCost_zero_congr c d π π' x₀, le_refl]

/-! ### Load one -/

/-- The policy that is busy at the first event and idle at every later one. -/
def onceBusy : Policy where
  act := fun n _ _ _ => decide (n = 0)
  measurable_act := fun _ _ _ => measurable_const

lemma stateAfter_idle {ω : ℕ → ℝ × Bool × ℝ} (h : ∀ n, (ω n).2.1 = true) (n : ℕ) :
    stateAfter (constPolicy false) (1, 0) ω n = (1, n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stateAfter, ih]; simp [h n, arrive, constPolicy]

lemma stateAfter_onceBusy {ω : ℕ → ℝ × Bool × ℝ} (h : ∀ n, (ω n).2.1 = true) (n : ℕ) :
    stateAfter onceBusy (1, 0) ω (n + 1) = (2, n) := by
  induction n with
  | zero => simp [stateAfter, h 0, arrive, onceBusy]
  | succ n ih => rw [stateAfter, ih]; simp [h (n + 1), arrive, onceBusy]

lemma expectedCost_idle (T : ℝ) : expectedCost 1 1 0 (constPolicy false) (1, 0) T = T := by
  have := pathLaw_prob zero_le_one le_rfl
  have h : ∀ᵐ ω ∂(pathLaw 1), (∫ u in (0 : ℝ)..T,
      ((1 : ℝ) * (stateAt (constPolicy false) (1, 0) ω u).1 +
        0 * (stateAt (constPolicy false) (1, 0) ω u).2)) = T := by
    filter_upwards [ae_arrival rfl] with ω hs
    simp [stateAt, stateAfter_idle hs]
  rw [expectedCost, integral_congr_ae h]
  simp

lemma averageCost_idle : averageCost 1 1 0 (constPolicy false) (1, 0) = 1 := by
  have h : (fun T : ℝ => ((expectedCost 1 1 0 (constPolicy false) (1, 0) T / T : ℝ) : EReal))
      =ᶠ[atTop] fun _ => 1 := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [expectedCost_idle, div_self hT.ne', EReal.coe_one]
  rw [averageCost, limsup_congr h, limsup_const]

lemma pathCost_onceBusy {ω : ℕ → ℝ × Bool × ℝ} (h : ∀ n, (ω n).2.1 = true) (hg : Good ω) {T : ℝ}
    (hT : 0 ≤ T) : (∫ u in (0 : ℝ)..T, ((1 : ℝ) * (stateAt onceBusy (1, 0) ω u).1 +
        0 * (stateAt onceBusy (1, 0) ω u).2)) = 2 * T - min (ω 0).1 T := by
  have hpos := hg.pos 0
  have hE1 : eventTime ω 1 = (ω 0).1 := by simp [eventTime]
  have hf : ∀ u ∈ uIcc (0 : ℝ) T, ((1 : ℝ) * (stateAt onceBusy (1, 0) ω u).1 +
        0 * (stateAt onceBusy (1, 0) ω u).2) = 2 - (Iio (ω 0).1).indicator (fun _ => (1 : ℝ)) u := by
    intro u hu
    rw [uIcc_of_le hT] at hu
    obtain ⟨n, hn⟩ := hg.exists_interval hu.1
    rw [hg.stateAt_eq _ _ hn]
    rcases n with _ | n
    · have : u ∈ Iio (ω 0).1 := by rw [← hE1]; exact hn.2
      rw [indicator_of_mem this]
      norm_num [stateAfter]
    · have : u ∉ Iio (ω 0).1 := by
        rw [← hE1, mem_Iio, not_lt]
        exact (hg.strictMono.monotone (by omega)).trans hn.1
      rw [indicator_of_notMem this, stateAfter_onceBusy h]
      norm_num
  have hi : IntegrableOn ((Iio (ω 0).1).indicator (fun _ => (1 : ℝ))) (Ioc 0 T) :=
    (integrableOn_const (by simp)).indicator measurableSet_Iio
  have hv : volume.real (Ioc 0 T ∩ Iio (ω 0).1) = min (ω 0).1 T := by
    rcases lt_or_ge T (ω 0).1 with hlt | hge
    · have : Ioc 0 T ∩ Iio (ω 0).1 = Ioc 0 T :=
        inter_eq_left.2 fun u hu => hu.2.trans_lt hlt
      rw [this, min_eq_right hlt.le, Real.volume_real_Ioc_of_le hT, sub_zero]
    · have : Ioc 0 T ∩ Iio (ω 0).1 = Ioo 0 (ω 0).1 := by
        ext u
        simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        exact ⟨fun hu => ⟨hu.1.1, hu.2⟩, fun hu => ⟨⟨hu.1, hu.2.le.trans hge⟩, hu.2⟩⟩
      rw [this, min_eq_left hge, Real.volume_real_Ioo_of_le hpos.le, sub_zero]
  rw [intervalIntegral.integral_congr hf, intervalIntegral.integral_sub (by simp)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hi), intervalIntegral.integral_const,
    intervalIntegral.integral_of_le hT, setIntegral_indicator measurableSet_Iio, setIntegral_const,
    hv, smul_eq_mul, smul_eq_mul]
  ring

lemma le_expectedCost_onceBusy {T : ℝ} (hT : 0 ≤ T) :
    2 * T - 1 ≤ expectedCost 1 1 0 onceBusy (1, 0) T := by
  have := pathLaw_prob zero_le_one le_rfl
  have h : ∀ᵐ ω ∂(pathLaw 1), (∫ u in (0 : ℝ)..T,
      ((1 : ℝ) * (stateAt onceBusy (1, 0) ω u).1 +
        0 * (stateAt onceBusy (1, 0) ω u).2)) = 2 * T - min (ω 0).1 T := by
    filter_upwards [ae_arrival rfl, ae_good zero_le_one le_rfl] with ω hs hg
    exact pathCost_onceBusy hs hg hT
  have hm : Measurable fun ω : ℕ → ℝ × Bool × ℝ => min (ω 0).1 T := by fun_prop
  have hnn : 0 ≤ᵐ[pathLaw 1] fun ω => min (ω 0).1 T := by
    filter_upwards [ae_gap_pos zero_le_one le_rfl] with ω hω
    exact le_min (hω 0).le hT
  have hint : Integrable (fun ω : ℕ → ℝ × Bool × ℝ => min (ω 0).1 T) (pathLaw 1) := by
    refine Integrable.of_bound hm.aestronglyMeasurable T ?_
    filter_upwards [hnn] with ω hω
    rw [Real.norm_of_nonneg hω]
    exact min_le_right _ _
  have hle : ∫ ω, min (ω 0).1 T ∂(pathLaw 1) ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one, ← lintegral_gap_exp,
      ← lintegral_gap zero_le_one le_rfl 0 ENNReal.measurable_ofReal]
    exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  rw [expectedCost, integral_congr_ae h, integral_sub (integrable_const _) hint, integral_const]
  simp only [probReal_univ, one_smul]
  linarith

lemma two_le_averageCost_onceBusy : 2 ≤ averageCost 1 1 0 onceBusy (1, 0) := by
  have hlim : Tendsto (fun T : ℝ => ((2 - 1 / T : ℝ) : EReal)) atTop (𝓝 ((2 : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto 2).comp ?_
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have h2 : ((2 : ℝ) : EReal) = 2 := rfl
  rw [← h2, ← hlim.limsup_eq, averageCost]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [EReal.coe_le_coe_iff, le_div_iff₀ hT, sub_mul, one_div, inv_mul_cancel₀ hT.ne']
  exact le_expectedCost_onceBusy hT.le

/-- At load one, being busy once costs at least one full unit more of long-run average cost than never being
busy. -/
lemma not_minimizesFrom_onceBusy : ¬ MinimizesFrom 1 1 0 onceBusy (1, 0) := by
  intro h
  have h1 := two_le_averageCost_onceBusy.trans (h (constPolicy false))
  rw [averageCost_idle] at h1
  exact absurd h1 (by norm_num)

end OptimalSwitchingCurveForTwoQueuePolling
