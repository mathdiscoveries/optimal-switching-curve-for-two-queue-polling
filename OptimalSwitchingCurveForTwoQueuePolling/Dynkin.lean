/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Value
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A Dynkin inequality for the process in continuous time

Let `0 ≤ p ≤ 1` and `T ≥ 0`, and start from a possible state. Suppose that a measurable function of
the state before an event and of the flag and the coin of the event is, on every path, a lower bound
for `F` after the event. Suppose that at every possible state its mean over flag and coin is
`F + G`. Then the expected value of `F` at time `T` is at least its value at time `0` plus the
expected integral of `G` up to time `T`. The three functions may grow exponentially in the
population with a base below two, because the number of events up to time `T` has thin tails.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

/-! ### Integrals over the exponential law -/

lemma expMeasure_eq : expMeasure 1 =
    (volume.restrict (Ioi (0 : ℝ))).withDensity fun x => ENNReal.ofReal (Real.exp (-x)) := by
  refine Measure.ext fun s hs => ?_
  have h := lintegral_exp_law (f := s.indicator 1) (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs] at h
  rw [h, withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s <;> simp [hx]

lemma integral_exp_law (f : ℝ → ℝ) :
    ∫ x, f x ∂(expMeasure 1) = ∫ x in Ioi 0, Real.exp (-x) * f x := by
  rw [expMeasure_eq, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma integral_exp_piece (r : ℝ) (hr : 0 ≤ r) :
    ∫ x in Ioi 0, Real.exp (-x) * min r x = 1 - Real.exp (-r) := by
  have e1 : ∫ x in Ioc 0 r, Real.exp (-x) * min r x = 1 - (r + 1) * Real.exp (-r) := by
    rw [setIntegral_congr_fun (g := fun x => x * Real.exp (-x)) measurableSet_Ioc
      (fun x hx => by simp only [min_eq_right hx.2]; ring), ← intervalIntegral.integral_of_le hr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -((x + 1) * Real.exp (-x)))
        (fun x _ => ?_) (by apply Continuous.intervalIntegrable; fun_prop)]
    · simp; ring
    · have a := ((hasDerivAt_id x).add_const 1).mul ((hasDerivAt_neg x).exp)
      refine (a.neg.congr_deriv ?_)
      simp only [id]
      ring
  have e2 : ∫ x in Ioi r, Real.exp (-x) * min r x = r * Real.exp (-r) := by
    rw [setIntegral_congr_fun (g := fun x => r * Real.exp (-x)) measurableSet_Ioi
      (fun x hx => by simp only [min_eq_left (le_of_lt (mem_Ioi.1 hx))]; ring), integral_const_mul,
      integral_exp_neg_Ioi]
  have i1 : IntegrableOn (fun x => Real.exp (-x) * min r x) (Ioc 0 r) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have i2 : IntegrableOn (fun x => Real.exp (-x) * min r x) (Ioi r) := by
    refine IntegrableOn.congr_fun (f := fun x => r * Real.exp (-x))
      ((integrableOn_exp_neg_Ioi r).const_mul r) (fun x hx => ?_) measurableSet_Ioi
    simp only [min_eq_left (le_of_lt (mem_Ioi.1 hx))]; ring
  rw [← Ioc_union_Ioi_eq_Ioi hr, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
    e1, e2]
  ring

lemma integral_exp_step (r : ℝ) (hr : 0 ≤ r) :
    ∫ x in Ioi 0, Real.exp (-x) * (if x ≤ r then (1 : ℝ) else 0) = 1 - Real.exp (-r) := by
  have e : ∀ x : ℝ, Real.exp (-x) * (if x ≤ r then (1 : ℝ) else 0) =
      (Iic r).indicator (fun x => Real.exp (-x)) x := fun x => by
    by_cases h : x ≤ r <;> simp [h]
  simp only [e]
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_comp_neg (fun x => Real.exp x), integral_exp]
  simp

/-- The probability that a gap ends before time `r` is the mean of the gap cut at `r`. -/
lemma gap_balance (r : ℝ) : ∫ x, (if x ≤ r then (1 : ℝ) else 0) ∂(expMeasure 1) =
    ∫ x, (if 0 ≤ r then min r x else 0) ∂(expMeasure 1) := by
  rw [integral_exp_law, integral_exp_law]
  rcases le_or_gt 0 r with h | h
  · simp only [h, ite_true]
    rw [integral_exp_step r h, integral_exp_piece r h]
  · simp only [not_le.2 h, ite_false, mul_zero]
    rw [setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun x (hx : 0 < x) => by
      simp only [show ¬ x ≤ r by linarith, ite_false, mul_zero]]

/-! ### Integration over the next event -/

/-- The law of the type and the coin of an event. -/
noncomputable def markLaw (p : ℝ) : Measure (Bool × ℝ) :=
  (flagLaw p).prod (volume.restrict (Icc (0 : ℝ) 1))

lemma markLaw_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (markLaw p) := by
  have := flagLaw_prob h0 h1
  rw [markLaw]; infer_instance

lemma integral_next {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ)
    {f : (ℕ → ℝ × Bool × ℝ) → (ℝ × Bool × ℝ) → ℝ} (hf : Measurable (Function.uncurry f))
    (hd : DependsBefore n f) (hi : Integrable (fun ω => f ω (ω n)) (pathLaw p)) :
    ∫ ω, f ω (ω n) ∂(pathLaw p) = ∫ ω, ∫ e, f ω e ∂(eventLaw p) ∂(pathLaw p) := by
  have := eventLaw_prob h0 h1
  have := pathLaw_prob h0 h1
  have hm : Measurable fun ω : ℕ → ℝ × Bool × ℝ => f ω (ω n) :=
    hf.comp (measurable_id.prodMk (measurable_pi_apply n))
  have hi2 : Integrable (Function.uncurry f) ((pathLaw p).prod (eventLaw p)) := by
    rw [← map_update h0 h1 n, integrable_map_measure hm.aestronglyMeasurable
      (measurable_update n).aemeasurable] at hi
    refine hi.congr (Eventually.of_forall fun z => ?_)
    simp only [Function.comp, Function.update_self, hd.update, Function.uncurry]
  conv_lhs => rw [← map_update h0 h1 n]
  rw [integral_map (measurable_update n).aemeasurable hm.aestronglyMeasurable]
  simp only [Function.update_self, hd.update]
  exact integral_prod _ hi2

/-! ### Sums of integrable functions -/

lemma sum_integral {μ : Measure (ℕ → ℝ × Bool × ℝ)} {f : ℕ → (ℕ → ℝ × Bool × ℝ) → ℝ}
    {g : (ℕ → ℝ × Bool × ℝ) → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hs : Summable fun n => ∫ ω, ‖f n ω‖ ∂μ) (hg : ∀ᵐ ω ∂μ, HasSum (fun n => f n ω) (g ω)) :
    Integrable g μ ∧ HasSum (fun n => ∫ ω, f n ω ∂μ) (∫ ω, g ω ∂μ) := by
  have h := hasSum_integral_of_summable_integral_norm hf hs
  have e : ∫ ω, ∑' n, f n ω ∂μ = ∫ ω, g ω ∂μ :=
    integral_congr_ae (hg.mono fun ω hω => hω.tsum_eq)
  rw [e] at h
  refine ⟨⟨?_, ?_⟩, h⟩
  · refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun N ω => ∑ n ∈ Finset.range N, f n ω)
      (fun N => (integrable_finsetSum _ fun n _ => hf n).aestronglyMeasurable) ?_
    filter_upwards [hg] with ω hω using hω.tendsto_sum_nat
  · have hle : ∫⁻ ω, ‖g ω‖ₑ ∂μ ≤ ∑' n, ∫⁻ ω, ‖f n ω‖ₑ ∂μ := by
      rw [← lintegral_tsum fun n => (hf n).aestronglyMeasurable.enorm]
      refine lintegral_mono_ae (hg.mono fun ω hω => ?_)
      rw [← hω.tsum_eq]
      exact enorm_tsum_le_tsum_enorm
    refine hle.trans_lt ?_
    have e2 : ∀ n, ∫⁻ ω, ‖f n ω‖ₑ ∂μ = ENNReal.ofReal (∫ ω, ‖f n ω‖ ∂μ) := fun n =>
      (ofReal_integral_norm_eq_lintegral_enorm (hf n)).symm
    simp only [e2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun ω => norm_nonneg _) hs]
    exact ENNReal.ofReal_lt_top

/-- A function that is bounded and vanishes unless `n` events occur by time `T`. -/
lemma dominated {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (T : ℝ) {B : ℝ} (hB : 0 ≤ B)
    {X : (ℕ → ℝ × Bool × ℝ) → ℝ} (hX : Measurable X)
    (h : ∀ᵐ ω ∂(pathLaw p), |X ω| ≤ B * (if eventTime ω n ≤ T then 1 else 0)) :
    Integrable X (pathLaw p) ∧ ∫ ω, ‖X ω‖ ∂(pathLaw p) ≤ B * (Real.exp T * (1 / 2) ^ n) := by
  have := pathLaw_prob h0 h1
  have hs : MeasurableSet {ω : ℕ → ℝ × Bool × ℝ | eventTime ω n ≤ T} :=
    measurableSet_le (measurable_eventTime n) measurable_const
  have hi : Integrable X (pathLaw p) := by
    refine Integrable.of_bound hX.aestronglyMeasurable B (h.mono fun ω hω => ?_)
    rw [Real.norm_eq_abs]
    refine hω.trans ?_
    split_ifs <;> simp [hB]
  refine ⟨hi, ?_⟩
  have hi2 : Integrable (fun ω => B * ({ω : ℕ → ℝ × Bool × ℝ | eventTime ω n ≤ T}.indicator
      (fun _ => (1 : ℝ)) ω)) (pathLaw p) := ((integrable_const 1).indicator hs).const_mul B
  calc _ ≤ ∫ ω, B * ({ω : ℕ → ℝ × Bool × ℝ | eventTime ω n ≤ T}.indicator
          (fun _ => (1 : ℝ)) ω) ∂(pathLaw p) := by
        refine integral_mono_ae hi.norm hi2 (h.mono fun ω hω => ?_)
        refine hω.trans (le_of_eq ?_)
        by_cases h : eventTime ω n ≤ T <;> simp [h]
    _ = B * (pathLaw p).real {ω | eventTime ω n ≤ T} := by
        rw [integral_const_mul, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) (measure_eventTime_le h0 h1 n T)

lemma summable_events {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 2) (c : ℝ) (m : ℕ) :
    Summable fun n : ℕ => c * a ^ (m + n) * (1 / 2) ^ n := by
  have := (summable_geometric_of_lt_one (r := a / 2) (by positivity) (by linarith)).mul_left
    (c * a ^ m)
  refine this.congr fun n => ?_
  rw [pow_add, div_pow, one_div, inv_pow]
  ring

/-! ### The path up to time `T` -/

lemma size_stateAfter_le (π : Policy) (x₀ : ℕ × ℕ) (ω : ℕ → ℝ × Bool × ℝ) (n : ℕ) :
    size (stateAfter π x₀ ω n) ≤ size x₀ + n := by
  have a : ∀ x b, size (arrive x b) ≤ size x + 1 := by
    intro x b
    rw [arrive]; split_ifs <;> simp only [size] <;> omega
  have s : ∀ x, size (serve x) ≤ size x := by
    rintro ⟨i, j⟩
    match i with
    | 0 => simp [serve, size]
    | 1 => simp [serve, size]
    | i + 2 => simp only [serve, size]; omega
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [stateAfter]
    split_ifs
    · exact (a _ _).trans (by omega)
    · exact (s _).trans (by omega)

/-- The part before time `T` of the gap that precedes event `n`, where events are counted from `0`.
During this gap exactly `n` events have occurred. -/
noncomputable def hold (T : ℝ) (ω : ℕ → ℝ × Bool × ℝ) (n : ℕ) : ℝ :=
  min T (eventTime ω (n + 1)) - min T (eventTime ω n)

lemma hasSum_jumps {ω : ℕ → ℝ × Bool × ℝ} (hω : Good ω) {T : ℝ} (hT : 0 ≤ T) (π : Policy)
    (x₀ : ℕ × ℕ) (F : ℕ × ℕ → ℝ) : HasSum (fun n => (F (stateAfter π x₀ ω (n + 1)) -
      F (stateAfter π x₀ ω n)) * (if eventTime ω (n + 1) ≤ T then 1 else 0))
        (F (stateAt π x₀ ω T) - F x₀) := by
  obtain ⟨N, hN⟩ := hω.exists_interval hT
  rw [hω.stateAt_eq π x₀ hN]
  have h1 : ∀ n, eventTime ω (n + 1) ≤ T ↔ n < N := fun n => by
    constructor
    · intro h
      have := hω.strictMono.lt_iff_lt.1 (h.trans_lt hN.2)
      omega
    · intro h
      exact (hω.strictMono.monotone (by omega : n + 1 ≤ N)).trans hN.1
  have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.range N)
    (f := fun n => (F (stateAfter π x₀ ω (n + 1)) -
      F (stateAfter π x₀ ω n)) * (if eventTime ω (n + 1) ≤ T then 1 else 0)) (fun n hn => by
        rw [ite_eq_right (by rw [h1]; simpa using hn), mul_zero])
  convert this using 1
  rw [Finset.sum_congr rfl fun n hn => by
    rw [ite_eq_left ((h1 n).2 (Finset.mem_range.1 hn)), mul_one]]
  exact (Finset.sum_range_sub (fun n => F (stateAfter π x₀ ω n)) N).symm

lemma integrate_path {ω : ℕ → ℝ × Bool × ℝ} (hω : Good ω) {T : ℝ} (hT : 0 ≤ T) (π : Policy)
    (x₀ : ℕ × ℕ) (G : ℕ × ℕ → ℝ) :
    IntervalIntegrable (fun u => G (stateAt π x₀ ω u)) volume 0 T ∧
    HasSum (fun n => G (stateAfter π x₀ ω n) * hold T ω n)
      (∫ u in (0 : ℝ)..T, G (stateAt π x₀ ω u)) := by
  obtain ⟨N, hN⟩ := hω.exists_interval hT
  let c : ℕ → ℝ := fun n => min T (eventTime ω n)
  have c0 : c 0 = 0 := by simp [c, eventTime_zero, hT]
  have cN : c (N + 1) = T := min_eq_left hN.2.le
  have cm : ∀ n, c n ≤ c (n + 1) := fun n =>
    min_le_min_left _ (hω.strictMono.monotone (Nat.le_succ n))
  have eq : ∀ n, EqOn (fun u => G (stateAt π x₀ ω u)) (fun _ => G (stateAfter π x₀ ω n))
      (Ioo (c n) (c (n + 1))) := by
    intro n u hu
    have h2 : eventTime ω n ≤ T := by
      by_contra h
      have a : c n = T := min_eq_left (not_le.1 h).le
      have b : c (n + 1) ≤ T := min_le_left _ _
      linarith [hu.1, hu.2]
    have h3 : c n = eventTime ω n := min_eq_right h2
    have h4 : u < eventTime ω (n + 1) := hu.2.trans_le (min_le_right _ _)
    simp only
    rw [hω.stateAt_eq π x₀ ⟨by rw [← h3]; exact hu.1.le, h4⟩]
  have ii : ∀ n, IntervalIntegrable (fun u => G (stateAt π x₀ ω u)) volume (c n) (c (n + 1)) := by
    intro n
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (cm n)]
    exact (integrableOn_const (by simp)).congr_fun (eq n).symm measurableSet_Ioo
  have val : ∀ n, ∫ u in (c n)..(c (n + 1)), G (stateAt π x₀ ω u) =
      G (stateAfter π x₀ ω n) * hold T ω n := by
    intro n
    rw [intervalIntegral.integral_of_le (cm n), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (eq n), setIntegral_const,
      Real.volume_real_Ioo_of_le (cm n), smul_eq_mul, mul_comm]
    rfl
  constructor
  · have := IntervalIntegrable.trans_iterate (a := c) (n := N + 1) fun k _ => ii k
    rwa [c0, cN] at this
  · have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (s := Finset.range (N + 1))
      (f := fun n => G (stateAfter π x₀ ω n) * hold T ω n) (fun n hn => by
        have hn' : N + 1 ≤ n := by simpa using hn
        have a : T ≤ eventTime ω n := hN.2.le.trans (hω.strictMono.monotone hn')
        have b := a.trans (hω.strictMono.monotone (Nat.le_succ n))
        rw [hold, min_eq_left a, min_eq_left b, sub_self, mul_zero])
    convert this using 1
    rw [← Finset.sum_congr rfl fun n _ => val n,
      intervalIntegral.sum_integral_adjacent_intervals fun k _ => ii k, c0, cN]

/-! ### The inequality -/

section
variable {p a C : ℝ} {F G : ℕ × ℕ → ℝ}

@[fun_prop]
lemma measurable_hold (T : ℝ) (n : ℕ) : Measurable fun ω => hold T ω n := by
  unfold hold; fun_prop

lemma measurable_state (π : Policy) (x₀ : ℕ × ℕ) (n : ℕ) (F : ℕ × ℕ → ℝ) :
    Measurable fun ω => F (stateAfter π x₀ ω n) :=
  (measurable_of_countable F).comp (measurable_stateAfter π x₀ n)

lemma growth_le (ha : 1 ≤ a) (hC : 0 ≤ C) (hF : ∀ x, |F x| ≤ C * a ^ size x) (π : Policy)
    (x₀ : ℕ × ℕ) (ω : ℕ → ℝ × Bool × ℝ) (n : ℕ) :
    |F (stateAfter π x₀ ω n)| ≤ C * a ^ (size x₀ + n) :=
  (hF _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ha (size_stateAfter_le π x₀ ω n)) hC)

lemma hold_abs_le {ω : ℕ → ℝ × Bool × ℝ} (hω : Good ω) (T : ℝ) (n : ℕ) :
    |hold T ω n| ≤ T * (if eventTime ω n ≤ T then 1 else 0) := by
  have h1 := hω.time_nonneg n
  have h2 := hω.strictMono.monotone (Nat.le_succ n)
  have h3 : min T (eventTime ω n) ≤ min T (eventTime ω (n + 1)) := min_le_min_left _ h2
  rw [hold, abs_of_nonneg (by linarith)]
  split_ifs with h
  · rw [min_eq_right h]; linarith [min_le_left T (eventTime ω (n + 1))]
  · rw [min_eq_left (not_le.1 h).le, min_eq_left ((not_le.1 h).le.trans h2)]; simp

/-- The expected integral of a function of the state, as a sum over the events. -/
theorem path_integrable (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 1 ≤ a) (ha2 : a < 2) (hC : 0 ≤ C)
    (hG : ∀ x, |G x| ≤ C * a ^ size x) (π : Policy) (x₀ : ℕ × ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∀ᵐ ω ∂(pathLaw p), IntervalIntegrable (fun u => G (stateAt π x₀ ω u)) volume 0 T) ∧
    (∀ n, Integrable (fun ω => G (stateAfter π x₀ ω n) * hold T ω n) (pathLaw p)) ∧
    Integrable (fun ω => ∫ u in (0 : ℝ)..T, G (stateAt π x₀ ω u)) (pathLaw p) ∧
    HasSum (fun n => ∫ ω, G (stateAfter π x₀ ω n) * hold T ω n ∂(pathLaw p))
      (∫ ω, (∫ u in (0 : ℝ)..T, G (stateAt π x₀ ω u)) ∂(pathLaw p)) := by
  have a0 : 0 ≤ a := by linarith
  have dom := fun n : ℕ => dominated h0 h1 n T (B := C * a ^ (size x₀ + n) * T) (by positivity)
    (X := fun ω => G (stateAfter π x₀ ω n) * hold T ω n)
    ((measurable_state π x₀ n G).mul (measurable_hold T n)) (by
      filter_upwards [ae_good h0 h1] with ω hω
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (growth_le ha hC hG π x₀ ω n) (hold_abs_le hω T n) (abs_nonneg _)
        (by positivity))
  have sm : Summable fun n => ∫ ω, ‖G (stateAfter π x₀ ω n) * hold T ω n‖ ∂(pathLaw p) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (dom n).2) ?_
    refine (summable_events a0 ha2 (C * T * Real.exp T) (size x₀)).congr fun n => ?_
    ring
  refine ⟨(ae_good h0 h1).mono fun ω hω => (integrate_path hω hT π x₀ G).1, fun n => (dom n).1, ?_⟩
  exact sum_integral (fun n => (dom n).1) sm
    ((ae_good h0 h1).mono fun ω hω => (integrate_path hω hT π x₀ G).2)

theorem jump_integrable (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 1 ≤ a) (ha2 : a < 2) (hC : 0 ≤ C)
    (hF : ∀ x, |F x| ≤ C * a ^ size x) (π : Policy) (x₀ : ℕ × ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∀ n, Integrable (fun ω => (F (stateAfter π x₀ ω (n + 1)) - F (stateAfter π x₀ ω n)) *
      (if eventTime ω (n + 1) ≤ T then 1 else 0)) (pathLaw p)) ∧
    Integrable (fun ω => F (stateAt π x₀ ω T) - F x₀) (pathLaw p) ∧
    HasSum (fun n => ∫ ω, (F (stateAfter π x₀ ω (n + 1)) - F (stateAfter π x₀ ω n)) *
      (if eventTime ω (n + 1) ≤ T then 1 else 0) ∂(pathLaw p))
      (∫ ω, (F (stateAt π x₀ ω T) - F x₀) ∂(pathLaw p)) := by
  have a0 : 0 ≤ a := by linarith
  have dom := fun n : ℕ => dominated h0 h1 (n + 1) T (B := 2 * C * a ^ (size x₀ + (n + 1)))
    (by positivity) (X := fun ω => (F (stateAfter π x₀ ω (n + 1)) - F (stateAfter π x₀ ω n)) *
      (if eventTime ω (n + 1) ≤ T then 1 else 0))
    (((measurable_state π x₀ (n + 1) F).sub (measurable_state π x₀ n F)).mul
      (Measurable.ite (measurableSet_le (measurable_eventTime (n + 1)) measurable_const)
        measurable_const measurable_const)) (Eventually.of_forall fun ω => by
      have b1 := growth_le ha hC hF π x₀ ω (n + 1)
      have b2 := growth_le ha hC hF π x₀ ω n
      have b3 : C * a ^ (size x₀ + n) ≤ C * a ^ (size x₀ + (n + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) hC
      have b4 := abs_sub (F (stateAfter π x₀ ω (n + 1))) (F (stateAfter π x₀ ω n))
      split_ifs
      · rw [mul_one, mul_one]; linarith
      · simp)
  have sm : Summable fun n => ∫ ω, ‖(F (stateAfter π x₀ ω (n + 1)) - F (stateAfter π x₀ ω n)) *
      (if eventTime ω (n + 1) ≤ T then 1 else 0)‖ ∂(pathLaw p) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (dom n).2) ?_
    have := (summable_nat_add_iff 1).2 (summable_events a0 ha2 (2 * C * Real.exp T) (size x₀))
    refine this.congr fun n => ?_
    ring
  exact ⟨fun n => (dom n).1, sum_integral (fun n => (dom n).1) sm
    ((ae_good h0 h1).mono fun ω hω => hasSum_jumps hω hT π x₀ F)⟩

lemma hold_eq {ω : ℕ → ℝ × Bool × ℝ} (hω : Good ω) (T : ℝ) (n : ℕ) :
    hold T ω n = if 0 ≤ T - eventTime ω n then min (T - eventTime ω n) (ω n).1 else 0 := by
  have h2 := hω.pos n
  rw [hold, eventTime_succ]
  split_ifs with h
  · rw [min_eq_right (by linarith : eventTime ω n ≤ T), ← min_sub_sub_right, add_sub_cancel_left]
  · rw [min_eq_left (by linarith), min_eq_left (by linarith), sub_self]

lemma eventTime_depends (n : ℕ) : DependsBefore n fun ω => eventTime ω n := by
  intro ω ω' h
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

/-- The contribution of event `n` to the mean of the time integral of `G`, as a mean over the
marks of that event. -/
lemma step_balance_eq (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 1 ≤ a) (ha2 : a < 2) (hC : 0 ≤ C)
    (hF : ∀ x, |F x| ≤ C * a ^ size x) (hG : ∀ x, |G x| ≤ C * a ^ size x)
    {Ψ : ℕ × ℕ → Bool × ℝ → ℝ} (hm : ∀ x, Measurable (Ψ x))
    (hb : ∀ x e, |Ψ x e| ≤ C * a ^ (size x + 1)) (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀)
    (hd : ∀ x, IsState x → ∫ e, Ψ x e ∂(markLaw p) = F x + G x)
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    Integrable (fun ω => (if eventTime ω (n + 1) ≤ T then (1 : ℝ) else 0) *
      (Ψ (stateAfter π x₀ ω n) (ω n).2 - F (stateAfter π x₀ ω n))) (pathLaw p) ∧
    ∫ ω, G (stateAfter π x₀ ω n) * hold T ω n ∂(pathLaw p) =
      ∫ ω, (if eventTime ω (n + 1) ≤ T then (1 : ℝ) else 0) *
        (Ψ (stateAfter π x₀ ω n) (ω n).2 - F (stateAfter π x₀ ω n)) ∂(pathLaw p) := by
  have := pathLaw_prob h0 h1
  have := eventLaw_prob h0 h1
  have := markLaw_prob h0 h1
  have a0 : 0 ≤ a := by linarith
  have mst := measurable_stateAfter π x₀ n
  let f : (ℕ → ℝ × Bool × ℝ) → (ℝ × Bool × ℝ) → ℝ := fun ω e =>
    (if e.1 ≤ T - eventTime ω n then (1 : ℝ) else 0) *
      (Ψ (stateAfter π x₀ ω n) e.2 - F (stateAfter π x₀ ω n))
  let g : (ℕ → ℝ × Bool × ℝ) → (ℝ × Bool × ℝ) → ℝ := fun ω e =>
    G (stateAfter π x₀ ω n) *
      (if 0 ≤ T - eventTime ω n then min (T - eventTime ω n) e.1 else 0)
  have hΨ : Measurable fun z : (ℕ → ℝ × Bool × ℝ) × (ℝ × Bool × ℝ) =>
      Ψ (stateAfter π x₀ z.1 n) z.2.2 :=
    measurable_choose (X := fun z : (ℕ → ℝ × Bool × ℝ) × (ℝ × Bool × ℝ) =>
      stateAfter π x₀ z.1 n) (mst.comp measurable_fst)
      (G := fun x (z : (ℕ → ℝ × Bool × ℝ) × (ℝ × Bool × ℝ)) => Ψ x z.2.2)
      (fun x => (hm x).comp (by fun_prop))
  have mT : Measurable fun z : (ℕ → ℝ × Bool × ℝ) × (ℝ × Bool × ℝ) => T - eventTime z.1 n := by
    fun_prop
  have mf : Measurable (Function.uncurry f) :=
    (Measurable.ite (measurableSet_le (by fun_prop) mT) measurable_const measurable_const).mul
      (hΨ.sub ((measurable_state π x₀ n F).comp measurable_fst))
  have mg : Measurable (Function.uncurry g) :=
    ((measurable_state π x₀ n G).comp measurable_fst).mul
      (Measurable.ite (measurableSet_le measurable_const mT) (mT.min (by fun_prop))
        measurable_const)
  have df : DependsBefore n f := fun ω ω' h => by
    have e1 := stateAfter_depends π x₀ n ω ω' h
    have e2 := eventTime_depends n ω ω' h
    dsimp only at e1 e2
    simp only [f, e1, e2]
  have dg : DependsBefore n g := fun ω ω' h => by
    have e1 := stateAfter_depends π x₀ n ω ω' h
    have e2 := eventTime_depends n ω ω' h
    dsimp only at e1 e2
    simp only [g, e1, e2]
  have time : ∀ ω : ℕ → ℝ × Bool × ℝ, (ω n).1 ≤ T - eventTime ω n ↔ eventTime ω (n + 1) ≤ T :=
    fun ω => by rw [eventTime_succ]; constructor <;> intro h <;> linarith
  have if' : Integrable (fun ω => f ω (ω n)) (pathLaw p) :=
    (dominated h0 h1 (n + 1) T (B := 2 * (C * a ^ (size x₀ + n + 1))) (by positivity)
      (X := fun ω => f ω (ω n)) (mf.comp (measurable_id.prodMk (measurable_pi_apply n)))
      (Eventually.of_forall fun ω => by
        have b1 := hb (stateAfter π x₀ ω n) (ω n).2
        have b2 := growth_le ha hC hF π x₀ ω n
        have b3 : C * a ^ (size x₀ + n) ≤ C * a ^ (size x₀ + n + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) hC
        have b5 : C * a ^ (size (stateAfter π x₀ ω n) + 1) ≤ C * a ^ (size x₀ + n + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha
            (by have := size_stateAfter_le π x₀ ω n; omega)) hC
        have b4 := abs_sub (Ψ (stateAfter π x₀ ω n) (ω n).2) (F (stateAfter π x₀ ω n))
        simp only [f, time]
        split_ifs
        · rw [mul_one, one_mul]; linarith
        · simp)).1
  have ig0 := (path_integrable h0 h1 ha ha2 hC hG π x₀ hT).2.1 n
  have eg : (fun ω => G (stateAfter π x₀ ω n) * hold T ω n) =ᵐ[pathLaw p] fun ω => g ω (ω n) := by
    filter_upwards [ae_good h0 h1] with ω hω
    simp only [g, hold_eq hω]
  have ig : Integrable (fun ω => g ω (ω n)) (pathLaw p) := ig0.congr eg
  have inner : ∀ ω, ∫ e, g ω e ∂(eventLaw p) = ∫ e, f ω e ∂(eventLaw p) := by
    intro ω
    have hst := isState_stateAfter π hx ω n
    have iΨ : Integrable (Ψ (stateAfter π x₀ ω n)) (markLaw p) :=
      Integrable.of_bound (hm _).aestronglyMeasurable _ (Eventually.of_forall fun e => hb _ e)
    have ef : ∫ e, f ω e ∂(eventLaw p) = (∫ x, (if x ≤ T - eventTime ω n then (1 : ℝ) else 0)
        ∂(expMeasure 1)) * G (stateAfter π x₀ ω n) := by
      have := integral_prod_mul (μ := expMeasure 1) (ν := markLaw p)
        (fun x : ℝ => if x ≤ T - eventTime ω n then (1 : ℝ) else 0)
        (fun e => Ψ (stateAfter π x₀ ω n) e - F (stateAfter π x₀ ω n))
      rw [integral_sub iΨ (integrable_const _), hd _ hst, integral_const, probReal_univ, one_smul,
        add_sub_cancel_left] at this
      exact this
    have eg : ∫ e, g ω e ∂(eventLaw p) = G (stateAfter π x₀ ω n) *
        ∫ x, (if 0 ≤ T - eventTime ω n then min (T - eventTime ω n) x else 0) ∂(expMeasure 1) := by
      have := integral_prod_mul (μ := expMeasure 1) (ν := markLaw p)
        (fun x : ℝ => G (stateAfter π x₀ ω n) *
          (if 0 ≤ T - eventTime ω n then min (T - eventTime ω n) x else 0)) (fun _ => (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, one_smul, integral_const_mul] at this
      rw [← this, ← integral_const_mul]
      rfl
    rw [ef, eg, gap_balance, mul_comm]
  have ef' : (fun ω => f ω (ω n)) = fun ω => (if eventTime ω (n + 1) ≤ T then (1 : ℝ) else 0) *
      (Ψ (stateAfter π x₀ ω n) (ω n).2 - F (stateAfter π x₀ ω n)) := by
    funext ω
    simp only [f, time]
  rw [← ef']
  refine ⟨if', ?_⟩
  calc _ = ∫ ω, g ω (ω n) ∂(pathLaw p) := integral_congr_ae eg
    _ = ∫ ω, f ω (ω n) ∂(pathLaw p) := by
      rw [integral_next h0 h1 n mg dg ig, integral_next h0 h1 n mf df if']
      simp only [inner]

/-- The contribution of event `n` if `Ψ` is a lower bound for `F` after the event. -/
lemma step_balance (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 1 ≤ a) (ha2 : a < 2) (hC : 0 ≤ C)
    (hF : ∀ x, |F x| ≤ C * a ^ size x) (hG : ∀ x, |G x| ≤ C * a ^ size x)
    {Ψ : ℕ × ℕ → Bool × ℝ → ℝ} (hm : ∀ x, Measurable (Ψ x))
    (hb : ∀ x e, |Ψ x e| ≤ C * a ^ (size x + 1)) (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀)
    (hd : ∀ x, IsState x → ∫ e, Ψ x e ∂(markLaw p) = F x + G x)
    (hle : ∀ ω n, Ψ (stateAfter π x₀ ω n) (ω n).2 ≤ F (stateAfter π x₀ ω (n + 1)))
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    ∫ ω, G (stateAfter π x₀ ω n) * hold T ω n ∂(pathLaw p) ≤
      ∫ ω, (F (stateAfter π x₀ ω (n + 1)) - F (stateAfter π x₀ ω n)) *
        (if eventTime ω (n + 1) ≤ T then 1 else 0) ∂(pathLaw p) := by
  obtain ⟨i, e⟩ := step_balance_eq h0 h1 ha ha2 hC hF hG hm hb π hx hd hT n
  rw [e]
  refine integral_mono i ((jump_integrable h0 h1 ha ha2 hC hF π x₀ hT).1 n) fun ω => ?_
  have := hle ω n
  dsimp only
  split_ifs
  · linarith
  · simp

/-- **The Dynkin inequality.** The function `Ψ x (flag, coin)` is a lower bound for `F` after one
event from the state `x`, and its mean is `F x + G x`. -/
theorem dynkin (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 1 ≤ a) (ha2 : a < 2) (hC : 0 ≤ C)
    (hF : ∀ x, |F x| ≤ C * a ^ size x) (hG : ∀ x, |G x| ≤ C * a ^ size x)
    {Ψ : ℕ × ℕ → Bool × ℝ → ℝ} (hm : ∀ x, Measurable (Ψ x))
    (hb : ∀ x e, |Ψ x e| ≤ C * a ^ (size x + 1)) (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀)
    (hd : ∀ x, IsState x → ∫ e, Ψ x e ∂(markLaw p) = F x + G x)
    (hle : ∀ ω n, Ψ (stateAfter π x₀ ω n) (ω n).2 ≤ F (stateAfter π x₀ ω (n + 1)))
    {T : ℝ} (hT : 0 ≤ T) :
    F x₀ + ∫ ω, (∫ u in (0 : ℝ)..T, G (stateAt π x₀ ω u)) ∂(pathLaw p) ≤
      ∫ ω, F (stateAt π x₀ ω T) ∂(pathLaw p) := by
  have := pathLaw_prob h0 h1
  obtain ⟨_, iF, sF⟩ := jump_integrable h0 h1 ha ha2 hC hF π x₀ hT
  obtain ⟨_, _, _, sG⟩ := path_integrable h0 h1 ha ha2 hC hG π x₀ hT
  have := hasSum_le (step_balance h0 h1 ha ha2 hC hF hG hm hb π hx hd hle hT) sG sF
  have iF2 : Integrable (fun ω => F (stateAt π x₀ ω T)) (pathLaw p) := by
    refine (iF.add (integrable_const (F x₀))).congr (Eventually.of_forall fun ω => ?_)
    simp
  rw [integral_sub iF2 (integrable_const _), integral_const, probReal_univ, one_smul] at this
  linarith

lemma end_integrable (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 1 ≤ a) (ha2 : a < 2) (hC : 0 ≤ C)
    (hF : ∀ x, |F x| ≤ C * a ^ size x) (π : Policy) (x₀ : ℕ × ℕ) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun ω => F (stateAt π x₀ ω T)) (pathLaw p) := by
  have := pathLaw_prob h0 h1
  refine ((jump_integrable h0 h1 ha ha2 hC hF π x₀ hT).2.1.add (integrable_const (F x₀))).congr
    (Eventually.of_forall fun ω => ?_)
  simp

end

end OptimalSwitchingCurveForTwoQueuePolling
