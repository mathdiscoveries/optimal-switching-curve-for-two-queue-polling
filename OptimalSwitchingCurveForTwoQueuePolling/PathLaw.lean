/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Defs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

/-!
# The law of the events and the time integral of the cost

For `0 ≤ p ≤ 1`, `eventLaw p` and `pathLaw p` are probability measures. A gap has mean one.
Almost surely the event epochs increase to infinity and the cost until the system empties is
a sum over the intervals between events.
-/

public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

/-! ### The exponential law -/

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

lemma lintegral_exp_law {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(expMeasure 1) = ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp (-x)) * f x := by
  have hm : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm hf,
    ← lintegral_indicator measurableSet_Ioi]
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · simp [gammaPDF_of_neg h, h.le]
  · have := exponentialPDF_of_nonneg (r := 1) h.le
    rw [exponentialPDF, exponentialPDFReal] at this
    simp only [Pi.mul_apply, indicator_of_mem (mem_Ioi.2 h)]
    rw [gammaPDF, this]
    simp

lemma gamma_two : Real.Gamma 2 = 1 := by norm_num

lemma lintegral_gap_exp : ∫⁻ x, ENNReal.ofReal x ∂(expMeasure 1) = 1 := by
  rw [lintegral_exp_law ENNReal.measurable_ofReal]
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) two_pos one_pos
  have hint : IntegrableOn (fun t : ℝ => t ^ ((2 : ℝ) - 1) * Real.exp (-(1 * t))) (Ioi 0) :=
    .of_integral_ne_zero (by rw [key]; norm_num [gamma_two])
  have h := ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => by
      simp only [Pi.zero_apply]; positivity))
  rw [key] at h
  norm_num [gamma_two] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

lemma lintegral_exp_neg_gap :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-x)) ∂(expMeasure 1) = ENNReal.ofReal (1 / 2) := by
  rw [lintegral_exp_law (by fun_prop)]
  have key := integral_exp_mul_Ioi (a := -2) (by norm_num) 0
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-2 * t)) (Ioi 0) :=
    .of_integral_ne_zero (by rw [key]; norm_num)
  have h := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t => by
      simp only [Pi.zero_apply]; positivity)
  rw [key] at h
  norm_num at h ⊢
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf

lemma expMeasure_Iic_zero : expMeasure 1 (Iic 0) = 0 := by
  have h := lintegral_exp_law (f := (Iic (0 : ℝ)).indicator 1)
    (measurable_one.indicator measurableSet_Iic)
  rw [lintegral_indicator_one measurableSet_Iic] at h
  rw [h, setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi]
  · simp
  · intro t (ht : 0 < t)
    simp [ht]

/-! ### The law of one event and of the sequence -/

/-- The law of the type of an event. -/
@[expose] noncomputable def flagLaw (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

lemma flagLaw_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (flagLaw p) := by
  constructor
  simp only [flagLaw, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  norm_num

instance coinLaw_prob : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

lemma eventLaw_eq (p : ℝ) :
    eventLaw p = (expMeasure 1).prod ((flagLaw p).prod (volume.restrict (Icc (0 : ℝ) 1))) := rfl

lemma eventLaw_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (eventLaw p) := by
  have := flagLaw_prob h0 h1
  rw [eventLaw_eq]
  infer_instance

lemma pathLaw_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (pathLaw p) := by
  have := eventLaw_prob h0 h1
  rw [pathLaw]
  infer_instance

lemma lintegral_eval {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) {f : ℝ × Bool × ℝ → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ ω, f (ω n) ∂(pathLaw p) = ∫⁻ e, f e ∂(eventLaw p) := by
  have := eventLaw_prob h0 h1
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => eventLaw p) n).lintegral_comp hf

lemma lintegral_gap {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ ω, f (ω n).1 ∂(pathLaw p) = ∫⁻ x, f x ∂(expMeasure 1) := by
  have := flagLaw_prob h0 h1
  rw [lintegral_eval h0 h1 n (f := fun e => f e.1) (by fun_prop), eventLaw_eq]
  exact (measurePreserving_fst (μ := expMeasure 1)
    (ν := (flagLaw p).prod (volume.restrict (Icc (0 : ℝ) 1)))).lintegral_comp hf

/-- An event of the sequence satisfies almost surely what one event satisfies almost surely. -/
lemma ae_eval {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {q : ℝ × Bool × ℝ → Prop}
    (hq : ∀ᵐ e ∂(eventLaw p), q e) : ∀ᵐ ω ∂(pathLaw p), ∀ n, q (ω n) := by
  have := eventLaw_prob h0 h1
  rw [ae_all_iff]
  intro n
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => eventLaw p) n).quasiMeasurePreserving.ae hq

lemma ae_gap_pos {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : ∀ᵐ ω ∂(pathLaw p), ∀ n, 0 < (ω n).1 := by
  have := flagLaw_prob h0 h1
  refine ae_eval h0 h1 (q := fun e => 0 < e.1) ?_
  rw [eventLaw_eq]
  refine (measurePreserving_fst (μ := expMeasure 1)
    (ν := (flagLaw p).prod (volume.restrict (Icc (0 : ℝ) 1)))).quasiMeasurePreserving.ae
    (p := fun x => 0 < x) ?_
  rw [ae_iff]
  simpa [Iic] using expMeasure_Iic_zero

/-- The type of every event, almost surely, is one that has positive probability. -/
lemma ae_flag {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {b : Bool} (hb : flagLaw p {b} = 0) :
    ∀ᵐ ω ∂(pathLaw p), ∀ n, (ω n).2.1 ≠ b := by
  have := flagLaw_prob h0 h1
  refine ae_eval h0 h1 (q := fun e => e.2.1 ≠ b) ?_
  rw [eventLaw_eq]
  refine (measurePreserving_snd (μ := expMeasure 1)
    (ν := (flagLaw p).prod (volume.restrict (Icc (0 : ℝ) 1)))).quasiMeasurePreserving.ae
    (p := fun x => x.1 ≠ b) ?_
  refine (measurePreserving_fst (μ := flagLaw p)
    (ν := volume.restrict (Icc (0 : ℝ) 1))).quasiMeasurePreserving.ae (p := fun x => x ≠ b) ?_
  rw [ae_iff]
  simpa using hb

lemma flagLaw_true (p : ℝ) : flagLaw p {true} = ENNReal.ofReal p := by simp [flagLaw]

lemma flagLaw_false (p : ℝ) : flagLaw p {false} = ENNReal.ofReal (1 - p) := by simp [flagLaw]

lemma ae_service {ω₀ : ℝ} (h : ω₀ = 0) : ∀ᵐ ω ∂(pathLaw ω₀), ∀ n, (ω n).2.1 = false := by
  subst h
  filter_upwards [ae_flag le_rfl zero_le_one (b := true) (by simp [flagLaw_true])] with ω hω n
  simpa using hω n

lemma ae_arrival {ω₀ : ℝ} (h : ω₀ = 1) : ∀ᵐ ω ∂(pathLaw ω₀), ∀ n, (ω n).2.1 = true := by
  subst h
  filter_upwards [ae_flag zero_le_one le_rfl (b := false) (by simp [flagLaw_false])] with ω hω n
  simpa using hω n

/-! ### The event epochs -/

lemma eventTime_zero (ω : ℕ → ℝ × Bool × ℝ) : eventTime ω 0 = 0 := by simp [eventTime]

lemma eventTime_succ (ω : ℕ → ℝ × Bool × ℝ) (n : ℕ) :
    eventTime ω (n + 1) = eventTime ω n + (ω n).1 := by simp [eventTime, Finset.sum_range_succ]

@[fun_prop]
lemma measurable_eventTime (n : ℕ) : Measurable fun ω => eventTime ω n := by
  unfold eventTime; fun_prop

lemma lintegral_exp_neg_eventTime {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-eventTime ω n)) ∂(pathLaw p) =
      ENNReal.ofReal ((1 / 2) ^ n) := by
  have := eventLaw_prob h0 h1
  have hX : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ × Bool × ℝ) =>
      ENNReal.ofReal (Real.exp (-(ω i).1))) (pathLaw p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => eventLaw p)
      (X := fun _ e => ENNReal.ofReal (Real.exp (-e.1))) (fun _ => by fun_prop)
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _ hX
    (fun _ => by fun_prop)
  have h2 : ∀ i : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(ω i).1)) ∂(pathLaw p) =
      ENNReal.ofReal (1 / 2) := fun i => by
    rw [lintegral_gap h0 h1 i (f := fun x => ENNReal.ofReal (Real.exp (-x))) (by fun_prop),
      lintegral_exp_neg_gap]
  simp only [h2, Finset.prod_const, Finset.card_range] at h
  rw [ENNReal.ofReal_pow (by norm_num), ← h]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  simp [eventTime]

/-- The probability that at least `n` events occur by time `T` decays geometrically. -/
lemma measure_eventTime_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (T : ℝ) :
    pathLaw p {ω | eventTime ω n ≤ T} ≤ ENNReal.ofReal (Real.exp T * (1 / 2) ^ n) := by
  have hs : MeasurableSet {ω : ℕ → ℝ × Bool × ℝ | eventTime ω n ≤ T} :=
    measurableSet_le (measurable_eventTime n) measurable_const
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← lintegral_exp_neg_eventTime h0 h1 n,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator_one hs]
  refine lintegral_mono fun ω => ?_
  by_cases h : eventTime ω n ≤ T
  · rw [indicator_of_mem (by exact h), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      Pi.one_apply, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
  · rw [indicator_of_notMem (by exact h)]
    exact zero_le

lemma ae_eventTime_unbounded {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∀ᵐ ω ∂(pathLaw p), ∀ M : ℕ, ∃ n, (M : ℝ) < eventTime ω n := by
  rw [ae_all_iff]
  intro M
  rw [ae_iff]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp M * (1 / 2) ^ n)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (Real.exp M)
    simpa using ENNReal.tendsto_ofReal this
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) (zero_le)
  refine le_trans (measure_mono fun ω hω => ?_) (measure_eventTime_le h0 h1 n M)
  simp only [mem_ofPred_eq, not_exists, not_lt] at hω
  exact hω n

/-- The sequences of events with positive gaps and epochs that increase to infinity. -/
structure Good (ω : ℕ → ℝ × Bool × ℝ) : Prop where
  pos : ∀ n, 0 < (ω n).1
  unbounded : ∀ M : ℕ, ∃ n, (M : ℝ) < eventTime ω n

lemma ae_good {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : ∀ᵐ ω ∂(pathLaw p), Good ω := by
  filter_upwards [ae_gap_pos h0 h1, ae_eventTime_unbounded h0 h1] with ω a b using ⟨a, b⟩

namespace Good

variable {ω : ℕ → ℝ × Bool × ℝ}

lemma strictMono (h : Good ω) : StrictMono (eventTime ω) :=
  strictMono_nat_of_lt_succ fun n => by rw [eventTime_succ]; linarith [h.pos n]

lemma time_nonneg (h : Good ω) (n : ℕ) : 0 ≤ eventTime ω n := by
  rw [← eventTime_zero ω]; exact h.strictMono.monotone (Nat.zero_le n)

lemma eventCount_eq (h : Good ω) {n : ℕ} {u : ℝ} (hu : u ∈ Ico (eventTime ω n) (eventTime ω (n + 1))) :
    eventCount ω u = n := by
  have : {m : ℕ | eventTime ω (m + 1) ≤ u} = (Finset.range n : Set ℕ) := by
    ext m
    simp only [mem_ofPred_eq, Finset.coe_range, mem_Iio]
    constructor
    · intro hm
      have := h.strictMono.lt_iff_lt.1 (hm.trans_lt hu.2)
      omega
    · intro hm
      exact (h.strictMono.monotone (by omega : m + 1 ≤ n)).trans hu.1
  rw [eventCount, this, ncard_coe_finset, Finset.card_range]

lemma exists_interval (h : Good ω) {u : ℝ} (hu : 0 ≤ u) :
    ∃ n, u ∈ Ico (eventTime ω n) (eventTime ω (n + 1)) := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt u
  obtain ⟨n, hn⟩ := h.unbounded M
  have hex : ∃ n, u < eventTime ω n := ⟨n, hM.trans hn⟩
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, eventTime_zero] at this
    linarith
  refine ⟨Nat.find hex - 1, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hpos)]
  exact Nat.find_spec hex

lemma stateAt_eq (h : Good ω) (π : Policy) (x₀ : ℕ × ℕ) {n : ℕ} {u : ℝ}
    (hu : u ∈ Ico (eventTime ω n) (eventTime ω (n + 1))) :
    stateAt π x₀ ω u = stateAfter π x₀ ω n := by
  rw [stateAt, h.eventCount_eq hu]

lemma iUnion_Ico (h : Good ω) :
    ⋃ n, Ico (eventTime ω n) (eventTime ω (n + 1)) = Ici 0 := by
  ext u
  simp only [mem_iUnion, mem_Ici]
  exact ⟨fun ⟨n, hn⟩ => (h.time_nonneg n).trans hn.1, fun hu => h.exists_interval hu⟩

lemma lintegral_Ici (h : Good ω) (f : ℝ → ℝ≥0∞) (g : ℕ → ℝ≥0∞)
    (hg : ∀ n, ∀ u ∈ Ico (eventTime ω n) (eventTime ω (n + 1)), f u = g n) :
    ∫⁻ u in Ici (0 : ℝ), f u = ∑' n, ENNReal.ofReal (ω n).1 * g n := by
  have hd : Pairwise (Function.onFun Disjoint
      fun n => Ico (eventTime ω n) (eventTime ω (n + 1))) :=
    Monotone.pairwise_disjoint_on_Ico_succ h.strictMono.monotone
  rw [← h.iUnion_Ico, lintegral_iUnion (fun _ => measurableSet_Ico) hd]
  refine tsum_congr fun n => ?_
  rw [setLIntegral_congr_fun measurableSet_Ico (hg n), setLIntegral_const, Real.volume_Ico,
    eventTime_succ, add_sub_cancel_left, mul_comm]

open scoped Classical in
/-- The time integral of the busy-queue length until the system empties, as a sum over events. -/
lemma emptyIntegral_eq (h : Good ω) (π : Policy) (x₀ : ℕ × ℕ) :
    ∫⁻ u in Ici (0 : ℝ),
      (if ∀ w ∈ Icc (0 : ℝ) u, stateAt π x₀ ω w ≠ (0, 0) then ((stateAt π x₀ ω u).1 : ℝ≥0∞) else 0) =
      ∑' n, ENNReal.ofReal (ω n).1 *
        (if ∀ m ≤ n, stateAfter π x₀ ω m ≠ (0, 0) then ((stateAfter π x₀ ω n).1 : ℝ≥0∞) else 0) := by
  refine h.lintegral_Ici _ _ fun n u hu => ?_
  have key : (∀ w ∈ Icc (0 : ℝ) u, stateAt π x₀ ω w ≠ (0, 0)) ↔
      ∀ m ≤ n, stateAfter π x₀ ω m ≠ (0, 0) := by
    constructor
    · intro H m hm
      have hmem : eventTime ω m ∈ Ico (eventTime ω m) (eventTime ω (m + 1)) :=
        ⟨le_rfl, h.strictMono (Nat.lt_succ_self m)⟩
      rw [← h.stateAt_eq π x₀ hmem]
      exact H _ ⟨h.time_nonneg m, (h.strictMono.monotone hm).trans hu.1⟩
    · intro H w hw
      obtain ⟨m, hm⟩ := h.exists_interval hw.1
      rw [h.stateAt_eq π x₀ hm]
      refine H m ?_
      have := h.strictMono.lt_iff_lt.1 ((hm.1.trans hw.2).trans_lt hu.2)
      omega
  rw [h.stateAt_eq π x₀ hu]
  simp only [key]

end Good

end OptimalSwitchingCurveForTwoQueuePolling
