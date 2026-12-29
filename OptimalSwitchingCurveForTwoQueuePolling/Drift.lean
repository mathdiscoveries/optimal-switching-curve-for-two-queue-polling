/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Dynkin
public import OptimalSwitchingCurveForTwoQueuePolling.Potential

/-!
# Means at time `T` and over `[0, T]`, and the drift of a function of the state

`endMean` is the mean of a function of the state at time `T`, and `pathMean` is the mean of its
integral over `[0, T]`. The results on them assume `0 ≤ p ≤ 1`, `T ≥ 0`, and functions `F` of the
state with `|F x| ≤ C a ^ size x` for some `C` and some base `a` with `1 ≤ a < 2` (`Grows a F`).
From a possible initial state the two are related by an identity if the policy is stationary. For a
general policy `endMean` has a lower bound, in which the smaller of the two values of `F` after an
arrival is used.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {p a : ℝ} {F G : ℕ × ℕ → ℝ}

/-! ### Growth -/

/-- `F` grows at most like `a ^ size`. -/
def Grows (a : ℝ) (F : ℕ × ℕ → ℝ) : Prop := ∃ C, 0 ≤ C ∧ ∀ x, |F x| ≤ C * a ^ size x

lemma Grows.of_poly (ha : 1 < a) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (h : ∀ x, |F x| ≤ C * ((size x : ℝ) + 1) ^ k) : Grows a F := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (poly_le_exp k ha one_pos C)
  refine ⟨1 + C * ((N : ℝ) + 1) ^ k, by positivity, fun x => (h x).trans ?_⟩
  have h3 : 1 ≤ a ^ size x := one_le_pow₀ ha.le
  have h4 : 0 ≤ C * ((N : ℝ) + 1) ^ k := by positivity
  rcases le_total N (size x) with h | h
  · have := hN _ h
    nlinarith
  · have : C * ((size x : ℝ) + 1) ^ k ≤ C * ((N : ℝ) + 1) ^ k := by gcongr
    nlinarith

lemma Grows.lin (hF : Grows a F) (hG : Grows a G) (α β : ℝ) :
    Grows a fun x => α * F x + β * G x := by
  obtain ⟨C, hC, h⟩ := hF
  obtain ⟨D, hD, k⟩ := hG
  refine ⟨|α| * C + |β| * D, by positivity, fun x => ?_⟩
  have a1 := mul_le_mul_of_nonneg_left (h x) (abs_nonneg α)
  have a2 := mul_le_mul_of_nonneg_left (k x) (abs_nonneg β)
  have a3 := abs_add_le (α * F x) (β * G x)
  rw [abs_mul, abs_mul] at a3
  linarith

lemma Grows.of_abs_le (hG : Grows a G) (h : ∀ x, |F x| ≤ |G x|) : Grows a F := by
  obtain ⟨C, hC, k⟩ := hG
  exact ⟨C, hC, fun x => (h x).trans (k x)⟩

lemma Grows.const (ha : 1 ≤ a) (c : ℝ) : Grows a fun _ => c :=
  ⟨|c|, abs_nonneg c, fun _ => le_mul_of_one_le_right (abs_nonneg c) (one_le_pow₀ ha)⟩

lemma size_arrive_le (x : ℕ × ℕ) (b : Bool) : size (arrive x b) ≤ size x + 1 := by
  rw [arrive]; split_ifs <;> simp only [size] <;> omega

lemma size_serve_le : ∀ x : ℕ × ℕ, size (serve x) ≤ size x := by
  rintro ⟨i, j⟩
  match i with
  | 0 => simp [serve, size]
  | 1 => simp [serve, size]
  | i + 2 => simp only [serve, size]; omega

lemma Grows.arrive (ha : 1 ≤ a) (hF : Grows a F) (b : Bool) : Grows a fun x => F (arrive x b) := by
  obtain ⟨C, hC, h⟩ := hF
  have a0 : 0 ≤ a := by linarith
  refine ⟨C * a, by positivity, fun x => (h _).trans ?_⟩
  rw [mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (size_arrive_le x b)) hC

lemma Grows.serve (ha : 1 ≤ a) (hF : Grows a F) : Grows a fun x => F (serve x) := by
  obtain ⟨C, hC, h⟩ := hF
  exact ⟨C, hC, fun x => (h _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (size_serve_le x)) hC)⟩

/-! ### Means -/

/-- The mean of `F` at time `T`. -/
noncomputable def endMean (p : ℝ) (π : Policy) (x₀ : ℕ × ℕ) (T : ℝ) (F : ℕ × ℕ → ℝ) : ℝ :=
  ∫ ω, F (stateAt π x₀ ω T) ∂(pathLaw p)

/-- The mean of the integral of `F` up to time `T`. -/
noncomputable def pathMean (p : ℝ) (π : Policy) (x₀ : ℕ × ℕ) (T : ℝ) (F : ℕ × ℕ → ℝ) : ℝ :=
  ∫ ω, (∫ u in (0 : ℝ)..T, F (stateAt π x₀ ω u)) ∂(pathLaw p)

section means
variable (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 1 ≤ a) (ha2 : a < 2) (π : Policy) {x₀ : ℕ × ℕ} {T : ℝ}
  (hT : 0 ≤ T)
include h0 h1 ha ha2 hT

lemma pathMean_lin (hF : Grows a F) (hG : Grows a G) (α β : ℝ) :
    pathMean p π x₀ T (fun x => α * F x + β * G x) =
      α * pathMean p π x₀ T F + β * pathMean p π x₀ T G := by
  obtain ⟨C, hC, h⟩ := hF
  obtain ⟨D, hD, k⟩ := hG
  obtain ⟨f1, -, f3, -⟩ := path_integrable h0 h1 ha ha2 hC h π x₀ hT
  obtain ⟨g1, -, g3, -⟩ := path_integrable h0 h1 ha ha2 hD k π x₀ hT
  rw [pathMean, pathMean, pathMean, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (f3.const_mul α) (g3.const_mul β)]
  refine integral_congr_ae ?_
  filter_upwards [f1, g1] with ω hf hg
  rw [intervalIntegral.integral_add (hf.const_mul α) (hg.const_mul β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma pathMean_mono (hx : IsState x₀) (hF : Grows a F) (hG : Grows a G)
    (hle : ∀ x, IsState x → F x ≤ G x) : pathMean p π x₀ T F ≤ pathMean p π x₀ T G := by
  obtain ⟨C, hC, h⟩ := hF
  obtain ⟨D, hD, k⟩ := hG
  obtain ⟨f1, -, f3, -⟩ := path_integrable h0 h1 ha ha2 hC h π x₀ hT
  obtain ⟨g1, -, g3, -⟩ := path_integrable h0 h1 ha ha2 hD k π x₀ hT
  refine integral_mono_ae f3 g3 ?_
  filter_upwards [f1, g1] with ω hf hg
  exact intervalIntegral.integral_mono_on hT hf hg fun u _ => hle _ (isState_stateAfter π hx ω _)

lemma pathMean_congr (hx : IsState x₀) (hF : Grows a F) (hG : Grows a G)
    (hle : ∀ x, IsState x → F x = G x) : pathMean p π x₀ T F = pathMean p π x₀ T G :=
  le_antisymm (pathMean_mono h0 h1 ha ha2 π hT hx hF hG fun x h => (hle x h).le)
    (pathMean_mono h0 h1 ha ha2 π hT hx hG hF fun x h => (hle x h).ge)

omit ha ha2 hT in
lemma pathMean_const (c : ℝ) : pathMean p π x₀ T (fun _ => c) = c * T := by
  have := pathLaw_prob h0 h1
  simp [pathMean, mul_comm]

lemma endMean_lin (hF : Grows a F) (hG : Grows a G) (α β : ℝ) :
    endMean p π x₀ T (fun x => α * F x + β * G x) =
      α * endMean p π x₀ T F + β * endMean p π x₀ T G := by
  obtain ⟨C, hC, h⟩ := hF
  obtain ⟨D, hD, k⟩ := hG
  have f := end_integrable h0 h1 ha ha2 hC h π x₀ hT
  have g := end_integrable h0 h1 ha ha2 hD k π x₀ hT
  rw [endMean, endMean, endMean, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (f.const_mul α) (g.const_mul β)]

lemma endMean_mono (hx : IsState x₀) (hF : Grows a F) (hG : Grows a G)
    (hle : ∀ x, IsState x → F x ≤ G x) : endMean p π x₀ T F ≤ endMean p π x₀ T G := by
  obtain ⟨C, hC, h⟩ := hF
  obtain ⟨D, hD, k⟩ := hG
  exact integral_mono (end_integrable h0 h1 ha ha2 hC h π x₀ hT)
    (end_integrable h0 h1 ha ha2 hD k π x₀ hT) fun ω => hle _ (isState_stateAfter π hx ω _)

omit ha ha2 hT in
lemma endMean_const (c : ℝ) : endMean p π x₀ T (fun _ => c) = c := by
  have := pathLaw_prob h0 h1
  simp [endMean]

end means

/-! ### The drift -/

/-- The drift of `F` if busy is chosen with probability `θ x` in the state `x`. -/
noncomputable def drift (p : ℝ) (θ F : ℕ × ℕ → ℝ) (x : ℕ × ℕ) : ℝ :=
  p * (θ x * F (arrive x true) + (1 - θ x) * F (arrive x false)) + (1 - p) * F (serve x) - F x

lemma drift_grows (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 1 ≤ a) {θ : ℕ × ℕ → ℝ}
    (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (hF : Grows a F) : Grows a (drift p θ F) := by
  obtain ⟨A, hA, h⟩ := hF.arrive ha true
  obtain ⟨B, hB, k⟩ := hF.arrive ha false
  obtain ⟨C, hC, l⟩ := hF.serve ha
  obtain ⟨D, hD, m⟩ := hF
  refine ⟨A + B + C + D, by positivity, fun x => ?_⟩
  have h2 := abs_le.1 (h x)
  have k2 := abs_le.1 (k x)
  have l2 := abs_le.1 (l x)
  have m2 := abs_le.1 (m x)
  have a0 : 0 ≤ a ^ size x := by positivity
  obtain ⟨t0, t1⟩ := hθ x
  have key : ∀ c y Y : ℝ, 0 ≤ c → c ≤ 1 → -Y ≤ y ∧ y ≤ Y → -Y ≤ c * y ∧ c * y ≤ Y := by
    intro c y Y c0 c1 ⟨y0, y1⟩
    constructor <;> nlinarith
  have u1 := key _ _ _ t0 t1 h2
  have u2 := key (1 - θ x) _ _ (by linarith) (by linarith) k2
  have u3 := key (1 - p) _ _ (by linarith) (by linarith) l2
  have u4 := key p (θ x * F (arrive x true) + (1 - θ x) * F (arrive x false))
    (A * a ^ size x + B * a ^ size x) h0 h1 ⟨by linarith, by linarith⟩
  rw [drift, abs_le]
  constructor <;> linarith

lemma mark_mean (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : Bool × ℝ → ℝ} (hf : Integrable f (markLaw p)) :
    ∫ e, f e ∂(markLaw p) = p * (∫ c in Icc (0 : ℝ) 1, f (true, c)) +
      (1 - p) * ∫ c in Icc (0 : ℝ) 1, f (false, c) := by
  have := flagLaw_prob h0 h1
  rw [markLaw] at hf ⊢
  rw [integral_prod _ hf, flagLaw, integral_add_measure ((Integrable.of_finite
    (μ := Measure.dirac true)).smul_measure ENNReal.ofReal_ne_top) ((Integrable.of_finite
    (μ := Measure.dirac false)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  rfl

/-- For the drift inequality, compare `b` with the policy by evaluating `F` at their respective
successor states after an arrival. -/
lemma drift_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 1 ≤ a) (ha2 : a < 2) (hF : Grows a F) (π : Policy)
    {x₀ : ℕ × ℕ} (hx : IsState x₀) {T : ℝ} (hT : 0 ≤ T) {b : ℕ × ℕ → ℝ → Bool}
    (hb : ∀ x, Measurable (b x)) {θ : ℕ × ℕ → ℝ} (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1)
    (hbθ : ∀ x, ∫ c in Icc (0 : ℝ) 1, (if b x c = true then (1 : ℝ) else 0) = θ x)
    (hle : ∀ (ω : ℕ → ℝ × Bool × ℝ) (n : ℕ),
      F (arrive (stateAfter π x₀ ω n) (b (stateAfter π x₀ ω n) (ω n).2.2)) ≤
        F (arrive (stateAfter π x₀ ω n) (π.act n x₀ (stateAfter π x₀ ω n) fun k => ω k))) :
    F x₀ + pathMean p π x₀ T (drift p θ F) ≤ endMean p π x₀ T F := by
  have := markLaw_prob h0 h1
  obtain ⟨C, hC, h⟩ := hF
  obtain ⟨D, hD, k⟩ := drift_grows h0 h1 ha hθ ⟨C, hC, h⟩
  have a0 : 0 ≤ a := by linarith
  let Ψ : ℕ × ℕ → Bool × ℝ → ℝ := fun x e =>
    if e.1 = true then F (arrive x (b x e.2)) else F (serve x)
  have mΨ : ∀ x, Measurable (Ψ x) := fun x => by
    refine Measurable.ite (measurable_fst (measurableSet_singleton true)) ?_ measurable_const
    exact (measurable_of_finite fun c : Bool => F (arrive x c)).comp ((hb x).comp measurable_snd)
  have bΨ : ∀ x e, |Ψ x e| ≤ C * a ^ (size x + 1) := by
    intro x e
    simp only [Ψ]
    split_ifs
    · exact (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (size_arrive_le _ _)) hC)
    · exact (h _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ha ((size_serve_le _).trans (Nat.le_succ _))) hC)
  refine dynkin h0 h1 ha ha2 (C := C + D) (by positivity)
    (fun x => (h x).trans (by gcongr; linarith)) (fun x => (k x).trans (by gcongr; linarith))
    (Ψ := Ψ) mΨ (fun x e => (bΨ x e).trans (by gcongr; linarith)) π hx (fun x _ => ?_)
    (fun ω n => ?_) hT
  · rw [mark_mean h0 h1 (Integrable.of_bound (mΨ x).aestronglyMeasurable _
      (Eventually.of_forall fun e => bΨ x e))]
    simp only [Ψ, ite_true, Bool.false_eq_true, ite_false]
    have mb : MeasurableSet {c : ℝ | b x c = true} := hb x (measurableSet_singleton true)
    have ib : Integrable (fun c : ℝ => if b x c = true then (1 : ℝ) else 0)
        (volume.restrict (Icc 0 1)) := by
      refine Integrable.of_bound (Measurable.ite mb measurable_const
        measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun c => ?_)
      split_ifs <;> simp
    have e : ∀ c : ℝ, F (arrive x (b x c)) = F (arrive x false) +
        (F (arrive x true) - F (arrive x false)) * (if b x c = true then (1 : ℝ) else 0) := by
      intro c
      cases b x c <;> simp
    simp only [e]
    rw [integral_add (integrable_const _) (ib.const_mul _), integral_const_mul, hbθ x]
    simp only [integral_const, smul_eq_mul, drift, measureReal_restrict_apply_univ,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul]
    ring
  · simp only [Ψ, stateAfter]
    split_ifs
    · exact hle ω n
    · exact le_rfl

/-- The choice of the smaller value. -/
noncomputable def minRule (F : ℕ × ℕ → ℝ) (x : ℕ × ℕ) : ℝ :=
  if F (arrive x true) ≤ F (arrive x false) then 1 else 0

lemma minRule_mem (F : ℕ × ℕ → ℝ) (x : ℕ × ℕ) : 0 ≤ minRule F x ∧ minRule F x ≤ 1 := by
  rw [minRule]; split_ifs <;> norm_num

lemma drift_minRule (p : ℝ) (F : ℕ × ℕ → ℝ) (x : ℕ × ℕ) : drift p (minRule F) F x =
    p * min (F (arrive x true)) (F (arrive x false)) + (1 - p) * F (serve x) - F x := by
  rw [drift, minRule]
  split_ifs with h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right (not_le.1 h).le]; ring

/-- The drift inequality for an arbitrary policy. -/
theorem drift_min_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 1 ≤ a) (ha2 : a < 2) (hF : Grows a F)
    (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀) {T : ℝ} (hT : 0 ≤ T) :
    F x₀ + pathMean p π x₀ T (drift p (minRule F) F) ≤ endMean p π x₀ T F := by
  classical
  refine drift_le h0 h1 ha ha2 hF π hx hT
    (b := fun x _ => decide (F (arrive x true) ≤ F (arrive x false))) (fun x => measurable_const)
    (minRule_mem F) (fun x => ?_) fun ω n => ?_
  · simp only [decide_eq_true_eq, integral_const, measureReal_restrict_apply_univ,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul, minRule]
  · generalize stateAfter π x₀ ω n = x
    generalize π.act n x₀ x (fun k => ω k) = c
    by_cases h : F (arrive x true) ≤ F (arrive x false)
    · simp only [h, decide_true]
      cases c
      · exact h
      · exact le_rfl
    · simp only [h, decide_false]
      cases c
      · exact le_rfl
      · exact (not_le.1 h).le

/-- The drift identity for a stationary policy. -/
theorem drift_eq (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 1 ≤ a) (ha2 : a < 2) (hF : Grows a F)
    (π : StationaryPolicy) {x₀ : ℕ × ℕ} (hx : IsState x₀) {T : ℝ} (hT : 0 ≤ T) :
    F x₀ + pathMean p π.toPolicy x₀ T (drift p π.busyProb F) = endMean p π.toPolicy x₀ T F := by
  classical
  have key : ∀ F : ℕ × ℕ → ℝ, Grows a F →
      F x₀ + pathMean p π.toPolicy x₀ T (drift p π.busyProb F) ≤ endMean p π.toPolicy x₀ T F := by
    intro F hF
    refine drift_le h0 h1 ha ha2 hF π.toPolicy hx hT
      (b := fun x c => if c < π.busyProb x then true else false)
      (fun x => Measurable.ite measurableSet_Iio measurable_const measurable_const)
      (fun x => ⟨π.nonneg x, π.le_one x⟩) (fun x => ?_) fun ω n => ?_
    · have e : ∀ c : ℝ, (if (if c < π.busyProb x then true else false) = true then (1 : ℝ) else 0) =
          (Iio (π.busyProb x)).indicator (fun _ => (1 : ℝ)) c := fun c => by
        by_cases h : c < π.busyProb x <;> simp [h]
      have : Icc 0 1 ∩ Iio (π.busyProb x) = Ico 0 (π.busyProb x) := by
        ext u
        simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans (π.le_one x)⟩, h.2⟩⟩
      simp only [e]
      rw [setIntegral_indicator measurableSet_Iio, this, setIntegral_const,
        Real.volume_real_Ico_of_le (π.nonneg x), sub_zero, smul_eq_mul, mul_one]
    · exact le_of_eq rfl
  refine le_antisymm (key F hF) ?_
  have hθ : ∀ x, 0 ≤ π.busyProb x ∧ π.busyProb x ≤ 1 := fun x => ⟨π.nonneg x, π.le_one x⟩
  have c0 := Grows.const ha (0 : ℝ)
  have b := key (fun x => (-1) * F x + 0 * 0) (hF.lin c0 (-1) 0)
  have e : drift p π.busyProb (fun x => (-1) * F x + 0 * 0) =
      fun x => (-1) * drift p π.busyProb F x + 0 * 0 := by
    funext x; simp only [drift]; ring
  rw [e, pathMean_lin h0 h1 ha ha2 _ hT (drift_grows h0 h1 ha hθ hF) c0,
    endMean_lin h0 h1 ha ha2 _ hT hF c0] at b
  linarith

/-- The upper drift bound for an arbitrary policy. -/
theorem le_drift_max (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 1 ≤ a) (ha2 : a < 2) (hF : Grows a F)
    (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀) {T : ℝ} (hT : 0 ≤ T) (hG : Grows a G)
    (h : ∀ x, IsState x → ∀ b, p * F (arrive x b) + (1 - p) * F (serve x) - F x ≤ G x) :
    endMean p π x₀ T F ≤ F x₀ + pathMean p π x₀ T G := by
  have c0 := Grows.const ha (0 : ℝ)
  have hF' := hF.lin c0 (-1) 0
  have b := drift_min_le h0 h1 ha ha2 hF' π hx hT
  have c : pathMean p π x₀ T (fun x => (-1) * G x + 0 * 0) ≤ pathMean p π x₀ T
      (drift p (minRule fun x => (-1) * F x + 0 * 0) fun x => (-1) * F x + 0 * 0) := by
    refine pathMean_mono h0 h1 ha ha2 π hT hx (hG.lin c0 (-1) 0)
      (drift_grows h0 h1 ha (minRule_mem _) hF') fun x hs => ?_
    rw [drift_minRule]
    rcases min_choice ((-1) * F (arrive x true) + 0 * 0) ((-1) * F (arrive x false) + 0 * 0)
      with e | e <;> rw [e]
    · linarith [h x hs true]
    · linarith [h x hs false]
  rw [pathMean_lin h0 h1 ha ha2 _ hT hG c0] at c
  rw [endMean_lin h0 h1 ha ha2 _ hT hF c0] at b
  linarith

end OptimalSwitchingCurveForTwoQueuePolling
