/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import OptimalSwitchingCurveForTwoQueuePolling.Switch
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Iteration of the curve equation

Throughout `0 < p < 1/2`. The curve equation is a fixed-point equation for a monotone map `next` on
curves. This file proves that the map sends curves to curves, that its iterates from zero, or from
any lower solution, increase to the switching curve `W`, and that `W` has the series
representation which the equation gives when it is solved forward. It also treats the map
`z ↦ 1 - p / ((1 - p) + p z)` on slopes, whose only fixed point in `[0, ∞)` is `s`.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter Set
open scoped Topology

variable {p : ℝ}

/-! ### The monotone map -/

/-- The curve `w'` with `H(w'(j)) = max(0, upd p w j)` for `j ≥ 1` and `w'(0) = 0`. -/
noncomputable def next (p : ℝ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else Function.invFunOn (gainH p) (Ici 0) (max 0 (upd p w j))

lemma next_zero (w : ℕ → ℝ) : next p w 0 = 0 := by simp [next]

lemma next_spec (h0 : 0 < p) (h1 : p < 1 / 2) (w : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ next p w j ∧ gainX p (next p w j) = max 0 (upd p w j) := by
  have hy : max 0 (upd p w j) ∈ gainH p '' Ici 0 := by
    rw [(gainH_bijOn h0 h1).image_eq]; exact le_max_left _ _
  have a : 0 ≤ next p w j := by
    rw [next, ite_eq_right_iff.2 fun h => absurd h (by omega)]
    exact Function.invFunOn_mem hy
  refine ⟨a, ?_⟩
  rw [gainX_of_nonneg a, next, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  exact Function.invFunOn_eq hy

lemma next_nonneg (h0 : 0 < p) (h1 : p < 1 / 2) (w : ℕ → ℝ) (j : ℕ) : 0 ≤ next p w j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [next_zero]
  · exact (next_spec h0 h1 w hj).1

/-- The map is monotone. -/
theorem next_mono (h0 : 0 < p) (h1 : p < 1 / 2) {w w' : ℕ → ℝ} (h : ∀ j, w j ≤ w' j) (j : ℕ) :
    next p w j ≤ next p w' j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [next_zero, next_zero]
  · refine (gainX_le_iff h0 h1 (next_nonneg h0 h1 w j) (next_nonneg h0 h1 w' j)).1 ?_
    rw [(next_spec h0 h1 w hj).2, (next_spec h0 h1 w' hj).2]
    exact max_le_max_left _ (upd_mono h0 h1 h j)

/-- The map sends curves to curves. -/
theorem next_isCurve (h0 : 0 < p) (h1 : p < 1 / 2) {w : ℕ → ℝ} (c : IsCurve w) :
    IsCurve (next p w) := by
  have hq : 0 < 1 - p := by linarith
  have r1 := ratio_lt_one h0 h1
  obtain ⟨M, B, hM, hB, M0, B0, hw⟩ := exists_major h0 h1 c
  refine ⟨monotone_nat_of_le_succ fun j => ?_, next_zero w, M + B, fun j => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [next_zero]; exact next_nonneg h0 h1 w _
    · refine (gainX_le_iff h0 h1 (next_nonneg h0 h1 w j) (next_nonneg h0 h1 w _)).1 ?_
      rw [(next_spec h0 h1 w hj).2, (next_spec h0 h1 w (Nat.le_add_left 1 j)).2]
      exact max_le_max_left _ (by linarith [upd_succ h0 h1 c.mono j])
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [next_zero]; positivity
    · have a := le_gainX h0 h1 (next_nonneg h0 h1 w j)
      rw [(next_spec h0 h1 w hj).2, div_le_iff₀ hq] at a
      have b := upd_le_linear h0 h1 hM hB (fun k _ => hw k) hj
      have d : (0 : ℝ) ≤ j := j.cast_nonneg
      have e : 0 ≤ M * j + B := by positivity
      have f : max 0 (upd p w j) * (1 - p) ≤ (M * j + B) * 1 :=
        mul_le_mul b (by linarith) hq.le e
      nlinarith

lemma next_eq (h0 : 0 < p) (h1 : p < 1 / 2) {w : ℕ → ℝ} (hw : IsFixed p w) : next p w = w := by
  funext j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [next_zero, hw.zero]
  · have a := next_spec h0 h1 w hj
    rw [← hw.eq j hj] at a
    exact le_antisymm ((gainX_le_iff h0 h1 a.1 (hw.nonneg j)).1 a.2.le)
      ((gainX_le_iff h0 h1 (hw.nonneg j) a.1).1 a.2.ge)

/-! ### Passage to the limit -/

lemma continuous_clip : Continuous clip := by unfold clip; fun_prop

/-- The sums `P` are continuous under pointwise convergence of the curves. -/
lemma loss_tendsto (h0 : 0 < p) (h1 : p < 1 / 2) {v : ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (h : ∀ j, Tendsto (fun m => v m j) atTop (𝓝 (w j))) (i : ℕ) :
    ∀ j, Tendsto (fun m => loss p (v m) i j) atTop (𝓝 (loss p w i j)) := by
  induction i with
  | zero => intro j; simp only [loss]; exact tendsto_const_nhds
  | succ i ih =>
    intro j
    simp only [loss]
    refine tendsto_tsum_of_dominated_convergence (bound := fun a => p ^ a * (1 + i)) ?_
      (fun a => ?_) (Eventually.of_forall fun m a => ?_)
    · exact (summable_geometric_of_lt_one h0.le (by linarith)).mul_right _
    · refine Tendsto.const_mul _ (Tendsto.add ?_ ((ih _).const_mul _))
      exact (continuous_clip.tendsto _).comp ((h (j + a)).const_sub _)
    · have b := loss_term_nonneg h0 h1 (v m) i (j + a) ((i + 1 : ℕ) - v m (j + a))
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg h0.le a) b)]
      exact mul_le_mul_of_nonneg_left (loss_term_le h0 h1 _ _ _ _) (pow_nonneg h0.le a)

lemma upd_tendsto (h0 : 0 < p) (h1 : p < 1 / 2) {v : ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (h : ∀ j, Tendsto (fun m => v m j) atTop (𝓝 (w j))) (j : ℕ) :
    Tendsto (fun m => upd p (v m) j) atTop (𝓝 (upd p w j)) := by
  have g := continuous_gainX h0 h1
  unfold upd
  exact (((((g.tendsto _).comp (h (j + 1))).add ((g.tendsto _).comp ((h j).sub_const 1))).sub
    (loss_tendsto h0 h1 h (j + 1) 0)).const_mul p).const_add _

/-- The iterates of the map from a lower solution are curves, increase, and stay below `W`. -/
lemma iterate_props (h0 : 0 < p) (h1 : p < 1 / 2) {w : ℕ → ℝ} (c : IsCurve w)
    (sub : ∀ j, 1 ≤ j → gainX p (w j) ≤ max 0 (upd p w j)) (m : ℕ) :
    IsCurve ((next p)^[m] w) ∧ (∀ j, (next p)^[m] w j ≤ (next p)^[m + 1] w j) ∧
      ∀ j, (next p)^[m] w j ≤ curveW p j := by
  induction m with
  | zero =>
    refine ⟨c, fun j => ?_, le_curveW h0 h1 c sub⟩
    simp only [Function.iterate_zero, id, zero_add, Function.iterate_one]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [c.zero, next_zero]
    · refine (gainX_le_iff h0 h1 (c.nonneg j) (next_nonneg h0 h1 w j)).1 ?_
      rw [(next_spec h0 h1 w hj).2]; exact sub j hj
  | succ m ih =>
    refine ⟨?_, fun j => ?_, fun j => ?_⟩
    · rw [Function.iterate_succ_apply']; exact next_isCurve h0 h1 ih.1
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (next p) (m + 1)]
      exact next_mono h0 h1 ih.2.1 j
    · rw [Function.iterate_succ_apply', ← next_eq h0 h1 (curveW_isFixed h0 h1)]
      exact next_mono h0 h1 ih.2.2 j

/-- The iterates of the map from any lower solution increase to the switching curve. -/
theorem iterate_tendsto (h0 : 0 < p) (h1 : p < 1 / 2) {w : ℕ → ℝ} (c : IsCurve w)
    (sub : ∀ j, 1 ≤ j → gainX p (w j) ≤ max 0 (upd p w j)) (j : ℕ) :
    Monotone (fun m => (next p)^[m] w j) ∧
      Tendsto (fun m => (next p)^[m] w j) atTop (𝓝 (curveW p j)) := by
  have hW := curveW_isFixed h0 h1
  have pr := iterate_props h0 h1 c sub
  have mono : ∀ j, Monotone fun m => (next p)^[m] w j :=
    fun j => monotone_nat_of_le_succ fun m => (pr m).2.1 j
  have bdd : ∀ j, BddAbove (range fun m => (next p)^[m] w j) :=
    fun j => ⟨curveW p j, by rintro _ ⟨m, rfl⟩; exact (pr m).2.2 j⟩
  let u : ℕ → ℝ := fun j => ⨆ m, (next p)^[m] w j
  have lim : ∀ j, Tendsto (fun m => (next p)^[m] w j) atTop (𝓝 (u j)) :=
    fun j => tendsto_atTop_ciSup (mono j) (bdd j)
  have uW : ∀ j, u j ≤ curveW p j := fun j => ciSup_le fun m => (pr m).2.2 j
  have cu : IsCurve u := by
    refine ⟨fun i j hij => le_of_tendsto_of_tendsto' (lim i) (lim j) fun m => (pr m).1.mono hij,
      tendsto_nhds_unique (lim 0) (by simp only [(pr _).1.zero]; exact tendsto_const_nhds), ?_⟩
    obtain ⟨M, hM⟩ := hW.growth
    exact ⟨M, fun j => (uW j).trans (hM j)⟩
  have hu : IsFixed p u := by
    refine ⟨cu, fun j hj => ?_⟩
    refine tendsto_nhds_unique (((continuous_gainX h0 h1).tendsto _).comp
      ((tendsto_add_atTop_iff_nat 1).2 (lim j))) ?_
    have : (gainX p ∘ fun m => (next p)^[m + 1] w j) =
        fun m => max 0 (upd p ((next p)^[m] w) j) := by
      funext m
      simp only [Function.comp_apply, Function.iterate_succ_apply']
      exact (next_spec h0 h1 _ hj).2
    rw [this]
    exact tendsto_const_nhds.max (upd_tendsto h0 h1 lim j)
  rw [hu.curveW_eq h0 h1]
  exact ⟨mono j, lim j⟩

/-- The iterates of the map from the zero curve increase to the switching curve. -/
theorem iterate_zero_tendsto (h0 : 0 < p) (h1 : p < 1 / 2) (j : ℕ) :
    Monotone (fun m => (next p)^[m] (fun _ => 0) j) ∧
      Tendsto (fun m => (next p)^[m] (fun _ => 0) j) atTop (𝓝 (curveW p j)) :=
  iterate_tendsto h0 h1 ⟨fun _ _ _ => le_rfl, rfl, 0, fun j => by simp⟩
    (fun j _ => by rw [gainX_of_nonpos le_rfl]; exact le_max_left _ _) j

/-! ### The series for the switching curve -/

/-- The correction `δ_j` in the series for the switching curve. It is at most
`p ^ 2 / (1 - 2 p) ^ 2` in absolute value, hence at most `p / (1 - 2 p) ^ 2`, and tends to `0`. -/
noncomputable def corr (p : ℝ) (j : ℕ) : ℝ :=
  p * excess p (curveW p (j + 1)) - (1 - p) * excess p (curveW p j + 1)

lemma corr_eq (h0 : 0 < p) (h1 : p < 1 / 2) (j : ℕ) :
    corr p j = p * excess p (curveW p (j + 1)) - p * excess p (curveW p j) := by
  have hq : 1 - p ≠ 0 := by linarith
  rw [corr, excess_succ h1 ((curveW_isFixed h0 h1).nonneg j)]
  field_simp

lemma corr_abs_le (h0 : 0 < p) (h1 : p < 1 / 2) (j : ℕ) :
    |corr p j| ≤ p * (p / (1 - 2 * p) ^ 2) := by
  have hW := curveW_isFixed h0 h1
  have a := excess_nonneg h0 h1 (hW.nonneg j)
  have b := excess_nonneg h0 h1 (hW.nonneg (j + 1))
  have c := excess_le h0 h1 (hW.nonneg j)
  have d := excess_le h0 h1 (hW.nonneg (j + 1))
  rw [corr_eq h0 h1, ← mul_sub, abs_mul, abs_of_pos h0]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) h0.le

lemma curveW_atTop (h0 : 0 < p) (h1 : p < 1 / 2) : Tendsto (curveW p) atTop atTop := by
  obtain ⟨κ, hκ⟩ := curveW_near h0 h1
  have hs := (consts h0 h1).s_pos
  refine tendsto_atTop_mono (fun j => (by linarith [(abs_le.1 (hκ j)).1] :
    slopeS p * j + -κ ≤ curveW p j)) ?_
  exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hs)

lemma corr_tendsto (h0 : 0 < p) (h1 : p < 1 / 2) : Tendsto (corr p) atTop (𝓝 0) := by
  have a := (excess_tendsto h0 h1).comp (curveW_atTop h0 h1)
  have b := (a.comp (tendsto_add_atTop_nat 1)).const_mul p
  have c := b.sub (a.const_mul p)
  rw [mul_zero, sub_zero] at c
  exact c.congr fun j => (corr_eq h0 h1 j).symm

/-- The curve equation, solved for `W(j)` in terms of `W(j + 1)`. -/
lemma curveW_step (h0 : 0 < p) (h1 : p < 1 / 2) {j : ℕ} (hj : 1 ≤ j) :
    curveW p j = p / (1 - p) * curveW p (j + 1) +
      (1 - p / (1 - p)) * (j - p * loss p (curveW p) (j + 1) 0 + corr p j) := by
  have hW := curveW_isFixed h0 h1
  have hq : 1 - p ≠ 0 := by linarith
  have hh : 1 - 2 * p ≠ 0 := by linarith
  have a := upd_sub (p := p) h1 (hW.nonneg j)
  rw [hW.gain_eq h0 h1 j hj, sub_self] at a
  rw [one_sub_ratio h1, corr_eq h0 h1]
  have b : ((1 - p) * curveW p j - p * curveW p (j + 1)) / (1 - 2 * p) =
      j - p * loss p (curveW p) (j + 1) 0 +
        (p * excess p (curveW p (j + 1)) - p * excess p (curveW p j)) := by linarith
  rw [← b, div_mul_div_comm, mul_comm (1 - 2 * p), mul_div_mul_right _ _ hh]
  field_simp
  ring

/-- The mean of the geometric weights: `(1 - r) ∑ m r ^ m = p / (1 - 2 p)` for `r = p / (1 - p)`. -/
lemma geometric_mean (h0 : 0 < p) (h1 : p < 1 / 2) :
    HasSum (fun m : ℕ => (1 - p / (1 - p)) * (m * (p / (1 - p)) ^ m)) (p / (1 - 2 * p)) := by
  have r0 := ratio_pos h0 h1
  have a := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖p / (1 - p)‖ < 1 by rw [Real.norm_of_nonneg r0.le]; exact ratio_lt_one h0 h1)).mul_left
      (1 - p / (1 - p))
  have e : (1 - p / (1 - p)) * (p / (1 - p) / (1 - p / (1 - p)) ^ 2) = p / (1 - 2 * p) := by
    have hq : 1 - p ≠ 0 := by linarith
    have hh : 1 - 2 * p ≠ 0 := by linarith
    rw [one_sub_ratio h1]
    field_simp
  rwa [e] at a

/-- The series (4.3) of the written proof for `W(j)`, `j ≥ 1`, with `r = p / (1 - p)`. -/
theorem curveW_series (h0 : 0 < p) (h1 : p < 1 / 2) {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun m : ℕ => (1 - p / (1 - p)) * ((p / (1 - p)) ^ m *
      (((j + m : ℕ) : ℝ) - p * loss p (curveW p) (j + m + 1) 0 + corr p (j + m)))) (curveW p j) := by
  have hW := curveW_isFixed h0 h1
  have r0 := ratio_pos h0 h1
  have r1 := ratio_lt_one h0 h1
  obtain ⟨M, hM⟩ := hW.growth
  have M0 : 0 ≤ M := by have := (hW.nonneg 0).trans (hM 0); simpa using this
  have e : ∀ m : ℕ, (1 - p / (1 - p)) * ((p / (1 - p)) ^ m *
      (((j + m : ℕ) : ℝ) - p * loss p (curveW p) (j + m + 1) 0 + corr p (j + m))) =
      (p / (1 - p)) ^ m * curveW p (j + m) -
        (p / (1 - p)) ^ (m + 1) * curveW p (j + (m + 1)) := by
    intro m
    have := curveW_step h0 h1 (j := j + m) (by omega)
    rw [← add_assoc j m 1, pow_succ]
    linear_combination (-(p / (1 - p)) ^ m) * this
  -- the terms `r ^ m W(j + m)` are summable, hence tend to zero
  have s1 : Summable fun m : ℕ => (p / (1 - p)) ^ m * curveW p (j + m) := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (pow_nonneg r0.le m) (hW.nonneg _))
      (fun m => ?_) ((summable_mass h0 h1).mul_left (M * (j + 1)))
    have a := hM (j + m)
    push_cast at a
    have b : (j : ℝ) + m + 1 ≤ (j + 1) * (m + 1) := by
      have : (0 : ℝ) ≤ j * m := by positivity
      nlinarith
    calc _ ≤ (p / (1 - p)) ^ m * (M * ((j + 1) * (m + 1))) := by
          refine mul_le_mul_of_nonneg_left (a.trans ?_) (pow_nonneg r0.le m)
          exact mul_le_mul_of_nonneg_left b M0
      _ = _ := by ring
  have s2 : Summable fun m : ℕ => (p / (1 - p)) ^ (m + 1) * curveW p (j + (m + 1)) :=
    (summable_nat_add_iff 1).2 s1
  simp only [e]
  rw [(s1.sub s2).hasSum_iff_tendsto_nat]
  have t : Tendsto (fun n => curveW p j - (p / (1 - p)) ^ n * curveW p (j + n)) atTop
      (𝓝 (curveW p j)) := by
    have := s1.tendsto_atTop_zero.const_sub (curveW p j)
    rwa [sub_zero] at this
  refine t.congr fun n => ?_
  rw [Finset.sum_range_sub' (fun m => (p / (1 - p)) ^ m * curveW p (j + m)) n]
  simp

/-! ### The map on slopes -/

/-- The map `F(z) = 1 - p / ((1 - p) + p z)` on slopes. -/
noncomputable def slopeMap (p z : ℝ) : ℝ := 1 - p / ((1 - p) + p * z)

lemma slopeMap_nil (h1 : p < 1 / 2) : slopeMap p 0 = 1 - p / (1 - p) ∧ 0 < slopeMap p 0 := by
  have : 0 < 1 - p := by linarith
  have e : slopeMap p 0 = 1 - p / (1 - p) := by rw [slopeMap, mul_zero, add_zero]
  refine ⟨e, ?_⟩
  rw [e, one_sub_ratio h1]
  exact div_pos (by linarith) this

/-- The slope `s` is a fixed point of the map. -/
lemma slopeMap_slope (h0 : 0 < p) (h1 : p < 1 / 2) : slopeMap p (slopeS p) = slopeS p := by
  have c := consts h0 h1
  have hs := c.s_pos
  have hm : 0 < (1 - p) + p * slopeS p := add_pos (by linarith) (by positivity)
  have : p / ((1 - p) + p * slopeS p) = rootT p := by
    rw [div_eq_iff hm.ne']
    have u : 1 + rootT p ^ 2 ≠ 0 := by positivity
    refine mul_right_cancel₀ u ?_
    linear_combination c.load - rootT p * c.mu_mul
  rw [slopeMap, this, c.s_eq]

lemma slopeMap_sub (h0 : 0 < p) (h1 : p < 1 / 2) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    slopeMap p z - slopeMap p y =
      p ^ 2 / (((1 - p) + p * y) * ((1 - p) + p * z)) * (z - y) := by
  have a : (1 - p) + p * y ≠ 0 := by nlinarith [mul_nonneg h0.le hy]
  have b : (1 - p) + p * z ≠ 0 := by nlinarith [mul_nonneg h0.le hz]
  rw [slopeMap, slopeMap]
  field_simp
  ring

/-- The map is strictly increasing on `[0, ∞)`. -/
theorem slopeMap_strictMonoOn (h0 : 0 < p) (h1 : p < 1 / 2) :
    StrictMonoOn (slopeMap p) (Ici 0) := by
  intro y hy z hz hyz
  have hy' : 0 ≤ y := hy
  have hz' : 0 ≤ z := hz
  have hq : 0 < 1 - p := by linarith
  have := slopeMap_sub h0 h1 hy' hz'
  have k : 0 < p ^ 2 / (((1 - p) + p * y) * ((1 - p) + p * z)) * (z - y) :=
    mul_pos (by positivity) (by linarith)
  linarith

/-- The map is concave on `[0, ∞)`. -/
theorem slopeMap_concaveOn (h0 : 0 < p) (h1 : p < 1 / 2) :
    ConcaveOn ℝ (Ici 0) (slopeMap p) := by
  have hq : 0 < 1 - p := by linarith
  refine ⟨convex_Ici 0, fun y hy z hz a b ha hb hab => ?_⟩
  have hy' : 0 ≤ y := hy
  have hz' : 0 ≤ z := hz
  simp only [smul_eq_mul]
  have hx : 0 ≤ a * y + b * z := by positivity
  have e1 := slopeMap_sub h0 h1 hx hy'
  have e2 := slopeMap_sub h0 h1 hx hz'
  have d1 : y - (a * y + b * z) = b * (y - z) := by linear_combination (-y) * hab
  have d2 : z - (a * y + b * z) = -(a * (y - z)) := by linear_combination (-z) * hab
  rw [d1] at e1
  rw [d2] at e2
  have key : a * (p ^ 2 / (((1 - p) + p * (a * y + b * z)) * ((1 - p) + p * y)) * (b * (y - z))) +
      b * (p ^ 2 / (((1 - p) + p * (a * y + b * z)) * ((1 - p) + p * z)) * -(a * (y - z))) =
      -(a * b * (p ^ 3 * (y - z) ^ 2 / (((1 - p) + p * (a * y + b * z)) * ((1 - p) + p * y) *
        ((1 - p) + p * z)))) := by
    have k1 : (1 - p) + p * (a * y + b * z) ≠ 0 := by positivity
    have k2 : (1 - p) + p * y ≠ 0 := by positivity
    have k3 : (1 - p) + p * z ≠ 0 := by positivity
    generalize (1 - p) + p * (a * y + b * z) = m at k1
    field_simp
    ring
  have sgn : 0 ≤ a * b * (p ^ 3 * (y - z) ^ 2 / (((1 - p) + p * (a * y + b * z)) *
      ((1 - p) + p * y) * ((1 - p) + p * z))) := by positivity
  have split : slopeMap p (a * y + b * z) =
      a * slopeMap p (a * y + b * z) + b * slopeMap p (a * y + b * z) := by
    rw [← add_mul, hab, one_mul]
  nlinarith

/-- Below `s` the map increases a slope, above `s` it decreases it, and it contracts the distance to
`s` by a factor of at most `(p / (1 - p)) ^ 2`. -/
theorem slopeMap_compare (h0 : 0 < p) (h1 : p < 1 / 2) {z : ℝ} (hz : 0 ≤ z) :
    (z < slopeS p → z < slopeMap p z) ∧ (slopeS p < z → slopeMap p z < z) ∧
      |slopeMap p z - slopeS p| ≤ (p / (1 - p)) ^ 2 * |z - slopeS p| := by
  have hs := (consts h0 h1).s_pos
  have hq : 0 < 1 - p := by linarith
  have r0 := ratio_pos h0 h1
  have r1 := ratio_lt_one h0 h1
  have e := slopeMap_sub h0 h1 hs.le hz
  rw [slopeMap_slope h0 h1] at e
  set k := p ^ 2 / (((1 - p) + p * slopeS p) * ((1 - p) + p * z)) with hk
  have k0 : 0 < k := by positivity
  have k1 : k ≤ (p / (1 - p)) ^ 2 := by
    rw [hk, div_pow]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [pow_two]
    exact mul_le_mul (by nlinarith) (by nlinarith) hq.le (by positivity)
  have k2 : k < 1 := k1.trans_lt (by nlinarith)
  refine ⟨fun h => by nlinarith, fun h => by nlinarith, ?_⟩
  rw [e, abs_mul, abs_of_pos k0]
  exact mul_le_mul_of_nonneg_right k1 (abs_nonneg _)

lemma slopeMap_nonneg (h0 : 0 < p) (h1 : p < 1 / 2) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ slopeMap p z :=
  (slopeMap_nil h1).2.le.trans ((slopeMap_strictMonoOn h0 h1).monotoneOn (mem_Ici.2 le_rfl) hz hz)

/-- The slope `s` is the only fixed point of the map in `[0, ∞)`. -/
theorem slopeMap_eq_iff (h0 : 0 < p) (h1 : p < 1 / 2) {z : ℝ} (hz : 0 ≤ z) :
    slopeMap p z = z ↔ z = slopeS p := by
  refine ⟨fun h => ?_, fun h => by rw [h, slopeMap_slope h0 h1]⟩
  have a := slopeMap_compare h0 h1 hz
  rcases lt_trichotomy z (slopeS p) with h2 | h2 | h2
  · linarith [a.1 h2]
  · exact h2
  · linarith [a.2.1 h2]

/-- The iterates of the map from any nonnegative slope converge to `s`. -/
theorem slopeMap_iterate_tendsto (h0 : 0 < p) (h1 : p < 1 / 2) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun m => (slopeMap p)^[m] z) atTop (𝓝 (slopeS p)) := by
  have r0 := ratio_pos h0 h1
  have r1 := ratio_lt_one h0 h1
  have key : ∀ m, 0 ≤ (slopeMap p)^[m] z ∧
      |(slopeMap p)^[m] z - slopeS p| ≤ ((p / (1 - p)) ^ 2) ^ m * |z - slopeS p| := by
    intro m
    induction m with
    | zero => simpa using hz
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨slopeMap_nonneg h0 h1 ih.1, ((slopeMap_compare h0 h1 ih.1).2.2).trans ?_⟩
      rw [pow_succ' ((p / (1 - p)) ^ 2) m, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 (by positivity)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p / (1 - p)) ^ 2) (by positivity)
    (by nlinarith)).mul_const |z - slopeS p|
  rw [zero_mul] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun m => by rw [Real.dist_eq]; exact (key m).2) lim

end OptimalSwitchingCurveForTwoQueuePolling
