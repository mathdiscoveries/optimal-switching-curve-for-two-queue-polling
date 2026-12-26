/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Limit
public import OptimalSwitchingCurveForTwoQueuePolling.Potential

/-!
# Affine bounds and the asymptote

Let `0 < p < 1/2`. For all large `κ`, the curve with value `0` at `j = 0` and `s j + κ` at `j ≥ 1`
is an upper solution, and the curve `max(0, s j - κ)` is a lower solution. So there is a fixed curve
`w` with `w(j) - s j` bounded. The equation then determines the limit of `w(j) - s j`.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Set Filter
open scoped Topology

section
variable {p s t : ℝ}

lemma Consts.p_mul (c : Consts p t s) : p * (1 + t ^ 2) = t := c.load

lemma Consts.ps_div (c : Consts p t s) (h1 : p < 1 / 2) : p * s / (1 - 2 * p) = t / s := by
  have hh : 0 < 1 - 2 * p := by linarith
  have hs := c.s_pos
  have ht : 0 < 1 + t ^ 2 := by positivity
  rw [div_eq_div_iff hh.ne' hs.ne']
  have : (p * s * s) * (1 + t ^ 2) = (t * (1 - 2 * p)) * (1 + t ^ 2) := by
    linear_combination s ^ 2 * c.load - t * c.h_mul
  exact mul_right_cancel₀ ht.ne' this

/-- The equation with `H` removed, for a curve that is near the line of slope `s`. -/
lemma upd_near (h1 : p < 1 / 2) (c : Consts p t s) {w : ℕ → ℝ} {j : ℕ} (a : 0 ≤ w j) :
    upd p w j - gainX p (w j) = t * j + t / s -
      ((1 - p) * (w j - s * j) - p * (w (j + 1) - s * (j + 1 : ℕ))) / (1 - 2 * p) +
      p * excess p (w (j + 1)) - p * excess p (w j) - p * loss p w (j + 1) 0 := by
  have hh : 1 - 2 * p ≠ 0 := by linarith
  rw [upd_sub h1 a, ← c.ps_div h1]
  have hs := c.s_eq
  have e : t * (j : ℝ) = j - s * j := by rw [hs]; ring
  rw [e]
  have k : (j : ℝ) * s = (1 - 2 * p) * (s * j) / (1 - 2 * p) := by field_simp
  have : (j : ℝ) - ((1 - p) * w j - p * w (j + 1)) / (1 - 2 * p) =
      j - j * s + p * s / (1 - 2 * p) -
        ((1 - p) * (w j - s * j) - p * (w (j + 1) - s * (j + 1 : ℕ))) / (1 - 2 * p) := by
    rw [k]; push_cast; ring
  linear_combination this

/-! ### Affine upper and lower solutions -/

/-- The curve that is zero at zero and `s j + κ` for `j ≥ 1`. -/
noncomputable def aff (s κ : ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else s * j + κ

/-- The positive part of `s j - κ`. -/
noncomputable def low (s κ : ℝ) (j : ℕ) : ℝ := max 0 (s * j - κ)

lemma aff_le {κ : ℝ} (hκ : 0 ≤ κ) (j : ℕ) : aff s κ j ≤ s * j + κ := by
  rw [aff]; split_ifs with h
  · subst h; simpa using hκ
  · exact le_rfl

lemma aff_isCurve (hs : 0 ≤ s) {κ : ℝ} (hκ : 0 ≤ κ) : IsCurve (aff s κ) := by
  refine ⟨monotone_nat_of_le_succ fun j => ?_, by simp [aff], s + κ, fun j => ?_⟩
  · refine (aff_le hκ j).trans ?_
    rw [aff, ite_eq_right (by omega)]; push_cast; linarith
  · refine (aff_le hκ j).trans ?_
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith

lemma low_isCurve (hs : 0 ≤ s) {κ : ℝ} (hκ : 0 ≤ κ) : IsCurve (low s κ) := by
  refine ⟨fun i j hij => max_le_max_left _ (by gcongr), by simp [low, hκ], s, fun j => ?_⟩
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact max_le (by positivity) (by nlinarith)

lemma low_le_aff (hs : 0 ≤ s) {κ κ' : ℝ} (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (j : ℕ) :
    low s κ j ≤ aff s κ' j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [low, aff, hκ]
  · rw [aff, ite_eq_right (by omega)]
    exact max_le (by positivity) (by linarith)

lemma ren_eq_gap (c : Consts p t s) {x : ℝ} (hx : 0 ≤ x) :
    p * ren p s x = p * gap p t x + t * x := by
  rw [gap, max_eq_left hx, ← c.s_eq]
  linear_combination x * c.load

lemma le_ren_gap (c : Consts p t s) (x : ℝ) :
    p * gap p t x + t * x ≤ p * ren p s x := by
  rcases le_total 0 x with hx | hx
  · exact (ren_eq_gap c hx).ge
  · rw [gap_of_nonpos c.t_lt hx, ren_of_nonpos c.s_pos hx]
    nlinarith [c.t_pos]

/-- An affine curve is an upper solution if its intercept is large. The bound `m` for `gap`
decides how large. A curve that is below the affine one everywhere and equal to it at `j` and
`j + 1` satisfies the inequality at `j`. -/
lemma upd_le_of_affine (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) {κ m : ℝ} (hκ : 0 ≤ κ)
    (hm : ∀ x, -m ≤ gap p t x) (h : t ^ 2 / s + p * m ≤ s * κ) {w : ℕ → ℝ} {j : ℕ}
    (hle : ∀ a : ℕ, w a ≤ s * a + κ) (e1 : w j = s * j + κ)
    (e2 : w (j + 1) = s * (j + 1 : ℕ) + κ) : upd p w j ≤ gainX p (w j) := by
  have hs := c.s_pos
  have hh : 0 < 1 - 2 * p := by linarith
  have a := upd_near h1 c (w := w) (j := j) (by rw [e1]; positivity)
  have b := ren_le_loss h0 h1 hs c.s_lt.le hκ hle (j + 1) 0
  have d := le_ren_gap c ((j + 1 : ℕ) - (s * (0 : ℕ) + κ))
  have e := hm ((j + 1 : ℕ) - (s * (0 : ℕ) + κ))
  have f := excess_anti h0 h1 (show w j ≤ w (j + 1) by rw [e1, e2]; push_cast; linarith)
  have b' := mul_le_mul_of_nonneg_left b h0.le
  have e' := mul_le_mul_of_nonneg_left e h0.le
  have f' := mul_le_mul_of_nonneg_left f h0.le
  have g : ((1 - p) * (w j - s * j) - p * (w (j + 1) - s * (j + 1 : ℕ))) / (1 - 2 * p) = κ := by
    rw [e1, e2, div_eq_iff hh.ne']; ring
  rw [g] at a
  have k : t / s = t + t ^ 2 / s := by field_simp; rw [c.s_eq]; ring
  push_cast at d a
  have l : s * κ = κ - t * κ := by rw [c.s_eq]; ring
  push_cast at *
  nlinarith

lemma aff_upper (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) {κ m : ℝ} (hκ : 0 ≤ κ)
    (hm : ∀ x, -m ≤ gap p t x) (h : t ^ 2 / s + p * m ≤ s * κ) (j : ℕ) (hj : 1 ≤ j) :
    upd p (aff s κ) j ≤ gainX p (aff s κ j) :=
  upd_le_of_affine h0 h1 c hκ hm h (aff_le hκ) (by rw [aff, ite_eq_right (by omega)])
    (by rw [aff, ite_eq_right (by omega)])

/-- The lower bound for the equation at an index where the curve is `s j + κ`, if it is above that
line everywhere. -/
lemma le_upd_of_affine (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) {κ : ℝ}
    {w : ℕ → ℝ} (hw : Monotone w) {j : ℕ}
    (hle : ∀ a : ℕ, s * a + κ ≤ w a) (e0 : 0 ≤ s * j + κ) (hκ : κ ≤ j + 1) (e1 : w j = s * j + κ)
    (e2 : w (j + 1) = s * (j + 1 : ℕ) + κ) :
    t ^ 2 / s - s * κ - p * drop p s (s * j + κ) ≤ upd p w j - gainX p (w j) := by
  have hs := c.s_pos
  have hh : 0 < 1 - 2 * p := by linarith
  have a := upd_near h1 c (w := w) (j := j) (by rw [e1]; exact e0)
  have b := loss_le_ren h0 h1 hs c.s_lt.le hw hle (j + 1) 0
  have d := ren_eq_gap c (x := (j + 1 : ℕ) - (s * (0 : ℕ) + κ)) (by push_cast; linarith)
  have e := gap_nonpos h0 h1 c ((j + 1 : ℕ) - (s * (0 : ℕ) + κ))
  have b' := mul_le_mul_of_nonneg_left b h0.le
  have e' := mul_nonpos_of_nonneg_of_nonpos h0.le e
  have g : ((1 - p) * (w j - s * j) - p * (w (j + 1) - s * (j + 1 : ℕ))) / (1 - 2 * p) = κ := by
    rw [e1, e2, div_eq_iff hh.ne']; ring
  rw [g] at a
  have k : t / s = t + t ^ 2 / s := by field_simp; rw [c.s_eq]; ring
  have l : s * κ = κ - t * κ := by rw [c.s_eq]; ring
  have m : drop p s (s * j + κ) = excess p (w j) - excess p (w (j + 1)) := by
    rw [drop, e1, e2]; congr 2; push_cast; ring
  rw [m, a]
  push_cast at *
  nlinarith

lemma low_lower (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ j : ℕ, 1 ≤ j → κ < s * j → p * drop p s (s * j - κ) ≤ t ^ 2 / s + s * κ)
    (j : ℕ) (hj : 1 ≤ j) : gainX p (low s κ j) ≤ max 0 (upd p (low s κ) j) := by
  have hs := c.s_pos
  rcases le_or_gt (s * j) κ with h2 | h2
  · rw [low, max_eq_left (by linarith), gainX_of_nonpos le_rfl]
    exact le_max_left _ _
  · refine le_max_of_le_right ?_
    have a := le_upd_of_affine h0 h1 c (κ := -κ) (low_isCurve hs.le hκ).mono (j := j)
      (fun a => le_max_right _ _ |>.trans' (by linarith)) (by linarith)
      (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith) (by rw [low, max_eq_right (by linarith)]; ring)
      (by rw [low, max_eq_right (by push_cast; linarith)]; ring)
    have b := h j hj h2
    rw [← sub_eq_add_neg] at a
    linarith

/-- A fixed curve exists, at a bounded distance from the line. -/
theorem exists_fixed_near (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) :
    ∃ w, IsFixed p w ∧ ∃ κ, ∀ j : ℕ, |w j - s * j| ≤ κ := by
  have hs := c.s_pos
  have hh : 0 < 1 - 2 * p := by linarith
  have t0 := c.t_pos
  set κ₂ := (t ^ 2 / s + p * 2) / s with h2
  set κ₁ := p * (p / (1 - 2 * p) ^ 2) / s with h3
  have k2 : 0 ≤ κ₂ := by positivity
  have k1 : 0 ≤ κ₁ := by positivity
  obtain ⟨w, hw, hl, hu⟩ := exists_fixed h0 h1 (low_isCurve hs.le k1) (aff_isCurve hs.le k2)
    (low_le_aff hs.le k1 k2)
    (low_lower h0 h1 c k1 fun j _ hj2 => by
      have a := excess_le h0 h1 (x := s * j - κ₁) (by linarith)
      have b := excess_nonneg h0 h1 (x := s * j - κ₁ + s) (by linarith)
      have e : s * κ₁ = p * (p / (1 - 2 * p) ^ 2) := by rw [h3]; field_simp
      have f : 0 ≤ t ^ 2 / s := by positivity
      have g := mul_le_mul_of_nonneg_left (show drop p s (s * j - κ₁) ≤ p / (1 - 2 * p) ^ 2 by
        rw [drop]; linarith) h0.le
      linarith)
    (aff_upper h0 h1 c k2 (m := 2) (le_gap h0 h1 c) (by rw [h2]; field_simp; exact le_rfl))
  refine ⟨w, hw, max κ₁ κ₂, fun j => abs_le.2 ⟨?_, ?_⟩⟩
  · have a := hl j
    have b := le_max_right 0 (s * j - κ₁)
    rw [low] at a
    linarith [le_max_left κ₁ κ₂]
  · linarith [hu j, aff_le k2 (s := s) j, le_max_right κ₁ κ₂]

/-! ### The limit of the distance -/

/-- The right side of the equation for partial limits. -/
noncomputable def relax (p t s β : ℝ) : ℝ :=
  (p * β + (1 - 2 * p) * (t ^ 2 / s + s * t ^ 3 / 2 + t * β)) / (1 - p)

lemma relax_le (h1 : p < 1 / 2) (c : Consts p t s) {β : ℝ} (h : relax p t s β ≤ β) :
    t ^ 2 / s ^ 2 + t ^ 3 / 2 ≤ β := by
  have hq : 0 < 1 - p := by linarith
  have hh : 0 < 1 - 2 * p := by linarith
  have hs := c.s_pos
  rw [relax, div_le_iff₀ hq] at h
  have a : (1 - 2 * p) * (t ^ 2 / s + s * t ^ 3 / 2) ≤ (1 - 2 * p) * (s * β) := by
    rw [c.s_eq] at h ⊢; linarith
  have b := le_of_mul_le_mul_left a hh
  have d : t ^ 2 / s + s * t ^ 3 / 2 = s * (t ^ 2 / s ^ 2 + t ^ 3 / 2) := by field_simp
  rw [d] at b
  exact le_of_mul_le_mul_left b hs

lemma le_relax (h1 : p < 1 / 2) (c : Consts p t s) {β : ℝ} (h : β ≤ relax p t s β) :
    β ≤ t ^ 2 / s ^ 2 + t ^ 3 / 2 := by
  have hq : 0 < 1 - p := by linarith
  have hh : 0 < 1 - 2 * p := by linarith
  have hs := c.s_pos
  rw [relax, le_div_iff₀ hq] at h
  have a : (1 - 2 * p) * (s * β) ≤ (1 - 2 * p) * (t ^ 2 / s + s * t ^ 3 / 2) := by
    rw [c.s_eq] at h ⊢; linarith
  have b := le_of_mul_le_mul_left a hh
  have d : t ^ 2 / s + s * t ^ 3 / 2 = s * (t ^ 2 / s ^ 2 + t ^ 3 / 2) := by field_simp
  rw [d] at b
  exact le_of_mul_le_mul_left b hs

/-- The comparison term of the equation along the axis, with an error `δ`. -/
noncomputable def model (p t s β δ : ℝ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  (p * β + (1 - 2 * p) * (t ^ 2 / s + t * β + p * excess p (w (j + 1)) - p * excess p (w j) -
    p * gap p t ((j + 1 : ℕ) - β) + δ)) / (1 - p)

lemma model_tendsto (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) {w : ℕ → ℝ}
    (hw : Tendsto w atTop atTop) (β δ : ℝ) :
    Tendsto (model p t s β δ w) atTop (𝓝 (relax p t s β + (1 - 2 * p) * δ / (1 - p))) := by
  have e1 := (excess_tendsto h0 h1).comp hw
  have e2 := e1.comp (tendsto_add_atTop_nat 1)
  have g : Tendsto (fun j : ℕ => gap p t ((j + 1 : ℕ) - β)) atTop
      (𝓝 (-((1 - t) * t ^ 2 / 2) * (1 + t ^ 2))) :=
    (gap_tendsto h0 h1 c).comp (tendsto_atTop_add_const_right _ (-β)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have := ((((((e2.const_mul p).const_add (t ^ 2 / s + t * β)).sub (e1.const_mul p)).sub
    (g.const_mul p)).add_const δ).const_mul (1 - 2 * p)).const_add (p * β) |>.div_const (1 - p)
  have e : relax p t s β + (1 - 2 * p) * δ / (1 - p) = (p * β + (1 - 2 * p) *
      (t ^ 2 / s + t * β + p * 0 - p * 0 - p * (-((1 - t) * t ^ 2 / 2) * (1 + t ^ 2)) + δ)) /
        (1 - p) := by
    rw [relax, ← add_div, c.s_eq]
    congr 1
    linear_combination -(1 - 2 * p) * (1 - t) * t ^ 2 / 2 * c.load
  rw [e]
  exact this

lemma near_eq (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) {w : ℕ → ℝ} (hw : IsFixed p w)
    {j : ℕ} (hj : 1 ≤ j) : (1 - p) * (w j - s * j) = p * (w (j + 1) - s * (j + 1 : ℕ)) +
      (1 - 2 * p) * (t * j + t / s + p * excess p (w (j + 1)) - p * excess p (w j) -
        p * loss p w (j + 1) 0) := by
  have hh : 1 - 2 * p ≠ 0 := by linarith
  have a := upd_near h1 c (hw.nonneg j)
  rw [hw.gain_eq h0 h1 j hj, sub_self] at a
  have b : ((1 - p) * (w j - s * j) - p * (w (j + 1) - s * (j + 1 : ℕ))) / (1 - 2 * p) =
      t * j + t / s + p * excess p (w (j + 1)) - p * excess p (w j) - p * loss p w (j + 1) 0 := by
    linarith
  rw [div_eq_iff hh] at b
  linarith

lemma step_lower (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) {w : ℕ → ℝ} (hw : IsFixed p w)
    (hinf : Tendsto w atTop atTop) {β : ℝ} (h : ∀ᶠ j : ℕ in atTop, β ≤ w j - s * j) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, relax p t s β - ε ≤ w j - s * j := by
  have hq : 0 < 1 - p := by linarith
  have hh : 0 < 1 - 2 * p := by linarith
  have hs := c.s_pos
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  have line : Monotone fun j : ℕ => s * j + β := fun i j hij => by dsimp only; gcongr
  have ev := (tendsto_add_atTop_nat 1).eventually (loss_eventually h0 h1 (w := fun j => s * j + β)
    (w' := w) (J := J) (fun j hj => by linarith [hJ j hj]) (half_pos hε) 0)
  have hδ : relax p t s β - ε < relax p t s β + (1 - 2 * p) * (-(ε / 2)) / (1 - p) := by
    have : (1 - 2 * p) * (ε / 2) / (1 - p) ≤ ε / 2 := by
      rw [div_le_iff₀ hq]; nlinarith
    have e : (1 - 2 * p) * (-(ε / 2)) / (1 - p) = -((1 - 2 * p) * (ε / 2) / (1 - p)) := by ring
    linarith
  filter_upwards [ev, (model_tendsto h0 h1 c hinf β (-(ε / 2))).eventually (lt_mem_nhds hδ),
    (tendsto_add_atTop_nat 1).eventually h, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop β)] with j a b d e f
  refine b.le.trans ?_
  rw [model, div_le_iff₀ hq, mul_comm _ (1 - p), near_eq h0 h1 c hw e]
  have g := loss_le_ren h0 h1 hs c.s_lt.le line (κ := β) (fun _ => le_rfl) (j + 1) 0
  have g2 := ren_eq_gap c (x := (j + 1 : ℕ) - (s * (0 : ℕ) + β)) (by push_cast; linarith)
  have k : t / s = t + t ^ 2 / s := by field_simp; rw [c.s_eq]; ring
  have m := mul_le_mul_of_nonneg_left (a.trans (add_le_add_left g _)) h0.le
  have n := mul_le_mul_of_nonneg_left d h0.le
  simp only [Nat.cast_zero, mul_zero, zero_add] at g2 m
  refine add_le_add n (mul_le_mul_of_nonneg_left ?_ hh.le)
  rw [mul_add, g2] at m
  have : p * (ε / 2) ≤ ε / 2 := by nlinarith
  push_cast at *
  rw [k]
  linarith

lemma step_upper (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) {w : ℕ → ℝ} (hw : IsFixed p w)
    (hinf : Tendsto w atTop atTop) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ᶠ j : ℕ in atTop, w j - s * j ≤ β) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, w j - s * j ≤ relax p t s β + ε := by
  have hq : 0 < 1 - p := by linarith
  have hh : 0 < 1 - 2 * p := by linarith
  have hs := c.s_pos
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  have ev := (tendsto_add_atTop_nat 1).eventually (loss_eventually h0 h1 (w := w)
    (w' := fun j => s * j + β) (J := J) (fun j hj => by linarith [hJ j hj]) (half_pos hε) 0)
  have hδ : relax p t s β + (1 - 2 * p) * (ε / 2) / (1 - p) < relax p t s β + ε := by
    have : (1 - 2 * p) * (ε / 2) / (1 - p) ≤ ε / 2 := by
      rw [div_le_iff₀ hq]; nlinarith
    linarith
  filter_upwards [ev, (model_tendsto h0 h1 c hinf β (ε / 2)).eventually (gt_mem_nhds hδ),
    (tendsto_add_atTop_nat 1).eventually h, eventually_ge_atTop 1] with j a b d e
  refine le_trans ?_ b.le
  rw [model, le_div_iff₀ hq, mul_comm _ (1 - p), near_eq h0 h1 c hw e]
  have g := ren_le_loss h0 h1 hs c.s_lt.le hβ (w := fun j => s * j + β) (fun _ => le_rfl) (j + 1) 0
  have g2 := le_ren_gap c ((j + 1 : ℕ) - (s * (0 : ℕ) + β))
  have k : t / s = t + t ^ 2 / s := by field_simp; rw [c.s_eq]; ring
  have m := mul_le_mul_of_nonneg_left (g.trans a) h0.le
  have n := mul_le_mul_of_nonneg_left d h0.le
  simp only [Nat.cast_zero, mul_zero, zero_add] at g2 m
  refine add_le_add n (mul_le_mul_of_nonneg_left ?_ hh.le)
  rw [mul_add] at m
  have : p * (ε / 2) ≤ ε / 2 := by nlinarith
  push_cast at *
  rw [k]
  linarith

/-- If `w` is a fixed curve and `w(j) - s j` is bounded, then `w(j) - s j` converges to `K`. -/
theorem fixed_tendsto (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) {w : ℕ → ℝ}
    (hw : IsFixed p w) {κ : ℝ} (hκ : ∀ j : ℕ, |w j - s * j| ≤ κ) :
    Tendsto (fun j : ℕ => w j - s * j) atTop (𝓝 (t ^ 2 / s ^ 2 + t ^ 3 / 2)) := by
  have hs := c.s_pos
  have t0 := c.t_pos
  have hinf : Tendsto w atTop atTop := by
    have a : Tendsto (fun j : ℕ => s * (j : ℝ) + -κ) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hs)
    exact tendsto_atTop_mono (fun j => by linarith [(abs_le.1 (hκ j)).1]) a
  set u : ℕ → ℝ := fun j => w j - s * j with hu
  have b1 : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨κ, fun j => (abs_le.1 (hκ j)).2⟩
  have b2 : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨-κ, fun j => (abs_le.1 (hκ j)).1⟩
  have cont : Continuous (relax p t s) := by unfold relax; fun_prop
  have lo : t ^ 2 / s ^ 2 + t ^ 3 / 2 ≤ liminf u atTop := by
    refine relax_le h1 c ?_
    have key : ∀ η > 0, relax p t s (liminf u atTop - η) - η ≤ liminf u atTop := by
      intro η hη
      have a : ∀ᶠ j in atTop, liminf u atTop - η ≤ u j :=
        (eventually_lt_of_lt_liminf (by linarith) b2).mono fun _ h => h.le
      exact le_liminf_of_le b1.isCoboundedUnder_ge (step_lower h0 h1 c hw hinf a hη)
    have lim : Tendsto (fun η => relax p t s (liminf u atTop - η) - η) (𝓝[>] 0)
        (𝓝 (relax p t s (liminf u atTop))) := by
      have : Continuous fun η => relax p t s (liminf u atTop - η) - η := by fun_prop
      have := this.tendsto 0
      simp only [sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto lim (eventually_nhdsWithin_of_forall key)
  have hle := liminf_le_limsup b1 b2
  have pos : 0 < t ^ 2 / s ^ 2 + t ^ 3 / 2 := by positivity
  have hi : limsup u atTop ≤ t ^ 2 / s ^ 2 + t ^ 3 / 2 := by
    refine le_relax h1 c ?_
    have key : ∀ η > 0, limsup u atTop ≤ relax p t s (limsup u atTop + η) + η := by
      intro η hη
      have a : ∀ᶠ j in atTop, u j ≤ limsup u atTop + η :=
        (eventually_lt_of_limsup_lt (by linarith) b1).mono fun _ h => h.le
      exact limsup_le_of_le b2.isCoboundedUnder_le
        (step_upper h0 h1 c hw hinf (by linarith) a hη)
    have lim : Tendsto (fun η => relax p t s (limsup u atTop + η) + η) (𝓝[>] 0)
        (𝓝 (relax p t s (limsup u atTop))) := by
      have : Continuous fun η => relax p t s (limsup u atTop + η) + η := by fun_prop
      have := this.tendsto 0
      simp only [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall key)
  exact tendsto_of_le_liminf_of_limsup_le lo hi b1 b2

end

end OptimalSwitchingCurveForTwoQueuePolling
