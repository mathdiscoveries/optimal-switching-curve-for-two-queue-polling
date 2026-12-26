/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import OptimalSwitchingCurveForTwoQueuePolling.Loads
public import OptimalSwitchingCurveForTwoQueuePolling.Shape

/-!
# First values, and other explicit facts about the switching curve

Throughout `0 < p < 1/2` and `q = 1 - p`. This file proves the exact values
`W(1) = q (1 + p) / (1 + p q)` and `D(1, 1) = p / (1 + p q)`, the bound `W(2) > 1`, the limit
`N(j) / j → s`, the formula `N(j) = ⌊s j + K⌋` for large `j` at rational `s`, the identity for the
curve equation along a line, a sharp bracket for the threshold in part (c), and the case of equal
holding costs, in which all policies have the same cost.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter Set
open scoped Topology

variable {p : ℝ}

/-! ### Identities between the constants -/

/-- With `h = 1 - 2 p`, `r = p / (1 - p)` and `μ = (1 - p) + p s`: the ratios `p / h`, `r` and
`p / μ` in terms of `t` and `s`. -/
lemma Consts.ratios {t s : ℝ} (c : Consts p t s) (h1 : p < 1 / 2) :
    p / (1 - 2 * p) = t / s ^ 2 ∧ p / (1 - p) = t / (s + t ^ 2) ∧ p / ((1 - p) + p * s) = t := by
  have hs := c.s_pos
  have ht := c.t_pos
  have u : 0 < 1 + t ^ 2 := by positivity
  have hm : (1 - p) + p * s ≠ 0 := fun h => by
    have := c.mu_mul
    rw [h, zero_mul] at this; exact zero_ne_one this
  have a := c.load
  have b := c.h_mul
  have d := c.mu_mul
  have e := c.s_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_div_iff (by linarith) (by positivity)]
    refine mul_right_cancel₀ u.ne' ?_
    linear_combination s ^ 2 * a - t * b
  · rw [div_eq_div_iff (by linarith) (by positivity), e]
    linear_combination a
  · rw [div_eq_iff hm]
    refine mul_right_cancel₀ u.ne' ?_
    linear_combination a - t * d

/-! ### The first two values -/

section values
variable {w : ℕ → ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w)
include h0 h1 hw

/-- The vanishing of the second diagonal sum. -/
lemma IsFixed.gain_two : gainX p (w 2) = loss p w 1 1 + loss p w 2 0 := by
  have a := hw.diag_eq h0 h1 2
  have b := hw.one_lt h0 h1
  rw [diag, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at a
  norm_num at a
  rw [dif_nil, dif, dif, hw.zero, gainX_of_nonpos (by push_cast; linarith : w 1 - (1 : ℕ) ≤ 0),
    gainX_of_nonpos (by norm_num : (0 : ℝ) - (2 : ℕ) ≤ 0)] at a
  linarith

theorem IsFixed.one_lt_two : 1 < w 2 := by
  have hq : 0 < 1 - p := by linarith
  have w1 := hw.one_lt h0 h1
  have a := hw.gain_two h0 h1
  have b : loss p w 2 0 = 1 + (1 - p) * loss p w 1 0 + p * loss p w 2 1 := by
    have := loss_step h0 h1 w 1 0
    rwa [hw.zero, clip_of_one_le (by norm_num)] at this
  have c : loss p w 2 1 = 1 + (1 - p) * loss p w 1 1 + p * loss p w 2 2 := by
    have := loss_step h0 h1 w 1 1
    rwa [clip_of_one_le (by push_cast; linarith)] at this
  have d1 := one_le_loss h0 h1 hw.toIsCurve
  have d2 := loss_nonneg h0 h1 w 1 1
  have d3 := loss_nonneg h0 h1 w 2 2
  have e : 1 / (1 - p) < 2 := by rw [div_lt_iff₀ hq]; linarith
  have f : gainX p 1 = 1 / (1 - p) := by
    rw [gainX_of_nonneg zero_le_one, gainH_unit h1 zero_le_one le_rfl]
  refine (gainX_lt_iff h0 h1 zero_le_one (hw.nonneg 2)).1 ?_
  have g : 1 ≤ loss p w 2 1 := by rw [c]; nlinarith [mul_nonneg hq.le d2, mul_nonneg h0.le d3]
  rw [f, a, b]
  nlinarith

theorem IsFixed.first_value : w 1 = (1 - p) * (1 + p) / (1 + p * (1 - p)) ∧
    dif p w 1 1 = p / (1 + p * (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  have hd : 0 < 1 + p * (1 - p) := by positivity
  have w1 := hw.one_lt h0 h1
  have w2 := hw.one_lt_two h0 h1
  have z : loss p w 1 2 = 0 := loss_eq_zero hw.mono 1 2 (by push_cast; exact w2.le)
  have a : loss p w 1 1 = 1 - w 1 := by
    have := loss_step h0 h1 w 0 1
    rw [clip_of_mem (by push_cast; linarith) (by push_cast; linarith [hw.nonneg 1])] at this
    simp only [zero_add, Nat.reduceAdd, z] at this
    simpa [loss] using this
  have b : loss p w 1 0 = 1 + p * (1 - w 1) := by
    have := loss_step h0 h1 w 0 0
    rw [hw.zero, clip_of_one_le (by norm_num)] at this
    simp only [zero_add, a] at this
    simpa [loss] using this
  have c := hw.diag_eq h0 h1 1
  rw [diag_one hw.toIsCurve, b, gainX_of_nonneg (hw.nonneg 1), gainH_unit h1 (hw.nonneg 1) w1.le]
    at c
  have e : w 1 = (1 - p) * (1 + p) / (1 + p * (1 - p)) := by
    rw [eq_div_iff hd.ne']
    field_simp at c
    linarith
  refine ⟨e, ?_⟩
  rw [dif, a, gainX_of_nonpos (by push_cast; linarith), sub_zero, e]
  field_simp
  ring

end values

/-- The exact values `W(1)` and `D(1, 1)`, the bounds `W(1) < 1 < W(2)`, and the only optimal
action at the state `(1, 1)`, which is idle. -/
theorem first_values (h0 : 0 < p) (h1 : p < 1 / 2) :
    curveW p 1 = (1 - p) * (1 + p) / (1 + p * (1 - p)) ∧
      diffD p 1 1 = p / (1 + p * (1 - p)) ∧ curveW p 1 < 1 ∧ 1 < curveW p 2 ∧
      IsOptimalAction p (1, 1) false ∧ ¬ IsOptimalAction p (1, 1) true := by
  have hw := curveW_isFixed h0 h1
  have a := hw.one_lt h0 h1
  refine ⟨(hw.first_value h0 h1).1, ?_, a, hw.one_lt_two h0 h1, ?_, ?_⟩
  · rw [hw.diffD_eq h0 h1 1 le_rfl]; exact (hw.first_value h0 h1).2
  · rw [idle_iff h0 h1 1 le_rfl]; push_cast; exact a.le
  · rw [busy_iff h0 h1 1 le_rfl]; push_cast; exact not_le.2 a

/-- Idle is the only optimal action at each state `(i, 0)` with `i ≥ 1`. -/
theorem idle_at_edge (h0 : 0 < p) (h1 : p < 1 / 2) {i : ℕ} (hi : 1 ≤ i) :
    IsOptimalAction p (i, 0) false ∧ ¬ IsOptimalAction p (i, 0) true := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  rw [idle_iff h0 h1 0 hi, busy_iff h0 h1 0 hi, (curveW_isFixed h0 h1).zero]
  exact ⟨hi'.le, not_le.2 hi'⟩

/-! ### The staircase -/

lemma staircase_near (h0 : 0 < p) (h1 : p < 1 / 2) (j : ℕ) :
    |(staircase p j : ℝ) - curveW p j| ≤ 1 := by
  have hw := curveW_isFixed h0 h1
  have a := hw.nonneg j
  have b := Nat.le_ceil (curveW p j)
  have c := Nat.ceil_lt_add_one a
  rw [staircase_eq h0 h1, abs_le]
  rcases Nat.eq_zero_or_pos ⌈curveW p j⌉₊ with h | h
  · rw [h] at b ⊢
    norm_num at b ⊢
    constructor <;> linarith
  · rw [Nat.cast_pred h]
    constructor <;> linarith

/-- The staircase has slope `s`: `N(j) / j → s`. -/
theorem staircase_div_tendsto (h0 : 0 < p) (h1 : p < 1 / 2) :
    Tendsto (fun j : ℕ => (staircase p j : ℝ) / j) atTop (𝓝 (slopeS p)) := by
  obtain ⟨κ, hκ⟩ := curveW_near h0 h1
  have k : Tendsto (fun j : ℕ => (κ + 1) / (j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ k
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have e : (staircase p j : ℝ) / j - slopeS p = (staircase p j - slopeS p * j) / j := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hj']
  gcongr
  have := abs_sub_le (staircase p j : ℝ) (curveW p j) (slopeS p * j)
  linarith [hκ j, staircase_near h0 h1 j]

/-- If `s = a / b` in lowest terms, then `N(j) = ⌊s j + K⌋` for all large `j`. -/
theorem staircase_eq_floor (h0 : 0 < p) (h1 : p < 1 / 2) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (h : slopeS p = a / b) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → staircase p j = ⌊slopeS p * j + interceptK p⌋₊ := by
  obtain ⟨J, hJ⟩ := side_iff h0 h1 ha hb hab h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨J, fun j hj => ?_⟩
  have pos : 0 ≤ slopeS p * j + interceptK p := by
    have := (consts h0 h1).s_pos
    have := interceptK_pos h0 h1
    positivity
  have e : {i : ℕ | 1 ≤ i ∧ diffD p i j < 0} =
      ↑(Finset.Icc 1 ⌊slopeS p * j + interceptK p⌋₊) := by
    ext i
    simp only [mem_ofPred_eq, Finset.coe_Icc, mem_Icc, and_congr_right_iff]
    intro hi
    rw [diffD_neg_iff h0 h1 j hi, (hJ i j hj).1, Nat.le_floor_iff pos]
    have ne := intercept_ne h0 h1 ha hb hab h ((b : ℤ) * i - a * j)
    push_cast at ne
    have k : b * (slopeS p * j + interceptK p) = a * j + b * interceptK p := by
      rw [h]; field_simp
    constructor
    · intro h2
      refine le_of_mul_le_mul_left ?_ hb'
      rw [k]; linarith
    · intro h2
      have := mul_le_mul_of_nonneg_left h2 hb'.le
      rw [k] at this
      exact lt_of_le_of_ne (by linarith) ne
  rw [staircase, e, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]

/-! ### The curve equation along a line -/

/-- The identity (8.1) of the written proof. If `w` agrees with the line `s j + κ` at `j` and
`j + 1`, and `0 ≤ κ ≤ j + 1`, the defect of the curve equation at `j` is the sum of an explicit
constant, a term with `drop`, a renewal term with `gap` and the error made by replacing `w` with
the line in the sum `P`. -/
theorem upd_on_line (h0 : 0 < p) (h1 : p < 1 / 2) {w : ℕ → ℝ} {κ : ℝ} {j : ℕ} (k0 : 0 ≤ κ)
    (k1 : κ ≤ j + 1) (e1 : w j = slopeS p * j + κ) (e2 : w (j + 1) = slopeS p * (j + 1 : ℕ) + κ) :
    upd p w j - gainX p (w j) = rootT p ^ 2 / slopeS p - slopeS p * κ -
      p * drop p (slopeS p) (slopeS p * j + κ) - p * gap p (rootT p) (j + 1 - κ) -
      p * (loss p w (j + 1) 0 - ren p (slopeS p) (j + 1 - κ)) := by
  have c := consts h0 h1
  have hs := c.s_pos
  have hh : 1 - 2 * p ≠ 0 := by linarith
  have a : 0 ≤ w j := by rw [e1]; positivity
  have g := ren_eq_gap (p := p) c (x := j + 1 - κ) (by linarith)
  have e3 : w (j + 1) = slopeS p * j + κ + slopeS p := by rw [e2]; push_cast; ring
  rw [upd_near h1 c a, drop, e3, e1]
  have k : ((1 - p) * (slopeS p * j + κ - slopeS p * j) -
      p * (slopeS p * j + κ + slopeS p - slopeS p * (j + 1 : ℕ))) / (1 - 2 * p) = κ := by
    rw [div_eq_iff hh]; push_cast; ring
  have m : rootT p / slopeS p - rootT p = rootT p ^ 2 / slopeS p := by
    rw [c.s_eq]
    have := c.t_lt
    field_simp [show 1 - rootT p ≠ 0 by linarith]
    ring
  have n : slopeS p * κ = κ - rootT p * κ := by rw [c.s_eq]; ring
  rw [k, ← m, n]
  linear_combination -g

/-! ### The threshold in part (c) -/

/-- The solution `τ` of the threshold equation in `(0, 1)` satisfies `0.36988 < τ < 0.36989`, and
`0.32536 < τ / (1 + τ ^ 2) < 0.32538`. -/
theorem threshold_sharp {τ : ℝ} (t0 : 0 < τ) (t1 : τ < 1)
    (h : τ / (1 - τ) ^ 2 + τ ^ 2 / 2 = 1) :
    0.36988 < τ ∧ τ < 0.36989 ∧ 0.32536 < τ / (1 + τ ^ 2) ∧ τ / (1 + τ ^ 2) < 0.32538 := by
  have h' : ratioK τ = 1 := h
  have a : 0.36988 < τ := by
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with h2 | h2
    · have := ratioK_lt t0 h2 (by norm_num)
      rw [h'] at this; norm_num [ratioK] at this
    · rw [h2] at h'; norm_num [ratioK] at h'
  have b : τ < 0.36989 := by
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with h2 | h2
    · have := ratioK_lt (by norm_num) h2 t1
      rw [h'] at this; norm_num [ratioK] at this
    · rw [← h2] at h'; norm_num [ratioK] at h'
  refine ⟨a, b, lt_trans ?_ (load_lt (by norm_num) a t1),
    (load_lt t0 b (by norm_num)).trans ?_⟩ <;> norm_num

/-! ### Equal holding costs -/

/-- If the two holding costs are equal, all policies have the same expected cost. -/
theorem expectedCost_equal (p c : ℝ) (π π' : Policy) (x₀ : ℕ × ℕ) (T : ℝ) :
    expectedCost p c c π x₀ T = expectedCost p c c π' x₀ T := by
  have e : ∀ (ρ : Policy) ω (u : ℝ), c * ((stateAt ρ x₀ ω u).1 : ℝ) + c * (stateAt ρ x₀ ω u).2 =
      c * (((stateAt ρ x₀ ω u).1 + (stateAt ρ x₀ ω u).2 : ℕ) : ℝ) := fun ρ ω u => by
    push_cast; ring
  simp only [expectedCost, e, size_stateAt π π' x₀]

theorem minimizesFrom_equal (p c : ℝ) (π : Policy) (x₀ : ℕ × ℕ) : MinimizesFrom p c c π x₀ := by
  intro π'
  rw [averageCost, averageCost]
  simp only [expectedCost_equal p c π π' x₀, le_refl]

end OptimalSwitchingCurveForTwoQueuePolling
