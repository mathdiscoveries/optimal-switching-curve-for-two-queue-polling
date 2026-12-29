/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Values
public import OptimalSwitchingCurveForTwoQueuePolling.Fluid

/-!
# Opposite signs at the endpoints in Section 12

The left sign uses the fluid bound. For the right sign the second diagonal
determines the clipped deficit under a contrary assumption. The third diagonal
then contradicts that assumption.
-/

@[expose] public section
namespace OptimalSwitchingCurveForTwoQueuePolling

theorem tie_left : diffD (3/10) 2 3 < 0 := by
  have h₀ : (0 : ℝ) < 3/10 := by norm_num
  have h₁ : (3/10 : ℝ) < 1/2 := by norm_num
  have ht := root_of_family h₀ h₁ (m := 3) (by decide) (by norm_num)
  norm_num at ht
  have h := (curveW_near_line h₀ h₁ ht.le (j := 3) (by decide)).1
  norm_num [slopeS, ht] at h
  exact (diffD_neg_iff h₀ h₁ 3 (by decide : 1 ≤ 2)).2 (by norm_num; exact h)

section
local notation "P" => (2/5 : ℝ)
variable {w : ℕ → ℝ}

private lemma two_gain : gainX P 2 = 40/9 := by
  rw [gainX_of_nonneg (by norm_num), show (2 : ℝ) = ↑(2 : ℕ) by norm_num, gainH_nat]
  norm_num [gridH]

private lemma second_diag (hw : IsFixed P w) (h : 2 ≤ w 3) :
    2 - w 2 = 13720/20491 ∧ loss P w 2 2 = 2 - w 2 ∧
    loss P w 2 1 < 1.4616 ∧ loss P w 2 0 < 2.2621 := by
  have h₀ : 0 < P := by norm_num
  have h₁ : P < 1/2 := by norm_num
  have w1 := hw.one_lt h₀ h₁
  have w2 := hw.one_lt_two h₀ h₁
  have e11 := (hw.first_value h₀ h₁).2
  rw [dif, gainX_of_nonpos (by push_cast; linarith)] at e11
  have e10 := loss_step h₀ h₁ w 0 0
  rw [hw.zero, clip_of_one_le (by norm_num), show loss P w 0 0 = 0 by simp [loss]] at e10
  have e22 := loss_step h₀ h₁ w 1 2
  rw [loss_eq_zero hw.mono 1 2 (by push_cast; exact w2.le),
    loss_eq_zero hw.mono 2 3 (by push_cast; exact h)] at e22
  have e21 := loss_step h₀ h₁ w 1 1
  rw [clip_of_one_le (by push_cast; linarith)] at e21
  have e20 := loss_step h₀ h₁ w 1 0
  rw [hw.zero, clip_of_one_le (by norm_num)] at e20
  have e2 := hw.gain_two h₀ h₁
  norm_num at e11 e10 e22 e21 e20
  have u : w 2 < 2 := by
    apply (gainX_lt_iff h₀ h₁ (hw.nonneg 2) (by norm_num)).mp
    linarith [two_gain, clip_le_one (2 - w 2)]
  rw [clip_of_mem (by linarith) (by linarith)] at e22
  have he := gainH_add P 1 (y := w 2 - 1) (by linarith) (by linarith)
  rw [show (↑(1 : ℕ) : ℝ) + (w 2 - 1) = w 2 by push_cast; ring] at he
  norm_num [gridH] at he
  rw [gainX_of_nonneg (hw.nonneg 2)] at e2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma third_diag (hw : IsFixed P w) (h : 2 ≤ w 3) : False := by
  have h₀ : 0 < P := by norm_num
  have h₁ : P < 1/2 := by norm_num
  obtain ⟨hx, e22, e21, e20⟩ := second_diag hw h
  have ub (j : ℕ) : loss P w 3 j ≤ 1 + (1-P) * loss P w 2 j + P * loss P w 3 (j+1) := by
    rw [loss_step h₀ h₁ w 2 j]
    gcongr
    exact clip_le_one _
  have e33 : loss P w 3 3 ≤ 5/3 := by
    have e := ub 3
    rw [loss_eq_zero hw.mono 2 3 (by push_cast; exact h)] at e
    linarith [loss_anti_right h₀ h₁ hw.mono 3 3 4 (by decide)]
  have e32 : loss P w 3 2 < 2.0687 := by linarith [ub 2]
  have e31 : loss P w 3 1 < 2.7045 := by linarith [ub 1]
  have e30 : loss P w 3 0 < 3.4391 := by linarith [ub 0]
  have w1 := hw.one_lt h₀ h₁
  have e := hw.diag_eq h₀ h₁ 3
  rw [diag, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at e
  norm_num at e
  rw [dif_nil, dif, dif, dif, hw.zero, loss_eq_zero hw.mono 1 2 (by push_cast; linarith),
    gainX_of_nonpos (by push_cast; linarith : w 1 - (2 : ℕ) ≤ 0),
    gainX_of_nonpos (by norm_num : (0 : ℝ) - (3 : ℕ) ≤ 0),
    gainX_of_nonneg (by push_cast; linarith : 0 ≤ w 2 - (1 : ℕ)),
    gainH_unit h₁ (by push_cast; linarith) (by push_cast; linarith)] at e
  norm_num at e
  have hh : w 3 < 2 := (gainX_lt_iff h₀ h₁ (hw.nonneg 3) (by norm_num)).mp
    (by linarith [two_gain])
  exact h.not_gt hh

theorem tie_right : 0 < diffD P 2 3 := by
  have h₀ : 0 < P := by norm_num
  have h₁ : P < 1/2 := by norm_num
  apply (diffD_pos_iff h₀ h₁ 3 (by decide : 1 ≤ 2)).mpr
  push_cast
  exact lt_of_not_ge (third_diag (curveW_isFixed h₀ h₁))

end
end OptimalSwitchingCurveForTwoQueuePolling
