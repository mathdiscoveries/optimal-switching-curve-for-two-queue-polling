/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Fluid
public import OptimalSwitchingCurveForTwoQueuePolling.Table

/-!
# The load `p = 10 / 29`

Here `s = 3/5`. A lower solution that is equal to `(3 j + 1) / 5` for `j ≥ 3` shows that the affine
threshold policy with the line `5 i = 3 j + 2` takes only optimal actions off its line.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Set

/-- The lower solution. -/
def wA (j : ℕ) : ℚ :=
  if j = 0 then 0 else if j = 1 then 3 / 5 else if j = 2 then 13 / 10 else (3 * j + 1) / 5

/-- Upper bounds for `loss`, times a million. -/
def tabA : List (List ℤ) :=
  [[], [1137932, 400000], [2263973, 1503449, 700000], [3387879, 2623299, 1851012, 1137932,
    400000], [4513892, 3753314, 3000341, 2284064, 1561713, 868966, 200000]]

lemma checkA_step : ∀ i < 4, ∀ j < 7, clipQ ((i + 1 : ℕ) - wA j) + (1 - 10 / 29) * entry tabA i j +
    10 / 29 * entry tabA (i + 1) (j + 1) ≤ entry tabA (i + 1) j := by decide +kernel

lemma checkA_edge : (∀ j ≤ 7, 0 ≤ entry tabA 0 j) ∧ (∀ i ≤ 4, 0 ≤ entry tabA i 7) ∧
    ((4 : ℕ) : ℚ) ≤ wA 7 := by decide +kernel

lemma checkA_upd : ∀ j < 4, 1 ≤ j →
    gainQ (10 / 29) (wA j) ≤ updQ (10 / 29) wA (entry tabA (j + 1) 0) j := by decide +kernel

lemma wA_big {j : ℕ} (hj : 3 ≤ j) : wA j = (3 * j + 1) / 5 := by
  rw [wA, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

lemma wA_curve : IsCurve fun j => (wA j : ℝ) := by
  refine ⟨monotone_nat_of_le_succ fun j => ?_, by simp [wA], 1, fun j => ?_⟩
  · have : wA j ≤ wA (j + 1) := by
      rcases Nat.lt_or_ge j 3 with hj | hj
      · interval_cases j <;> decide +kernel
      · rw [wA_big hj, wA_big (by omega)]; push_cast; linarith
    exact_mod_cast this
  · have : wA j ≤ 1 * (j + 1) := by
      rcases Nat.lt_or_ge j 3 with hj | hj
      · interval_cases j <;> decide +kernel
      · rw [wA_big hj]
        have : (0 : ℚ) ≤ j := Nat.cast_nonneg j
        linarith
    exact_mod_cast this

section
variable {p s t : ℝ} {w w' : ℕ → ℝ}

/-- `loss p w i j` depends only on the curve from `j` on. -/
lemma loss_tail (h0 : 0 < p) (h1 : p < 1 / 2) (i : ℕ) :
    ∀ j, (∀ k, j ≤ k → w' k ≤ w k) → loss p w i j ≤ loss p w' i j := by
  induction i with
  | zero => intro j _; simp [loss]
  | succ i ih =>
    intro j h
    rw [loss, loss]
    refine (loss_summable h0 h1 w i j).tsum_le_tsum (fun a => ?_) (loss_summable h0 h1 w' i j)
    have h2 : j ≤ j + a := Nat.le_add_right j a
    refine mul_le_mul_of_nonneg_left (add_le_add (clip_mono (by linarith [h _ h2]))
      (mul_le_mul_of_nonneg_left (ih _ fun k hk => h k (h2.trans hk)) (by linarith)))
        (pow_pos h0 a).le

lemma diff_step (h0 : 0 < p) (h1 : p < 1 / 2) {i j : ℕ} {c x y z : ℝ}
    (hc : clip ((i + 1 : ℕ) - w j) ≤ clip ((i + 1 : ℕ) - w' j) + c)
    (hx : loss p w i j ≤ loss p w' i j + x)
    (hy : loss p w (i + 1) (j + 1) ≤ loss p w' (i + 1) (j + 1) + y)
    (hz : c + (1 - p) * x + p * y ≤ z) : loss p w (i + 1) j ≤ loss p w' (i + 1) j + z := by
  rw [loss_step h0 h1, loss_step h0 h1 w']
  have e := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1 - p by linarith)
  have f := mul_le_mul_of_nonneg_left hy h0.le
  linarith

/-- The lower bound for the equation at an index where the curve is affine, if `loss` is known up
to `m`. -/
lemma le_upd_of_loss (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) {κ m : ℝ} {j : ℕ}
    (e0 : 0 ≤ s * j + κ) (hκ : κ ≤ j + 1) (e1 : w j = s * j + κ)
    (e2 : w (j + 1) = s * (j + 1 : ℕ) + κ)
    (hl : loss p w (j + 1) 0 ≤ ren p s ((j + 1 : ℕ) - (s * (0 : ℕ) + κ)) + m) :
    t ^ 2 / s - s * κ - p * drop p s (s * j + κ) - p * m ≤ upd p w j - gainX p (w j) := by
  have hs := c.s_pos
  have hh : 0 < 1 - 2 * p := by linarith
  have a := upd_near h1 c (w := w) (j := j) (by rw [e1]; exact e0)
  have d := ren_eq_gap c (x := (j + 1 : ℕ) - (s * (0 : ℕ) + κ)) (by push_cast; linarith)
  have e := gap_nonpos h0 h1 c ((j + 1 : ℕ) - (s * (0 : ℕ) + κ))
  have b' := mul_le_mul_of_nonneg_left hl h0.le
  have e' := mul_nonpos_of_nonneg_of_nonpos h0.le e
  have g : ((1 - p) * (w j - s * j) - p * (w (j + 1) - s * (j + 1 : ℕ))) / (1 - 2 * p) = κ := by
    rw [e1, e2, div_eq_iff hh.ne']; ring
  rw [g] at a
  have k : t / s = t + t ^ 2 / s := by field_simp; rw [c.s_eq]; ring
  have l : s * κ = κ - t * κ := by rw [c.s_eq]; ring
  have m' : drop p s (s * j + κ) = excess p (w j) - excess p (w (j + 1)) := by
    rw [drop, e1, e2]; congr 2; push_cast; ring
  rw [m', a]
  push_cast at *
  nlinarith

end

/-- The line that the lower solution follows for `j ≥ 3`. -/
noncomputable def lineA (j : ℕ) : ℝ := 3 / 5 * j + 1 / 5

lemma lossA_le {i : ℕ} (hi : 5 ≤ i) : loss (10 / 29) (fun j => (wA j : ℝ)) i 0 ≤
    loss (10 / 29) lineA i 0 + 7 / 50 := by
  have h0 : (0 : ℝ) < 10 / 29 := by norm_num
  have h1 : (10 / 29 : ℝ) < 1 / 2 := by norm_num
  have w0 : ((wA 0 : ℚ) : ℝ) = 0 := by norm_num [wA]
  have w1 : ((wA 1 : ℚ) : ℝ) = 3 / 5 := by norm_num [wA]
  have w2 : ((wA 2 : ℚ) : ℝ) = 13 / 10 := by norm_num [wA]
  have l0 : lineA 0 = 1 / 5 := by norm_num [lineA]
  have l1 : lineA 1 = 4 / 5 := by norm_num [lineA]
  have l2 : lineA 2 = 7 / 5 := by norm_num [lineA]
  have c3 : ∀ i, loss (10 / 29) (fun j => (wA j : ℝ)) i 3 ≤ loss (10 / 29) lineA i 3 + 0 := by
    intro i
    rw [add_zero]
    refine loss_tail h0 h1 i 3 fun k hk => ?_
    rw [wA_big hk, lineA]; push_cast; linarith
  have z : ∀ j, loss (10 / 29) (fun j => (wA j : ℝ)) 0 j ≤ loss (10 / 29) lineA 0 j + 0 := by
    intro j; simp [loss]
  -- the values of `clip` that occur
  have a2 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 0) (j := 2) (c := 0)
    (z := 0) (by rw [w2, l2]; norm_num [clip]) (z 2) (c3 1) (by norm_num)
  have b2 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 1) (j := 2) (c := 1 / 10)
    (z := 1 / 10) (by rw [w2, l2]; norm_num [clip]) a2 (c3 2) (by norm_num)
  have far : ∀ i : ℕ, 2 ≤ i → ∀ x : ℝ, x ≤ 2 → clip ((i + 1 : ℕ) - x) = 1 := by
    intro i hi x hx
    have : (2 : ℝ) ≤ i := by exact_mod_cast hi
    exact clip_of_one_le (by push_cast; linarith)
  have d2 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 2) (j := 2) (c := 0)
    (z := 33 / 500) (by rw [w2, l2, far 2 le_rfl _ (by norm_num), far 2 le_rfl _ (by norm_num)]; simp)
    b2 (c3 3) (by norm_num)
  have e2 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 3) (j := 2) (c := 0)
    (z := 11 / 250) (by rw [w2, l2, far 3 (by norm_num) _ (by norm_num),
      far 3 (by norm_num) _ (by norm_num)]; simp) d2 (c3 4) (by norm_num)
  have f2 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 4) (j := 2) (c := 0)
    (z := 3 / 100) (by rw [w2, l2, far 4 (by norm_num) _ (by norm_num),
      far 4 (by norm_num) _ (by norm_num)]; simp) e2 (c3 5) (by norm_num)
  have a1 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 0) (j := 1) (c := 1 / 5)
    (z := 1 / 5) (by rw [w1, l1]; norm_num [clip]) (z 1) a2 (by norm_num)
  have b1 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 1) (j := 1) (c := 0)
    (z := 83 / 500) (by rw [w1, l1]; norm_num [clip]) a1 b2 (by norm_num)
  have d1 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 2) (j := 1) (c := 0)
    (z := 33 / 250) (by rw [w1, l1, far 2 le_rfl _ (by norm_num), far 2 le_rfl _ (by norm_num)]; simp)
    b1 d2 (by norm_num)
  have e1 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 3) (j := 1) (c := 0)
    (z := 51 / 500) (by rw [w1, l1, far 3 (by norm_num) _ (by norm_num),
      far 3 (by norm_num) _ (by norm_num)]; simp) d1 e2 (by norm_num)
  have f1 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 4) (j := 1) (c := 0)
    (z := 2 / 25) (by rw [w1, l1, far 4 (by norm_num) _ (by norm_num),
      far 4 (by norm_num) _ (by norm_num)]; simp) e1 f2 (by norm_num)
  have a0 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 0) (j := 0) (c := 1 / 5)
    (z := 27 / 100) (by rw [w0, l0]; norm_num [clip]) (z 0) a1 (by norm_num)
  have b0 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 1) (j := 0) (c := 0)
    (z := 47 / 200) (by rw [w0, l0]; norm_num [clip]) a0 b1 (by norm_num)
  have d0 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 2) (j := 0) (c := 0)
    (z := 1 / 5) (by rw [w0, l0, far 2 le_rfl _ (by norm_num), far 2 le_rfl _ (by norm_num)]; simp)
    b0 d1 (by norm_num)
  have e0 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 3) (j := 0) (c := 0)
    (z := 167 / 1000) (by rw [w0, l0, far 3 (by norm_num) _ (by norm_num),
      far 3 (by norm_num) _ (by norm_num)]; simp) d0 e1 (by norm_num)
  have f0 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 4) (j := 0) (c := 0)
    (z := 7 / 50) (by rw [w0, l0, far 4 (by norm_num) _ (by norm_num),
      far 4 (by norm_num) _ (by norm_num)]; simp) e0 f1 (by norm_num)
  have all : ∀ n : ℕ,
      loss (10 / 29) (fun j => (wA j : ℝ)) (5 + n) 2 ≤ loss (10 / 29) lineA (5 + n) 2 + 3 / 100 ∧
      loss (10 / 29) (fun j => (wA j : ℝ)) (5 + n) 1 ≤ loss (10 / 29) lineA (5 + n) 1 + 2 / 25 ∧
      loss (10 / 29) (fun j => (wA j : ℝ)) (5 + n) 0 ≤ loss (10 / 29) lineA (5 + n) 0 + 7 / 50 := by
    intro n
    induction n with
    | zero => exact ⟨f2, f1, f0⟩
    | succ n ih =>
      obtain ⟨i2, i1, i0⟩ := ih
      have g2 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 5 + n) (j := 2)
        (c := 0) (z := 3 / 100) (by rw [w2, l2, far _ (by omega) _ (by norm_num),
          far _ (by omega) _ (by norm_num)]; simp) i2 (c3 _) (by norm_num)
      have g1 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 5 + n) (j := 1)
        (c := 0) (z := 2 / 25) (by rw [w1, l1, far _ (by omega) _ (by norm_num),
          far _ (by omega) _ (by norm_num)]; simp) i1 g2 (by norm_num)
      have g0 := diff_step (w := fun j => (wA j : ℝ)) (w' := lineA) h0 h1 (i := 5 + n) (j := 0)
        (c := 0) (z := 7 / 50) (by rw [w0, l0, far _ (by omega) _ (by norm_num),
          far _ (by omega) _ (by norm_num)]; simp) i0 g1 (by norm_num)
      exact ⟨g2, g1, g0⟩
  have := (all (i - 5)).2.2
  rwa [show 5 + (i - 5) = i by omega] at this

lemma root_of_eq {p x : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) (hx0 : 0 < x) (hx1 : x < 1)
    (h : p * x ^ 2 - x + p = 0) : rootT p = x := ((rootT_iff h0 h1 x).1 ⟨hx0, hx1, h⟩).symm

lemma rootA : rootT (10 / 29) = 2 / 5 :=
  root_of_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma slopeA : slopeS (10 / 29) = 3 / 5 := by rw [slopeS, rootA]; norm_num

theorem wA_le (j : ℕ) : (wA j : ℝ) ≤ curveW (10 / 29) j := by
  have h0 : (0 : ℝ) < 10 / 29 := by norm_num
  have h1 : (10 / 29 : ℝ) < 1 / 2 := by norm_num
  have c := consts h0 h1
  rw [rootA, slopeA] at c
  refine le_curveW h0 h1 wA_curve (fun j hj => le_max_of_le_right ?_) j
  rcases Nat.lt_or_ge j 4 with h4 | h4
  · have cast : (((10 / 29 : ℚ)) : ℝ) = 10 / 29 := by norm_num
    have L := loss_le_table (P := 10 / 29) (W := wA) (I := 4) (J := 7) (L := entry tabA)
      (by rw [cast]; exact h0) (by rw [cast]; exact h1) wA_curve.mono checkA_edge.2.2 checkA_edge.1
      checkA_edge.2.1 checkA_step (j + 1) (by omega) 0 (by norm_num)
    have a : (gainQ (10 / 29) (wA j) : ℝ) ≤ (updQ (10 / 29) wA (entry tabA (j + 1) 0) j : ℝ) := by
      exact_mod_cast checkA_upd j h4 hj
    rw [updQ_cast, ← gainQ_cast, cast] at a
    rw [cast] at L
    linarith
  · have h4' : (4 : ℝ) ≤ j := by exact_mod_cast h4
    have e1 : (wA j : ℝ) = 3 / 5 * j + 1 / 5 := by rw [wA_big (by omega)]; push_cast; ring
    have e2 : (wA (j + 1) : ℝ) = 3 / 5 * (j + 1 : ℕ) + 1 / 5 := by
      rw [wA_big (by omega)]; push_cast; ring
    have b := loss_le_ren h0 h1 c.s_pos c.s_lt.le (w := lineA) (κ := 1 / 5)
      (fun a b hab => by
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        rw [lineA, lineA]; linarith) (fun a => le_of_eq rfl) (j + 1) 0
    have key := le_upd_of_loss h0 h1 c (w := fun j => (wA j : ℝ)) (κ := 1 / 5) (m := 7 / 50) (j := j)
      (by positivity) (by linarith) e1 e2 ((lossA_le (by omega)).trans (by linarith))
    have d := drop_anti h0 h1 c.s_pos.le c.s_lt.le (x := 13 / 5) (y := 3 / 5 * j + 1 / 5)
      (by norm_num) (by linarith)
    have x1 := excess_add h1 2 (y := 3 / 5) (by norm_num) (by norm_num)
    have x2 := excess_add h1 3 (y := 1 / 5) (by norm_num) (by norm_num)
    have d' : drop (10 / 29) (3 / 5) (13 / 5) ≤ 1 / 4 := by
      rw [drop, show (13 / 5 : ℝ) + 3 / 5 = ((3 : ℕ) : ℝ) + 1 / 5 by norm_num,
        show (13 / 5 : ℝ) = ((2 : ℕ) : ℝ) + 3 / 5 by norm_num, x1, x2]
      norm_num
    norm_num at key ⊢
    linarith

end OptimalSwitchingCurveForTwoQueuePolling
