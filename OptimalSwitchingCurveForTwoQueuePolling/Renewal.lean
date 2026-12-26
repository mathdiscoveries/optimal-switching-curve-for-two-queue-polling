/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Curve
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The renewal function

Let `0 < p < 1/2` and `0 < s ≤ 1`. For steps of length `1` (probability `q`) and `s` (probability
`p`), `ren p s x` is the expected sum of `clip (x - T_n)` over the partial sums `T_n`. It is defined
by a recursion that stops, because each step is at least `s`. For `s = 1 - t`, the function `gap` is
`ren` minus `(1 + t²) max(x, 0)`.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Set Filter
open scoped Topology

/-- The expected sum of the first `n` terms. -/
noncomputable def renN (p s : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => clip x + (1 - p) * renN p s n (x - 1) + p * renN p s n (x - s)

/-- The renewal function. -/
noncomputable def ren (p s x : ℝ) : ℝ := renN p s ⌈x / s⌉₊ x

section
variable {p s t : ℝ}

lemma renN_of_nonpos (hs : 0 < s) (n : ℕ) : ∀ x ≤ (0 : ℝ), renN p s n x = 0 := by
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    rw [renN, clip_of_nonpos hx, ih _ (by linarith), ih _ (by linarith)]
    ring

lemma renN_succ (hs : 0 < s) (hs1 : s ≤ 1) (n : ℕ) :
    ∀ x ≤ n * s, renN p s (n + 1) x = renN p s n x := by
  induction n with
  | zero =>
    intro x hx
    rw [Nat.cast_zero, zero_mul] at hx
    rw [renN_of_nonpos hs _ _ hx, renN_of_nonpos hs _ _ hx]
  | succ n ih =>
    intro x hx
    push_cast at hx
    rw [renN, ih _ (by linarith), ih _ (by linarith), ← renN]

lemma ren_eq (hs : 0 < s) (hs1 : s ≤ 1) {n : ℕ} {x : ℝ} (hx : x ≤ n * s) :
    ren p s x = renN p s n x := by
  have h1 : ⌈x / s⌉₊ ≤ n := Nat.ceil_le.2 ((div_le_iff₀ hs).2 hx)
  have h2 : x ≤ ⌈x / s⌉₊ * s := (div_le_iff₀ hs).1 (Nat.le_ceil _)
  rw [ren]
  induction n, h1 using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have : x ≤ m * s := h2.trans (by gcongr)
    rw [renN_succ hs hs1 m x this]
    exact ih this

lemma ren_of_nonpos (hs : 0 < s) {x : ℝ} (hx : x ≤ 0) : ren p s x = 0 := renN_of_nonpos hs _ x hx

lemma exists_steps (hs : 0 < s) (x : ℝ) : ∃ n : ℕ, x ≤ n * s := by
  obtain ⟨n, hn⟩ := exists_nat_ge (x / s)
  exact ⟨n, (div_le_iff₀ hs).1 hn⟩

lemma ren_step (hs : 0 < s) (hs1 : s ≤ 1) (x : ℝ) :
    ren p s x = clip x + (1 - p) * ren p s (x - 1) + p * ren p s (x - s) := by
  obtain ⟨n, hn⟩ := exists_steps hs x
  rw [ren_eq (n := n + 1) hs hs1 (by push_cast; linarith), renN,
    ren_eq (n := n) hs hs1 (by linarith), ren_eq (n := n) hs hs1 (by linarith)]

/-- Induction along the steps: a property that holds on `x ≤ 0` and passes from `x - 1` and
`x - s` to `x` holds everywhere. -/
lemma step_induct (hs : 0 < s) (hs1 : s ≤ 1) {Q : ℝ → Prop} (base : ∀ x ≤ 0, Q x)
    (step : ∀ x, 0 < x → Q (x - 1) → Q (x - s) → Q x) (x : ℝ) : Q x := by
  have : ∀ n : ℕ, ∀ x ≤ n * s, Q x := by
    intro n
    induction n with
    | zero => intro x hx; exact base x (by simpa using hx)
    | succ n ih =>
      intro x hx
      push_cast at hx
      rcases le_or_gt x 0 with h | h
      · exact base x h
      · exact step x h (ih _ (by linarith)) (ih _ (by linarith))
  obtain ⟨n, hn⟩ := exists_steps hs x
  exact this n x hn

lemma ren_nonneg (h0 : 0 < p) (h1 : p < 1 / 2) (hs : 0 < s) (hs1 : s ≤ 1) (x : ℝ) :
    0 ≤ ren p s x := by
  refine step_induct hs hs1 (Q := fun x => 0 ≤ ren p s x) (fun x hx => (ren_of_nonpos hs hx).ge)
    (fun x _ a b => ?_) x
  rw [ren_step hs hs1]
  have := clip_nonneg x
  have : 0 < 1 - p := by linarith
  positivity

/-! ### Comparison with `P` -/

lemma loss_le_ren (h0 : 0 < p) (h1 : p < 1 / 2) (hs : 0 < s) (hs1 : s ≤ 1) {w : ℕ → ℝ}
    (hw : Monotone w) {κ : ℝ} (h : ∀ j : ℕ, s * j + κ ≤ w j) (i j : ℕ) :
    loss p w i j ≤ ren p s (i - (s * j + κ)) := by
  have hq : 0 < 1 - p := by linarith
  have : ∀ n : ℕ, ∀ i j : ℕ, (i : ℝ) - (s * j + κ) ≤ n * s →
      loss p w i j ≤ ren p s (i - (s * j + κ)) := by
    intro n
    induction n with
    | zero =>
      intro i j hij
      rw [loss_eq_zero hw i j (by simp at hij; linarith [h j])]
      exact ren_nonneg h0 h1 hs hs1 _
    | succ n ih =>
      intro i j hij
      push_cast at hij
      rcases i with _ | i
      · exact ren_nonneg h0 h1 hs hs1 _
      rw [loss_step h0 h1, ren_step hs hs1]
      have a := ih i j (by push_cast at hij; linarith)
      have b := ih (i + 1) (j + 1) (by push_cast at hij ⊢; linarith)
      have c := clip_mono (show ((i + 1 : ℕ) : ℝ) - w j ≤ (i + 1 : ℕ) - (s * j + κ) by
        linarith [h j])
      have e1 : ((i + 1 : ℕ) : ℝ) - (s * j + κ) - 1 = i - (s * j + κ) := by push_cast; ring
      have e2 : ((i + 1 : ℕ) : ℝ) - (s * j + κ) - s =
        (i + 1 : ℕ) - (s * (j + 1 : ℕ) + κ) := by push_cast; ring
      rw [e1, e2]
      gcongr
  obtain ⟨n, hn⟩ := exists_steps hs ((i : ℝ) - (s * j + κ))
  exact this n i j hn

lemma ren_le_loss (h0 : 0 < p) (h1 : p < 1 / 2) (hs : 0 < s) (hs1 : s ≤ 1) {w : ℕ → ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ j : ℕ, w j ≤ s * j + κ) (i j : ℕ) :
    ren p s (i - (s * j + κ)) ≤ loss p w i j := by
  have hq : 0 < 1 - p := by linarith
  have : ∀ n : ℕ, ∀ i j : ℕ, (i : ℝ) - (s * j + κ) ≤ n * s →
      ren p s (i - (s * j + κ)) ≤ loss p w i j := by
    intro n
    induction n with
    | zero =>
      intro i j hij
      rw [ren_of_nonpos hs (by simpa using hij)]
      exact loss_nonneg h0 h1 _ _ _
    | succ n ih =>
      intro i j hij
      push_cast at hij
      rcases i with _ | i
      · rw [ren_of_nonpos hs (by push_cast; have : 0 ≤ s * j := by positivity
                                 linarith)]
        exact loss_nonneg h0 h1 _ _ _
      rw [loss_step h0 h1, ren_step hs hs1]
      have a := ih i j (by push_cast at hij; linarith)
      have b := ih (i + 1) (j + 1) (by push_cast at hij ⊢; linarith)
      have c := clip_mono (show ((i + 1 : ℕ) : ℝ) - (s * j + κ) ≤ (i + 1 : ℕ) - w j by
        linarith [h j])
      have e1 : ((i + 1 : ℕ) : ℝ) - (s * j + κ) - 1 = i - (s * j + κ) := by push_cast; ring
      have e2 : ((i + 1 : ℕ) : ℝ) - (s * j + κ) - s =
        (i + 1 : ℕ) - (s * (j + 1 : ℕ) + κ) := by push_cast; ring
      rw [e1, e2]
      gcongr
  obtain ⟨n, hn⟩ := exists_steps hs ((i : ℝ) - (s * j + κ))
  exact this n i j hn

/-! ### The signed difference from the positive part of a line -/

/-- The renewal function with step `1 - t` minus `(1 + t²) max(x, 0)`. For the constants of `Consts`
the slope `1 + t²` is `1 / μ`. -/
noncomputable def gap (p t x : ℝ) : ℝ := ren p (1 - t) x - (1 + t ^ 2) * max x 0

/-- The source term of the equation of `gap`: a tent on `[0, 1]` with its knot at `s`. -/
noncomputable def tent (t x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 - t then -(t ^ 2 * x) else
    if x ≤ 1 then -(t * (1 - t) * (1 - x)) else 0

lemma tent_nonpos (h0 : 0 < t) (h1 : t < 1) (x : ℝ) : tent t x ≤ 0 := by
  have : 0 < 1 - t := by linarith
  rw [tent]; split_ifs with a b c
  · exact le_rfl
  · rw [neg_nonpos]; have := not_le.1 a; positivity
  · rw [neg_nonpos]; have : 0 ≤ 1 - x := by linarith
    positivity
  · exact le_rfl

lemma tent_of_one_le (h1 : t < 1) (h0 : 0 < t) {x : ℝ} (hx : 1 ≤ x) : tent t x = 0 := by
  rw [tent, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  split_ifs with h
  · rw [le_antisymm h hx]; ring
  · rfl

lemma gap_of_nonpos (h1 : t < 1) {x : ℝ} (hx : x ≤ 0) : gap p t x = 0 := by
  rw [gap, ren_of_nonpos (by linarith) hx, max_eq_right hx]; ring

lemma gap_step (c : Consts p t s) (x : ℝ) :
    gap p t x = tent t x + (1 - p) * gap p t (x - 1) + p * gap p t (x - (1 - t)) := by
  obtain ⟨t0, t1, hs, hp, _, hmu⟩ := c
  subst hs
  rw [gap, gap, gap, ren_step (by linarith) (by linarith)]
  suffices clip x - (1 + t ^ 2) * max x 0 = tent t x - (1 - p) * ((1 + t ^ 2) * max (x - 1) 0) -
      p * ((1 + t ^ 2) * max (x - (1 - t)) 0) by linear_combination this
  rw [tent]
  split_ifs with a b c
  · rw [clip_of_nonpos a, max_eq_right a, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [clip_of_mem (by linarith) (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [clip_of_mem (by linarith) (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith), max_eq_left (by linarith)]
    linear_combination (x - (1 - t)) * hp
  · rw [clip_of_one_le (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    linear_combination -hmu

lemma gap_avg (c : Consts p t s) {x : ℝ} (hx : 1 ≤ x) :
    gap p t x = (1 - p) * gap p t (x - 1) + p * gap p t (x - (1 - t)) := by
  rw [gap_step c, tent_of_one_le c.t_lt c.t_pos hx, zero_add]

lemma gap_nonpos (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) (x : ℝ) : gap p t x ≤ 0 := by
  have t0 := c.t_pos
  have t1 := c.t_lt
  refine step_induct (s := 1 - t) (by linarith) (by linarith) (Q := fun x => gap p t x ≤ 0)
    (fun x hx => (gap_of_nonpos t1 hx).le) (fun x _ a b => ?_) x
  rw [gap_step c]
  have := tent_nonpos t0 t1 x
  have : 0 < 1 - p := by linarith
  nlinarith

lemma le_gap_of (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) {m : ℝ} (hm : m ≤ 0)
    (h : ∀ x, 0 < x → x < 1 → m ≤ gap p t x) (x : ℝ) : m ≤ gap p t x := by
  have t0 := c.t_pos
  have t1 := c.t_lt
  refine step_induct (s := 1 - t) (by linarith) (by linarith) (Q := fun x => m ≤ gap p t x)
    (fun x hx => by rw [gap_of_nonpos t1 hx]; exact hm) (fun x hx a b => ?_) x
  rcases lt_or_ge x 1 with h2 | h2
  · exact h x hx h2
  rw [gap_avg c h2]
  nlinarith

lemma le_gap (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) (x : ℝ) : -2 ≤ gap p t x := by
  have t0 := c.t_pos
  have t1 := c.t_lt
  refine le_gap_of h0 h1 c (by norm_num) (fun x hx hx1 => ?_) x
  rw [gap, max_eq_left hx.le]
  have := ren_nonneg h0 h1 (s := 1 - t) (by linarith) (by linarith) x
  nlinarith

/-- The sharper bound for `s ≥ 1/2`. -/
lemma le_gap_half (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) (hs : t ≤ 1 / 2) (x : ℝ) :
    -(2 * (1 - t) * t ^ 2) ≤ gap p t x := by
  have t0 := c.t_pos
  have t1 := c.t_lt
  have low : ∀ x, 0 ≤ x → x ≤ 1 - t → gap p t x = -(t ^ 2 * x) := by
    intro x hx hx1
    rw [gap_step c, gap_of_nonpos t1 (by linarith), gap_of_nonpos t1 (by linarith), tent]
    rcases hx.eq_or_lt with rfl | hx
    · simp
    · rw [ite_eq_right (by linarith), ite_eq_left hx1]; ring
  refine le_gap_of h0 h1 c (by rw [neg_nonpos]; have : 0 < 1 - t := by linarith
                               positivity) (fun x hx hx1 => ?_) x
  have ht2 : 0 < t ^ 2 := by positivity
  rcases le_or_gt x (1 - t) with h2 | h2
  · rw [low x hx.le h2]; nlinarith
  · rw [gap_step c, gap_of_nonpos t1 (x := x - 1) (by linarith),
      low (x - (1 - t)) (by linarith) (by linarith), tent, ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left hx1.le]
    have a : t * (1 - t) * (1 - x) ≤ (1 - t) * t ^ 2 := by nlinarith [mul_pos t0 (sub_pos.2 t1)]
    have b : p * (t ^ 2 * (x - (1 - t))) ≤ t ^ 2 * (1 - t) := by
      have : x - (1 - t) ≤ 1 - t := by linarith
      have : p * (t ^ 2 * (x - (1 - t))) ≤ 1 * (t ^ 2 * (1 - t)) := by
        gcongr
        linarith
      linarith
    nlinarith

end

end OptimalSwitchingCurveForTwoQueuePolling
