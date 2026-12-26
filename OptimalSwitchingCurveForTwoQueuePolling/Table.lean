/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Asymptote
public import Mathlib.Data.Rat.Floor

/-!
# Finite tables

At a rational load, and for a curve with rational values, bounds for `loss` on a finite set of
pairs follow from finitely many inequalities between rational numbers. The kernel checks these.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Set

/-! ### Rational versions -/

/-- `gridH` at a rational load. -/
def gridQ (P : ℚ) (k : ℕ) : ℚ := (k - P / (1 - 2 * P) * (1 - (P / (1 - P)) ^ k)) / (1 - 2 * P)

/-- `gainX` at a rational load and a rational point. -/
def gainQ (P x : ℚ) : ℚ :=
  if x ≤ 0 then 0 else (1 - (x - ⌊x⌋₊)) * gridQ P ⌊x⌋₊ + (x - ⌊x⌋₊) * gridQ P (⌊x⌋₊ + 1)

/-- `clip` at a rational point. -/
def clipQ (x : ℚ) : ℚ := min 1 (max 0 x)

lemma gridQ_cast (P : ℚ) (k : ℕ) : gridH (P : ℝ) k = (gridQ P k : ℝ) := by
  rw [gridH, gridQ]; push_cast; rfl

lemma gainQ_cast (P x : ℚ) : gainX (P : ℝ) (x : ℝ) = (gainQ P x : ℝ) := by
  rw [gainQ]
  split_ifs with h
  · rw [gainX_of_nonpos (by exact_mod_cast h), Rat.cast_zero]
  · have h0 : 0 ≤ x := (not_le.1 h).le
    have a := Nat.floor_le h0
    have b := Nat.lt_floor_add_one x
    set k := ⌊x⌋₊
    have a' : (k : ℝ) ≤ x := by exact_mod_cast a
    have b' : (x : ℝ) < k + 1 := by exact_mod_cast b
    rw [gainX_of_nonneg (by exact_mod_cast h0), show (x : ℝ) = k + (x - k) by ring,
      gainH_add _ k (by linarith) (by linarith), gridQ_cast, gridQ_cast]
    push_cast; ring

lemma clipQ_cast (x : ℚ) : clip (x : ℝ) = (clipQ x : ℝ) := by
  rw [clip, clipQ]; push_cast; rfl

/-! ### Tables -/

section
variable {P : ℚ} (h0 : 0 < (P : ℝ)) (h1 : (P : ℝ) < 1 / 2) {W : ℕ → ℚ}
  (hW : Monotone fun j => (W j : ℝ)) {I J : ℕ} (top : (I : ℚ) ≤ W J) {L : ℕ → ℕ → ℚ}
include h0 h1 hW top

lemma loss_le_table (base : ∀ j ≤ J, 0 ≤ L 0 j) (edge : ∀ i ≤ I, 0 ≤ L i J)
    (step : ∀ i < I, ∀ j < J, clipQ ((i + 1 : ℕ) - W j) + (1 - P) * L i j + P * L (i + 1) (j + 1) ≤
      L (i + 1) j) : ∀ i ≤ I, ∀ j ≤ J, loss P (fun j => (W j : ℝ)) i j ≤ L i j := by
  intro i
  induction i with
  | zero => intro _ j hj; rw [loss]; exact_mod_cast base j hj
  | succ i ih =>
    intro hi
    have : ∀ n j, j + n = J → loss P (fun j => (W j : ℝ)) (i + 1) j ≤ L (i + 1) j := by
      intro n
      induction n with
      | zero =>
        rintro j rfl
        rw [loss_eq_zero hW _ _ (by
          have : ((i + 1 : ℕ) : ℚ) ≤ I := by exact_mod_cast hi
          exact_mod_cast this.trans top)]
        exact_mod_cast edge (i + 1) hi
      | succ n ih2 =>
        intro j hj
        rw [loss_step h0 h1]
        have a := ih (by omega) j (by omega)
        have b := ih2 (j + 1) (by omega)
        have c : ((clipQ ((i + 1 : ℕ) - W j) + (1 - P) * L i j + P * L (i + 1) (j + 1) : ℚ) : ℝ) ≤
          (L (i + 1) j : ℝ) := by exact_mod_cast step i hi j (by omega)
        have d := clipQ_cast ((i + 1 : ℕ) - W j)
        push_cast at c d ⊢
        rw [d]
        have e := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - (P : ℝ) by linarith)
        have f := mul_le_mul_of_nonneg_left b h0.le
        linarith
    exact fun j hj => this (J - j) j (by omega)

omit hW top in
lemma table_le_loss (base : ∀ j ≤ J, L 0 j ≤ 0) (edge : ∀ i ≤ I, L i J ≤ 0)
    (step : ∀ i < I, ∀ j < J, L (i + 1) j ≤
      clipQ ((i + 1 : ℕ) - W j) + (1 - P) * L i j + P * L (i + 1) (j + 1)) :
    ∀ i ≤ I, ∀ j ≤ J, (L i j : ℝ) ≤ loss P (fun j => (W j : ℝ)) i j := by
  intro i
  induction i with
  | zero => intro _ j hj; rw [loss]; exact_mod_cast base j hj
  | succ i ih =>
    intro hi
    have : ∀ n j, j + n = J → (L (i + 1) j : ℝ) ≤ loss P (fun j => (W j : ℝ)) (i + 1) j := by
      intro n
      induction n with
      | zero =>
        rintro j rfl
        refine le_trans ?_ (loss_nonneg h0 h1 _ _ _)
        exact_mod_cast edge (i + 1) hi
      | succ n ih2 =>
        intro j hj
        rw [loss_step h0 h1]
        have a := ih (by omega) j (by omega)
        have b := ih2 (j + 1) (by omega)
        have c : (L (i + 1) j : ℝ) ≤ ((clipQ ((i + 1 : ℕ) - W j) + (1 - P) * L i j +
          P * L (i + 1) (j + 1) : ℚ) : ℝ) := by exact_mod_cast step i hi j (by omega)
        have d := clipQ_cast ((i + 1 : ℕ) - W j)
        push_cast at c d ⊢
        rw [d]
        have e := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - (P : ℝ) by linarith)
        have f := mul_le_mul_of_nonneg_left b h0.le
        linarith
    exact fun j hj => this (J - j) j (by omega)

end

/-- The right side of the curve equation, with the value `ℓ` for `loss`. -/
def updQ (P : ℚ) (W : ℕ → ℚ) (ℓ : ℚ) (j : ℕ) : ℚ :=
  j + P * (gainQ P (W (j + 1)) + gainQ P (W j - 1) - ℓ)

lemma updQ_cast (P : ℚ) (W : ℕ → ℚ) (ℓ : ℚ) (j : ℕ) : (updQ P W ℓ j : ℝ) =
    upd P (fun j => (W j : ℝ)) j + P * (loss P (fun j => (W j : ℝ)) (j + 1) 0 - ℓ) := by
  have a := gainQ_cast P (W (j + 1))
  have b := gainQ_cast P (W j - 1)
  push_cast at b
  rw [updQ, upd]
  push_cast
  rw [← a, ← b]; ring

/-- An entry of a table of integers, divided by a million. -/
def entry (t : List (List ℤ)) (i j : ℕ) : ℚ := ((t.getD i []).getD j 0 : ℤ) / 1000000

end OptimalSwitchingCurveForTwoQueuePolling
