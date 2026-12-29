/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Kernel
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# The constants and the fixed point

This file gives the elementary facts about `t` and `s`. It then introduces the one-dimensional
equation of the switching curve. For `0 < p < 1/2` and an ordered pair of lower and upper solutions
satisfying `IsCurve`, `exists_fixed` constructs a solution between them by taking the pointwise
supremum of all lower solutions satisfying `IsCurve` and bounded above by the given upper solution.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Set Filter
open scoped Topology

section
variable {p : ℝ}

/-! ### The root `t` -/

lemma rootT_spec (h0 : 0 < p) (h1 : p < 1 / 2) :
    0 < rootT p ∧ rootT p < 1 ∧ p * rootT p ^ 2 - rootT p + p = 0 := by
  have hd : 0 < 1 - 4 * p ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hd.le
  have hs0 := Real.sqrt_pos.2 hd
  have hs1 : √(1 - 4 * p ^ 2) < 1 := by nlinarith
  have hs2 : 1 - 2 * p < √(1 - 4 * p ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt; nlinarith
  refine ⟨div_pos (by linarith) (by linarith), ?_, ?_⟩
  · rw [rootT, div_lt_one (by linarith)]; linarith
  · rw [rootT]
    generalize √(1 - 4 * p ^ 2) = y at *
    field_simp
    linear_combination hs

lemma root_unique (h0 : 0 < p) {x y : ℝ} (hx1 : x < 1) (hy1 : y < 1) (hy0 : 0 < y)
    (hx : p * x ^ 2 - x + p = 0) (hy : p * y ^ 2 - y + p = 0) : x = y := by
  have h : (x - y) * (1 - x * y) = 0 := by
    have : p * ((x - y) * (1 - x * y)) = 0 := by linear_combination x * hy - y * hx
    exact (mul_eq_zero.1 this).resolve_left h0.ne'
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · nlinarith

lemma rootT_iff (h0 : 0 < p) (h1 : p < 1 / 2) (x : ℝ) :
    (0 < x ∧ x < 1 ∧ p * x ^ 2 - x + p = 0) ↔ x = rootT p := by
  obtain ⟨a, b, c⟩ := rootT_spec h0 h1
  constructor
  · rintro ⟨_, e, f⟩
    exact root_unique h0 e b a f c
  · rintro rfl
    exact ⟨a, b, c⟩

lemma load_eq (h0 : 0 < p) (h1 : p < 1 / 2) : p = rootT p / (1 + rootT p ^ 2) := by
  obtain ⟨_, _, c⟩ := rootT_spec h0 h1
  rw [eq_div_iff (by positivity)]
  linarith

/-- The relations between the load and `t`, `s`, in polynomial form. -/
structure Consts (p t s : ℝ) : Prop where
  t_pos : 0 < t
  t_lt : t < 1
  s_eq : s = 1 - t
  load : p * (1 + t ^ 2) = t
  h_mul : (1 - 2 * p) * (1 + t ^ 2) = s ^ 2
  mu_mul : ((1 - p) + p * s) * (1 + t ^ 2) = 1

lemma consts (h0 : 0 < p) (h1 : p < 1 / 2) : Consts p (rootT p) (slopeS p) := by
  obtain ⟨a, b, c⟩ := rootT_spec h0 h1
  refine ⟨a, b, rfl, by linarith, ?_, ?_⟩ <;> rw [slopeS]
  · linear_combination -2 * c
  · linear_combination -rootT p * c

lemma Consts.s_pos {t s : ℝ} (h : Consts p t s) : 0 < s := by rw [h.s_eq]; linarith [h.t_lt]
lemma Consts.s_lt {t s : ℝ} (h : Consts p t s) : s < 1 := by rw [h.s_eq]; linarith [h.t_pos]

/-! ### The equation of the curve -/

/-- The right side of the equation of the curve. -/
noncomputable def upd (p : ℝ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  j + p * (gainX p (w (j + 1)) + gainX p (w j - 1) - loss p w (j + 1) 0)

/-- Nondecreasing curves that start at zero and grow at most linearly. -/
structure IsCurve (w : ℕ → ℝ) : Prop where
  mono : Monotone w
  zero : w 0 = 0
  growth : ∃ M, ∀ j : ℕ, w j ≤ M * (j + 1)

lemma IsCurve.nonneg {w : ℕ → ℝ} (h : IsCurve w) (j : ℕ) : 0 ≤ w j := by
  rw [← h.zero]; exact h.mono (Nat.zero_le j)

/-- A curve that solves the equation. -/
structure IsFixed (p : ℝ) (w : ℕ → ℝ) : Prop extends IsCurve w where
  eq : ∀ j, 1 ≤ j → gainX p (w j) = max 0 (upd p w j)

lemma upd_mono (h0 : 0 < p) (h1 : p < 1 / 2) {w w' : ℕ → ℝ} (h : ∀ j, w j ≤ w' j) (j : ℕ) :
    upd p w j ≤ upd p w' j := by
  have a := gainX_mono h0 h1 (h (j + 1))
  have b := gainX_mono h0 h1 (show w j - 1 ≤ w' j - 1 by linarith [h j])
  have c := loss_anti h0 h1 h (j + 1) 0
  rw [upd, upd]
  gcongr

lemma upd_succ (h0 : 0 < p) (h1 : p < 1 / 2) {w : ℕ → ℝ} (h : Monotone w) (j : ℕ) :
    upd p w j + (1 - p / (1 - p)) ≤ upd p w (j + 1) := by
  have a := gainX_mono h0 h1 (h (show j + 1 ≤ j + 1 + 1 by omega))
  have b := gainX_mono h0 h1 (show w j - 1 ≤ w (j + 1) - 1 by linarith [h (Nat.le_succ j)])
  have c := loss_succ_le h0 h1 h (j + 1) 0
  have d : p / (1 - p) = p * (1 / (1 - p)) := by ring
  rw [upd, upd, d]
  push_cast
  nlinarith

/-- A solution of the equation between a lower and an upper solution. -/
theorem exists_fixed (h0 : 0 < p) (h1 : p < 1 / 2) {w₁ w₂ : ℕ → ℝ} (c₁ : IsCurve w₁)
    (c₂ : IsCurve w₂) (h12 : ∀ j, w₁ j ≤ w₂ j)
    (sub : ∀ j, 1 ≤ j → gainX p (w₁ j) ≤ max 0 (upd p w₁ j))
    (sup : ∀ j, 1 ≤ j → upd p w₂ j ≤ gainX p (w₂ j)) :
    ∃ w, IsFixed p w ∧ (∀ j, w₁ j ≤ w j) ∧ ∀ j, w j ≤ w₂ j := by
  let 𝒮 : Set (ℕ → ℝ) := {v | IsCurve v ∧ (∀ j, v j ≤ w₂ j) ∧
    ∀ j, 1 ≤ j → gainX p (v j) ≤ max 0 (upd p v j)}
  have : Nonempty 𝒮 := ⟨⟨w₁, c₁, h12, sub⟩⟩
  have hb : ∀ j, BddAbove (range fun v : 𝒮 => v.1 j) :=
    fun j => ⟨w₂ j, by rintro _ ⟨v, rfl⟩; exact v.2.2.1 j⟩
  let w : ℕ → ℝ := fun j => ⨆ v : 𝒮, v.1 j
  have hle : ∀ v ∈ 𝒮, ∀ j, v j ≤ w j := fun v hv j => le_ciSup (hb j) ⟨v, hv⟩
  have hw2 : ∀ j, w j ≤ w₂ j := fun j => ciSup_le fun v => v.2.2.1 j
  have hw : IsCurve w := by
    refine ⟨fun i j hij => ciSup_le fun v => (v.2.1.mono hij).trans (hle v v.2 j),
      le_antisymm ((hw2 0).trans c₂.zero.le) (by rw [← c₁.zero]; exact hle w₁ ⟨c₁, h12, sub⟩ 0), ?_⟩
    obtain ⟨M, hM⟩ := c₂.growth
    exact ⟨M, fun j => (hw2 j).trans (hM j)⟩
  choose inv inv0 invH using fun y : {y : ℝ // 0 ≤ y} => exists_gainX h0 h1 y.2
  let next : ℕ → ℝ := fun j => if j = 0 then 0 else inv ⟨max 0 (upd p w j), le_max_left _ _⟩
  have nextH : ∀ j, 1 ≤ j → gainX p (next j) = max 0 (upd p w j) := fun j hj => by
    simp only [next, show j ≠ 0 by omega, ite_false]; exact invH _
  have next0 : ∀ j, 0 ≤ next j := fun j => by
    simp only [next]; split_ifs
    · exact le_rfl
    · exact inv0 _
  have hwn : ∀ j, w j ≤ next j := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hw.zero]; exact next0 0
    refine ciSup_le fun v => (gainX_le_iff h0 h1 (v.2.1.nonneg j) (next0 j)).1 ?_
    rw [nextH j hj]
    exact (v.2.2.2 j hj).trans (max_le_max_left _ (upd_mono h0 h1 (hle v v.2) j))
  have hn2 : ∀ j, next j ≤ w₂ j := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [next, c₂.zero]
    refine (gainX_le_iff h0 h1 (next0 j) (c₂.nonneg j)).1 ?_
    rw [nextH j hj]
    exact max_le (gainX_nonneg h0 h1 _) ((upd_mono h0 h1 hw2 j).trans (sup j hj))
  have hnS : next ∈ 𝒮 := by
    refine ⟨⟨monotone_nat_of_le_succ fun j => ?_, by simp [next], ?_⟩, hn2, fun j hj => ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [next, ite_true]; exact next0 1
      refine (gainX_le_iff h0 h1 (next0 j) (next0 _)).1 ?_
      rw [nextH j hj, nextH _ (by omega)]
      have := upd_succ h0 h1 hw.mono j
      exact max_le_max_left _ (by linarith [ratio_lt_one h0 h1])
    · obtain ⟨M, hM⟩ := c₂.growth
      exact ⟨M, fun j => (hn2 j).trans (hM j)⟩
    · rw [nextH j hj]
      exact max_le_max_left _ (upd_mono h0 h1 hwn j)
  have heq : ∀ j, w j = next j := fun j => le_antisymm (hwn j) (hle next hnS j)
  exact ⟨w, ⟨hw, fun j hj => by rw [heq j]; exact nextH j hj⟩, hle w₁ ⟨c₁, h12, sub⟩, hw2⟩

/-- The equation with the linear part of `H` removed. -/
lemma upd_sub (h1 : p < 1 / 2) {w : ℕ → ℝ} {j : ℕ} (a : 0 ≤ w j) :
    upd p w j - gainX p (w j) = j - ((1 - p) * w j - p * w (j + 1)) / (1 - 2 * p) +
      p * excess p (w (j + 1)) - p * excess p (w j) - p * loss p w (j + 1) 0 := by
  have hq : 1 - p ≠ 0 := by linarith
  have hh : 1 - 2 * p ≠ 0 := by linarith
  have e := gainX_equation h1 (w j)
  rw [clip_of_nonpos (by linarith)] at e
  have f := excess_succ h1 a
  have f' : (1 - p) * excess p (w j + 1) = p * excess p (w j) := by rw [f]; field_simp
  have g : ∀ x, gainX p x = excess p x + (x - p / (1 - 2 * p)) / (1 - 2 * p) := fun x => by
    rw [excess]; ring
  rw [upd, ← f']
  have k : (1 - p) * gainX p (w j + 1) = (1 - p) * excess p (w j + 1) +
    (1 - p) * ((w j + 1 - p / (1 - 2 * p)) / (1 - 2 * p)) := by rw [g]; ring
  rw [g (w (j + 1))]
  have m : (1 : ℝ) + p * ((w (j + 1) - p / (1 - 2 * p)) / (1 - 2 * p)) -
      (1 - p) * ((w j + 1 - p / (1 - 2 * p)) / (1 - 2 * p)) =
      - ((1 - p) * w j - p * w (j + 1)) / (1 - 2 * p) := by
    obtain ⟨i, hi⟩ : ∃ i, i = (1 - 2 * p)⁻¹ := ⟨_, rfl⟩
    have hi' : i * (1 - 2 * p) = 1 := by rw [hi, inv_mul_cancel₀ hh]
    simp only [div_eq_mul_inv, ← hi]
    linear_combination (p * i - 1) * hi'
  linear_combination e - k + m

end

end OptimalSwitchingCurveForTwoQueuePolling
