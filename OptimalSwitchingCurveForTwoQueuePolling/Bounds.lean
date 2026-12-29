/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Enclosures
public import OptimalSwitchingCurveForTwoQueuePolling.Affine
public import OptimalSwitchingCurveForTwoQueuePolling.Table
public import Mathlib.Order.Filter.Curry

/-!
# Finite rational certificates for the numerical comparisons in Section 12

The two weights in a finite Bellman tree can be varied independently.
Using lower weights throughout gives a lower bound. Upper weights and
a bound on the omitted tail give an upper bound.
-/

@[expose] public section
namespace OptimalSwitchingCurveForTwoQueuePolling
open Filter
open scoped Topology

/-- Bellman recursion with rational arrival and service weights and zero terminal cost. -/
def treeQ (a b : ℚ) : ℕ → ℕ × ℕ → ℚ
  | 0, _ => 0
  | n + 1, x => if x.1 = 0 then 0 else
      x.1 + (a * min (treeQ a b n (arrive x true)) (treeQ a b n (arrive x false)) +
        b * treeQ a b n (serve x))

/-- The formula for K evaluated at a rational candidate for t. -/
def offsetQ (t : ℚ) : ℚ := t^2/(1-t)^2 + t^3/2

/-- A finite test with load bounds L and U, tail parameters a and θ, horizon n,
brackets [l,u] for t and [v,w] for W(j), and proposed lower endpoints d, y, z
for D, the displacement and the displacement minus K. Each output interval has width δ. -/
def pollingTest (i j : ℕ) (δ L U a θ : ℚ) (n : ℕ) (l u v w d y z : ℚ) : Bool :=
  let lo := treeQ L (1-U) n
  let hi := fun x : ℕ × ℕ => treeQ U (1-L) n x + Approx.tailQ a θ (x.1+x.2) n
  decide (0 < L ∧ U < 1/2 ∧ 1 < a ∧ 0 ≤ θ ∧ θ < 1 ∧ ((1-U)+U*a^2)/a ≤ θ ∧
    0 < l ∧ l < u ∧ u < 1 ∧ l/(1+l^2) < L ∧ U < u/(1+u^2) ∧ 0 ≤ v ∧ 0 ≤ w ∧
    (v = 0 ∨ gainQ U v < lo (j+1,0) - hi (1,j)) ∧ hi (j+1,0) - lo (1,j) < gainQ L w ∧
    d = lo (i+1,j) - hi (i,j+1) ∧ hi (i+1,j) - lo (i,j+1) < d + δ ∧
    y = v - (1-l)*j ∧ w - (1-u)*j < y + δ ∧
    z = y - offsetQ u ∧ w - (1-u)*j - offsetQ l < z + δ)

/-- A rational approximation from below, including strict sign certificates,
separation for sufficiently small width and nonseparation at equality. -/
def Certified (x : ℝ) (d δ : ℚ) : Prop :=
  (d : ℝ) ≤ x ∧ x < ↑(d+δ) ∧ |x - d| < δ ∧
    (d+δ < 0 → x < 0) ∧ (0 < d → 0 < x) ∧
    ((δ : ℝ) < |x| → d+δ < 0 ∨ 0 < d) ∧ (x = 0 → d ≤ 0 ∧ 0 ≤ d+δ)

namespace Bounds
variable {p : ℝ}

lemma certified {x : ℝ} {d δ : ℚ} (hl : (d : ℝ) ≤ x) (hu : x < (d : ℝ) + δ) :
    Certified x d δ := by
  have a := Approx.interval_sign hl hu.le
  unfold Certified
  push_cast
  refine ⟨hl, hu, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]; linarith
  · intro h; exact hu.trans (by exact_mod_cast h)
  · intro h; exact lt_of_lt_of_le (by exact_mod_cast h) hl
  · intro h; exact_mod_cast a.1 (by linarith)
  · intro h; exact_mod_cast a.2 h

lemma cast_gain (b x : ℚ) (hx : 0 ≤ x) : (gainQ b x : ℝ) = gainH b x := by
  rw [← gainQ_cast, gainX_of_nonneg (by exact_mod_cast hx : 0 ≤ (x : ℝ))]

/-- The increment recursion allows the two endpoint loads to bound the inverse test. -/
lemma gain_mono {b x : ℝ} (h0 : 0 < p) (hp : p ≤ b) (hb : b < 1/2) (hx : 0 ≤ x) :
    gainH p x ≤ gainH b x := by
  have h1 := hp.trans_lt hb
  have step (k : ℕ) : gridH p (k+1) - gridH p k ≤ gridH b (k+1) - gridH b k := by
    induction k with
    | zero =>
      rw [gridH_nil, gridH_nil, gridH_one h1, gridH_one hb, sub_zero, sub_zero]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    | succ k ih =>
      have g (m : ℕ) : 0 ≤ gridH p (m+1) - gridH p m :=
        (one_div_pos.mpr (by linarith : 0 < 1-p)).le.trans (gridH_step_ge h0 h1 m)
      apply le_of_mul_le_mul_left _ (show 0 < 1-b by linarith)
      have e := mul_nonneg (sub_nonneg.mpr hp) (g (k+1))
      have e' := mul_le_mul hp ih (g k) (h0.le.trans hp)
      linarith only [e, e', gridH_equation h1 k, gridH_equation hb k]
  have grid (k : ℕ) : gridH p k ≤ gridH b k := by
    induction k with
    | zero => simp [gridH_nil]
    | succ k ih => linarith only [ih, step k]
  exact add_le_add (grid _) (mul_le_mul_of_nonneg_left (step _) (sub_nonneg.mpr (Nat.floor_le hx)))

lemma offset_mono {x y : ℝ} (hx : 0 < x) (h : x < y) (hy : y < 1) :
    x^2/(1-x)^2 + x^3/2 ≤ y^2/(1-y)^2 + y^3/2 := by
  have h' := mul_le_mul h.le (ratioK_lt hx h hy).le
    (show 0 ≤ ratioK x by unfold ratioK; positivity) (hx.trans h).le
  unfold ratioK at h'
  convert h' using 1 <;> ring

/-- Bound both weighted trees before adding the truncation error. -/
lemma trees {L U : ℚ} (hL : 0 < (L : ℝ)) (hl : (L : ℝ) ≤ p) (hu : p ≤ (U : ℝ))
    (hU : (U : ℝ) < 1/2) (n : ℕ) (x : ℕ × ℕ) :
    0 ≤ (treeQ L (1-U) n x : ℝ) ∧ (treeQ L (1-U) n x : ℝ) ≤ horizon p n x ∧
      horizon p n x ≤ (treeQ U (1-L) n x : ℝ) := by
  have hq : 0 ≤ 1-(U : ℝ) := by linarith
  have hq' : 0 ≤ 1-p := by linarith
  have hp := hL.le.trans hl
  have hu' := hp.trans hu
  have hq'' : 0 ≤ 1-(L : ℝ) := by linarith
  induction n generalizing x with
  | zero => simp [treeQ, horizon]
  | succ n ih =>
    simp only [treeQ, horizon]
    split
    · simp
    push_cast
    have a := ih (arrive x true)
    have b := ih (arrive x false)
    have c := ih (serve x)
    have t := le_min a.1 b.1
    have h := min_le_min a.2.1 b.2.1
    exact ⟨add_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hL.le t)
      (mul_nonneg hq c.1)), add_le_add le_rfl (add_le_add (mul_le_mul hl h t hp)
      (mul_le_mul (sub_le_sub_left hu _) c.2.1 c.1 hq')), add_le_add le_rfl
      (add_le_add (mul_le_mul hu (min_le_min a.2.2 b.2.2) (t.trans h) hu')
        (mul_le_mul (sub_le_sub_left hl _) c.2.2 (c.1.trans c.2.1) hq''))⟩

lemma tree_limit {A B : ℕ → ℚ} (ha : Tendsto (fun m => (A m : ℝ)) atTop (𝓝 p))
    (hb : Tendsto (fun m => (B m : ℝ)) atTop (𝓝 p)) (n : ℕ) (x : ℕ × ℕ) :
    Tendsto (fun m => (treeQ (A m) (1-B m) n x : ℝ)) atTop (𝓝 (horizon p n x)) := by
  induction n generalizing x with
  | zero => simp [treeQ, horizon]
  | succ n ih =>
    by_cases he : x.1 = 0
    · simp [treeQ, horizon, he]
    simp only [treeQ, horizon, ite_eq_right he]
    push_cast
    exact tendsto_const_nhds.add ((ha.mul ((ih _).min (ih _))).add
      ((tendsto_const_nhds.sub hb).mul (ih _)))

end Bounds
end OptimalSwitchingCurveForTwoQueuePolling
