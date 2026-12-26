/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import OptimalSwitchingCurveForTwoQueuePolling.Gain
public import Mathlib.Analysis.Convex.Function

/-!
# The shape of `H`

Throughout `0 < p < 1/2`, `h = 1 - 2 p`, `r = p / (1 - p)` and `L = p / h`. The function `H` is
convex on `[0, ∞)`, and each of its increments is smaller than `1 / h` times the step. The
difference `excess` between `H(x)` and the line `(x - L) / h` is positive, strictly decreasing and
convex on `[0, ∞)`. For every `x ≥ 0` it satisfies the equation of `H` at `x` without the constant
term. The argument `x - 1` in this equation may be negative, and there `H` is zero.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Set Filter
open scoped Topology

variable {p : ℝ}

/-- A comparison of a geometric sequence with its tangent at an integer, linear between integers. -/
lemma pow_support {r y : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    1 - (n + y) * (1 - r) ≤ r ^ n * (1 - y * (1 - r)) ∧
      r ^ n * (1 + (n - y) * (1 - r)) ≤ 1 - y * (1 - r) := by
  have d0 : 0 ≤ 1 - r := by linarith
  have e0 : 0 ≤ 1 - y * (1 - r) := by nlinarith
  have e1 : 1 - y * (1 - r) ≤ 1 := by nlinarith
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      have a : r ^ n * (1 - y * (1 - r)) ≤ 1 := by
        have := mul_le_mul (pow_le_one₀ r0 r1 : r ^ n ≤ 1) e1 e0 zero_le_one
        linarith
      have b : r ^ (n + 1) * (1 - y * (1 - r)) =
          r ^ n * (1 - y * (1 - r)) - (1 - r) * (r ^ n * (1 - y * (1 - r))) := by ring
      rw [b]
      push_cast
      nlinarith
  · induction n with
    | zero => simp
    | succ n ih =>
      refine le_trans ?_ ih
      have a : r * (1 + ((n + 1 : ℕ) - y) * (1 - r)) ≤ 1 + (n - y) * (1 - r) := by
        push_cast
        have : 0 ≤ (1 - r) ^ 2 * (n + 1 - y) :=
          mul_nonneg (sq_nonneg _) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        nlinarith
      calc r ^ (n + 1) * (1 + ((n + 1 : ℕ) - y) * (1 - r)) =
          r ^ n * (r * (1 + ((n + 1 : ℕ) - y) * (1 - r))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a (pow_nonneg r0 n)

/-- The line through the values of `excess` at `k` and `k + 1`. -/
noncomputable def chord (p : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  p / (1 - 2 * p) ^ 2 * (p / (1 - p)) ^ k * (1 - (x - k) * (1 - p / (1 - p)))

lemma excess_chord (h1 : p < 1 / 2) {k : ℕ} {x : ℝ} (hx : (k : ℝ) ≤ x) (hx1 : x ≤ k + 1) :
    excess p x = chord p k x := by
  have := excess_add (p := p) h1 k (y := x - k) (by linarith) (by linarith)
  rwa [add_sub_cancel] at this

/-- On `[0, ∞)` the function `excess` lies above each of these lines. -/
lemma chord_le (h0 : 0 < p) (h1 : p < 1 / 2) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    chord p k x ≤ excess p x := by
  have r0 := (ratio_pos h0 h1).le
  have r1 := (ratio_lt_one h0 h1).le
  have hh : 0 < 1 - 2 * p := by linarith
  have hm := Nat.floor_le hx
  have hm1 := (Nat.lt_floor_add_one x).le
  rw [excess_chord h1 hm hm1, chord, chord, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  generalize ⌊x⌋₊ = m at hm hm1
  generalize p / (1 - p) = r at r0 r1
  rcases le_total k m with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    push_cast at hm hm1 ⊢
    have := (pow_support r0 r1 (y := x - (k + n)) (by linarith) (by linarith) n).1
    rw [pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg r0 k)
    linarith
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    push_cast at hm hm1 ⊢
    have := (pow_support r0 r1 (y := x - m) (by linarith) (by linarith) n).2
    rw [pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) this) (pow_nonneg r0 m)
    ring

/-- `excess` is convex on `[0, ∞)`. -/
theorem excess_convexOn (h0 : 0 < p) (h1 : p < 1 / 2) : ConvexOn ℝ (Ici 0) (excess p) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have hz : 0 ≤ a * x + b * y := by positivity
  rw [excess_chord h1 (Nat.floor_le hz) (Nat.lt_floor_add_one _).le]
  set k := ⌊a * x + b * y⌋₊
  have e : chord p k (a * x + b * y) = a * chord p k x + b * chord p k y := by
    simp only [chord]
    linear_combination (p / (1 - 2 * p) ^ 2 * (p / (1 - p)) ^ k *
      (1 + k * (1 - p / (1 - p)))) * (-hab)
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left (chord_le h0 h1 k hx') ha)
    (mul_le_mul_of_nonneg_left (chord_le h0 h1 k hy') hb)

/-- `excess` is strictly decreasing on `[0, ∞)`. -/
theorem excess_strictAntiOn (h0 : 0 < p) (h1 : p < 1 / 2) : StrictAntiOn (excess p) (Ici 0) := by
  intro x hx y hy hxy
  have hy' : 0 ≤ y := hy
  have r0 := ratio_pos h0 h1
  have r1 := ratio_lt_one h0 h1
  have hh : 0 < 1 - 2 * p := by linarith
  refine lt_of_lt_of_le ?_ (chord_le h0 h1 ⌊y⌋₊ hx)
  rw [excess_chord h1 (Nat.floor_le hy') (Nat.lt_floor_add_one _).le, chord, chord]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  nlinarith

lemma excess_pos (h0 : 0 < p) (h1 : p < 1 / 2) {x : ℝ} (hx : 0 ≤ x) : 0 < excess p x :=
  (excess_nonneg h0 h1 (by linarith : 0 ≤ x + 1)).trans_lt
    (excess_strictAntiOn h0 h1 hx (show 0 ≤ x + 1 by linarith) (by linarith))

/-- `H` is convex on `[0, ∞)`. -/
theorem gainH_convexOn (h0 : 0 < p) (h1 : p < 1 / 2) : ConvexOn ℝ (Ici 0) (gainH p) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have key := (excess_convexOn h0 h1).2 hx hy ha hb hab
  simp only [smul_eq_mul] at key ⊢
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  simp only [excess, gainX_of_nonneg hx', gainX_of_nonneg hy',
    gainX_of_nonneg (by positivity : 0 ≤ a * x + b * y)] at key
  have e : (a * x + b * y - p / (1 - 2 * p)) / (1 - 2 * p) =
      a * ((x - p / (1 - 2 * p)) / (1 - 2 * p)) + b * ((y - p / (1 - 2 * p)) / (1 - 2 * p)) := by
    linear_combination (p / (1 - 2 * p) / (1 - 2 * p)) * hab
  rw [e] at key
  linarith

/-- The slopes of `H` on `[0, ∞)` are smaller than `1 / (1 - 2 p)`. -/
theorem gainH_slope_lt (h0 : 0 < p) (h1 : p < 1 / 2) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    gainH p y - gainH p x < (y - x) / (1 - 2 * p) := by
  have key := excess_strictAntiOn h0 h1 hx (hx.trans hxy.le) hxy
  rw [excess, excess, gainX_of_nonneg hx, gainX_of_nonneg (hx.trans hxy.le)] at key
  have e : (y - x) / (1 - 2 * p) = (y - p / (1 - 2 * p)) / (1 - 2 * p) -
      (x - p / (1 - 2 * p)) / (1 - 2 * p) := by ring
  rw [e]; linarith

/-- The equation of `excess` at `x ≥ 0`: that of `H` without the constant term. -/
theorem excess_equation (h1 : p < 1 / 2) {x : ℝ} (hx : 0 ≤ x) :
    (1 - p) * excess p (x + 1) + p * excess p (x - 1) = excess p x := by
  have key := gainX_equation h1 x
  rw [clip_of_nonpos (by linarith : -x ≤ 0)] at key
  have hh : 1 - 2 * p ≠ 0 := by linarith
  simp only [excess]
  have e : (1 - p) * ((x + 1 - p / (1 - 2 * p)) / (1 - 2 * p)) +
      p * ((x - 1 - p / (1 - 2 * p)) / (1 - 2 * p)) - (x - p / (1 - 2 * p)) / (1 - 2 * p) = 1 := by
    refine Eq.trans ?_ (div_self hh)
    ring
  linarith

/-- The function `b` of Lemma 8 of the written proof, for `y ≥ 1`, in terms of `drop`. The lemmas
`drop_nonneg` and `drop_anti` give its sign and its monotonicity. -/
lemma excess_sub_eq_drop (h1 : p < 1 / 2) (h0 : 0 < p) (t : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    (1 - p) * excess p y - p * excess p (y - t) = p * drop p (1 - t) (y - 1) := by
  have a := excess_succ (p := p) h1 (x := y - 1) (by linarith)
  have hq : 1 - p ≠ 0 := by linarith
  rw [sub_add_cancel] at a
  rw [a, drop, show y - 1 + (1 - t) = y - t by ring]
  field_simp

/-- For `0 ≤ t ≤ 1` the function `b` of Lemma 8 of the written proof is nonnegative and
nonincreasing on `[1, ∞)`. -/
theorem excess_sub_anti (h0 : 0 < p) (h1 : p < 1 / 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x y : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) :
    0 ≤ (1 - p) * excess p y - p * excess p (y - t) ∧
      (1 - p) * excess p y - p * excess p (y - t) ≤
        (1 - p) * excess p x - p * excess p (x - t) := by
  rw [excess_sub_eq_drop h1 h0 t hx, excess_sub_eq_drop h1 h0 t (hx.trans hxy)]
  exact ⟨mul_nonneg h0.le (drop_nonneg h0 h1 (by linarith)),
    mul_le_mul_of_nonneg_left (drop_anti h0 h1 (by linarith) (by linarith) (by linarith)
      (by linarith)) h0.le⟩

end OptimalSwitchingCurveForTwoQueuePolling
