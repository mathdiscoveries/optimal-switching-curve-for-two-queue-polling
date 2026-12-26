/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Switch
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Integers near the switching curve

Let `0 < p < 1/2`, and let `i ≥ 1` and `j ≥ 0` be integers. The numbers `i - s j` are dense if `s`
is irrational. If `s = a / b` in lowest terms they are the multiples of `1 / b`, and `K` is not one
of them. So in this case, for large `j`, the side of the curve on which `(i, j)` lies is decided by
comparing `b i - a j` with `b K`.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter Set
open scoped Topology

/-! ### Values of `i - s j` -/

/-- For positive irrational `s` the numbers `i - s j`, with integers `i ≥ 1` and `j ≥ 0`, enter
every nonempty open interval with `j` arbitrarily large. -/
lemma exists_between {s α β : ℝ} (hs : Irrational s) (s0 : 0 < s) (hαβ : α < β) (J : ℕ) :
    ∃ i j : ℕ, 1 ≤ i ∧ J ≤ j ∧ α < i - s * j ∧ i - s * j < β := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hαβ)
  obtain ⟨m, k, k0, -, hk⟩ := Real.exists_int_int_abs_mul_sub_le s (n := n + 1) (Nat.succ_pos n)
  have hη : |k * s - m| < β - α := by
    refine hk.trans_lt (lt_of_le_of_lt ?_ hn)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hne : (k : ℝ) * s - m ≠ 0 := by
    intro h
    refine hs ⟨(m : ℚ) / k, ?_⟩
    have : (k : ℝ) ≠ 0 := by exact_mod_cast k0.ne'
    push_cast
    rw [div_eq_iff this]
    linarith
  -- a start `J₀` so large that every hit has `i ≥ 1`
  obtain ⟨J₁, hJ₁⟩ := exists_nat_gt ((1 - α) / s)
  set J₀ := max J J₁ with hJ₀
  have start : ∀ j : ℕ, J₀ ≤ j → 0 ≤ s * j + α := fun j hj => by
    have h2 : (J₁ : ℝ) ≤ j := by exact_mod_cast (le_max_right J J₁).trans hj
    rw [div_lt_iff₀ s0] at hJ₁
    nlinarith
  -- it is enough to find an integer `i`
  suffices h : ∃ (i : ℤ) (j : ℕ), J₀ ≤ j ∧ α < i - s * j ∧ i - s * j < β by
    obtain ⟨i, j, hj, h2, h3⟩ := h
    have i0 : (0 : ℝ) < i := by linarith [start j hj]
    have i0' : 0 < i := by exact_mod_cast i0
    lift i to ℕ using i0'.le
    exact ⟨i, j, by exact_mod_cast i0', (le_max_left J J₁).trans hj, by exact_mod_cast h2,
      by exact_mod_cast h3⟩
  lift k to ℕ using k0.le
  simp only [Int.cast_natCast] at hne hη
  have step : ∀ (i₀ : ℤ) (r : ℕ), ((i₀ + r * m : ℤ) : ℝ) - s * (J₀ + r * k : ℕ) =
      (i₀ - s * J₀) - r * (k * s - m) := by
    intro i₀ r; push_cast; ring
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨i₀, hi₀⟩ := exists_int_lt (s * J₀ + α)
    set η := -((k : ℝ) * s - m) with hηdef
    have η0 : 0 < η := by linarith
    have hη' : η < β - α := by rwa [abs_of_neg hneg] at hη
    have x0 : 0 ≤ (α - (i₀ - s * J₀)) / η := div_nonneg (by linarith) η0.le
    have f1 := Nat.lt_floor_add_one ((α - (i₀ - s * J₀)) / η)
    have f2 := Nat.floor_le x0
    set r := ⌊(α - (i₀ - s * J₀)) / η⌋₊
    rw [div_lt_iff₀ η0] at f1
    rw [le_div_iff₀ η0] at f2
    refine ⟨i₀ + (r + 1 : ℕ) * m, J₀ + (r + 1) * k, Nat.le_add_right _ _, ?_, ?_⟩ <;>
      rw [step, show (k : ℝ) * s - m = -η by rw [hηdef]; ring] <;> push_cast <;> linarith
  · obtain ⟨i₀, hi₀⟩ := exists_int_gt (s * J₀ + β)
    set η := (k : ℝ) * s - m with hηdef
    have η0 : 0 < η := hpos
    have hη' : η < β - α := by rwa [abs_of_pos hpos] at hη
    have x0 : 0 ≤ ((i₀ - s * J₀) - β) / η := div_nonneg (by linarith) η0.le
    have f1 := Nat.lt_floor_add_one (((i₀ - s * J₀) - β) / η)
    have f2 := Nat.floor_le x0
    set r := ⌊((i₀ - s * J₀) - β) / η⌋₊
    rw [div_lt_iff₀ η0] at f1
    rw [le_div_iff₀ η0] at f2
    refine ⟨i₀ + (r + 1 : ℕ) * m, J₀ + (r + 1) * k, Nat.le_add_right _ _, ?_, ?_⟩ <;>
      rw [step] <;> push_cast <;> linarith

/-- For coprime positive integers `a` and `b` every integer is `b i - a j` for some integer `i ≥ 1`
and arbitrarily large `j`. -/
lemma exists_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (n : ℤ) (J : ℕ) :
    ∃ i j : ℕ, 1 ≤ i ∧ J ≤ j ∧ (b * i - a * j : ℤ) = n := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hab
  set M : ℤ := J + 1 + |v * n| + |u * n| with hM
  have M0 : 0 ≤ M := by positivity
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have m1 : M ≤ a * M := le_mul_of_one_le_left M0 ha'
  have m2 : M ≤ b * M := le_mul_of_one_le_left M0 hb'
  have e1 := neg_abs_le (v * n)
  have e2 := le_abs_self (u * n)
  have e3 := abs_nonneg (v * n)
  have e4 := abs_nonneg (u * n)
  have hJ : (0 : ℤ) ≤ J := Int.natCast_nonneg J
  have i0 : 1 ≤ v * n + a * M := by linarith
  have j0 : (J : ℤ) ≤ -(u * n) + b * M := by linarith
  refine ⟨(v * n + a * M).toNat, (-(u * n) + b * M).toNat, by omega, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)]
  linear_combination n * huv

/-! ### Rational slopes -/

variable {p : ℝ}

lemma lt_of_slope (h0 : 0 < p) (h1 : p < 1 / 2) {a b : ℕ} (hb : 0 < b) (h : slopeS p = a / b) :
    a < b := by
  have hs := (consts h0 h1).s_lt
  rw [h, div_lt_one (by exact_mod_cast hb)] at hs
  exact_mod_cast hs

/-- A rational slope is `a / b` for coprime positive integers. -/
lemma exists_coprime (h0 : 0 < p) (h1 : p < 1 / 2) {r : ℚ} (h : slopeS p = r) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ slopeS p = a / b := by
  have hs := (consts h0 h1).s_pos
  have r0 : 0 < r := by rw [h] at hs; exact_mod_cast hs
  have n0 : 0 < r.num := Rat.num_pos.2 r0
  refine ⟨r.num.natAbs, r.den, Int.natAbs_pos.2 n0.ne', r.den_pos, r.reduced, ?_⟩
  rw [h]
  have e : ((r.num.natAbs : ℕ) : ℝ) = (r.num : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ) r.num.natAbs, Int.natAbs_of_nonneg n0.le]
  rw [e]
  exact_mod_cast (Rat.num_div_den r).symm

lemma root_of_slope {a b : ℕ} (hb : 0 < b) (h : slopeS p = a / b) :
    rootT p = ((b : ℝ) - a) / b := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [slopeS] at h
  rw [sub_div, div_self hb', ← h]; ring

/-- If `s = a / b` in lowest terms then `b K` is not an integer. -/
lemma intercept_ne (h0 : 0 < p) (h1 : p < 1 / 2) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (h : slopeS p = a / b) (n : ℤ) : (n : ℝ) ≠ b * interceptK p := by
  intro hn
  have hlt := lt_of_slope h0 h1 hb h
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [interceptK, h, root_of_slope hb h] at hn
  have e : 2 * (a : ℝ) ^ 2 * b ^ 2 * n = 2 * b ^ 3 * (b - a) ^ 2 + a ^ 2 * (b - a) ^ 3 := by
    rw [hn]; field_simp
  have e' : 2 * (a : ℤ) ^ 2 * b ^ 2 * n = 2 * b ^ 3 * (b - a) ^ 2 + a ^ 2 * (b - a) ^ 3 := by
    exact_mod_cast e
  have d : (b : ℤ) ∣ (a : ℤ) ^ 5 := by
    refine ⟨-(2 * (a : ℤ) ^ 2 * b * n) + 2 * b ^ 2 * (b - a) ^ 2 +
      a ^ 2 * (b ^ 2 - 3 * b * a + 3 * a ^ 2), ?_⟩
    linear_combination e'
  have d' : b ∣ a ^ 5 := by exact_mod_cast d
  have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 5 hab.symm) d'
  omega

/-- For large `j` the position of `(i, j)` relative to the curve is decided by `b i - a j`. -/
lemma side_iff (h0 : 0 < p) (h1 : p < 1 / 2) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (h : slopeS p = a / b) : ∃ J : ℕ, ∀ i j : ℕ, J ≤ j →
      ((i : ℝ) < curveW p j ↔ (b * i - a * j : ℝ) < b * interceptK p) ∧
      (curveW p j < i ↔ b * interceptK p < (b * i - a * j : ℝ)) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set X := b * interceptK p with hX
  -- the distance from `b K` to the integers is positive
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, ∀ n : ℤ, δ ≤ |(n : ℝ) - X| := by
    have hf : 0 < Int.fract X := by
      refine lt_of_le_of_ne (Int.fract_nonneg _) fun hz => ?_
      have := intercept_ne h0 h1 ha hb hab h ⌊X⌋
      exact this (by rw [← hX]; linarith [Int.floor_add_fract X])
    refine ⟨min (Int.fract X) (1 - Int.fract X), lt_min hf (sub_pos.2 (Int.fract_lt_one X)),
      fun n => ?_⟩
    have e := Int.floor_add_fract X
    rcases le_or_gt n ⌊X⌋ with hn | hn
    · have : (n : ℝ) ≤ ⌊X⌋ := by exact_mod_cast hn
      refine (min_le_left _ _).trans ?_
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : (⌊X⌋ : ℝ) + 1 ≤ n := by exact_mod_cast hn
      refine (min_le_right _ _).trans ?_
      rw [abs_of_nonneg (by linarith [Int.fract_lt_one X])]; linarith
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 (curveW_tendsto h0 h1) (δ / b) (by positivity)
  refine ⟨J, fun i j hj => ?_⟩
  have h2 := hJ j hj
  rw [Real.dist_eq, lt_div_iff₀ hb'] at h2
  replace h2 : |(curveW p j - slopeS p * j - interceptK p) * b| < δ := by
    rwa [abs_mul, abs_of_pos hb']
  have e : (curveW p j - slopeS p * j - interceptK p) * b = b * curveW p j - a * j - X := by
    rw [h, hX]; field_simp
  rw [e] at h2
  have h3 := hδ (b * i - a * j)
  push_cast at h3
  have h4 := abs_lt.1 h2
  have m1 : (i : ℝ) < curveW p j ↔ (b : ℝ) * i < b * curveW p j := (mul_lt_mul_iff_right₀ hb').symm
  have m2 : curveW p j < i ↔ (b : ℝ) * curveW p j < b * i := (mul_lt_mul_iff_right₀ hb').symm
  rw [m1, m2]
  rcases le_total ((b : ℝ) * i - a * j) X with h5 | h5
  · rw [abs_of_nonpos (by linarith)] at h3
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  · rw [abs_of_nonneg (by linarith)] at h3
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

/-- For large `j` the curve is above any line of slope `s` with a smaller intercept. -/
lemma line_lt (h0 : 0 < p) (h1 : p < 1 / 2) {κ : ℝ} (h : κ < interceptK p) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → slopeS p * j + κ < curveW p j := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((curveW_tendsto h0 h1).eventually (lt_mem_nhds h))
  exact ⟨J, fun j hj => by linarith [hJ j hj]⟩

lemma interceptK_pos (h0 : 0 < p) (h1 : p < 1 / 2) : 0 < interceptK p := by
  have c := consts h0 h1
  have := c.s_pos
  have := c.t_pos
  rw [interceptK]; positivity

/-! ### Part (a): the staircase -/

lemma stairs_eq (h0 : 0 < p) (h1 : p < 1 / 2) (j : ℕ) :
    {i : ℕ | 1 ≤ i ∧ diffD p i j < 0} = ↑(Finset.Ico 1 ⌈curveW p j⌉₊) := by
  ext i
  simp only [mem_ofPred_eq, Finset.coe_Ico, mem_Ico, Nat.lt_ceil]
  exact and_congr_right fun hi => diffD_neg_iff h0 h1 j hi

lemma stairs_finite (h0 : 0 < p) (h1 : p < 1 / 2) (j : ℕ) :
    {i : ℕ | 1 ≤ i ∧ diffD p i j < 0}.Finite := by
  rw [stairs_eq h0 h1]; exact Finset.finite_toSet _

lemma staircase_eq (h0 : 0 < p) (h1 : p < 1 / 2) (j : ℕ) :
    staircase p j = ⌈curveW p j⌉₊ - 1 := by
  rw [staircase, stairs_eq h0 h1, ncard_coe_finset, Nat.card_Ico]

lemma one_le_ceil (h0 : 0 < p) (h1 : p < 1 / 2) {j : ℕ} (hj : 1 ≤ j) : 1 ≤ ⌈curveW p j⌉₊ := by
  have hw := curveW_isFixed h0 h1
  have := hw.strictMono h0 h1 hj
  rw [hw.zero] at this
  exact Nat.ceil_pos.2 this

theorem periodic_iff (h0 : 0 < p) (h1 : p < 1 / 2) :
    IsEventuallyPeriodic (staircase p) ↔ ∃ r : ℚ, slopeS p = r := by
  constructor
  · rintro ⟨u, v, J, hu, -, hN⟩
    refine ⟨(v : ℚ) / u, ?_⟩
    have hu' : (0 : ℝ) < u := by exact_mod_cast hu
    push_cast
    rw [eq_div_iff hu'.ne']
    have iter : ∀ m : ℕ, staircase p (J + m * u) = staircase p J + m * v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show J + (m + 1) * u = J + m * u + u by ring, hN _ (Nat.le_add_right _ _), ih]; ring
    obtain ⟨κ, hκ⟩ := curveW_near h0 h1
    have near : ∀ j, |(staircase p j : ℝ) - slopeS p * j| ≤ κ + 1 := by
      intro j
      have a1 := abs_le.1 (hκ j)
      have w0 := (curveW_isFixed h0 h1).nonneg j
      have a2 := Nat.ceil_lt_add_one w0
      have a3 := Nat.le_ceil (curveW p j)
      have a4 : (staircase p j : ℝ) ≤ ⌈curveW p j⌉₊ := by
        rw [staircase_eq h0 h1]; exact_mod_cast Nat.sub_le _ _
      have a5 : (⌈curveW p j⌉₊ : ℝ) ≤ staircase p j + 1 := by
        rw [staircase_eq h0 h1]; exact_mod_cast (by omega : ⌈curveW p j⌉₊ ≤ ⌈curveW p j⌉₊ - 1 + 1)
      rw [abs_le]
      constructor <;> linarith
    by_contra hne
    have hd : 0 < |slopeS p * u - v| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨m, hm⟩ := exists_nat_gt ((2 * (κ + 1)) / |slopeS p * u - v|)
    rw [div_lt_iff₀ hd] at hm
    have b1 := near (J + m * u)
    have b2 := near J
    rw [iter] at b1
    have e : (m : ℝ) * (slopeS p * u - v) = ((staircase p J : ℝ) - slopeS p * J) -
        ((staircase p J + m * v : ℕ) - slopeS p * (J + m * u : ℕ)) := by push_cast; ring
    have b3 := abs_sub ((staircase p J : ℝ) - slopeS p * J)
      ((staircase p J + m * v : ℕ) - slopeS p * (J + m * u : ℕ))
    rw [← e, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at b3
    linarith
  · rintro ⟨r, hr⟩
    obtain ⟨a, b, ha, hb, hab, h⟩ := exists_coprime h0 h1 hr
    obtain ⟨J, hJ⟩ := side_iff h0 h1 ha hb hab h
    refine ⟨b, a, J + 1, hb, ha, fun j hj => ?_⟩
    have shift : ∀ i : ℕ, ((i + a : ℕ) : ℝ) < curveW p (j + b) ↔ (i : ℝ) < curveW p j := by
      intro i
      rw [(hJ _ (j + b) (by omega)).1, (hJ i j (by omega)).1]
      push_cast
      rw [show (b : ℝ) * (i + a) - a * (j + b) = b * i - a * j by ring]
    have c1 := one_le_ceil h0 h1 (show 1 ≤ j by omega)
    have key : ⌈curveW p (j + b)⌉₊ = ⌈curveW p j⌉₊ + a := by
      refine le_antisymm ?_ ?_
      · rw [Nat.ceil_le, ← not_lt, shift, not_lt]
        exact Nat.le_ceil _
      · have : ⌈curveW p j⌉₊ - 1 + a < ⌈curveW p (j + b)⌉₊ := by
          rw [Nat.lt_ceil, shift, ← Nat.lt_ceil]; omega
        omega
    rw [staircase_eq h0 h1, staircase_eq h0 h1, key]
    omega

end OptimalSwitchingCurveForTwoQueuePolling
