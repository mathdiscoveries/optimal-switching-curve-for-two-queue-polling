/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Lattice
public import OptimalSwitchingCurveForTwoQueuePolling.Optimal
public import OptimalSwitchingCurveForTwoQueuePolling.Policies

/-!
# The fluid rule

Throughout `0 < p < 1/2`. The fluid rule, with some choice of actions on the line `i = s j`, takes
optimal actions at all but finitely many states exactly when `s = a / b` for coprime positive
integers `a`, `b` with `b K < 1`. If `s = 1 - k / b` for positive integers `k`, `b` with
`b ≥ 3 k²`, the switching curve is so close to the line `i = s j` that the fluid rule with busy on
the line takes an optimal action at every possible state.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter Set
open scoped Topology

variable {p : ℝ}

/-- The affine threshold policy with `A = 1 / s` and `B = 0`, busy on its line `j = i / s`, is a
fluid rule. -/
lemma fluid_threshold (h0 : 0 < p) (h1 : p < 1 / 2) :
    IsFluidRule p (thresholdPolicy (1 / slopeS p) 0 1 zero_le_one le_rfl) ∧
      ∀ i j : ℕ, 1 ≤ i → (i : ℝ) = slopeS p * j →
        (thresholdPolicy (1 / slopeS p) 0 1 zero_le_one le_rfl).busyProb (i, j) = 1 := by
  have hs := (consts h0 h1).s_pos
  refine ⟨fun i j _ => ⟨fun h => ?_, fun h => ?_⟩, fun i j _ h => ?_⟩
  · have : 1 / slopeS p * i + 0 < j := by
      rw [add_zero, one_div, inv_mul_eq_div, div_lt_iff₀ hs]; linarith
    simp only [thresholdPolicy, this, ite_true]
  · have : (j : ℝ) < 1 / slopeS p * i + 0 := by
      rw [add_zero, one_div, inv_mul_eq_div, lt_div_iff₀ hs]; linarith
    simp only [thresholdPolicy, not_lt.2 this.le, this, ite_true, ite_false]
  · have : 1 / slopeS p * i + 0 = j := by
      rw [add_zero, one_div, inv_mul_eq_div, div_eq_iff hs.ne']; linarith
    simp only [thresholdPolicy, this, lt_irrefl, ite_false]

/-- Part (b): the fluid rule, with some choice of actions on the line `i = s j`, takes an optimal
action at all but finitely many states if and only if `s = a / b` for coprime positive integers
`a`, `b` with `b K < 1`. -/
theorem fluid_iff (h0 : 0 < p) (h1 : p < 1 / 2) :
    (∃ π : StationaryPolicy, IsFluidRule p π ∧
        {x : ℕ × ℕ | IsState x ∧ ¬ TakesOptimalAction p π x}.Finite) ↔
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ slopeS p = a / b ∧ b * interceptK p < 1 := by
  have K0 := interceptK_pos h0 h1
  have hs := (consts h0 h1).s_pos
  constructor
  · rintro ⟨π, hπ, hfin⟩
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ i j : ℕ, 1 ≤ i → J ≤ j → TakesOptimalAction p π (i, j) := by
      obtain ⟨M, hM⟩ := (hfin.image Prod.snd).bddAbove
      refine ⟨M + 1, fun i j hi hj => ?_⟩
      by_contra h
      have : j ≤ M := hM ⟨(i, j), ⟨isState_of_pos hi, h⟩, rfl⟩
      omega
    have clash : ∀ i j : ℕ, 1 ≤ i → J ≤ j → slopeS p * j < i → ¬ (i : ℝ) < curveW p j := by
      intro i j hi hj h2 h3
      have e1 := ((takes_iff h0 h1 π j hi).1 (hJ i j hi hj)).1 h3
      rw [(hπ i j hi).2 h2] at e1
      exact zero_ne_one e1
    by_cases hr : ∃ r : ℚ, slopeS p = r
    · obtain ⟨r, hr⟩ := hr
      obtain ⟨a, b, ha, hb, hab, h⟩ := exists_coprime h0 h1 hr
      refine ⟨a, b, ha, hb, hab, h, ?_⟩
      by_contra h2
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      have h3 : 1 < b * interceptK p := by
        refine lt_of_le_of_ne (not_lt.1 h2) ?_
        exact_mod_cast intercept_ne h0 h1 ha hb hab h 1
      obtain ⟨J', hJ'⟩ := side_iff h0 h1 ha hb hab h
      obtain ⟨i, j, hi, hj, hij⟩ := exists_eq ha hb hab 1 (max J J')
      have hij' : (b * i - a * j : ℝ) = 1 := by exact_mod_cast hij
      refine clash i j hi ((le_max_left _ _).trans hj) ?_
        ((hJ' i j ((le_max_right _ _).trans hj)).1.2 (by rw [hij']; exact h3))
      rw [h, div_mul_eq_mul_div, div_lt_iff₀ hb']
      linarith
    · exfalso
      have hirr : Irrational (slopeS p) := fun ⟨r, hr'⟩ => hr ⟨r, hr'.symm⟩
      obtain ⟨J', hJ'⟩ := line_lt h0 h1 (κ := interceptK p / 2) (by linarith)
      obtain ⟨i, j, hi, hj, h2, h3⟩ := exists_between hirr hs (show 0 < interceptK p / 2 by linarith)
        (max J J')
      exact clash i j hi ((le_max_left _ _).trans hj) (by linarith)
        (by linarith [hJ' j ((le_max_right _ _).trans hj)])
  · rintro ⟨a, b, ha, hb, hab, h, hK⟩
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    obtain ⟨hf, hline⟩ := fluid_threshold h0 h1
    refine ⟨_, hf, ?_⟩
    obtain ⟨J, hJ⟩ := side_iff h0 h1 ha hb hab h
    have hw := curveW_isFixed h0 h1
    obtain ⟨M, hM⟩ := exists_nat_gt (max (curveW p J) (slopeS p * J))
    refine ((finite_Iic M).prod (finite_Iic J)).subset ?_
    rintro ⟨i, j⟩ ⟨hst, hn⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · obtain rfl : j = 0 := hst rfl
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    rw [takes_iff h0 h1 _ j hi] at hn
    by_contra hout
    apply hn
    rw [mem_prod, mem_Iic, mem_Iic, not_and_or, not_le, not_le] at hout
    by_cases hj : J ≤ j
    · have hs' := hJ i j hj
      rcases le_or_gt (i : ℝ) (slopeS p * j) with h2 | h2
      · have h3 : (b * i - a * j : ℝ) ≤ 0 := by
          rw [h, div_mul_eq_mul_div, le_div_iff₀ hb'] at h2; linarith
        have h4 := hs'.1.2 (by have : 0 < b * interceptK p := by positivity
                               linarith)
        refine ⟨fun _ => ?_, fun h5 => absurd h4 (not_lt.2 h5.le)⟩
        rcases h2.lt_or_eq with h2 | h2
        · exact (hf i j hi).1 h2
        · exact hline i j hi h2
      · have h3 : (1 : ℝ) ≤ b * i - a * j := by
          rw [h, div_mul_eq_mul_div, div_lt_iff₀ hb'] at h2
          have : (0 : ℤ) < b * i - a * j := by
            have : (0 : ℝ) < b * i - a * j := by linarith
            exact_mod_cast this
          have : (1 : ℤ) ≤ b * i - a * j := by omega
          exact_mod_cast this
        have h4 := hs'.2.2 (by linarith)
        exact ⟨fun h5 => absurd h4 (not_lt.2 h5.le), fun _ => (hf i j hi).2 h2⟩
    · have hiM : M < i := by
        rcases hout with h2 | h2
        · exact h2
        · omega
      have h2 : (M : ℝ) < i := by exact_mod_cast hiM
      have h3 := hw.mono (not_le.1 hj).le
      have h4 : slopeS p * j ≤ slopeS p * J :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (not_le.1 hj).le) hs.le
      have h5 := le_max_left (curveW p J) (slopeS p * J)
      have h6 := le_max_right (curveW p J) (slopeS p * J)
      exact ⟨fun h7 => by linarith, fun _ => (hf i j hi).2 (by linarith)⟩

/-! ### Bounds for every `j` -/

/-- An upper bound for the curve if `s ≥ 1/2`. -/
theorem curveW_le_line (h0 : 0 < p) (h1 : p < 1 / 2) (ht : rootT p ≤ 1 / 2) (j : ℕ) :
    curveW p j ≤ slopeS p * j + (rootT p ^ 2 / slopeS p ^ 2 + 2 * p * rootT p ^ 2) := by
  have c := consts h0 h1
  have hs := c.s_pos
  have hκ : 0 ≤ rootT p ^ 2 / slopeS p ^ 2 + 2 * p * rootT p ^ 2 := by positivity
  refine (curveW_le h0 h1 (aff_isCurve hs.le hκ) (aff_upper h0 h1 c hκ
    (m := 2 * (1 - rootT p) * rootT p ^ 2) (le_gap_half h0 h1 c ht) (le_of_eq ?_)) j).trans
      (aff_le hκ j)
  have e : 1 - rootT p = slopeS p := rfl
  rw [e]
  field_simp

/-- If `t ≤ 1/3`, then `p` times the drop of `excess` from `s` to `2 s` is less than `t² / s`. -/
lemma drop_lt (h0 : 0 < p) (h1 : p < 1 / 2) (ht : rootT p ≤ 1 / 3) :
    p * drop p (slopeS p) (slopeS p) < rootT p ^ 2 / slopeS p := by
  have c := consts h0 h1
  have hs := c.s_pos
  have t0 := c.t_pos
  have hq : 0 < 1 - p := by linarith
  have hh : 0 < 1 - 2 * p := by linarith
  have se : slopeS p = 1 - rootT p := rfl
  have e1 := excess_add h1 0 (y := slopeS p) hs.le c.s_lt.le
  have e2 := excess_add h1 1 (y := 2 * slopeS p - 1) (by rw [se]; linarith) (by rw [se]; linarith)
  rw [Nat.cast_zero, zero_add, pow_zero] at e1
  rw [Nat.cast_one, pow_one, show (1 : ℝ) + (2 * slopeS p - 1) = slopeS p + slopeS p by ring] at e2
  rw [drop, e1, e2]
  -- everything in terms of `t`
  set t := rootT p with htdef
  have T0 : 0 < 1 + t ^ 2 := by positivity
  have D0 : 0 < 1 - t + t ^ 2 := by nlinarith
  have pe : p = t / (1 + t ^ 2) := by rw [eq_div_iff T0.ne']; exact c.load
  have he : 1 - 2 * p = (1 - t) ^ 2 / (1 + t ^ 2) := by
    rw [eq_div_iff T0.ne', ← se]; exact c.h_mul
  have qe : 1 - p = (1 - t + t ^ 2) / (1 + t ^ 2) := by
    rw [pe]; field_simp; ring
  have re : p / (1 - p) = t / (1 - t + t ^ 2) := by
    rw [qe]; nth_rewrite 1 [pe]; field_simp
  have s0 : 0 < 1 - t := by linarith
  have hre : p / (1 - 2 * p) ^ 2 = t * (1 + t ^ 2) / (1 - t) ^ 4 := by
    rw [he]; nth_rewrite 1 [pe]; field_simp
  rw [re, hre, se]
  nth_rewrite 1 [pe]
  have poly : 0 < 1 - 5 * t + 8 * t ^ 2 - 6 * t ^ 3 + 3 * t ^ 4 - t ^ 5 := by
    have a1 : 0 ≤ (1 - 2 * t) * (1 - 3 * t) := mul_nonneg (by linarith) (by linarith)
    have a2 : 0 ≤ t ^ 2 * (1 - 3 * t) := mul_nonneg (by positivity) (by linarith)
    have a3 : 0 < t ^ 4 * (3 - t) := mul_pos (by positivity) (by linarith)
    nlinarith
  rw [← sub_pos]
  have key : t ^ 2 / (1 - t) - t / (1 + t ^ 2) * (t * (1 + t ^ 2) / (1 - t) ^ 4 * 1 *
      (1 - (1 - t) * (1 - t / (1 - t + t ^ 2))) - t * (1 + t ^ 2) / (1 - t) ^ 4 *
        (t / (1 - t + t ^ 2)) * (1 - (2 * (1 - t) - 1) * (1 - t / (1 - t + t ^ 2)))) =
      t ^ 2 * (1 - 5 * t + 8 * t ^ 2 - 6 * t ^ 3 + 3 * t ^ 4 - t ^ 5) /
        ((1 - t) ^ 2 * (1 - t + t ^ 2) ^ 2) := by
    field_simp
    ring
  rw [key]
  positivity

/-- Proposition 10 of the paper proof: `s j < W(j) < s j + 3 t²` if `s ≥ 2/3` and `j ≥ 1`. -/
theorem curveW_near_line (h0 : 0 < p) (h1 : p < 1 / 2) (ht : rootT p ≤ 1 / 3) {j : ℕ}
    (hj : 1 ≤ j) : slopeS p * j < curveW p j ∧ curveW p j < slopeS p * j + 3 * rootT p ^ 2 := by
  have c := consts h0 h1
  have hs := c.s_pos
  have t0 := c.t_pos
  have se : slopeS p = 1 - rootT p := rfl
  have hd : ∀ j : ℕ, 1 ≤ j →
      p * drop p (slopeS p) (slopeS p * j) < rootT p ^ 2 / slopeS p := by
    intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (drop_anti h0 h1 hs.le c.s_lt.le hs.le ?_)
      h0.le) (drop_lt h0 h1 ht)
    exact le_mul_of_one_le_right hs.le hj'
  have low0 : ∀ j : ℕ, low (slopeS p) 0 j = slopeS p * j := fun j => by
    rw [low, sub_zero, max_eq_right (by positivity)]
  constructor
  · rw [← low0]
    have c1 := low_isCurve hs.le (le_refl (0 : ℝ))
    refine lt_curveW h0 h1 c1
      (low_lower h0 h1 c le_rfl fun j hj _ => ?_) hj ?_
    · rw [sub_zero, mul_zero, add_zero]; exact (hd j hj).le
    · have := le_upd_of_affine h0 h1 c (κ := 0) c1.mono (j := j) (fun a => by rw [low0, add_zero])
        (by rw [add_zero]; positivity) (by positivity) (by rw [low0, add_zero])
        (by rw [low0, add_zero])
      rw [mul_zero, sub_zero, add_zero] at this
      linarith [hd j hj]
  · refine (curveW_le_line h0 h1 (by linarith) j).trans_lt (add_lt_add_right ?_ _)
    have p1 : p ≤ 3 / 10 := by
      have := c.load
      nlinarith
    have s1 : 1 / slopeS p ^ 2 ≤ 9 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have t2 : 0 < rootT p ^ 2 := by positivity
    have e : rootT p ^ 2 / slopeS p ^ 2 + 2 * p * rootT p ^ 2 =
        rootT p ^ 2 * (1 / slopeS p ^ 2 + 2 * p) := by ring
    rw [e]
    nlinarith

/-! ### Part (d) -/

theorem fluid_optimal (h0 : 0 < p) (h1 : p < 1 / 2) {k b : ℕ} (hk : 0 < k) (hb : 0 < b)
    (h : slopeS p = 1 - k / b) (hkb : 3 * k ^ 2 ≤ b) {π : StationaryPolicy} (hπ : IsFluidRule p π)
    (hline : ∀ i j : ℕ, 1 ≤ i → (i : ℝ) = slopeS p * j → π.busyProb (i, j) = 1) {x : ℕ × ℕ}
    (hx : IsState x) : TakesOptimalAction p π x := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkb' : 3 * (k : ℝ) ^ 2 ≤ b := by exact_mod_cast hkb
  have te : rootT p = k / b := by
    have : slopeS p = 1 - rootT p := rfl
    linarith
  have ht : rootT p ≤ 1 / 3 := by
    rw [te, div_le_iff₀ hb']; nlinarith
  have ht2 : 3 * rootT p ^ 2 ≤ 1 / b := by
    rw [te, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hb', one_mul, sq (b : ℝ)]
    exact mul_le_mul_of_nonneg_right hkb' hb'.le
  have hs := (consts h0 h1).s_pos
  rcases eq_zero_or hx with rfl | ⟨i, j, rfl⟩
  · exact takes_nil π
  have hi : 1 ≤ i + 1 := Nat.succ_pos i
  generalize i + 1 = i at hi hx
  rw [takes_iff h0 h1 π j hi]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [(curveW_isFixed h0 h1).zero]
    have hi' : (0 : ℝ) < i := by exact_mod_cast hi
    exact ⟨fun h2 => by linarith, fun _ => (hπ i 0 hi).2 (by simpa using hi')⟩
  obtain ⟨w1, w2⟩ := curveW_near_line h0 h1 ht hj
  rcases le_or_gt (i : ℝ) (slopeS p * j) with h2 | h2
  · refine ⟨fun _ => ?_, fun h3 => by linarith⟩
    rcases h2.lt_or_eq with h2 | h2
    · exact (hπ i j hi).1 h2
    · exact hline i j hi h2
  · refine ⟨fun h3 => ?_, fun _ => (hπ i j hi).2 h2⟩
    exfalso
    have e : slopeS p * j * b = (b - k) * j := by rw [h]; field_simp
    have h4 : (0 : ℝ) < b * i - (b - k) * j := by
      have := mul_lt_mul_of_pos_right h2 hb'
      rw [e] at this; linarith
    have h5 : (0 : ℤ) < b * i - (b - k) * j := by exact_mod_cast h4
    have h6 : (1 : ℤ) ≤ b * i - (b - k) * j := by omega
    have h7 : (1 : ℝ) ≤ b * i - (b - k) * j := by exact_mod_cast h6
    have h8 : slopeS p * j + 1 / b ≤ i := by
      rw [← mul_le_mul_iff_left₀ hb', add_mul, e, one_div, inv_mul_cancel₀ hb'.ne']
      linarith
    linarith

end OptimalSwitchingCurveForTwoQueuePolling
