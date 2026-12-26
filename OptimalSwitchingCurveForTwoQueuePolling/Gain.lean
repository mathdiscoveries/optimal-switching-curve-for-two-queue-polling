/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# The function `H`

Let `0 < p < 1/2`. Then `H` is piecewise linear with slopes between `1 / q` and `1 / h`. This file
proves that it is an increasing bijection of `[0, ∞)` onto itself and that it solves a second order
equation. It also studies `excess`, the difference of `H` and its asymptote.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Set Filter
open scoped Topology

/-! ### Gluing on unit intervals -/

lemma mono_glue {F : ℝ → ℝ}
    (h : ∀ (k : ℕ) (x y : ℝ), (k : ℝ) ≤ x → x ≤ y → y ≤ k + 1 → F x ≤ F y) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : F x ≤ F y := by
  have hn : Monotone fun k : ℕ => F k := monotone_nat_of_le_succ fun k => by
    have := h k k (k + 1) le_rfl (by linarith) le_rfl
    simpa using this
  have hy := hx.trans hxy
  have h1 := Nat.floor_le hx
  have h2 := (Nat.lt_floor_add_one x).le
  have h3 := Nat.floor_le hy
  have h4 := (Nat.lt_floor_add_one y).le
  rcases (Nat.floor_mono hxy).eq_or_lt with he | hl
  · rw [← he] at h4
    exact h _ x y h1 hxy h4
  · have a := h _ x (⌊x⌋₊ + 1) h1 h2 le_rfl
    have b := hn (show ⌊x⌋₊ + 1 ≤ ⌊y⌋₊ from hl)
    have c := h _ ⌊y⌋₊ y le_rfl h3 h4
    push_cast at b
    linarith

/-! ### The values at the integers -/

section
variable {p : ℝ}

lemma ratio_pos (h0 : 0 < p) (h1 : p < 1 / 2) : 0 < p / (1 - p) := by
  have : 0 < 1 - p := by linarith
  positivity

lemma ratio_lt_one (_h0 : 0 < p) (h1 : p < 1 / 2) : p / (1 - p) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

lemma one_sub_ratio (h1 : p < 1 / 2) : 1 - p / (1 - p) = (1 - 2 * p) / (1 - p) := by
  have hq : 1 - p ≠ 0 := by linarith
  field_simp
  ring

lemma gridH_nil : gridH p 0 = 0 := by simp [gridH]

lemma gridH_step (h1 : p < 1 / 2) (k : ℕ) :
    gridH p (k + 1) - gridH p k = (1 - (p / (1 - p)) ^ (k + 1)) / (1 - 2 * p) := by
  have hq : 1 - p ≠ 0 := by linarith
  have hh : 1 - 2 * p ≠ 0 := by linarith
  have key : p / (1 - 2 * p) * (1 - p / (1 - p)) = p / (1 - p) := by
    rw [one_sub_ratio h1, div_mul_div_comm, mul_comm (1 - 2 * p) (1 - p),
      mul_div_mul_right _ _ hh]
  rw [gridH, gridH, ← sub_div, pow_succ]
  congr 1
  push_cast
  linear_combination (-(p / (1 - p)) ^ k) * key

lemma gridH_one (h1 : p < 1 / 2) : gridH p 1 = 1 / (1 - p) := by
  have hq : 1 - p ≠ 0 := by linarith
  have hh : 1 - 2 * p ≠ 0 := by linarith
  have := gridH_step h1 0
  rw [gridH_nil, sub_zero, zero_add] at this
  rw [this, pow_one, one_sub_ratio h1]
  field_simp

/-- The increments of `H` between integers are at least `1 / q`. -/
lemma gridH_step_ge (h0 : 0 < p) (h1 : p < 1 / 2) (k : ℕ) :
    1 / (1 - p) ≤ gridH p (k + 1) - gridH p k := by
  have hh : 0 < 1 - 2 * p := by linarith
  rw [← gridH_one h1, ← sub_zero (gridH p 1), ← gridH_nil (p := p), ← zero_add 1,
    gridH_step h1 0, gridH_step h1 k]
  gcongr ?_ / _
  have := pow_le_pow_of_le_one (ratio_pos h0 h1).le (ratio_lt_one h0 h1).le
    (show 0 + 1 ≤ k + 1 by omega)
  linarith

lemma gridH_step_le (h0 : 0 < p) (h1 : p < 1 / 2) (k : ℕ) :
    gridH p (k + 1) - gridH p k ≤ 1 / (1 - 2 * p) := by
  have hh : 0 < 1 - 2 * p := by linarith
  rw [gridH_step h1 k]
  gcongr ?_ / _
  have := pow_pos (ratio_pos h0 h1) (k + 1)
  linarith

/-! ### Linear interpolation -/

lemma gainH_add (p : ℝ) (k : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    gainH p (k + y) = (1 - y) * gridH p k + y * gridH p (k + 1) := by
  rcases h1.eq_or_lt with rfl | h
  · have : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by exact_mod_cast Nat.floor_natCast (k + 1)
    rw [gainH, this]
    push_cast
    ring
  · have : ⌊(k : ℝ) + y⌋₊ = k := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor <;> linarith
    rw [gainH, this]
    ring

lemma gainH_nat (p : ℝ) (k : ℕ) : gainH p k = gridH p k := by
  have := gainH_add p k le_rfl zero_le_one
  simpa using this

lemma gainH_nil : gainH p 0 = 0 := by
  have := gainH_nat p 0
  rw [gridH_nil] at this
  exact_mod_cast this

lemma gainH_unit (h1 : p < 1 / 2) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    gainH p y = y / (1 - p) := by
  have := gainH_add p 0 hy0 hy1
  rw [gridH_nil, zero_add, gridH_one h1] at this
  simp only [Nat.cast_zero, zero_add] at this
  rw [this]
  ring

lemma gainH_diff (p : ℝ) (k : ℕ) {x y : ℝ} (hx : (k : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ k + 1) :
    gainH p y - gainH p x = (y - x) * (gridH p (k + 1) - gridH p k) := by
  have a := gainH_add p k (y := x - k) (by linarith) (by linarith)
  have b := gainH_add p k (y := y - k) (by linarith) (by linarith)
  rw [add_sub_cancel] at a b
  rw [a, b]
  ring

lemma gainH_slope_ge (h0 : 0 < p) (h1 : p < 1 / 2) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) / (1 - p) ≤ gainH p y - gainH p x := by
  have := mono_glue (F := fun x => gainH p x - x / (1 - p)) (fun k x y hx hxy hy => by
    have a := gainH_diff p k hx hxy hy
    have b := mul_le_mul_of_nonneg_left (gridH_step_ge h0 h1 k) (sub_nonneg.2 hxy)
    have c : (y - x) * (1 / (1 - p)) = y / (1 - p) - x / (1 - p) := by ring
    linarith) hx hxy
  have c : (y - x) / (1 - p) = y / (1 - p) - x / (1 - p) := by ring
  linarith

lemma gainH_slope_le (h0 : 0 < p) (h1 : p < 1 / 2) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    gainH p y - gainH p x ≤ (y - x) / (1 - 2 * p) := by
  have := mono_glue (F := fun x => x / (1 - 2 * p) - gainH p x) (fun k x y hx hxy hy => by
    have a := gainH_diff p k hx hxy hy
    have b := mul_le_mul_of_nonneg_left (gridH_step_le h0 h1 k) (sub_nonneg.2 hxy)
    have c : (y - x) * (1 / (1 - 2 * p)) = y / (1 - 2 * p) - x / (1 - 2 * p) := by ring
    linarith) hx hxy
  have c : (y - x) / (1 - 2 * p) = y / (1 - 2 * p) - x / (1 - 2 * p) := by ring
  linarith

lemma gainH_strictMonoOn (h0 : 0 < p) (h1 : p < 1 / 2) : StrictMonoOn (gainH p) (Ici 0) := by
  intro x hx y _ hxy
  have := gainH_slope_ge h0 h1 hx hxy.le
  have : 0 < (y - x) / (1 - p) := div_pos (by linarith) (by linarith)
  linarith

/-! ### `H` extended by zero -/

/-- `H` extended by zero to the negative numbers. -/
noncomputable def gainX (p x : ℝ) : ℝ := gainH p (max x 0)

lemma gainX_of_nonneg {x : ℝ} (hx : 0 ≤ x) : gainX p x = gainH p x := by
  rw [gainX, max_eq_left hx]

lemma gainX_of_nonpos {x : ℝ} (hx : x ≤ 0) : gainX p x = 0 := by
  rw [gainX, max_eq_right hx, gainH_nil]

lemma gainX_mono (h0 : 0 < p) (h1 : p < 1 / 2) : Monotone (gainX p) := fun _ _ hxy =>
  (gainH_strictMonoOn h0 h1).monotoneOn (le_max_right _ _) (le_max_right _ _)
    (max_le_max_right _ hxy)

lemma gainX_nonneg (h0 : 0 < p) (h1 : p < 1 / 2) (x : ℝ) : 0 ≤ gainX p x := by
  rw [← gainX_of_nonpos (p := p) (min_le_right x 0)]
  exact gainX_mono h0 h1 (min_le_left _ _)

lemma gainX_pos (h0 : 0 < p) (h1 : p < 1 / 2) {x : ℝ} (hx : 0 < x) : 0 < gainX p x := by
  rw [gainX_of_nonneg hx.le, ← gainH_nil (p := p)]
  exact gainH_strictMonoOn h0 h1 self_mem_Ici hx.le hx

lemma gainX_lipschitz (h0 : 0 < p) (h1 : p < 1 / 2) {x y : ℝ} (hxy : x ≤ y) :
    gainX p y - gainX p x ≤ (y - x) / (1 - 2 * p) := by
  have := gainH_slope_le h0 h1 (le_max_right x 0) (max_le_max_right 0 hxy)
  refine this.trans ?_
  have hh : 0 < 1 - 2 * p := by linarith
  refine div_le_div_of_nonneg_right ?_ hh.le
  rcases le_total x 0 with a | a <;> rcases le_total y 0 with b | b <;>
    simp only [a, b, max_eq_left, max_eq_right] <;> linarith

lemma gainX_le (h0 : 0 < p) (h1 : p < 1 / 2) {x : ℝ} (hx : 0 ≤ x) :
    gainX p x ≤ x / (1 - 2 * p) := by
  have := gainX_lipschitz h0 h1 hx
  rw [gainX_of_nonpos le_rfl] at this
  simpa using this

lemma le_gainX (h0 : 0 < p) (h1 : p < 1 / 2) {x : ℝ} (hx : 0 ≤ x) :
    x / (1 - p) ≤ gainX p x := by
  have := gainH_slope_ge h0 h1 le_rfl hx
  rw [gainH_nil, sub_zero, sub_zero] at this
  rwa [gainX_of_nonneg hx]

lemma continuous_gainX (h0 : 0 < p) (h1 : p < 1 / 2) : Continuous (gainX p) := by
  have hh : 0 < 1 - 2 * p := by linarith
  refine LipschitzWith.continuous (K := ⟨1 / (1 - 2 * p), by positivity⟩)
    (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ 1 / (1 - 2 * p) * _
  rcases le_total x y with h | h
  · have a := gainX_lipschitz h0 h1 h
    have b := gainX_mono h0 h1 h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    calc _ = gainX p y - gainX p x := by ring
      _ ≤ _ := a
      _ = _ := by ring
  · have a := gainX_lipschitz h0 h1 h
    have b := gainX_mono h0 h1 h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    calc _ ≤ _ := a
      _ = _ := by ring

lemma exists_gainX (h0 : 0 < p) (h1 : p < 1 / 2) {y : ℝ} (hy : 0 ≤ y) :
    ∃ x, 0 ≤ x ∧ gainX p x = y := by
  have hq : 0 < 1 - p := by linarith
  have h2 : 0 ≤ (1 - p) * y := by positivity
  have h3 := le_gainX h0 h1 h2
  rw [mul_div_cancel_left₀ _ hq.ne'] at h3
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc h2 (continuous_gainX h0 h1).continuousOn
    (show y ∈ Icc _ _ from ⟨by rw [gainX_of_nonpos le_rfl]; exact hy, h3⟩)
  exact ⟨x, hx.1, hxy⟩

lemma gainH_bijOn (h0 : 0 < p) (h1 : p < 1 / 2) : BijOn (gainH p) (Ici 0) (Ici 0) := by
  refine ⟨fun x hx => ?_, (gainH_strictMonoOn h0 h1).injOn, fun y hy => ?_⟩
  · rw [mem_Ici, ← gainX_of_nonneg hx]
    exact gainX_nonneg h0 h1 x
  · obtain ⟨x, hx, hxy⟩ := exists_gainX h0 h1 hy
    exact ⟨x, hx, by rw [← gainX_of_nonneg hx, hxy]⟩

lemma gainX_le_iff (h0 : 0 < p) (h1 : p < 1 / 2) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gainX p x ≤ gainX p y ↔ x ≤ y := by
  rw [gainX_of_nonneg hx, gainX_of_nonneg hy]
  exact (gainH_strictMonoOn h0 h1).le_iff_le hx hy

lemma gainX_lt_iff (h0 : 0 < p) (h1 : p < 1 / 2) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gainX p x < gainX p y ↔ x < y := by
  rw [gainX_of_nonneg hx, gainX_of_nonneg hy]
  exact (gainH_strictMonoOn h0 h1).lt_iff_lt hx hy

/-! ### The distance to the asymptote -/

/-- The difference of `H` and its asymptote `(x - L) / h`. -/
noncomputable def excess (p x : ℝ) : ℝ :=
  gainX p x - (x - p / (1 - 2 * p)) / (1 - 2 * p)

lemma excess_add (h1 : p < 1 / 2) (k : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    excess p (k + y) =
      p / (1 - 2 * p) ^ 2 * (p / (1 - p)) ^ k * (1 - y * (1 - p / (1 - p))) := by
  have hh : 1 - 2 * p ≠ 0 := by linarith
  rw [excess, gainX_of_nonneg (by positivity), gainH_add p k hy0 hy1, gridH, gridH, pow_succ]
  generalize p / (1 - p) = r
  obtain ⟨i, hi⟩ : ∃ i, i = (1 - 2 * p)⁻¹ := ⟨_, rfl⟩
  have hi' : i * (1 - 2 * p) = 1 := by rw [hi, inv_mul_cancel₀ hh]
  simp only [div_eq_mul_inv, ← inv_pow, ← hi]
  push_cast
  ring

lemma excess_succ (h1 : p < 1 / 2) {x : ℝ} (hx : 0 ≤ x) :
    excess p (x + 1) = p / (1 - p) * excess p x := by
  have h2 := Nat.floor_le hx
  have h3 := Nat.lt_floor_add_one x
  have a := excess_add h1 ⌊x⌋₊ (y := x - ⌊x⌋₊) (by linarith) (by linarith)
  have b := excess_add h1 (⌊x⌋₊ + 1) (y := x - ⌊x⌋₊) (by linarith) (by linarith)
  rw [add_sub_cancel] at a
  have e : ((⌊x⌋₊ + 1 : ℕ) : ℝ) + (x - ⌊x⌋₊) = x + 1 := by push_cast; ring
  rw [e] at b
  rw [a, b, pow_succ]
  ring

lemma excess_anti (h0 : 0 < p) (h1 : p < 1 / 2) {x y : ℝ} (hxy : x ≤ y) :
    excess p y ≤ excess p x := by
  have := gainX_lipschitz h0 h1 hxy
  have hh : 1 - 2 * p ≠ 0 := by linarith
  have e : (y - x) / (1 - 2 * p) = (y - p / (1 - 2 * p)) / (1 - 2 * p) -
    (x - p / (1 - 2 * p)) / (1 - 2 * p) := by field_simp; ring
  rw [excess, excess]
  linarith

lemma excess_nonneg (h0 : 0 < p) (h1 : p < 1 / 2) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ excess p x := by
  have h2 := Nat.floor_le hx
  have h3 := Nat.lt_floor_add_one x
  have a := excess_add h1 ⌊x⌋₊ (y := x - ⌊x⌋₊) (by linarith) (by linarith)
  rw [add_sub_cancel] at a
  rw [a]
  have r0 := ratio_pos h0 h1
  have r1 := ratio_lt_one h0 h1
  have : 0 ≤ 1 - (x - ⌊x⌋₊) * (1 - p / (1 - p)) := by nlinarith
  positivity

lemma excess_nil (h1 : p < 1 / 2) : excess p 0 = p / (1 - 2 * p) ^ 2 := by
  have := excess_add h1 0 le_rfl zero_le_one
  simpa using this

lemma excess_le (h0 : 0 < p) (h1 : p < 1 / 2) {x : ℝ} (hx : 0 ≤ x) :
    excess p x ≤ p / (1 - 2 * p) ^ 2 := by
  rw [← excess_nil h1]; exact excess_anti h0 h1 hx

lemma excess_tendsto (h0 : 0 < p) (h1 : p < 1 / 2) : Tendsto (excess p) atTop (𝓝 0) := by
  have r0 := ratio_pos h0 h1
  have r1 := ratio_lt_one h0 h1
  have hpow : Tendsto (fun x : ℝ => p / (1 - 2 * p) ^ 2 * (p / (1 - p)) ^ ⌊x⌋₊) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul (p / (1 - 2 * p) ^ 2)
    rw [mul_zero] at this
    exact this.comp tendsto_nat_floor_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with x hx using excess_nonneg h0 h1 hx
  · filter_upwards [eventually_ge_atTop 0] with x hx
    have h2 := Nat.floor_le hx
    refine (excess_anti h0 h1 h2).trans ?_
    have := excess_add h1 ⌊x⌋₊ le_rfl zero_le_one
    simp only [add_zero, zero_mul, sub_zero, mul_one] at this
    exact this.le

/-- The decrease of `excess` over an interval of length `s`. -/
noncomputable def drop (p s x : ℝ) : ℝ := excess p x - excess p (x + s)

lemma drop_nonneg (h0 : 0 < p) (h1 : p < 1 / 2) {s x : ℝ} (hs : 0 ≤ s) :
    0 ≤ drop p s x := sub_nonneg.2 (excess_anti h0 h1 (by linarith))

lemma drop_anti (h0 : 0 < p) (h1 : p < 1 / 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : drop p s y ≤ drop p s x := by
  have r0 := ratio_pos h0 h1
  have r1 := ratio_lt_one h0 h1
  suffices -drop p s x ≤ -drop p s y by linarith
  refine mono_glue (F := fun x => -drop p s x) (fun k x y hx hxy hy => ?_) hx hxy
  have hc : 0 ≤ p / (1 - 2 * p) ^ 2 * (p / (1 - p)) ^ k := by positivity
  have low : ∀ z : ℝ, (k : ℝ) ≤ z → z ≤ k + 1 → excess p z =
      p / (1 - 2 * p) ^ 2 * (p / (1 - p)) ^ k * (1 - (z - k) * (1 - p / (1 - p))) :=
    fun z h2 h3 => by
      have := excess_add h1 k (y := z - k) (by linarith) (by linarith)
      rwa [add_sub_cancel] at this
  have high : ∀ z : ℝ, (k : ℝ) + 1 ≤ z → z ≤ k + 2 → excess p z =
      p / (1 - 2 * p) ^ 2 * (p / (1 - p)) ^ k *
        (p / (1 - p) * (1 - (z - k - 1) * (1 - p / (1 - p)))) := fun z h2 h3 => by
    have := excess_add h1 (k + 1) (y := z - k - 1) (by linarith) (by linarith)
    have e : ((k + 1 : ℕ) : ℝ) + (z - k - 1) = z := by push_cast; ring
    rw [e, pow_succ] at this
    rw [this]; ring
  dsimp only [drop]
  rw [low x hx (by linarith), low y (by linarith) hy]
  generalize p / (1 - 2 * p) ^ 2 * (p / (1 - p)) ^ k = c at *
  generalize p / (1 - p) = r at *
  rcases le_total (x + s) (k + 1) with h2 | h2 <;> rcases le_total (y + s) (k + 1) with h3 | h3
  · rw [low _ (by linarith) h2, low _ (by linarith) h3]
    apply le_of_eq; ring
  · rw [low _ (by linarith) h2, high _ h3 (by linarith)]
    have : 0 ≤ (1 - r) * (y + s - (k + 1)) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg hc (mul_nonneg this (sub_nonneg.2 r1.le))]
  · have : x = y := by linarith
    subst this; exact le_rfl
  · rw [high _ h2 (by linarith), high _ h3 (by linarith)]
    have : 0 ≤ (1 - r) * (y - x) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg hc (mul_nonneg this (sub_nonneg.2 r1.le))]

/-! ### The equation of `H` -/

/-- The function `min(1, max(0, x))`. -/
noncomputable def clip (x : ℝ) : ℝ := min 1 (max 0 x)

lemma clip_nonneg (x : ℝ) : 0 ≤ clip x := le_min zero_le_one (le_max_left _ _)
lemma clip_le_one (x : ℝ) : clip x ≤ 1 := min_le_left _ _
lemma clip_mono : Monotone clip := fun _ _ h => min_le_min_left _ (max_le_max_left _ h)
lemma clip_of_nonpos {x : ℝ} (h : x ≤ 0) : clip x = 0 := by simp [clip, h]
lemma clip_of_one_le {x : ℝ} (h : 1 ≤ x) : clip x = 1 := by
  rw [clip, max_eq_right (by linarith), min_eq_left h]
lemma clip_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clip x = x := by
  rw [clip, max_eq_right h0, min_eq_right h1]
lemma clip_pos {x : ℝ} (h : 0 < x) : 0 < clip x := lt_min one_pos (lt_max_of_lt_right h)

lemma gridH_equation (h1 : p < 1 / 2) (k : ℕ) :
    (1 - p) * gridH p (k + 2) + p * gridH p k - gridH p (k + 1) = 1 := by
  have a := gridH_step h1 k
  have b := gridH_step h1 (k + 1)
  have hq : 1 - p ≠ 0 := by linarith
  have hh : 1 - 2 * p ≠ 0 := by linarith
  have e : (1 - p) * gridH p (k + 2) + p * gridH p k - gridH p (k + 1) =
      (1 - p) * (gridH p (k + 1 + 1) - gridH p (k + 1)) - p * (gridH p (k + 1) - gridH p k) := by
    ring
  rw [e, a, b, pow_succ _ (k + 1)]
  generalize (p / (1 - p)) ^ (k + 1) = z
  have e2 : (1 - p) * ((1 - z * (p / (1 - p))) / (1 - 2 * p)) = (1 - p - z * p) / (1 - 2 * p) := by
    field_simp
  rw [e2, ← mul_div_assoc, ← sub_div, div_eq_one_iff_eq hh]
  ring

lemma gainX_equation (h1 : p < 1 / 2) (x : ℝ) :
    (1 - p) * gainX p (x + 1) + p * gainX p (x - 1) - gainX p x = 1 - clip (-x) := by
  have hq : 1 - p ≠ 0 := by linarith
  rcases le_or_gt x (-1) with h | h
  · rw [gainX_of_nonpos (by linarith), gainX_of_nonpos (by linarith), gainX_of_nonpos (by linarith),
      clip_of_one_le (by linarith)]
    ring
  rcases le_or_gt x 0 with h' | h'
  · rw [gainX_of_nonpos (x := x) h', gainX_of_nonpos (x := x - 1) (by linarith),
      gainX_of_nonneg (by linarith), gainH_unit h1 (by linarith) (by linarith),
      clip_of_mem (by linarith) (by linarith)]
    field_simp
    ring
  rw [clip_of_nonpos (by linarith)]
  rcases le_or_gt x 1 with h'' | h''
  · rw [gainX_of_nonpos (x := x - 1) (by linarith), gainX_of_nonneg h'.le,
      gainX_of_nonneg (by linarith), gainH_unit h1 h'.le h'']
    have a := gainH_add p 1 h'.le h''
    have b := gridH_equation h1 0
    rw [gridH_nil] at b
    simp only [Nat.cast_one, zero_add] at a b
    rw [add_comm x 1, a]
    have c := gridH_one h1
    rw [show x / (1 - p) = x * gridH p 1 by rw [c]; ring]
    have d : (1 - p) * gridH p 1 = 1 := by rw [c]; field_simp
    linear_combination x * b + (1 - x) * d
  · obtain ⟨k, hk⟩ : ∃ k, ⌊x⌋₊ = k + 1 :=
      ⟨⌊x⌋₊ - 1, by have := (Nat.one_le_floor_iff x).2 h''.le; omega⟩
    have h2 := Nat.floor_le h'.le
    have h3 := Nat.lt_floor_add_one x
    rw [hk] at h2 h3
    push_cast at h2 h3
    obtain ⟨y, rfl⟩ : ∃ y, x = k + 1 + y := ⟨x - (k + 1), by ring⟩
    have a := gainH_add p (k + 2) (y := y) (by linarith) (by linarith)
    have b := gainH_add p (k + 1) (y := y) (by linarith) (by linarith)
    have c := gainH_add p k (y := y) (by linarith) (by linarith)
    push_cast at a b
    rw [gainX_of_nonneg (by linarith), gainX_of_nonneg (by linarith), gainX_of_nonneg (by linarith),
      show (k : ℝ) + 1 + y + 1 = k + 2 + y by ring, show (k : ℝ) + 1 + y - 1 = k + y by ring, a, b,
      c]
    linear_combination (1 - y) * gridH_equation h1 k + y * gridH_equation h1 (k + 1)

end

end OptimalSwitchingCurveForTwoQueuePolling
