/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Lattice
public import OptimalSwitchingCurveForTwoQueuePolling.Optimal

/-!
# Affine threshold policies

Throughout `0 < p < 1/2`. An affine threshold policy that takes only optimal actions at the states
with `i ≥ 1` has a line `i = s j + β` with `β ≤ t`. If `K > t`, this line is too low for large `j`,
up to the exceptions that the main theorem names.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter Set
open scoped Topology

variable {p : ℝ}

/-- The policy is busy below the line `i = s j + β` and idle above it, and idle at `(1, 1)`. -/
structure Follows (p β : ℝ) (π : StationaryPolicy) : Prop where
  le_root : β ≤ rootT p
  busy : ∀ i j : ℕ, 1 ≤ i → (i : ℝ) < slopeS p * j + β → π.busyProb (i, j) = 1
  idle : ∀ i j : ℕ, 1 ≤ i → slopeS p * j + β < i → π.busyProb (i, j) = 0
  one : π.busyProb (1, 1) = 0

/-- An affine threshold policy that takes only optimal actions has slope `1 / s` and `β ≤ t`. -/
theorem affine_form (h0 : 0 < p) (h1 : p < 1 / 2) {A B : ℝ} {π : StationaryPolicy}
    (hA : IsAffineThreshold A B π) (hT : ∀ i j : ℕ, 1 ≤ i → TakesOptimalAction p π (i, j)) :
    A * slopeS p = 1 ∧ ∃ β, B = -(A * β) ∧ Follows p β π := by
  have T := fun i j hi => (takes_iff h0 h1 π j hi).1 (hT i j hi)
  have hs := (consts h0 h1).s_pos
  have A0 : 0 < A := by
    by_contra hA0
    obtain ⟨j, hj⟩ := exists_nat_gt B
    obtain ⟨m, hm⟩ := exists_nat_gt (curveW p j)
    have hi : 1 ≤ m + 1 := Nat.succ_pos m
    have e1 := (hA (m + 1) j hi).1 (by
      have : A * ((m + 1 : ℕ) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hA0) (Nat.cast_nonneg _)
      linarith)
    have e2 := (T (m + 1) j hi).2 (by push_cast; linarith)
    exact zero_ne_one (e2.symm.trans e1)
  obtain ⟨α, hα⟩ : ∃ α, α = 1 / A := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = -(B / A) := ⟨_, rfl⟩
  have Aα : A * α = 1 := by rw [hα]; field_simp
  have α0 : 0 < α := by rw [hα]; positivity
  have Bβ : B = -(A * β) := by rw [hβ]; field_simp
  have busy : ∀ i j : ℕ, 1 ≤ i → (i : ℝ) < α * j + β → π.busyProb (i, j) = 1 := by
    intro i j hi h
    refine (hA i j hi).1 ?_
    have := mul_lt_mul_of_pos_left h A0
    rw [mul_add, ← mul_assoc, Aα] at this
    linarith
  have idle : ∀ i j : ℕ, 1 ≤ i → α * j + β < i → π.busyProb (i, j) = 0 := by
    intro i j hi h
    refine (hA i j hi).2 ?_
    have := mul_lt_mul_of_pos_left h A0
    rw [mul_add, ← mul_assoc, Aα] at this
    linarith
  have clash : ∀ i j : ℕ, 1 ≤ i → ¬ ((i : ℝ) < α * j + β ∧ curveW p j < i) ∧
      ¬ (α * j + β < i ∧ (i : ℝ) < curveW p j) := by
    intro i j hi
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact zero_ne_one (((T i j hi).2 h.2).symm.trans (busy i j hi h.1))
    · exact zero_ne_one ((idle i j hi h.1).symm.trans ((T i j hi).1 h.2))
  obtain ⟨κ, hκ⟩ := curveW_near h0 h1
  have αs : α = slopeS p := by
    rcases lt_trichotomy α (slopeS p) with h | h | h
    · exfalso
      obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((κ + β + 1) / (slopeS p - α))
      obtain ⟨j₂, hj₂⟩ := exists_nat_gt ((κ + 1) / slopeS p)
      rw [div_lt_iff₀ (sub_pos.2 h)] at hj₁
      rw [div_lt_iff₀ hs] at hj₂
      set j := max j₁ j₂ with hj
      have g1 : (j₁ : ℝ) ≤ j := by exact_mod_cast le_max_left j₁ j₂
      have g2 : (j₂ : ℝ) ≤ j := by exact_mod_cast le_max_right j₁ j₂
      have g3 := mul_le_mul_of_nonneg_right g1 (sub_pos.2 h).le
      have g4 := mul_le_mul_of_nonneg_right g2 hs.le
      have g5 := (abs_le.1 (hκ j)).1
      have f1 := Nat.lt_floor_add_one (max (α * j + β) 0)
      have f2 := Nat.floor_le (le_max_right (α * j + β) 0)
      refine (clash (⌊max (α * j + β) 0⌋₊ + 1) j (Nat.succ_pos _)).2 ⟨?_, ?_⟩
      · push_cast
        linarith [le_max_left (α * j + β) 0]
      · push_cast
        rcases max_choice (α * j + β) 0 with e | e <;> rw [e] at f2 ⊢ <;> linarith
    · exact h
    · exfalso
      obtain ⟨j, hj⟩ := exists_nat_gt ((κ - β + 1) / (α - slopeS p))
      rw [div_lt_iff₀ (sub_pos.2 h)] at hj
      have g5 := (abs_le.1 (hκ j)).2
      have f1 := Nat.lt_floor_add_one (curveW p j)
      have f2 := Nat.floor_le ((curveW_isFixed h0 h1).nonneg j)
      refine (clash (⌊curveW p j⌋₊ + 1) j (Nat.succ_pos _)).1 ⟨?_, ?_⟩ <;> push_cast <;> linarith
  rw [αs] at Aα busy idle
  have one := (T 1 1 le_rfl).2 (by simpa using curveW_one_lt h0 h1)
  refine ⟨Aα, β, Bβ, ?_, busy, idle, one⟩
  by_contra h
  have := busy 1 1 le_rfl (by
    have : slopeS p = 1 - rootT p := rfl
    push_cast; linarith)
  exact zero_ne_one (one.symm.trans this)

/-- No state with `s j + β < i < W(j)`. -/
lemma Follows.clash (h0 : 0 < p) (h1 : p < 1 / 2) {β : ℝ} {π : StationaryPolicy}
    (hF : Follows p β π) (hT : ∀ i j : ℕ, 1 ≤ i → TakesOptimalAction p π (i, j)) {i j : ℕ}
    (hi : 1 ≤ i) (h : slopeS p * j + β < i) (h' : (i : ℝ) < curveW p j) : False :=
  zero_ne_one ((hF.idle i j hi h).symm.trans (((takes_iff h0 h1 π j hi).1 (hT i j hi)).1 h'))

lemma Follows.not_irrational (h0 : 0 < p) (h1 : p < 1 / 2) (hK : rootT p < interceptK p) {β : ℝ}
    {π : StationaryPolicy} (hF : Follows p β π)
    (hT : ∀ i j : ℕ, 1 ≤ i → TakesOptimalAction p π (i, j)) : ¬ Irrational (slopeS p) := by
  intro hirr
  have hs := (consts h0 h1).s_pos
  obtain ⟨J, hJ⟩ := line_lt h0 h1 (κ := (rootT p + interceptK p) / 2) (by linarith)
  obtain ⟨i, j, hi, hj, h2, h3⟩ := exists_between hirr hs
    (show rootT p < (rootT p + interceptK p) / 2 by linarith) J
  exact hF.clash h0 h1 hT hi (by linarith [hF.le_root]) (by linarith [hJ j hj])

/-- For `s = a / b` in lowest terms, a multiple `n / b` of `1 / b` with `n / b < K` is at most `β`. -/
lemma Follows.le_of_lt (h0 : 0 < p) (h1 : p < 1 / 2) {β : ℝ} {π : StationaryPolicy}
    (hF : Follows p β π) (hT : ∀ i j : ℕ, 1 ≤ i → TakesOptimalAction p π (i, j)) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (h : slopeS p = a / b) {n : ℤ}
    (hn : (n : ℝ) < b * interceptK p) : (n : ℝ) / b ≤ β := by
  by_contra hlt
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨J, hJ⟩ := side_iff h0 h1 ha hb hab h
  obtain ⟨i, j, hi, hj, hij⟩ := exists_eq ha hb hab n J
  have hij' : (b * i - a * j : ℝ) = n := by exact_mod_cast hij
  refine hF.clash h0 h1 hT hi ?_ ((hJ i j hj).1.2 (by rw [hij']; exact hn))
  have e : (i : ℝ) = slopeS p * j + n / b := by rw [h, ← hij']; field_simp; ring
  rw [e]
  linarith

lemma root_mul {a b : ℕ} (hb : 0 < b) (h : slopeS p = a / b) :
    ((((b : ℤ) - a : ℤ) : ℝ)) = b * rootT p := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [root_of_slope hb h]; push_cast; field_simp

/-- If `K > t` and `s` is rational, then `β = t`. -/
lemma Follows.eq_root (h0 : 0 < p) (h1 : p < 1 / 2) (hK : rootT p < interceptK p) {β : ℝ}
    {π : StationaryPolicy} (hF : Follows p β π)
    (hT : ∀ i j : ℕ, 1 ≤ i → TakesOptimalAction p π (i, j)) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (h : slopeS p = a / b) : β = rootT p := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine le_antisymm hF.le_root ?_
  have := hF.le_of_lt h0 h1 hT ha hb hab h (n := (b : ℤ) - a)
    (by rw [root_mul hb h]; exact mul_lt_mul_of_pos_left hK hb')
  rwa [root_mul hb h, mul_div_cancel_left₀ _ hb'.ne'] at this

/-- Part (c): if `K > t`, no affine threshold policy with a uniform tie rule takes only optimal
actions at the states with `i ≥ 1`. -/
theorem not_uniform (h0 : 0 < p) (h1 : p < 1 / 2) (hK : rootT p < interceptK p) {A B : ℝ}
    {π : StationaryPolicy} (hA : IsAffineThreshold A B π) (hU : HasUniformTieRule A B π)
    (hT : ∀ i j : ℕ, 1 ≤ i → TakesOptimalAction p π (i, j)) : False := by
  obtain ⟨As, β, Bβ, hF⟩ := affine_form h0 h1 hA hT
  by_cases hr : ∃ r : ℚ, slopeS p = r
  · obtain ⟨r, hr⟩ := hr
    obtain ⟨a, b, ha, hb, hab, h⟩ := exists_coprime h0 h1 hr
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hβ := hF.eq_root h0 h1 hK hT ha hb hab h
    obtain ⟨θ, hθ⟩ := hU
    have line : ∀ i j : ℕ, 1 ≤ i → (i : ℝ) = slopeS p * j + rootT p → π.busyProb (i, j) = θ := by
      intro i j hi hij
      refine hθ i j hi ?_
      rw [hij, Bβ, hβ]
      linear_combination -(j : ℝ) * As
    have e1 := line 1 1 le_rfl (by
      have : slopeS p = 1 - rootT p := rfl
      push_cast; linarith)
    rw [hF.one] at e1
    obtain ⟨J, hJ⟩ := side_iff h0 h1 ha hb hab h
    obtain ⟨i, j, hi, hj, hij⟩ := exists_eq ha hb hab ((b : ℤ) - a) J
    have hij' : (b * i - a * j : ℝ) = b * rootT p := by
      rw [← root_mul hb h]; exact_mod_cast hij
    have e2 := line i j hi (by
      rw [h]; field_simp; linarith)
    have e3 := ((takes_iff h0 h1 π j hi).1 (hT i j hi)).1 ((hJ i j hj).1.2 (by
      rw [hij']; exact mul_lt_mul_of_pos_left hK hb'))
    rw [e2, ← e1] at e3
    exact zero_ne_one e3
  · exact hF.not_irrational h0 h1 hK hT fun ⟨r, hr'⟩ => hr ⟨r, hr'.symm⟩

/-- Part (c): no affine threshold policy at all takes only optimal actions at the states with
`i ≥ 1`, if `K > t` and either `s` is irrational, or `s = a / b` for coprime positive integers `a`,
`b` with `K > t + 1 / b`. -/
theorem not_affine (h0 : 0 < p) (h1 : p < 1 / 2) (hK : rootT p < interceptK p)
    (hc : Irrational (slopeS p) ∨ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ slopeS p = a / b ∧
      rootT p + 1 / b < interceptK p) {A B : ℝ} {π : StationaryPolicy}
    (hA : IsAffineThreshold A B π) (hT : ∀ i j : ℕ, 1 ≤ i → TakesOptimalAction p π (i, j)) :
    False := by
  obtain ⟨-, β, -, hF⟩ := affine_form h0 h1 hA hT
  rcases hc with hirr | ⟨a, b, ha, hb, hab, h, hK2⟩
  · exact hF.not_irrational h0 h1 hK hT hirr
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have e : (((b : ℤ) - a + 1 : ℤ) : ℝ) = b * (rootT p + 1 / b) := by
      have := root_mul hb h
      push_cast at this ⊢
      rw [this]; field_simp
    have h2 := hF.le_of_lt h0 h1 hT ha hb hab h (n := (b : ℤ) - a + 1) (by
      rw [e]; exact mul_lt_mul_of_pos_left hK2 hb')
    rw [e, mul_div_cancel_left₀ _ hb'.ne'] at h2
    have h3 := hF.le_root
    have : 0 < 1 / (b : ℝ) := by positivity
    linarith

/-! ### The threshold `K > t` -/

/-- The function `K / t` of `t`. -/
noncomputable def ratioK (x : ℝ) : ℝ := x / (1 - x) ^ 2 + x ^ 2 / 2

lemma ratioK_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) : ratioK x < ratioK y := by
  have a : x / (1 - x) ^ 2 < y / (1 - y) ^ 2 := by
    rw [div_lt_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)]
    have : 0 < (y - x) * (1 - x * y) := mul_pos (by linarith) (by nlinarith)
    nlinarith
  have b : x ^ 2 < y ^ 2 := by nlinarith
  rw [ratioK, ratioK]; linarith

lemma load_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    x / (1 + x ^ 2) < y / (1 + y ^ 2) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < (y - x) * (1 - x * y) := mul_pos (by linarith) (by nlinarith)
  nlinarith

theorem threshold (h0 : 0 < p) (h1 : p < 1 / 2) :
    ∃ τ : ℝ, (∀ x : ℝ, (0 < x ∧ x < 1 ∧ x / (1 - x) ^ 2 + x ^ 2 / 2 = 1) ↔ x = τ) ∧
      0.36985 < τ ∧ τ < 0.36995 ∧ 0.32535 < τ / (1 + τ ^ 2) ∧ τ / (1 + τ ^ 2) < 0.32545 ∧
      (rootT p < interceptK p ↔ τ / (1 + τ ^ 2) < p) := by
  have cont : ContinuousOn ratioK (Icc 0.36988 0.36989) := by
    refine (ContinuousOn.div continuousOn_id (by fun_prop) fun x hx => ?_).add (by fun_prop)
    have : x < 1 := lt_of_le_of_lt hx.2 (by norm_num)
    exact (pow_pos (by linarith) 2).ne'
  obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc (by norm_num) cont
    (show (1 : ℝ) ∈ Icc (ratioK 0.36988) (ratioK 0.36989) by
      constructor <;> rw [ratioK] <;> norm_num)
  have τ0 : 0 < τ := lt_of_lt_of_le (by norm_num) hτ.1
  have τ1 : τ < 1 := lt_of_le_of_lt hτ.2 (by norm_num)
  have cmp : ∀ {x : ℝ}, 0 < x → x < 1 → (1 < ratioK x ↔ τ < x) := by
    intro x x0 x1
    constructor
    · intro h
      by_contra h2
      rcases (not_lt.1 h2).lt_or_eq with h3 | h3
      · linarith [ratioK_lt x0 h3 τ1]
      · rw [h3, e] at h; exact lt_irrefl _ h
    · intro h; rw [← e]; exact ratioK_lt τ0 h x1
  refine ⟨τ, fun x => ⟨fun ⟨x0, x1, hx⟩ => ?_, ?_⟩, lt_of_lt_of_le (by norm_num) hτ.1,
    lt_of_le_of_lt hτ.2 (by norm_num), ?_, ?_, ?_⟩
  · have hx' : ratioK x = 1 := hx
    rcases lt_trichotomy x τ with h | h | h
    · linarith [ratioK_lt x0 h τ1]
    · exact h
    · linarith [ratioK_lt τ0 h x1]
  · rintro rfl; exact ⟨τ0, τ1, e⟩
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [hτ.1, hτ.2]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [hτ.1, hτ.2]
  · have c := consts h0 h1
    have t0 := c.t_pos
    have t1 := c.t_lt
    have eK : interceptK p = rootT p * ratioK (rootT p) := by
      rw [interceptK, ratioK, slopeS]
      have : 1 - rootT p ≠ 0 := by linarith
      field_simp
    have eq : rootT p < interceptK p ↔ 1 < ratioK (rootT p) := by
      rw [eK]; exact lt_mul_iff_one_lt_right t0
    rw [eq, cmp t0 t1, load_eq h0 h1]
    rw [← load_eq h0 h1]
    constructor
    · intro h
      have := load_lt τ0 h t1
      rwa [← load_eq h0 h1] at this
    · intro h
      by_contra h2
      rw [load_eq h0 h1] at h
      rcases (not_lt.1 h2).lt_or_eq with h3 | h3
      · linarith [load_lt t0 h3 τ1]
      · rw [h3] at h; exact lt_irrefl _ h

end OptimalSwitchingCurveForTwoQueuePolling
