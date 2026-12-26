/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Asymptote
public import OptimalSwitchingCurveForTwoQueuePolling.Value

/-!
# The switching curve is the solution of the curve equation

Let `0 < p < 1/2`. Every solution `w` of the curve equation gives the value and is equal to
`curveW p`. So the equation has exactly one solution, and upper and lower solutions are bounds for
the switching curve.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {p : ℝ} {w : ℕ → ℝ}

lemma isState_succ (i j : ℕ) : IsState (i + 1, j) := by simp [IsState]

lemma isState_of_pos {i j : ℕ} (h : 1 ≤ i) : IsState (i, j) := fun h2 => by
  simp only at h2; omega

lemma isState_edge (n : ℕ) : IsState (n, 0) := fun _ => rfl

namespace IsFixed

lemma value_eq (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) {x : ℕ × ℕ} (hx : IsState x) :
    value p x = sol p w x := (hw.isSolution h0 h1).value_eq h0 h1 hx

lemma diffD_eq (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) {i : ℕ} (j : ℕ) (hi : 1 ≤ i) :
    diffD p i j = dif p w i j := by
  rw [diffD, hw.value_eq h0 h1 (isState_succ i j), hw.value_eq h0 h1 (isState_of_pos hi), sol_sub]

lemma gain_value (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) (j : ℕ) :
    value p (j + 1, 0) - value p (1, j) = gainX p (w j) := by
  have a := sol_sub (p := p) (w := w) 0 j
  rw [hw.sol_edge h0 h1, dif_nil] at a
  rw [hw.value_eq h0 h1 (isState_edge _), hw.value_eq h0 h1 (isState_of_pos le_rfl)]
  rw [zero_add] at a
  linarith

lemma curveW_eq (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) : curveW p = w := by
  funext j
  rw [curveW, hw.gain_value h0 h1, gainX_of_nonneg (hw.nonneg j)]
  exact (gainH_strictMonoOn h0 h1).injOn.leftInvOn_invFunOn (hw.nonneg j)

end IsFixed

theorem curveW_isFixed (h0 : 0 < p) (h1 : p < 1 / 2) : IsFixed p (curveW p) := by
  obtain ⟨w, hw, -⟩ := exists_fixed_near h0 h1 (consts h0 h1)
  rwa [hw.curveW_eq h0 h1]

theorem curveW_near (h0 : 0 < p) (h1 : p < 1 / 2) :
    ∃ κ, ∀ j : ℕ, |curveW p j - slopeS p * j| ≤ κ := by
  obtain ⟨w, hw, h⟩ := exists_fixed_near h0 h1 (consts h0 h1)
  rwa [hw.curveW_eq h0 h1]

theorem curveW_tendsto (h0 : 0 < p) (h1 : p < 1 / 2) :
    Tendsto (fun j : ℕ => curveW p j - slopeS p * j) atTop (𝓝 (interceptK p)) := by
  obtain ⟨κ, hκ⟩ := curveW_near h0 h1
  exact fixed_tendsto h0 h1 (consts h0 h1) (curveW_isFixed h0 h1) hκ

/-! ### Comparison -/

/-- For `M, B ≥ 0`, the curve on which `H` takes the values `M j + B` for `j ≥ 1`, and `0` at
`j = 0`. -/
noncomputable def major (p M B : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else Function.invFunOn (gainH p) (Ici 0) (M * j + B)

lemma major_spec (h0 : 0 < p) (h1 : p < 1 / 2) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) {j : ℕ}
    (hj : 1 ≤ j) : 0 ≤ major p M B j ∧ gainX p (major p M B j) = M * j + B := by
  have hy : M * j + B ∈ gainH p '' Ici 0 := by
    rw [(gainH_bijOn h0 h1).image_eq]; exact (by positivity : (0 : ℝ) ≤ M * j + B)
  have a : 0 ≤ major p M B j := by
    rw [major, ite_eq_right_iff.2 fun h => absurd h (by omega)]
    exact Function.invFunOn_mem hy
  refine ⟨a, ?_⟩
  rw [gainX_of_nonneg a, major, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  exact Function.invFunOn_eq hy

lemma major_isCurve (h0 : 0 < p) (h1 : p < 1 / 2) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) :
    IsCurve (major p M B) := by
  have z : major p M B 0 = 0 := by simp [major]
  have hq : 0 < 1 - p := by linarith
  have pos : ∀ j, 0 ≤ major p M B j := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact z.ge
    · exact (major_spec h0 h1 hM hB hj).1
  refine ⟨fun i j hij => ?_, z, M + B, fun j => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [z]; exact pos j
    · refine (gainX_le_iff h0 h1 (pos i) (pos j)).1 ?_
      rw [(major_spec h0 h1 hM hB hi).2, (major_spec h0 h1 hM hB (le_trans hi hij)).2]
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      nlinarith
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [z]; positivity
    · have a := le_gainX h0 h1 (pos j)
      rw [(major_spec h0 h1 hM hB hj).2, div_le_iff₀ hq] at a
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      have : 0 ≤ M * j + B := by positivity
      nlinarith

/-- The linear majorant: if `M (1 - 2 p) ≥ 1` and `B (1 - 2 p) ≥ p M`, and `H(w(j)) ≤ M j + B` for
all `j ≥ 1`, then the right side of the curve equation has the same bound. -/
theorem upd_le_linear (h0 : 0 < p) (h1 : p < 1 / 2) {M B : ℝ} (hM : 1 ≤ M * (1 - 2 * p))
    (hB : p * M ≤ B * (1 - 2 * p)) {w : ℕ → ℝ} (h : ∀ j : ℕ, 1 ≤ j → gainX p (w j) ≤ M * j + B)
    {j : ℕ} (hj : 1 ≤ j) : max 0 (upd p w j) ≤ M * j + B := by
  have hh : 0 < 1 - 2 * p := by linarith
  have M0 : 0 < M := pos_of_mul_pos_left (one_pos.trans_le hM) hh.le
  have B0 : 0 < B := pos_of_mul_pos_left ((mul_pos h0 M0).trans_le hB) hh.le
  have a := h (j + 1) (by omega)
  have b := (gainX_mono h0 h1 (by linarith : w j - 1 ≤ w j)).trans (h j hj)
  have c := loss_nonneg h0 h1 w (j + 1) 0
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  refine max_le (by positivity) ?_
  rw [upd]
  push_cast at a
  have d := mul_le_mul_of_nonneg_left (add_le_add a b) h0.le
  have e := mul_nonneg h0.le c
  nlinarith

/-- For each curve there are arbitrarily large admissible lines above it. -/
lemma exists_major (h0 : 0 < p) (h1 : p < 1 / 2) {w : ℕ → ℝ} (c : IsCurve w) :
    ∃ M B, 1 ≤ M * (1 - 2 * p) ∧ p * M ≤ B * (1 - 2 * p) ∧ 0 ≤ M ∧ 0 ≤ B ∧
      ∀ j : ℕ, gainX p (w j) ≤ M * j + B := by
  have hh : 0 < 1 - 2 * p := by linarith
  obtain ⟨m, hm⟩ := c.growth
  set M := max 1 m / (1 - 2 * p) with hMd
  have M1 : 1 / (1 - 2 * p) ≤ M := by rw [hMd]; gcongr; exact le_max_left _ _
  have M0 : 0 < M := (one_div_pos.2 hh).trans_le M1
  have hM : 1 ≤ M * (1 - 2 * p) := by rwa [div_le_iff₀ hh] at M1
  refine ⟨M, max M (p * M / (1 - 2 * p)), hM, ?_, M0.le, M0.le.trans (le_max_left _ _),
    fun j => ?_⟩
  · rw [← div_le_iff₀ hh]; exact le_max_right _ _
  · have a := gainX_le h0 h1 (c.nonneg j)
    have b : w j / (1 - 2 * p) ≤ M * (j + 1) := by
      rw [hMd, div_mul_eq_mul_div]
      gcongr
      exact (hm j).trans (by gcongr; exact le_max_right _ _)
    linarith [le_max_left M (p * M / (1 - 2 * p))]

/-- An upper solution is an upper bound for the switching curve. -/
theorem curveW_le (h0 : 0 < p) (h1 : p < 1 / 2) {w₂ : ℕ → ℝ} (c₂ : IsCurve w₂)
    (sup : ∀ j, 1 ≤ j → upd p w₂ j ≤ gainX p (w₂ j)) (j : ℕ) : curveW p j ≤ w₂ j := by
  obtain ⟨w, hw, -, h⟩ := exists_fixed h0 h1 (w₁ := fun _ => 0) (w₂ := w₂)
    ⟨fun _ _ _ => le_rfl, rfl, 0, fun j => by simp⟩ c₂ c₂.nonneg
    (fun j _ => by rw [gainX_of_nonpos le_rfl]; exact le_max_left _ _) sup
  rw [hw.curveW_eq h0 h1]; exact h j

/-- A lower solution is a lower bound for the switching curve. -/
theorem le_curveW (h0 : 0 < p) (h1 : p < 1 / 2) {w₁ : ℕ → ℝ} (c₁ : IsCurve w₁)
    (sub : ∀ j, 1 ≤ j → gainX p (w₁ j) ≤ max 0 (upd p w₁ j)) (j : ℕ) : w₁ j ≤ curveW p j := by
  obtain ⟨M, B, hM, hB, M0, B0, hw₁⟩ := exists_major h0 h1 c₁
  have spec := fun j hj => major_spec h0 h1 M0 B0 (j := j) hj
  obtain ⟨w, hw, h, -⟩ := exists_fixed h0 h1 c₁ (major_isCurve h0 h1 M0 B0) (fun j => by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [c₁.zero]; exact (major_isCurve h0 h1 M0 B0).nonneg 0
      · refine (gainX_le_iff h0 h1 (c₁.nonneg j) (spec j hj).1).1 ?_
        rw [(spec j hj).2]; exact hw₁ j) sub fun j hj => by
    rw [(spec j hj).2]
    exact (le_max_right _ _).trans (upd_le_linear h0 h1 hM hB (fun k hk => (spec k hk).2.le) hj)
  rw [hw.curveW_eq h0 h1]; exact h j

/-- Where a lower solution satisfies its inequality strictly, it lies strictly below the switching
curve. -/
theorem lt_curveW (h0 : 0 < p) (h1 : p < 1 / 2) {w₁ : ℕ → ℝ} (c₁ : IsCurve w₁)
    (sub : ∀ j, 1 ≤ j → gainX p (w₁ j) ≤ max 0 (upd p w₁ j)) {j : ℕ} (hj : 1 ≤ j)
    (h : gainX p (w₁ j) < upd p w₁ j) : w₁ j < curveW p j := by
  have hw := curveW_isFixed h0 h1
  rw [← gainX_lt_iff h0 h1 (c₁.nonneg j) (hw.nonneg j), hw.gain_eq h0 h1 j hj]
  exact h.trans_le (upd_mono h0 h1 (le_curveW h0 h1 c₁ sub) j)

/-! ### Values and optimal actions -/

theorem optCost_ne_top (h0 : 0 < p) (h1 : p < 1 / 2) {x : ℕ × ℕ} (hx : IsState x) :
    optCost p x ≠ ⊤ := by
  rw [((curveW_isFixed h0 h1).isSolution h0 h1).optCost_eq h0 h1 hx]
  exact ENNReal.ofReal_ne_top

/-- The value solves the optimality equation. -/
theorem value_isSolution (h0 : 0 < p) (h1 : p < 1 / 2) :
    value p (0, 0) = 0 ∧ (∀ i j : ℕ, value p (i + 1, j) = (i + 1 : ℕ) +
      (1 - p) * value p (serve (i + 1, j)) + p * min (value p (i + 2, j)) (value p (i + 1, j + 1))) ∧
    (∀ x, 0 ≤ value p x) ∧
    ∃ C, ∃ k : ℕ, 0 ≤ C ∧ ∀ x, IsState x → |value p x| ≤ C * ((size x : ℝ) + 1) ^ k := by
  have hw := curveW_isFixed h0 h1
  have hU := hw.isSolution h0 h1
  obtain ⟨C, k, hC, h⟩ := hU.growth
  refine ⟨?_, fun i j => ?_, fun x => ENNReal.toReal_nonneg, C, k, hC, fun x hx => ?_⟩
  · rw [hw.value_eq h0 h1 (isState_edge 0), hU.zero]
  · rw [hw.value_eq h0 h1 (isState_succ i j), hw.value_eq h0 h1 (isState_serve (isState_succ i j)),
      hw.value_eq h0 h1 (isState_succ (i + 1) j), hw.value_eq h0 h1 (isState_succ i (j + 1)), hU.eq]
  · rw [hw.value_eq h0 h1 hx]; exact h x

lemma arrive_busy {i : ℕ} (j : ℕ) (hi : 1 ≤ i) : arrive (i, j) true = (i + 1, j) := by
  simp [arrive, show i ≠ 0 by omega]

lemma arrive_idle {i : ℕ} (j : ℕ) (hi : 1 ≤ i) : arrive (i, j) false = (i, j + 1) := by
  simp [arrive, show i ≠ 0 by omega]

lemma optimal_busy {i : ℕ} (j : ℕ) (hi : 1 ≤ i) :
    IsOptimalAction p (i, j) true ↔ diffD p i j ≤ 0 := by
  rw [IsOptimalAction, Bool.forall_bool, arrive_busy j hi, arrive_idle j hi, diffD]
  simp

lemma optimal_idle {i : ℕ} (j : ℕ) (hi : 1 ≤ i) :
    IsOptimalAction p (i, j) false ↔ 0 ≤ diffD p i j := by
  rw [IsOptimalAction, Bool.forall_bool, arrive_busy j hi, arrive_idle j hi, diffD]
  simp

lemma diffD_neg_iff (h0 : 0 < p) (h1 : p < 1 / 2) {i : ℕ} (j : ℕ) (hi : 1 ≤ i) :
    diffD p i j < 0 ↔ (i : ℝ) < curveW p j := by
  have hw := curveW_isFixed h0 h1
  rw [hw.diffD_eq h0 h1 j hi, dif]
  constructor
  · intro h
    by_contra h2
    rw [gainX_of_nonpos (by linarith)] at h
    linarith [loss_nonneg h0 h1 (curveW p) i j]
  · intro h
    rw [loss_eq_zero hw.mono i j h.le]
    linarith [gainX_pos h0 h1 (sub_pos.2 h)]

lemma diffD_pos_iff (h0 : 0 < p) (h1 : p < 1 / 2) {i : ℕ} (j : ℕ) (hi : 1 ≤ i) :
    0 < diffD p i j ↔ curveW p j < i := by
  have hw := curveW_isFixed h0 h1
  rw [hw.diffD_eq h0 h1 j hi, dif]
  constructor
  · intro h
    by_contra h2
    rw [loss_eq_zero hw.mono i j (not_lt.1 h2)] at h
    linarith [gainX_nonneg h0 h1 (curveW p j - i)]
  · intro h
    rw [gainX_of_nonpos (by linarith)]
    linarith [loss_pos h0 h1 hi h]

lemma busy_iff (h0 : 0 < p) (h1 : p < 1 / 2) {i : ℕ} (j : ℕ) (hi : 1 ≤ i) :
    IsOptimalAction p (i, j) true ↔ (i : ℝ) ≤ curveW p j := by
  rw [optimal_busy j hi, ← not_lt, diffD_pos_iff h0 h1 j hi, not_lt]

lemma idle_iff (h0 : 0 < p) (h1 : p < 1 / 2) {i : ℕ} (j : ℕ) (hi : 1 ≤ i) :
    IsOptimalAction p (i, j) false ↔ curveW p j ≤ i := by
  rw [optimal_idle j hi, ← not_lt, diffD_neg_iff h0 h1 j hi, not_lt]

/-- At the empty system every action is optimal. -/
lemma optimal_nil (b : Bool) : IsOptimalAction p (0, 0) b := fun c => by simp [arrive]

lemma takes_nil (π : StationaryPolicy) : TakesOptimalAction p π (0, 0) :=
  ⟨fun _ => optimal_nil _, fun _ => optimal_nil _⟩

lemma takes_iff (h0 : 0 < p) (h1 : p < 1 / 2) (π : StationaryPolicy) {i : ℕ} (j : ℕ) (hi : 1 ≤ i) :
    TakesOptimalAction p π (i, j) ↔ ((i : ℝ) < curveW p j → π.busyProb (i, j) = 1) ∧
      (curveW p j < i → π.busyProb (i, j) = 0) := by
  rw [TakesOptimalAction, busy_iff h0 h1 j hi, idle_iff h0 h1 j hi]
  have a := π.nonneg (i, j)
  have b := π.le_one (i, j)
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h4
      linarith [h3 (lt_of_le_of_ne b h4)]
    · by_contra h4
      linarith [h2 (lt_of_le_of_ne a (Ne.symm h4))]
  · rintro ⟨h2, h3⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h4
      rw [h3 (not_le.1 h4)] at h
      exact lt_irrefl _ h
    · by_contra h4
      rw [h2 (not_le.1 h4)] at h
      exact lt_irrefl _ h

theorem curveW_one_lt (h0 : 0 < p) (h1 : p < 1 / 2) : curveW p 1 < 1 :=
  (curveW_isFixed h0 h1).one_lt h0 h1

end OptimalSwitchingCurveForTwoQueuePolling
