/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Affine
public import OptimalSwitchingCurveForTwoQueuePolling.LoadB

/-!
# Special loads

The conclusions of parts (c) and (d) at `p = 10/29`, at `p = 270/829` and at `p = m / (m² + 1)`,
and the fact that the number of customers does not depend on the policy.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {p : ℝ}

/-- The number of customers does not depend on the policy. -/
lemma size_stateAt (π π' : Policy) (x₀ : ℕ × ℕ) (ω : ℕ → ℝ × Bool × ℝ) (u : ℝ) :
    (stateAt π x₀ ω u).1 + (stateAt π x₀ ω u).2 =
      (stateAt π' x₀ ω u).1 + (stateAt π' x₀ ω u).2 := by
  -- the size after an event and the condition `x.1 = 0` propagate together on the states
  have arr : ∀ x y : ℕ × ℕ, IsState x → IsState y → size x = size y → ∀ b b',
      size (arrive x b) = size (arrive y b') := fun x y hx hy h b b' => by
    rw [size_arrive x hx, size_arrive y hy, h]
  have srv : ∀ x y : ℕ × ℕ, IsState x → IsState y → size x = size y →
      size (serve x) = size (serve y) := fun x y hx hy h => by
    rcases eq_zero_or hx with rfl | ⟨i, j, rfl⟩ <;> rcases eq_zero_or hy with rfl | ⟨k, l, rfl⟩
    · rfl
    · simp only [size] at h; omega
    · simp only [size] at h; omega
    · rw [size_serve, size_serve]; simp only [size] at h; omega
  have key : ∀ n, stateAfter π x₀ ω n = stateAfter π' x₀ ω n ∨
      (IsState (stateAfter π x₀ ω n) ∧ IsState (stateAfter π' x₀ ω n) ∧
        size (stateAfter π x₀ ω n) = size (stateAfter π' x₀ ω n)) := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [stateAfter, stateAfter]
      rcases ih with h | ⟨h1, h2, h3⟩
      · rw [h]
        generalize stateAfter π' x₀ ω n = x
        split_ifs
        · by_cases hx : IsState x
          · exact Or.inr ⟨isState_arrive _, isState_arrive _, arr x x hx hx rfl _ _⟩
          · by_cases h0 : x.1 = 0
            · left; simp [arrive, h0]
            · exact absurd (fun h => absurd h h0) hx
        · exact Or.inl rfl
      · right
        split_ifs
        · exact ⟨isState_arrive _, isState_arrive _, arr _ _ h1 h2 h3 _ _⟩
        · exact ⟨isState_serve h1, isState_serve h2, srv _ _ h1 h2 h3⟩
  rcases key (eventCount ω u) with h | ⟨_, _, h⟩
  · rw [stateAt, stateAt, h]
  · exact h

/-- The load `p = 10 / 29`. -/
theorem loadA (hp : p = 10 / 29) :
    slopeS p = 3 / 5 ∧ rootT p < interceptK p ∧ interceptK p < rootT p + 1 / 5 ∧
      (∃ π : StationaryPolicy, ∀ i j : ℕ, 1 ≤ i →
        (5 * i < 3 * j + 2 → π.busyProb (i, j) = 1) ∧
        (3 * j + 2 < 5 * i → π.busyProb (i, j) = 0) ∧
        (5 * i = 3 * j + 2 → TakesOptimalAction p π (i, j))) ∧
      ∀ π : StationaryPolicy, (∀ i j : ℕ, 1 ≤ i →
          (5 * i < 3 * j + 2 → π.busyProb (i, j) = 1) ∧
          (3 * j + 2 < 5 * i → π.busyProb (i, j) = 0) ∧
          (5 * i = 3 * j + 2 → TakesOptimalAction p π (i, j))) →
        IsAffineThreshold (5 / 3) (-2 / 3) π ∧ ∀ x, IsState x → TakesOptimalAction p π x := by
  subst hp
  have h0 : (0 : ℝ) < 10 / 29 := by norm_num
  have h1 : (10 / 29 : ℝ) < 1 / 2 := by norm_num
  refine ⟨slopeA, by rw [interceptK, slopeA, rootA]; norm_num,
    by rw [interceptK, slopeA, rootA]; norm_num, ?_, fun π hπ => ⟨fun i j hi => ⟨fun h => ?_,
      fun h => ?_⟩, fun x hx => ?_⟩⟩
  · let g := greedyStationary (10 / 29)
    refine ⟨⟨fun x => if 5 * x.1 < 3 * x.2 + 2 then 1 else if 3 * x.2 + 2 < 5 * x.1 then 0 else
      g.busyProb x, fun x => ?_, fun x => ?_⟩, fun i j hi => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
    · split_ifs
      · exact zero_le_one
      · exact le_rfl
      · exact g.nonneg x
    · split_ifs
      · exact le_rfl
      · exact zero_le_one
      · exact g.le_one x
    · simp only [h, ite_true]
    · simp only [h, not_lt.2 h.le, ite_true, ite_false]
    · have := greedy_takes h0 h1 (isState_of_pos (j := j) hi)
      rw [TakesOptimalAction] at this ⊢
      simpa only [h, lt_irrefl, ite_false] using this
  · refine (hπ i j hi).1 ?_
    have : (5 * i : ℝ) < 3 * j + 2 := by linarith
    exact_mod_cast this
  · refine (hπ i j hi).2.1 ?_
    have : (3 * j + 2 : ℝ) < 5 * i := by linarith
    exact_mod_cast this
  · rcases eq_zero_or hx with rfl | ⟨i, j, rfl⟩
    · exact takes_nil π
    have hi : 1 ≤ i + 1 := Nat.succ_pos i
    generalize i + 1 = i at hi hx
    obtain ⟨b1, b2, b3⟩ := hπ i j hi
    rcases lt_trichotomy (5 * i) (3 * j + 2) with h | h | h
    · rw [takes_iff h0 h1 π j hi]
      refine ⟨fun _ => b1 h, fun h2 => ?_⟩
      exfalso
      have low := wA_le j
      have : (i : ℚ) ≤ wA j := by
        have h5 : (5 * i : ℚ) ≤ 3 * j + 1 := by exact_mod_cast (by omega : 5 * i ≤ 3 * j + 1)
        rcases Nat.lt_or_ge j 3 with hj | hj
        · interval_cases j
          · omega
          · omega
          · obtain rfl : i = 1 := by omega
            norm_num [wA]
        · rw [wA_big hj]; linarith
      have : (i : ℝ) ≤ (wA j : ℝ) := by exact_mod_cast this
      linarith
    · exact b3 h
    · rw [takes_iff h0 h1 π j hi]
      refine ⟨fun h2 => ?_, fun _ => b2 h⟩
      exfalso
      have up := curveW_le_line h0 h1 (by rw [rootA]; norm_num) j
      rw [slopeA, rootA] at up
      have h5 : (3 * j + 3 : ℝ) ≤ 5 * i := by exact_mod_cast (by omega : 3 * j + 3 ≤ 5 * i)
      norm_num at up
      linarith

/-- The load `p = 270 / 829`. -/
theorem loadB (hp : p = 270 / 829) :
    slopeS p = 17 / 27 ∧ rootT p < interceptK p ∧ interceptK p < rootT p + 1 / 27 ∧
      ∀ (A B : ℝ) (π : StationaryPolicy), IsAffineThreshold A B π →
        ¬ ∀ i j : ℕ, 1 ≤ i → TakesOptimalAction p π (i, j) := by
  subst hp
  have h0 : (0 : ℝ) < 270 / 829 := by norm_num
  have h1 : (270 / 829 : ℝ) < 1 / 2 := by norm_num
  have hK : rootT (270 / 829) < interceptK (270 / 829) := by
    rw [interceptK, slopeB, rootB]; norm_num
  refine ⟨slopeB, hK, by rw [interceptK, slopeB, rootB]; norm_num, fun A B π hA hT => ?_⟩
  obtain ⟨-, β, -, hF⟩ := affine_form h0 h1 hA hT
  have hβ := hF.eq_root h0 h1 hK hT (a := 17) (b := 27) (by norm_num) (by norm_num) (by norm_num)
    (by rw [slopeB]; norm_num)
  have e1 := hF.busy 6 9 (by norm_num) (by rw [hβ, rootB, slopeB]; norm_num)
  have e2 := ((takes_iff h0 h1 π 9 (by norm_num)).1 (hT 6 9 (by norm_num))).2
    (by exact_mod_cast curveB_lt)
  exact zero_ne_one (e2.symm.trans e1)

lemma root_of_family (h0 : 0 < p) (h1 : p < 1 / 2) {m : ℕ} (hm : 2 ≤ m) (hpm : p = m / (m ^ 2 + 1)) :
    rootT p = 1 / m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine root_of_eq h0 h1 (by positivity) ?_ ?_
  · rw [div_lt_one (by linarith)]; linarith
  · rw [hpm]
    have : (m : ℝ) ≠ 0 := by linarith
    field_simp
    ring

/-- At `m = 2` no affine threshold policy takes only optimal actions. -/
lemma not_affine_two (h0 : 0 < p) (h1 : p < 1 / 2) (hp : p = (2 : ℕ) / ((2 : ℕ) ^ 2 + 1)) {A B : ℝ}
    {π : StationaryPolicy} (hA : IsAffineThreshold A B π)
    (hT : ∀ i j : ℕ, 1 ≤ i → TakesOptimalAction p π (i, j)) : False := by
  have ht : rootT p = 1 / 2 := by exact_mod_cast root_of_family h0 h1 le_rfl hp
  have hs : slopeS p = 1 / 2 := by rw [slopeS, ht]; norm_num
  have hK : interceptK p = 17 / 16 := by rw [interceptK, hs, ht]; norm_num
  exact not_affine h0 h1 (by rw [ht, hK]; norm_num) (Or.inr ⟨1, 2, one_pos, two_pos, by norm_num,
    by rw [hs]; norm_num, by rw [ht, hK]; norm_num⟩) hA hT

end OptimalSwitchingCurveForTwoQueuePolling
