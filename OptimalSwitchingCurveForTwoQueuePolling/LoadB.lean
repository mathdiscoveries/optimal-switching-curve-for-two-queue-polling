/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Table
public import OptimalSwitchingCurveForTwoQueuePolling.LoadA

/-!
# The load `p = 270 / 829`

Here `s = 17/27`. An upper solution shows that `W(9) < 6`. So idle is the only optimal action at
`(6, 9)`, which is below the only line that part (c) allows.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Set

/-- The distance of the upper solution from the line, times `400`. -/
def bumpB : List ℕ := [0, 45, 75, 97, 109, 117, 123, 127, 130, 133, 135, 138, 141, 146, 156]

/-- The upper solution. -/
def wB (j : ℕ) : ℚ := if j = 0 then 0 else 17 / 27 * j + (bumpB.getD j 176 : ℕ) / 400

/-- Lower bounds for `loss`, times a million. -/
def tabB : List (List ℤ) :=
  [[], [1083986, 257870], [2171950, 1354070, 553240], [3265639, 2459611, 1678122, 936674,
    208981], [4365273, 3571554, 2803320, 2062528, 1323094, 559351], [5470326, 4687825, 3928551,
    3187826, 2447241, 1704273, 1004317, 275092], [6580027, 5807149, 5054194, 4314324, 3576223,
    2843264, 2131027, 1393365, 638234, 833], [7693613, 6928780, 6180602, 5442315, 4707304,
    3978692, 3259081, 2524203, 1795087, 1119831, 366203], [8810425, 8052272, 7307948, 6571603,
    5839280, 5112520, 4389594, 3659807, 2940559, 2241741, 1494140, 759019, 91944], [9929924,
    9177334, 8436261, 7701919, 6971722, 6245928, 5522134, 4796541, 4079634, 3367571, 2628088,
    1905411, 1208499, 449814], [11051677, 10303753, 9565490, 8833043, 8104520, 7379464, 6655935,
    5932954, 5215380, 4496427, 3763207, 3042954, 2327721, 1574556, 832820, 115555], [12175336,
    11431358, 10695549, 9964821, 9237651, 8513283, 7790338, 7068604, 6349452, 5627033, 4897437,
    4175345, 3449444, 2701457, 1964192, 1236182, 485925], [13300619, 12560002, 11826343,
    11097137, 10371083, 9647338, 8924884, 8203446, 7482619, 6758327, 6030155, 5304932, 4573227,
    3829506, 3094615, 2364640, 1630596, 930119, 226666], [14427292, 13689554, 12957777, 12229895,
    11504755, 10781506, 10059284, 9337542, 8615173, 7889611, 7161420, 6433190, 5698734, 4958580,
    4225813, 3497444, 2772400, 2065989, 1347293, 597037], [15555160, 14819896, 14089755,
    13363000, 12638579, 11915645, 11193365, 10470963, 9747194, 9020528, 8291575, 7561047,
    6825759, 6088748, 5358244, 4632427, 3911893, 3200696, 2479590, 1753494, 1077419, 337777],
    [16684055, 15950917, 15222182, 14496356, 13772455, 13049629, 12327028, 11603760, 10878701,
    10150972, 9421041, 8689084, 7954171, 7220034, 6491845, 5768451, 5050072, 4336156, 3616609,
    2900291, 2204216, 1466733, 733720, 78518]]

lemma checkB_step : ∀ i < 15, ∀ j < 24, entry tabB (i + 1) j ≤ clipQ ((i + 1 : ℕ) - wB j) +
    (1 - 270 / 829) * entry tabB i j + 270 / 829 * entry tabB (i + 1) (j + 1) := by decide +kernel

lemma checkB_edge : (∀ j ≤ 24, entry tabB 0 j ≤ 0) ∧ ∀ i ≤ 15, entry tabB i 24 ≤ 0 := by
  decide +kernel

lemma checkB_upd : ∀ j < 15, 1 ≤ j →
    updQ (270 / 829) wB (entry tabB (j + 1) 0) j ≤ gainQ (270 / 829) (wB j) := by decide +kernel

lemma wB_big {j : ℕ} (hj : 15 ≤ j) : wB j = 17 / 27 * j + 11 / 25 := by
  have : bumpB.getD j 176 = 176 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [bumpB] using hj)]; rfl
  rw [wB, ite_eq_right (by omega), this]
  norm_num

lemma wB_le (j : ℕ) : wB j ≤ 17 / 27 * j + 11 / 25 := by
  rcases Nat.lt_or_ge j 15 with hj | hj
  · revert j; decide +kernel
  · exact (wB_big hj).le

lemma wB_curve : IsCurve fun j => (wB j : ℝ) := by
  refine ⟨monotone_nat_of_le_succ fun j => ?_, by simp [wB], 1, fun j => ?_⟩
  · have : wB j ≤ wB (j + 1) := by
      rcases Nat.lt_or_ge j 15 with hj | hj
      · revert j; decide +kernel
      · rw [wB_big hj, wB_big (by omega)]; push_cast; linarith
    exact_mod_cast this
  · have : wB j ≤ 1 * (j + 1) := by
      have := wB_le j
      have : (0 : ℚ) ≤ j := Nat.cast_nonneg j
      linarith
    exact_mod_cast this

lemma rootB : rootT (270 / 829) = 10 / 27 :=
  root_of_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma slopeB : slopeS (270 / 829) = 17 / 27 := by rw [slopeS, rootB]; norm_num

theorem curveB_lt : curveW (270 / 829) 9 < 6 := by
  have h0 : (0 : ℝ) < 270 / 829 := by norm_num
  have h1 : (270 / 829 : ℝ) < 1 / 2 := by norm_num
  have c := consts h0 h1
  rw [rootB, slopeB] at c
  have e : (wB 9 : ℝ) < 6 := by
    have : wB 9 < 6 := by decide +kernel
    exact_mod_cast this
  refine lt_of_le_of_lt (curveW_le h0 h1 wB_curve (fun j hj => ?_) 9) e
  rcases Nat.lt_or_ge j 15 with h4 | h4
  · have cast : (((270 / 829 : ℚ)) : ℝ) = 270 / 829 := by norm_num
    have L := table_le_loss (P := 270 / 829) (W := wB) (I := 15) (J := 24) (L := entry tabB)
      (by rw [cast]; exact h0) (by rw [cast]; exact h1) checkB_edge.1 checkB_edge.2
      checkB_step (j + 1) (by omega) 0 (by norm_num)
    have a : (updQ (270 / 829) wB (entry tabB (j + 1) 0) j : ℝ) ≤ (gainQ (270 / 829) (wB j) : ℝ) := by
      exact_mod_cast checkB_upd j h4 hj
    rw [updQ_cast, ← gainQ_cast, cast] at a
    rw [cast] at L
    linarith
  · refine upd_le_of_affine h0 h1 c (κ := 11 / 25) (m := 2 * (1 - 10 / 27) * (10 / 27) ^ 2)
      (by norm_num) (le_gap_half h0 h1 c (by norm_num)) (by norm_num) (fun a => ?_) ?_ ?_
    · have := wB_le a
      have : (wB a : ℝ) ≤ ((17 / 27 * a + 11 / 25 : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at this; exact this
    · rw [wB_big h4]; push_cast; ring
    · rw [wB_big (by omega)]; push_cast; ring

end OptimalSwitchingCurveForTwoQueuePolling
