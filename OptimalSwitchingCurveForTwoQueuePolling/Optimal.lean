/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.LongRun
public import OptimalSwitchingCurveForTwoQueuePolling.Switch

/-!
# Which stationary policies minimize long-run average cost

Let `0 < p < 1/2` and `c > d`. A stationary policy minimizes long-run average cost, from a given
possible initial state, if and only if it takes an optimal action at every possible state. If it
takes only optimal actions at the states at which its expected occupation time grows at least
linearly, then these are all the possible states.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {p a : ℝ}

/-! ### The relative value -/

/-- A function on all pairs that agrees with `value p` at every possible state. -/
noncomputable def val (p : ℝ) : ℕ × ℕ → ℝ := sol p (curveW p)

lemma value_eq_val (h0 : 0 < p) (h1 : p < 1 / 2) {x : ℕ × ℕ} (hx : IsState x) :
    value p x = val p x := (curveW_isFixed h0 h1).value_eq h0 h1 hx

/-- The least long-run average of the busy queue. -/
noncomputable def leastAvg (p : ℝ) : ℝ := p * (1 - 2 * p) * val p (1, 0) / (1 - p)

/-- The value minus its long-run part. -/
noncomputable def rel (p : ℝ) (x : ℕ × ℕ) : ℝ := val p x - leastAvg p / (1 - 2 * p) * size x

/-- The smaller value after an arrival. -/
noncomputable def best (p : ℝ) (x : ℕ × ℕ) : ℝ :=
  min (val p (arrive x true)) (val p (arrive x false))

lemma rel_bound (h0 : 0 < p) (h1 : p < 1 / 2) :
    ∃ C, ∃ k : ℕ, 0 ≤ C ∧ ∀ x, |rel p x| ≤ C * ((size x : ℝ) + 1) ^ k := by
  obtain ⟨C, k, hC, h⟩ := ((curveW_isFixed h0 h1).isSolution h0 h1).growth
  refine ⟨C + |leastAvg p / (1 - 2 * p)|, k + 1, by positivity, fun x => ?_⟩
  have n0 : (0 : ℝ) ≤ size x := Nat.cast_nonneg _
  have a1 : ((size x : ℝ) + 1) ^ k ≤ ((size x : ℝ) + 1) ^ (k + 1) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_succ k)
  have a2 : (size x : ℝ) + 1 ≤ ((size x : ℝ) + 1) ^ (k + 1) :=
    le_self_pow₀ (by linarith) (Nat.succ_ne_zero k)
  have a3 := abs_sub (val p x) (leastAvg p / (1 - 2 * p) * size x)
  rw [abs_mul, abs_of_nonneg n0] at a3
  have a4 := mul_le_mul_of_nonneg_left a1 hC
  have a5 := mul_le_mul_of_nonneg_left (show (size x : ℝ) ≤ ((size x : ℝ) + 1) ^ (k + 1) by linarith)
    (abs_nonneg (leastAvg p / (1 - 2 * p)))
  have a6 : |val p x| ≤ C * ((size x : ℝ) + 1) ^ k := h x
  rw [rel]
  linarith

/-- The drift of the relative value, if the value after an arrival is `y`. -/
lemma rel_drift (h0 : 0 < p) (h1 : p < 1 / 2) {x : ℕ × ℕ} (hx : IsState x) (y : ℝ) :
    p * (y - leastAvg p / (1 - 2 * p) * (size x + 1 : ℕ)) + (1 - p) * rel p (serve x) - rel p x =
      leastAvg p - x.1 + p * (y - best p x) := by
  have hh : 1 - 2 * p ≠ 0 := by linarith
  have hq : 1 - p ≠ 0 := by linarith
  have hU := (curveW_isFixed h0 h1).isSolution h0 h1
  obtain ⟨g, hg⟩ : ∃ g, g = leastAvg p / (1 - 2 * p) := ⟨_, rfl⟩
  have hg' : leastAvg p = g * (1 - 2 * p) := by rw [hg, div_mul_cancel₀ _ hh]
  rcases eq_zero_or hx with rfl | ⟨i, j, rfl⟩
  · have e1 : best p (0, 0) = val p (1, 0) := by simp [best, arrive]
    have e2 : val p (0, 0) = 0 := hU.zero
    have e3 : g * (1 - p) = p * val p (1, 0) := by
      rw [hg, leastAvg, div_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hq hh)]; ring
    rw [rel, rel, ← hg, hg', e1]
    simp only [serve, size, e2, Nat.cast_zero]
    push_cast
    linear_combination -e3
  · have e1 : val p (i + 1, j) = (i + 1 : ℕ) + (1 - p) * val p (serve (i + 1, j)) +
        p * best p (i + 1, j) := by
      rw [best, arrive_busy j (Nat.succ_pos i), arrive_idle j (Nat.succ_pos i)]
      exact hU.eq i j
    rw [rel, rel, ← hg, hg', size_serve]
    simp only [size]
    push_cast
    push_cast at e1
    linear_combination -e1

/-! ### Every policy, and stationary policies -/

/-- The mean excess of the actions of a stationary policy. -/
noncomputable def excessCost (p : ℝ) (π : StationaryPolicy) (x : ℕ × ℕ) : ℝ :=
  π.busyProb x * val p (arrive x true) + (1 - π.busyProb x) * val p (arrive x false) - best p x

lemma excessCost_nonneg (π : StationaryPolicy) (x : ℕ × ℕ) : 0 ≤ excessCost p π x := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (val p (arrive x true)) (val p (arrive x false)))
    (π.nonneg x)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (val p (arrive x true))
    (val p (arrive x false))) (sub_nonneg.2 (π.le_one x))
  rw [excessCost, best]
  linarith

lemma excessCost_eq_zero (h0 : 0 < p) (h1 : p < 1 / 2) (π : StationaryPolicy) {x : ℕ × ℕ}
    (_hx : IsState x) : excessCost p π x = 0 ↔ TakesOptimalAction p π x := by
  have hb : IsOptimalAction p x true ↔ val p (arrive x true) ≤ val p (arrive x false) := by
    rw [IsOptimalAction, Bool.forall_bool, value_eq_val h0 h1 (isState_arrive _),
      value_eq_val h0 h1 (isState_arrive _)]
    simp
  have hi : IsOptimalAction p x false ↔ val p (arrive x false) ≤ val p (arrive x true) := by
    rw [IsOptimalAction, Bool.forall_bool, value_eq_val h0 h1 (isState_arrive _),
      value_eq_val h0 h1 (isState_arrive _)]
    simp
  rw [TakesOptimalAction, hb, hi, excessCost, best]
  have t0 := π.nonneg x
  have t1 := π.le_one x
  generalize π.busyProb x = t at *
  generalize val p (arrive x true) = A
  generalize val p (arrive x false) = D
  constructor
  · intro h
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · by_contra h3
      rw [min_eq_right (not_le.1 h3).le] at h
      nlinarith [not_le.1 h3]
    · by_contra h3
      rw [min_eq_left (not_le.1 h3).le] at h
      nlinarith [not_le.1 h3]
  · rintro ⟨h2, h3⟩
    rcases t0.eq_or_lt with rfl | t0
    · rw [min_eq_right (h3 (by norm_num))]; ring
    rcases t1.eq_or_lt with rfl | t1
    · rw [min_eq_left (h2 t0)]; ring
    · rw [le_antisymm (h2 t0) (h3 t1), min_self]; ring

section
variable (h0 : 0 < p) (h1 : p < 1 / 2) (B : Base p a) {x₀ : ℕ × ℕ} (hx : IsState x₀)
include h0 h1 B

lemma rel_grows : Grows a (rel p) := by
  obtain ⟨C, k, hC, h⟩ := rel_bound h0 h1
  exact Grows.of_poly B.one_lt hC h

lemma excessCost_grows (π : StationaryPolicy) : Grows a (excessCost p π) := by
  have ha := B.one_lt.le
  have hθ : ∀ x, 0 ≤ π.busyProb x ∧ π.busyProb x ≤ 1 := fun x => ⟨π.nonneg x, π.le_one x⟩
  have hv : Grows a (val p) := by
    obtain ⟨C, k, hC, h⟩ := ((curveW_isFixed h0 h1).isSolution h0 h1).growth
    exact Grows.of_poly B.one_lt hC h
  have d1 := drift_grows h0.le (by linarith) ha hθ hv
  have d2 := drift_grows h0.le (by linarith) ha (minRule_mem (val p)) hv
  have := d1.lin d2 (1 / p) (-(1 / p))
  convert this using 2 with x
  rw [drift_minRule, drift, excessCost, best]
  field_simp
  ring

include hx

lemma rel_end (π : Policy) :
    Tendsto (fun T => (rel p x₀ - endMean p π x₀ T (rel p)) / T) atTop (𝓝 0) := by
  obtain ⟨C, k, hC, h⟩ := rel_bound h0 h1
  have l1 := endMean_div h0 h1 B π hx hC h
  have l2 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (rel p x₀)
  have := l2.sub l1
  rw [mul_zero, sub_zero] at this
  refine this.congr fun T => ?_
  ring

/-- No policy has a smaller long-run average than `leastAvg p`. -/
lemma leastAvg_le (π : Policy) {ℓ : ℝ}
    (h : Level (fun T => pathMean p π x₀ T (fun x => (x.1 : ℝ)) / T) ℓ) : leastAvg p ≤ ℓ := by
  have ha := B.one_lt.le
  have gr := rel_grows h0 h1 B
  have lim := (rel_end h0 h1 B hx π).const_add (leastAvg p)
  rw [add_zero] at lim
  refine h.ge_of lim ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have g1 := Grows.const ha (1 : ℝ)
  have a1 := drift_min_le h0.le (by linarith) ha B.lt_two gr π hx hT.le
  have a2 : pathMean p π x₀ T (drift p (minRule (rel p)) (rel p)) =
      pathMean p π x₀ T (fun x => leastAvg p * 1 + (-1) * (x.1 : ℝ)) := by
    refine pathMean_congr h0.le (by linarith) ha B.lt_two π hT.le hx
      (drift_grows h0.le (by linarith) ha (minRule_mem _) gr) (g1.lin (grows_busy B) _ _)
      fun x hs => ?_
    have := rel_drift h0 h1 hs (best p x)
    rw [sub_self, mul_zero, add_zero] at this
    rw [drift_minRule, rel, rel, size_arrive x hs, size_arrive x hs, min_sub_sub_right]
    rw [mul_one, neg_one_mul, ← sub_eq_add_neg, ← this, best]
  rw [a2, pathMean_lin h0.le (by linarith) ha B.lt_two π hT.le g1 (grows_busy B),
    pathMean_const h0.le (by linarith)] at a1
  rw [← sub_nonneg, show pathMean p π x₀ T (fun x => (x.1 : ℝ)) / T -
    (leastAvg p + (rel p x₀ - endMean p π x₀ T (rel p)) / T) =
    (pathMean p π x₀ T (fun x => (x.1 : ℝ)) - leastAvg p * T - rel p x₀ +
      endMean p π x₀ T (rel p)) / T by field_simp; ring]
  exact div_nonneg (by linarith) hT.le

/-- The time average of the busy queue under a stationary policy. -/
lemma busy_eq (π : StationaryPolicy) {T : ℝ} (hT : 0 < T) :
    pathMean p π.toPolicy x₀ T (fun x => (x.1 : ℝ)) / T = leastAvg p +
      p * (pathMean p π.toPolicy x₀ T (excessCost p π) / T) +
        (rel p x₀ - endMean p π.toPolicy x₀ T (rel p)) / T := by
  have ha := B.one_lt.le
  have gr := rel_grows h0 h1 B
  have g1 := Grows.const ha (1 : ℝ)
  have g2 := g1.lin (grows_busy B) (leastAvg p) (-1)
  have g3 := excessCost_grows h0 h1 B π
  have hθ : ∀ x, 0 ≤ π.busyProb x ∧ π.busyProb x ≤ 1 := fun x => ⟨π.nonneg x, π.le_one x⟩
  have a1 := drift_eq h0.le (by linarith) ha B.lt_two gr π hx hT.le
  have a2 : pathMean p π.toPolicy x₀ T (drift p π.busyProb (rel p)) = pathMean p π.toPolicy x₀ T
      (fun x => 1 * (leastAvg p * 1 + (-1) * (x.1 : ℝ)) + p * excessCost p π x) := by
    refine pathMean_congr h0.le (by linarith) ha B.lt_two _ hT.le hx
      (drift_grows h0.le (by linarith) ha hθ gr) (g2.lin g3 1 p) fun x hs => ?_
    have := rel_drift h0 h1 hs (π.busyProb x * val p (arrive x true) +
      (1 - π.busyProb x) * val p (arrive x false))
    rw [drift, excessCost]
    rw [show rel p (arrive x true) = val p (arrive x true) - leastAvg p / (1 - 2 * p) *
      (size x + 1 : ℕ) by rw [rel, size_arrive x hs], show rel p (arrive x false) =
      val p (arrive x false) - leastAvg p / (1 - 2 * p) * (size x + 1 : ℕ) by
        rw [rel, size_arrive x hs]]
    linear_combination this
  rw [a2, pathMean_lin h0.le (by linarith) ha B.lt_two _ hT.le g2 g3,
    pathMean_lin h0.le (by linarith) ha B.lt_two _ hT.le g1 (grows_busy B),
    pathMean_const h0.le (by linarith)] at a1
  field_simp
  linarith

lemma level_of_takes (π : StationaryPolicy) (h : ∀ x, IsState x → TakesOptimalAction p π x) :
    Level (fun T => pathMean p π.toPolicy x₀ T (fun x => (x.1 : ℝ)) / T) (leastAvg p) := by
  have ha := B.one_lt.le
  refine level_of_tendsto ?_
  have lim := (rel_end h0 h1 B hx π.toPolicy).const_add (leastAvg p)
  rw [add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [busy_eq h0 h1 B hx π hT, pathMean_congr h0.le (by linarith) ha B.lt_two _ hT.le hx
    (excessCost_grows h0 h1 B π) (Grows.const ha 0)
      fun x hs => (excessCost_eq_zero h0 h1 π hs).2 (h x hs), pathMean_const h0.le (by linarith)]
  simp

end

/-! ### States whose expected occupation time grows at least linearly -/

/-- The indicator of one state. -/
noncomputable def ind (y x : ℕ × ℕ) : ℝ := if x = y then 1 else 0

lemma ind_mem (y x : ℕ × ℕ) : 0 ≤ ind y x ∧ ind y x ≤ 1 := by
  rw [ind]; split_ifs <;> norm_num

lemma ind_self (y : ℕ × ℕ) : ind y y = 1 := by simp [ind]

/-- From `x₀`, the expected time spent at `y` up to time `T` is at least `ρ T - C` for all `T ≥ 0`,
for some constants `ρ > 0` and `C`. -/
def Visited (p : ℝ) (π : StationaryPolicy) (x₀ y : ℕ × ℕ) : Prop :=
  ∃ ρ > 0, ∃ C, ∀ T, 0 ≤ T → ρ * T - C ≤ pathMean p π.toPolicy x₀ T (ind y)

section
variable (h0 : 0 < p) (h1 : p < 1 / 2) (π : StationaryPolicy) {x₀ : ℕ × ℕ} (hx : IsState x₀)
include h0 h1 hx

lemma visited_nil : Visited p π x₀ (0, 0) := by
  obtain ⟨a, B⟩ := exists_base' h0 h1
  have ha := B.one_lt.le
  have hq : 0 < 1 - p := by linarith
  have g1 := Grows.const ha (1 : ℝ)
  have gi : Grows a (ind (0, 0)) := g1.of_abs_le fun x => by
    rw [abs_of_nonneg (ind_mem _ x).1, abs_one]; exact (ind_mem _ x).2
  refine ⟨(1 - 2 * p) / (1 - p), by apply div_pos <;> linarith, size x₀ / (1 - p), fun T hT => ?_⟩
  have a1 := drift_eq_of_free h0 h1 B π.toPolicy hx (grows_size B)
    (g1.lin gi (-(1 - 2 * p)) (1 - p)) (fun x hs b => by
      rw [size_arrive x hs]
      rcases size_serve_state hs with rfl | h
      · simp [serve, size, ind]; ring
      · have : x ≠ (0, 0) := by rintro rfl; simp [size] at h
        rw [← h, ind, ite_eq_right this]; push_cast; ring) hT
  have a2 := endMean_mono h0.le (by linarith) ha B.lt_two π.toPolicy hT hx (Grows.const ha 0)
    (grows_size B) fun x _ => Nat.cast_nonneg _
  rw [endMean_const h0.le (by linarith)] at a2
  rw [pathMean_lin h0.le (by linarith) ha B.lt_two _ hT g1 gi, pathMean_const h0.le (by linarith)]
    at a1
  rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hq]
  linarith

lemma Visited.next {x y : ℕ × ℕ} (hv : Visited p π x₀ x) {r : ℝ} (hr : 0 < r)
    (h : r ≤ p * (π.busyProb x * ind y (arrive x true) + (1 - π.busyProb x) *
      ind y (arrive x false)) + (1 - p) * ind y (serve x)) : Visited p π x₀ y := by
  obtain ⟨a, B⟩ := exists_base' h0 h1
  have ha := B.one_lt.le
  obtain ⟨ρ, hρ, C, hC⟩ := hv
  have g1 := Grows.const ha (1 : ℝ)
  have gi : ∀ y, Grows a (ind y) := fun y => g1.of_abs_le fun x => by
    rw [abs_of_nonneg (ind_mem _ x).1, abs_one]; exact (ind_mem _ x).2
  have hθ : ∀ x, 0 ≤ π.busyProb x ∧ π.busyProb x ≤ 1 := fun x => ⟨π.nonneg x, π.le_one x⟩
  refine ⟨r * ρ, by positivity, r * C + 1, fun T hT => ?_⟩
  have a1 := drift_eq h0.le (by linarith) ha B.lt_two (gi y) π hx hT
  have a2 := endMean_mono h0.le (by linarith) ha B.lt_two π.toPolicy hT hx (gi y) g1
    fun x _ => (ind_mem y x).2
  rw [endMean_const h0.le (by linarith)] at a2
  have a3 := pathMean_mono h0.le (by linarith) ha B.lt_two π.toPolicy hT hx
    ((gi x).lin (gi y) r (-1)) (drift_grows h0.le (by linarith) ha hθ (gi y)) fun z _ => by
      rw [drift]
      have pos : 0 ≤ p * (π.busyProb z * ind y (arrive z true) + (1 - π.busyProb z) *
          ind y (arrive z false)) + (1 - p) * ind y (serve z) := by
        have b1 := mul_nonneg (hθ z).1 (ind_mem y (arrive z true)).1
        have b2 := mul_nonneg (sub_nonneg.2 (hθ z).2) (ind_mem y (arrive z false)).1
        have b3 := mul_nonneg (show 0 ≤ 1 - p by linarith) (ind_mem y (serve z)).1
        have b4 := mul_nonneg h0.le (add_nonneg b1 b2)
        linarith
      by_cases hz : z = x
      · subst hz; rw [ind_self]; linarith
      · rw [show ind x z = 0 by simp [ind, hz]]; linarith
  rw [pathMean_lin h0.le (by linarith) ha B.lt_two _ hT (gi x) (gi y)] at a3
  have a4 := mul_le_mul_of_nonneg_left (hC T hT) hr.le
  linarith [(ind_mem y x₀).1]

lemma Visited.served {x : ℕ × ℕ} (hv : Visited p π x₀ x) : Visited p π x₀ (serve x) := by
  refine hv.next h0 h1 π hx (r := 1 - p) (by linarith) ?_
  have b1 := mul_nonneg (π.nonneg x) (ind_mem (serve x) (arrive x true)).1
  have b2 := mul_nonneg (sub_nonneg.2 (π.le_one x)) (ind_mem (serve x) (arrive x false)).1
  have b4 := mul_nonneg h0.le (add_nonneg b1 b2)
  rw [ind_self]; linarith

lemma Visited.busy {x : ℕ × ℕ} (hv : Visited p π x₀ x) (hb : 0 < π.busyProb x) :
    Visited p π x₀ (arrive x true) := by
  refine hv.next h0 h1 π hx (r := p * π.busyProb x) (by positivity) ?_
  have b2 := mul_nonneg h0.le (mul_nonneg (sub_nonneg.2 (π.le_one x))
    (ind_mem (arrive x true) (arrive x false)).1)
  have b3 := mul_nonneg (show 0 ≤ 1 - p by linarith) (ind_mem (arrive x true) (serve x)).1
  rw [ind_self]; linarith

lemma Visited.idle {x : ℕ × ℕ} (hv : Visited p π x₀ x) (hb : π.busyProb x < 1) :
    Visited p π x₀ (arrive x false) := by
  refine hv.next h0 h1 π hx (r := p * (1 - π.busyProb x)) (mul_pos h0 (by linarith)) ?_
  have b2 := mul_nonneg h0.le (mul_nonneg (π.nonneg x)
    (ind_mem (arrive x false) (arrive x true)).1)
  have b3 := mul_nonneg (show 0 ≤ 1 - p by linarith) (ind_mem (arrive x false) (serve x)).1
  rw [ind_self]; linarith

/-- If only optimal actions are taken at the visited states with `i ≥ 1`, then every state with
`i ≥ 1` is visited. -/
theorem visited_all (H : ∀ i j, 1 ≤ i → Visited p π x₀ (i, j) → TakesOptimalAction p π (i, j))
    (i j : ℕ) (hi : 1 ≤ i) : Visited p π x₀ (i, j) := by
  have idle : ∀ i j : ℕ, 1 ≤ i → curveW p j < i → Visited p π x₀ (i, j) → Visited p π x₀ (i, j + 1) := by
    intro i j hi hW hv
    have := ((takes_iff h0 h1 π j hi).1 (H i j hi hv)).2 hW
    rw [← arrive_idle j hi]
    exact hv.idle h0 h1 π hx (by rw [this]; norm_num)
  have up : ∀ j m i : ℕ, 1 ≤ i → curveW p j < i + m → Visited p π x₀ (i, j) →
      ∃ i', 1 ≤ i' ∧ Visited p π x₀ (i', j + 1) := by
    intro j m
    induction m with
    | zero => intro i hi hW hv; exact ⟨i, hi, idle i j hi (by simpa using hW) hv⟩
    | succ m ih =>
      intro i hi hW hv
      rcases lt_or_ge (π.busyProb (i, j)) 1 with hb | hb
      · exact ⟨i, hi, by rw [← arrive_idle j hi]; exact hv.idle h0 h1 π hx hb⟩
      · refine ih (i + 1) (by omega) (by push_cast at hW ⊢; linarith) ?_
        rw [← arrive_busy j hi]; exact hv.busy h0 h1 π hx (by linarith)
  have one : Visited p π x₀ (1, 0) := by
    have hv := visited_nil h0 h1 π hx
    rcases lt_or_ge (π.busyProb (0, 0)) 1 with hb | hb
    · exact hv.idle h0 h1 π hx hb
    · exact hv.busy h0 h1 π hx (by linarith)
  have stepA : ∀ j, ∃ i, 1 ≤ i ∧ Visited p π x₀ (i, j) := by
    intro j
    induction j with
    | zero => exact ⟨1, le_rfl, one⟩
    | succ j ih =>
      obtain ⟨i, hi, hv⟩ := ih
      obtain ⟨m, hm⟩ := exists_nat_gt (curveW p j)
      exact up j m i hi (hm.trans_le (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])) hv
  have down : ∀ j k i, Visited p π x₀ (i + 1 + k, j) → Visited p π x₀ (i + 1, j) := by
    intro j k
    induction k with
    | zero => exact fun i hv => hv
    | succ k ih =>
      intro i hv
      refine ih i ?_
      have := hv.served h0 h1 π hx
      rwa [show i + 1 + (k + 1) = (i + k) + 2 by ring, serve,
        show i + k + 1 = i + 1 + k by ring] at this
  have edge : ∀ n, Visited p π x₀ (n, 0) := by
    intro n
    obtain ⟨i, hi, hv⟩ := stepA n
    have := down n (i - 1) 0 (by rwa [show 0 + 1 + (i - 1) = i by omega])
    exact this.served h0 h1 π hx
  have hw := curveW_isFixed h0 h1
  obtain ⟨m, hm⟩ := exists_nat_gt (curveW p j)
  have right : ∀ j', j' ≤ j → Visited p π x₀ (i + m, j') := by
    intro j'
    induction j' with
    | zero => exact fun _ => edge _
    | succ j' ih =>
      intro hj
      refine idle _ _ (by omega) ?_ (ih (by omega))
      push_cast
      linarith [hw.mono (show j' ≤ j by omega), (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have := down j m (i - 1) (by rw [show i - 1 + 1 + m = i + m by omega]; exact right j le_rfl)
  rwa [show i - 1 + 1 = i by omega] at this

end

/-- The stationary policy that takes a minimizing action. -/
noncomputable def greedyStationary (p : ℝ) : StationaryPolicy where
  busyProb := minRule (val p)
  nonneg := fun x => (minRule_mem _ x).1
  le_one := fun x => (minRule_mem _ x).2

lemma greedy_takes (h0 : 0 < p) (h1 : p < 1 / 2) {x : ℕ × ℕ} (hx : IsState x) :
    TakesOptimalAction p (greedyStationary p) x := by
  rw [← excessCost_eq_zero h0 h1 _ hx, excessCost, best]
  simp only [greedyStationary, minRule]
  split_ifs with h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right (not_le.1 h).le]; ring

/-- Let `0 < p < 1/2`, let `c > d` be real, and let `x₀` be a possible state. **A stationary policy
minimizes long-run average cost from `x₀` if and only if it takes an optimal action at every
possible state.** -/
theorem minimizes_iff (h0 : 0 < p) (h1 : p < 1 / 2) {c d : ℝ} (hcd : d < c) {x₀ : ℕ × ℕ}
    (hx : IsState x₀) (π : StationaryPolicy) : MinimizesFrom p c d π.toPolicy x₀ ↔
      ∀ x, IsState x → TakesOptimalAction p π x := by
  obtain ⟨a, B⟩ := exists_base' h0 h1
  have ha := B.one_lt.le
  have avg := fun (π : Policy) (ℓ : ℝ) (h : Level (fun T => pathMean p π x₀ T
    (fun x => (x.1 : ℝ)) / T) ℓ) => averageCost_of_level h0 h1 B π hx h (c := 1) (d := 0) one_pos
  rw [minimizesFrom_iff h0 h1 hcd hx]
  constructor
  · intro hmin
    obtain ⟨ℓ, hℓ⟩ := busy_level h0 h1 B π.toPolicy hx
    have h2 := hmin (greedyStationary p).toPolicy
    rw [avg _ _ hℓ, avg _ _ (level_of_takes h0 h1 B hx _ fun x hs => greedy_takes h0 h1 hs),
      EReal.coe_le_coe_iff] at h2
    have h3 : ℓ ≤ leastAvg p := by linarith
    have H : ∀ y, IsState y → Visited p π x₀ y → TakesOptimalAction p π y := by
      intro y hy ⟨ρ, hρ, C, hC⟩
      rw [← excessCost_eq_zero h0 h1 π hy]
      by_contra hne
      have hpos : 0 < excessCost p π y :=
        lt_of_le_of_ne (excessCost_nonneg π y) (Ne.symm hne)
      set e := excessCost p π y with he
      have g1 := Grows.const ha (1 : ℝ)
      have gi : Grows a (ind y) := g1.of_abs_le fun x => by
        rw [abs_of_nonneg (ind_mem _ x).1, abs_one]; exact (ind_mem _ x).2
      have g0 := Grows.const ha (0 : ℝ)
      have lim : Tendsto (fun T => leastAvg p + p * (e * (ρ - C * T⁻¹)) +
          (rel p x₀ - endMean p π.toPolicy x₀ T (rel p)) / T) atTop
          (𝓝 (leastAvg p + p * (e * (ρ - C * 0)) + 0)) :=
        ((((((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C).const_sub ρ).const_mul e).const_mul
          p).const_add (leastAvg p)).add (rel_end h0 h1 B hx π.toPolicy)
      have := hℓ.ge_of lim (by
        filter_upwards [eventually_gt_atTop 0] with T hT
        rw [busy_eq h0 h1 B hx π hT]
        have m := pathMean_mono h0.le (by linarith) ha B.lt_two π.toPolicy hT.le hx
          (gi.lin g0 e 0) (excessCost_grows h0 h1 B π) fun x _ => by
            by_cases hxy : x = y
            · subst hxy; rw [ind_self, he]; linarith
            · rw [show ind y x = 0 by simp [ind, hxy]]
              linarith [excessCost_nonneg (p := p) π x]
        rw [pathMean_lin h0.le (by linarith) ha B.lt_two _ hT.le gi g0] at m
        have m2 := mul_le_mul_of_nonneg_left (hC T hT.le) hpos.le
        have m3 : e * (ρ - C * T⁻¹) ≤ pathMean p π.toPolicy x₀ T (excessCost p π) / T := by
          rw [le_div_iff₀ hT]
          have : e * (ρ - C * T⁻¹) * T = e * (ρ * T - C) := by field_simp
          rw [this]; linarith
        have m4 := mul_le_mul_of_nonneg_left m3 h0.le
        linarith)
      have : 0 < p * (e * ρ) := by positivity
      linarith
    intro x hs
    rcases eq_zero_or hs with rfl | ⟨i, j, rfl⟩
    · exact takes_nil π
    · exact H _ hs (visited_all h0 h1 π hx (fun i j hi => H _ (isState_of_pos hi)) _ _
        (Nat.succ_pos i))
  · intro h π'
    obtain ⟨ℓ, hℓ⟩ := busy_level h0 h1 B π' hx
    rw [avg _ _ (level_of_takes h0 h1 B hx π h), avg _ _ hℓ, EReal.coe_le_coe_iff]
    linarith [leastAvg_le h0 h1 B hx π' hℓ]

end OptimalSwitchingCurveForTwoQueuePolling
