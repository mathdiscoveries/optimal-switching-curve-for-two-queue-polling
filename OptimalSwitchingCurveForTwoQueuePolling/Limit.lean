/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Renewal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# The limit of the renewal function

Let `0 < p < 1/2`, and let `t` and `s` be the constants of `Consts p t s`. Then `gap p t x`
converges to `-(s t² / 2) (1 + t²)` as `x → ∞`. The proof does not cite the renewal theorem. Along a
filter on which `gap` tends to its limit superior, all shifts of `gap` by sums of steps have the
same limit. A weighted window of `gap` is conserved, and the shifts fill such a window. If `s` is
irrational, then for each tolerance they form a net of that fineness in a window that may depend on
the tolerance. If `s` is rational, they contain a full period of the lattice. So the limit superior
is determined. The limit inferior is treated by symmetry.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Set Filter
open scoped Topology

section
variable {p s t : ℝ}

/-! ### Shifts along a filter -/

lemma lower_of_avg {a b u v M δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (h1 : M - δ < a * u + b * v) (h2 : v < M + δ) (hδ : 0 < δ) : M - 2 * δ / a < u := by
  rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ ha]
  have : b * v < b * (M + δ) := mul_lt_mul_of_pos_left h2 hb
  have hb1 : b < 1 := by linarith
  have h3 : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
  have h4 := mul_lt_mul_of_pos_right hb1 hδ
  linarith

lemma tendsto_shift {g φ : ℝ → ℝ} {F : Filter ℝ} {M : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (havg : ∀ x, 1 ≤ x → g x = (1 - p) * g (x - 1) + p * g (x - s))
    (hub : ∀ ε > 0, ∀ᶠ x in atTop, g x < M + ε) (hφ : Tendsto φ F atTop)
    (hg : Tendsto (fun x => g (φ x)) F (𝓝 M)) :
    Tendsto (fun x => g (φ x - 1)) F (𝓝 M) ∧ Tendsto (fun x => g (φ x - s)) F (𝓝 M) := by
  have hq : 0 < 1 - p := by linarith
  have t1 : Tendsto (fun x => φ x - 1) F atTop := tendsto_atTop_add_const_right _ _ hφ
  have t2 : Tendsto (fun x => φ x - s) F atTop := tendsto_atTop_add_const_right _ _ hφ
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < (1 - p) * ε / 2 := by positivity
    filter_upwards [t1.eventually (hub ε hε), t2.eventually (hub _ hδ),
      hg.eventually (lt_mem_nhds (show M - (1 - p) * ε / 2 < M by linarith)),
      hφ.eventually (eventually_ge_atTop 1)] with x a b c d
    rw [havg _ d] at c
    have := lower_of_avg hq h0 (by ring) c b hδ
    have e : 2 * ((1 - p) * ε / 2) / (1 - p) = ε := by field_simp
    rw [e] at this
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < p * ε / 2 := by positivity
    filter_upwards [t2.eventually (hub ε hε), t1.eventually (hub _ hδ),
      hg.eventually (lt_mem_nhds (show M - p * ε / 2 < M by linarith)),
      hφ.eventually (eventually_ge_atTop 1)] with x a b c d
    rw [havg _ d, add_comm] at c
    have := lower_of_avg h0 hq (by ring) c b hδ
    have e : 2 * (p * ε / 2) / p = ε := by field_simp
    rw [e] at this
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

lemma tendsto_shifts {g : ℝ → ℝ} {F : Filter ℝ} {M : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (havg : ∀ x, 1 ≤ x → g x = (1 - p) * g (x - 1) + p * g (x - s))
    (hub : ∀ ε > 0, ∀ᶠ x in atTop, g x < M + ε) (hF : F ≤ atTop)
    (hg : Tendsto g F (𝓝 M)) (k l : ℕ) :
    Tendsto (fun x => g (x - (k + l * s))) F (𝓝 M) := by
  have hφ : ∀ c : ℝ, Tendsto (fun x : ℝ => x - c) F atTop := fun c =>
    (tendsto_atTop_add_const_right _ (-c) tendsto_id).mono_left hF
  induction k with
  | zero =>
    induction l with
    | zero => simpa using hg
    | succ l ih =>
      refine (tendsto_shift h0 h1 havg hub (hφ _) ih).2.congr fun x => ?_
      congr 1; push_cast; ring
  | succ k ih =>
    refine (tendsto_shift h0 h1 havg hub (hφ _) ih).1.congr fun x => ?_
    congr 1; push_cast; ring

/-- An upper bound for the limit superior. -/
lemma upper_of_window {g : ℝ → ℝ} {B c : ℝ} (h0 : 0 < p) (h1 : p < 1) (hB : ∀ x, |g x| ≤ B)
    (havg : ∀ x, 1 ≤ x → g x = (1 - p) * g (x - 1) + p * g (x - s))
    (hwin : ∀ (F : Filter ℝ) (M : ℝ), F.NeBot → F ≤ atTop →
      (∀ k l : ℕ, Tendsto (fun x => g (x - (k + l * s))) F (𝓝 M)) → M = c) :
    ∀ ε > 0, ∀ᶠ x in atTop, g x < c + ε := by
  have b1 : IsBoundedUnder (· ≤ ·) atTop g := isBoundedUnder_of ⟨B, fun x => (abs_le.1 (hB x)).2⟩
  have b2 : IsBoundedUnder (· ≥ ·) atTop g := isBoundedUnder_of ⟨-B, fun x => (abs_le.1 (hB x)).1⟩
  set M := limsup g atTop with hM
  have hub : ∀ ε > 0, ∀ᶠ x in atTop, g x < M + ε := fun ε hε =>
    eventually_lt_of_limsup_lt (by linarith) b1
  have hfr : ∀ ε > 0, ∃ᶠ x in atTop, M - ε < g x := fun ε hε =>
    frequently_lt_of_lt_limsup b2.isCoboundedUnder_le (by linarith)
  have hcl : MapClusterPt M atTop g := by
    rw [mapClusterPt_iff_frequently]
    intro u hu
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
    refine ((hfr ε hε).and_eventually (hub ε hε)).mono fun x hx => hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hne : (comap g (𝓝 M) ⊓ atTop).NeBot := by
    have := hcl
    rw [MapClusterPt, ClusterPt] at this
    rwa [← map_neBot_iff g, Filter.push_pull']
  have := hwin _ M hne inf_le_right (tendsto_shifts h0 h1 havg hub inf_le_right
    (tendsto_comap.mono_left inf_le_left))
  rw [this] at hub
  exact hub

/-- Convergence, when the shifts determine every partial limit. -/
lemma tendsto_of_window {g : ℝ → ℝ} {B c : ℝ} (h0 : 0 < p) (h1 : p < 1) (hB : ∀ x, |g x| ≤ B)
    (havg : ∀ x, 1 ≤ x → g x = (1 - p) * g (x - 1) + p * g (x - s))
    (hwin : ∀ (F : Filter ℝ) (M : ℝ), F.NeBot → F ≤ atTop →
      (∀ k l : ℕ, Tendsto (fun x => g (x - (k + l * s))) F (𝓝 M)) → M = c) :
    Tendsto g atTop (𝓝 c) := by
  have u := upper_of_window h0 h1 hB havg hwin
  have l := upper_of_window (p := p) (s := s) (g := fun x => -g x) (c := -c) h0 h1
    (fun x => by rw [abs_neg]; exact hB x) (fun x hx => by rw [havg x hx]; ring)
    (fun F M hF hle h => by
      have := hwin F (-M) hF hle fun k l => by simpa using (h k l).neg
      linarith)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [u ε hε, l ε hε] with x a b
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Regularity of `gap` -/

lemma tent_eq (h0 : 0 < t) (h1 : t < 1) (x : ℝ) :
    tent t x = -min (t ^ 2 * max 0 x) (t * (1 - t) * max 0 (1 - x)) := by
  have hs : 0 < 1 - t := by linarith
  have hts : 0 < t * (1 - t) := by positivity
  rw [tent]
  split_ifs with a b c
  · rw [max_eq_left a, mul_zero, min_eq_left (by positivity), neg_zero]
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left]
    nlinarith
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_right]
    nlinarith
  · rw [max_eq_left (by linarith : 1 - x ≤ 0), mul_zero, min_eq_right (by positivity), neg_zero]

lemma tent_low {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 - t) :
    tent t x = -(t ^ 2 * x) := by
  rw [tent]
  rcases hx.eq_or_lt with rfl | h
  · simp
  · rw [ite_eq_right (by linarith), ite_eq_left hx1]

lemma tent_high (h1 : t < 1) {x : ℝ} (hx : 1 - t ≤ x) (hx1 : x ≤ 1) :
    tent t x = -(t * (1 - t) * (1 - x)) := by
  rcases hx.eq_or_lt with rfl | h
  · rw [tent_low (by linarith) le_rfl]; ring
  · rw [tent, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hx1]

lemma tent_lipschitz (h0 : 0 < t) (h1 : t < 1) (x y : ℝ) : |tent t x - tent t y| ≤ |x - y| := by
  rw [tent_eq h0 h1, tent_eq h0 h1, neg_sub_neg]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < t ^ 2)]
    have := abs_max_sub_max_le_abs y x 0
    rw [max_comm y, max_comm x, abs_sub_comm y x] at this
    have h2 : t ^ 2 ≤ 1 := by nlinarith
    have := abs_nonneg (max 0 y - max 0 x)
    nlinarith
  · have hts : 0 < t * (1 - t) := mul_pos h0 (by linarith)
    rw [← mul_sub, abs_mul, abs_of_pos hts]
    have := abs_max_sub_max_le_abs (1 - y) (1 - x) 0
    rw [max_comm (1 - y), max_comm (1 - x), show 1 - y - (1 - x) = x - y by ring] at this
    have h2 : t * (1 - t) ≤ 1 := by nlinarith
    have := abs_nonneg (max 0 (1 - y) - max 0 (1 - x))
    nlinarith

lemma continuous_tent (h0 : 0 < t) (h1 : t < 1) : Continuous (tent t) := by
  have : tent t = fun x => -min (t ^ 2 * max 0 x) (t * (1 - t) * max 0 (1 - x)) :=
    funext (tent_eq h0 h1)
  rw [this]; fun_prop

lemma avg_abs_le (h0 : 0 < p) (h1 : p < 1) {a b c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c) :
    |(1 - p) * a + p * b| ≤ c := by
  have hq : 0 < 1 - p := by linarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_pos h0]
  nlinarith

lemma gap_lipschitz_low (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) (n : ℕ) :
    ∀ x y, x ≤ n * (1 - t) → y ≤ n * (1 - t) → |gap p t x - gap p t y| ≤ n * |x - y| := by
  have t0 := c.t_pos
  have t1 := c.t_lt
  induction n with
  | zero =>
    intro x y hx hy
    rw [Nat.cast_zero, zero_mul] at hx hy
    rw [gap_of_nonpos t1 hx, gap_of_nonpos t1 hy]; simp
  | succ n ih =>
    intro x y hx hy
    push_cast at hx hy
    have a := ih (x - 1) (y - 1) (by linarith) (by linarith)
    have b := ih (x - (1 - t)) (y - (1 - t)) (by linarith) (by linarith)
    rw [sub_sub_sub_cancel_right] at a b
    have d := avg_abs_le h0 (by linarith) a b
    have e := tent_lipschitz t0 t1 x y
    rw [gap_step c x, gap_step c y]
    calc _ = |(tent t x - tent t y) + ((1 - p) * (gap p t (x - 1) - gap p t (y - 1)) +
          p * (gap p t (x - (1 - t)) - gap p t (y - (1 - t))))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ |x - y| + n * |x - y| := add_le_add e d
      _ = _ := by push_cast; ring

lemma gap_lipschitz (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) :
    ∃ N : ℕ, ∀ x y, |x - y| ≤ 1 → |gap p t x - gap p t y| ≤ N * |x - y| := by
  have t0 := c.t_pos
  have t1 := c.t_lt
  have hs : 0 < 1 - t := by linarith
  obtain ⟨N, hN⟩ := exists_steps hs 2
  refine ⟨N, ?_⟩
  have key : ∀ n : ℕ, ∀ x y, x ≤ n * (1 - t) → y ≤ n * (1 - t) → |x - y| ≤ 1 →
      |gap p t x - gap p t y| ≤ N * |x - y| := by
    intro n
    induction n with
    | zero =>
      intro x y hx hy _
      rw [Nat.cast_zero, zero_mul] at hx hy
      rw [gap_of_nonpos t1 hx, gap_of_nonpos t1 hy, sub_zero, abs_zero]
      positivity
    | succ n ih =>
      intro x y hx hy hxy
      push_cast at hx hy
      have h3 := abs_le.1 hxy
      by_cases h2 : x ≤ 2 ∧ y ≤ 2
      · exact gap_lipschitz_low h0 h1 c N x y (h2.1.trans hN) (h2.2.trans hN)
      have h4 : 1 ≤ x ∧ 1 ≤ y := by
        rcases not_and_or.1 h2 with h | h <;> constructor <;> linarith
      have a := ih (x - 1) (y - 1) (by linarith) (by linarith)
      have b := ih (x - (1 - t)) (y - (1 - t)) (by linarith) (by linarith)
      rw [sub_sub_sub_cancel_right] at a b
      have d := avg_abs_le h0 (by linarith) (a hxy) (b hxy)
      rw [gap_avg c h4.1, gap_avg c h4.2]
      calc _ = |(1 - p) * (gap p t (x - 1) - gap p t (y - 1)) +
          p * (gap p t (x - (1 - t)) - gap p t (y - (1 - t)))| := by congr 1; ring
        _ ≤ _ := d
  intro x y hxy
  obtain ⟨n, hn⟩ := exists_steps hs (max x y)
  exact key n x y ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) hxy

lemma continuous_gap (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) : Continuous (gap p t) := by
  obtain ⟨N, hN⟩ := gap_lipschitz h0 h1 c
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨min 1 (ε / (N + 1)), by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have a := hy.trans_le (min_le_left _ _)
  have b := hy.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at b
  have := hN y x a.le
  have := abs_nonneg (y - x)
  nlinarith

/-! ### The conserved window, continuous form -/

lemma integral_tent (h0 : 0 < t) (h1 : t < 1) {x : ℝ} (hx : 1 ≤ x) :
    ∫ u in (0 : ℝ)..x, tent t u = -((1 - t) * t ^ 2 / 2) := by
  have hi : ∀ a b, IntervalIntegrable (tent t) MeasureTheory.volume a b :=
    fun a b => (continuous_tent h0 h1).intervalIntegrable a b
  have e1 : ∫ u in (0 : ℝ)..(1 - t), tent t u = ∫ u in (0 : ℝ)..(1 - t), -(t ^ 2 * u) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le (by linarith)] at hu
      exact tent_low hu.1 hu.2
  have e2 : ∫ u in (1 - t)..1, tent t u = ∫ u in (1 - t)..1, -(t * (1 - t) * (1 - u)) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le (by linarith)] at hu
      exact tent_high h1 hu.1 hu.2
  have e3 : ∫ u in (1 : ℝ)..x, tent t u = ∫ u in (1 : ℝ)..x, (0 : ℝ) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le hx] at hu
      exact tent_of_one_le h1 h0 hu.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 - t)) (hi _ x),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (1 - t) 1) (hi _ x), e1, e2, e3,
    intervalIntegral.integral_neg, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (by simp) (by simp), integral_id, integral_id]
  simp
  ring

lemma window_integral (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) {x : ℝ} (hx : 1 ≤ x) :
    (1 - p) * (∫ u in (x - 1)..x, gap p t u) + p * (∫ u in (x - (1 - t))..x, gap p t u) =
      -((1 - t) * t ^ 2 / 2) := by
  have t0 := c.t_pos
  have t1 := c.t_lt
  have hg := continuous_gap h0 h1 c
  have hi : ∀ a b, IntervalIntegrable (gap p t) MeasureTheory.volume a b :=
    fun a b => hg.intervalIntegrable a b
  have shift : ∀ d, 0 ≤ d → ∫ u in (0 : ℝ)..x, gap p t (u - d) = ∫ u in (0 : ℝ)..(x - d), gap p t u := by
    intro d hd
    rw [intervalIntegral.integral_comp_sub_right (fun u => gap p t u) d,
      ← intervalIntegral.integral_add_adjacent_intervals (hi (0 - d) 0) (hi _ _)]
    have : ∫ u in (0 - d)..0, gap p t u = ∫ u in (0 - d)..0, (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [uIcc_of_le (by linarith)] at hu
        exact gap_of_nonpos t1 hu.2
    rw [this]; simp
  have key : ∫ u in (0 : ℝ)..x, gap p t u = -((1 - t) * t ^ 2 / 2) +
      (1 - p) * (∫ u in (0 : ℝ)..(x - 1), gap p t u) +
        p * ∫ u in (0 : ℝ)..(x - (1 - t)), gap p t u := by
    have ht := continuous_tent t0 t1
    have e : ∫ u in (0 : ℝ)..x, gap p t u = ∫ u in (0 : ℝ)..x,
        (tent t u + (1 - p) * gap p t (u - 1) + p * gap p t (u - (1 - t))) :=
      intervalIntegral.integral_congr fun u _ => gap_step c u
    rw [e, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun u => tent t u + (1 - p) * gap p t (u - 1)).intervalIntegrable
          _ _)
        ((by fun_prop : Continuous fun u => p * gap p t (u - (1 - t))).intervalIntegrable _ _),
      intervalIntegral.integral_add (ht.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u => (1 - p) * gap p t (u - 1)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      shift 1 zero_le_one, shift (1 - t) (by linarith), integral_tent t0 t1 hx]
  have a := intervalIntegral.integral_add_adjacent_intervals (hi 0 (x - 1)) (hi (x - 1) x)
  have b := intervalIntegral.integral_add_adjacent_intervals (hi 0 (x - (1 - t))) (hi (x - (1 - t)) x)
  linear_combination key + (1 - p) * a + p * b

/-- Let `s > 0` be irrational. For every `η > 0` there is a window `[R, R + 1]`, which may depend on
`η`, in which every number is within `η` of a sum of steps `1` and `s`. -/
lemma dense_steps {s : ℝ} (hs : 0 < s) (hirr : Irrational s) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∃ N : ℕ, 0 ≤ R ∧ ∀ y, R ≤ y → y ≤ R + 1 →
      ∃ k ≤ N, ∃ l ≤ N, |y - ((k : ℝ) + l * s)| ≤ η := by
  have hd : Dense (AddSubgroup.closure {s, 1} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff, div_one]; exact hirr
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / η)
  have hn0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 2 / η).trans hn
  have happ : ∀ m : ℕ, ∃ a b : ℤ, |(m : ℝ) / n - (b + a * s)| < η / 2 := by
    intro m
    obtain ⟨z, hz, hz2⟩ := Metric.dense_iff.1 hd ((m : ℝ) / n) (η / 2) (by positivity)
    obtain ⟨a, b, rfl⟩ := AddSubgroup.mem_closure_pair.1 hz2
    refine ⟨a, b, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hz
    simpa [add_comm] using hz
  choose a b hab using happ
  let N₀ : ℕ := ∑ m ∈ Finset.range (n + 1), ((a m).natAbs + (b m).natAbs)
  have hN₀ : ∀ m ≤ n, (a m).natAbs + (b m).natAbs ≤ N₀ := fun m hm =>
    Finset.single_le_sum (f := fun m => (a m).natAbs + (b m).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  refine ⟨N₀ + N₀ * s, 2 * N₀, by positivity, fun y hy1 hy2 => ?_⟩
  set θ := y - (N₀ + N₀ * s) with hθ
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  set m := ⌊θ * n⌋₊ with hm
  have f1 := Nat.floor_le (by positivity : 0 ≤ θ * n)
  have f2 := Nat.lt_floor_add_one (θ * n)
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := f1.trans (by nlinarith)
    exact_mod_cast this
  have hm2 : |θ - (m : ℝ) / n| ≤ η / 2 := by
    have e : θ - (m : ℝ) / n = (θ * n - m) / n := by field_simp
    rw [e, abs_of_nonneg (div_nonneg (by linarith) hn0.le), div_le_iff₀ hn0]
    rw [div_lt_iff₀ hη] at hn
    nlinarith
  have h3 := hN₀ m hmn
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = N₀ + b m := ⟨(N₀ + b m).toNat, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = N₀ + a m := ⟨(N₀ + a m).toNat, by omega⟩
  refine ⟨k, by omega, l, by omega, ?_⟩
  have hk' : (k : ℝ) = N₀ + b m := by exact_mod_cast hk
  have hl' : (l : ℝ) = N₀ + a m := by exact_mod_cast hl
  have e : y - ((k : ℝ) + l * s) = (θ - (m : ℝ) / n) + ((m : ℝ) / n - (b m + a m * s)) := by
    rw [hk', hl', hθ]; ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith [hab m])

lemma window_irrational (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) (hirr : Irrational (1 - t))
    (F : Filter ℝ) (M : ℝ) (hF : F.NeBot) (hle : F ≤ atTop)
    (h : ∀ k l : ℕ, Tendsto (fun x => gap p t (x - (k + l * (1 - t)))) F (𝓝 M)) :
    ((1 - p) + p * (1 - t)) * M = -((1 - t) * t ^ 2 / 2) := by
  have t0 := c.t_pos
  have t1 := c.t_lt
  have hs : 0 < 1 - t := by linarith
  have hq : 0 < 1 - p := by linarith
  obtain ⟨L, hL⟩ := gap_lipschitz h0 h1 c
  have key : ∀ ε > 0, |-((1 - t) * t ^ 2 / 2) - ((1 - p) + p * (1 - t)) * M| ≤ ε := by
    intro ε hε
    have hη : 0 < min 1 (ε / 2 / (L + 1)) := by positivity
    obtain ⟨R, N, hR, hdense⟩ := dense_steps hs hirr hη
    have ev : ∀ᶠ x in F, ∀ k ∈ Finset.range (N + 1), ∀ l ∈ Finset.range (N + 1),
        |gap p t (x - (k + l * (1 - t))) - M| < ε / 2 := by
      rw [eventually_all_finset]
      intro k _
      rw [eventually_all_finset]
      intro l _
      have := (Metric.tendsto_nhds.1 (h k l)) (ε / 2) (by positivity)
      simpa only [Real.dist_eq] using this
    obtain ⟨x, hx, hx2⟩ := (ev.and (hle (eventually_ge_atTop (R + 1)))).exists
    have near : ∀ u, x - R - 1 ≤ u → u ≤ x - R → |gap p t u - M| ≤ ε := by
      intro u hu1 hu2
      obtain ⟨k, hk, l, hl, hkl⟩ := hdense (x - u) (by linarith) (by linarith)
      have a := hx k (Finset.mem_range.2 (by omega)) l (Finset.mem_range.2 (by omega))
      have e : |u - (x - (k + l * (1 - t)))| = |x - u - (k + l * (1 - t))| := by
        rw [← abs_neg]; congr 1; ring
      have b := hL u (x - (k + l * (1 - t))) (by rw [e]; exact hkl.trans (min_le_left _ _))
      rw [e] at b
      have d := hkl.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at d
      have f := abs_nonneg (x - u - (k + l * (1 - t)))
      have := abs_add_le (gap p t u - gap p t (x - (k + l * (1 - t))))
        (gap p t (x - (k + l * (1 - t))) - M)
      rw [sub_add_sub_cancel] at this
      nlinarith
    have hg := continuous_gap h0 h1 c
    have int : ∀ d, 0 ≤ d → d ≤ 1 → |(∫ u in (x - R - d)..(x - R), gap p t u) - d * M| ≤ ε * d := by
      intro d hd hd1
      have e : (∫ u in (x - R - d)..(x - R), gap p t u) - d * M =
          ∫ u in (x - R - d)..(x - R), (gap p t u - M) := by
        rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (by simp)]
        simp
      rw [e]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - R - d) (b := x - R)
        (f := fun u => gap p t u - M) (C := ε) (fun u hu => by
          rw [uIoc_of_le (by linarith)] at hu
          exact near u (by linarith [hu.1]) hu.2)
      rw [Real.norm_eq_abs, sub_sub_cancel, abs_of_nonneg hd] at this
      exact this
    have a := int 1 zero_le_one le_rfl
    have b := int (1 - t) hs.le (by linarith)
    rw [← window_integral h0 h1 c (show 1 ≤ x - R by linarith)]
    have e : (1 - p) * (∫ u in (x - R - 1)..(x - R), gap p t u) +
        p * (∫ u in (x - R - (1 - t))..(x - R), gap p t u) - ((1 - p) + p * (1 - t)) * M =
        (1 - p) * ((∫ u in (x - R - 1)..(x - R), gap p t u) - 1 * M) +
          p * ((∫ u in (x - R - (1 - t))..(x - R), gap p t u) - (1 - t) * M) := by ring
    rw [e]
    exact avg_abs_le h0 (by linarith) (by linarith) (b.trans (by nlinarith))
  by_contra hne
  have hpos : 0 < |-((1 - t) * t ^ 2 / 2) - ((1 - p) + p * (1 - t)) * M| :=
    abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  linarith [key _ (half_pos hpos)]

/-! ### The conserved window, lattice form -/

lemma sum_affine (α β : ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, (α + β * m) = n * α + β * (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_tent (a d : ℕ) (ha : 0 < a) (hd : 0 < d) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1 / (a + d : ℕ)) (ht : t = d / (a + d : ℕ)) :
    ∑ m ∈ Finset.range (a + d), tent t (θ + m / (a + d : ℕ)) =
      -((a + d : ℕ) * ((1 - t) * t ^ 2 / 2)) := by
  have hb : (0 : ℝ) < (a + d : ℕ) := by positivity
  have ha' : (0 : ℝ) < a := by positivity
  have hd' : (0 : ℝ) < d := by positivity
  have hs : 1 - t = a / (a + d : ℕ) := by rw [ht]; field_simp; push_cast; ring
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t < 1 := by
    have : 0 < 1 - t := by rw [hs]; positivity
    linarith
  have e1 : ∀ m ∈ Finset.range a, tent t (θ + m / (a + d : ℕ)) =
      -(t ^ 2 * θ) + -(t ^ 2 / (a + d : ℕ)) * m := by
    intro m hm
    have hm' : (m : ℝ) + 1 ≤ a := by exact_mod_cast Finset.mem_range.1 hm
    rw [tent_low (by positivity)]
    · ring
    · rw [hs]
      calc _ ≤ 1 / ((a + d : ℕ) : ℝ) + m / (a + d : ℕ) := by gcongr
        _ = ((m : ℝ) + 1) / (a + d : ℕ) := by ring
        _ ≤ _ := by gcongr
  have e2 : ∀ m ∈ Finset.range d, tent t (θ + (a + m : ℕ) / (a + d : ℕ)) =
      -(t * (1 - t) * (t - θ)) + t * (1 - t) / (a + d : ℕ) * m := by
    intro m hm
    have hm' : (m : ℝ) + 1 ≤ d := by exact_mod_cast Finset.mem_range.1 hm
    have e : ((a + m : ℕ) : ℝ) / (a + d : ℕ) = (1 - t) + m / (a + d : ℕ) := by
      rw [hs]; push_cast; ring
    rw [e, tent_high t1]
    · ring
    · have : (0 : ℝ) ≤ m / (a + d : ℕ) := by positivity
      linarith
    · have : θ + (m : ℝ) / (a + d : ℕ) ≤ t := by
        rw [ht]
        calc _ ≤ 1 / ((a + d : ℕ) : ℝ) + m / (a + d : ℕ) := by gcongr
          _ = ((m : ℝ) + 1) / (a + d : ℕ) := by ring
          _ ≤ _ := by gcongr
      linarith
  rw [Finset.sum_range_add, Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, sum_affine,
    sum_affine, hs, ht]
  push_cast
  field_simp
  ring

/-- The weighted sum over one window of the lattice. -/
noncomputable def comb (p t : ℝ) (a b : ℕ) (x : ℝ) : ℝ :=
  (1 - p) * ∑ k ∈ Finset.range b, gap p t (x - k / b) + p * ∑ k ∈ Finset.range a, gap p t (x - k / b)

lemma comb_step (c : Consts p t s) {a b : ℕ} (hb : 0 < b) (hs : 1 - t = a / b) (x : ℝ) :
    comb p t a b x = tent t x + comb p t a b (x - 1 / b) := by
  have hb' : (0 : ℝ) < b := by positivity
  have tel : ∀ n : ℕ, ∑ k ∈ Finset.range n, gap p t (x - k / b) =
      ∑ k ∈ Finset.range n, gap p t (x - 1 / b - k / b) + (gap p t x - gap p t (x - n / b)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
        show x - 1 / b - n / b = x - (n + 1 : ℕ) / b by push_cast; ring]
      ring
  rw [comb, comb, tel, tel, div_self hb'.ne', ← hs]
  linear_combination gap_step c x

lemma comb_eq (c : Consts p t s) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (ht : t = d / (a + d : ℕ)) {x : ℝ} (hx : 1 ≤ x) :
    comb p t a (a + d) x = -((a + d : ℕ) * ((1 - t) * t ^ 2 / 2)) := by
  have hb : (0 : ℝ) < (a + d : ℕ) := by positivity
  have hs : 1 - t = a / (a + d : ℕ) := by rw [ht]; field_simp; push_cast; ring
  have hb0 : 0 < a + d := by omega
  have t1 := c.t_lt
  have iter : ∀ x, ∀ n : ℕ, comb p t a (a + d) x =
      ∑ m ∈ Finset.range n, tent t (x - m / (a + d : ℕ)) +
        comb p t a (a + d) (x - n / (a + d : ℕ)) := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, comb_step c hb0 hs, Finset.sum_range_succ,
        show x - (n : ℝ) / (a + d : ℕ) - 1 / (a + d : ℕ) = x - (n + 1 : ℕ) / (a + d : ℕ) by
          push_cast; ring]
      ring
  have base : ∀ x : ℝ, 1 - 1 / (a + d : ℕ) ≤ x → x ≤ 1 →
      comb p t a (a + d) x = -((a + d : ℕ) * ((1 - t) * t ^ 2 / 2)) := by
    intro x hx hx1
    rw [iter x (a + d), div_self hb.ne']
    have z : ∀ k : ℕ, gap p t (x - 1 - k / (a + d : ℕ)) = 0 := fun k =>
      gap_of_nonpos t1 (by have : (0 : ℝ) ≤ k / (a + d : ℕ) := by positivity
                           linarith)
    have z2 : comb p t a (a + d) (x - 1) = 0 := by
      simp only [comb, z, Finset.sum_const_zero, mul_zero, add_zero]
    rw [z2, add_zero, ← sum_tent a d ha hd (θ := x - 1 + 1 / (a + d : ℕ)) (by linarith)
      (by linarith) ht, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm => ?_
    congr 1
    have := Finset.mem_range.1 hm
    rw [show a + d - 1 - m = a + d - (m + 1) by omega, Nat.cast_sub (by omega)]
    field_simp
    push_cast
    ring
  have ind : ∀ n : ℕ, ∀ x : ℝ, 1 - 1 / (a + d : ℕ) ≤ x → x ≤ 1 + n / (a + d : ℕ) →
      comb p t a (a + d) x = -((a + d : ℕ) * ((1 - t) * t ^ 2 / 2)) := by
    intro n
    induction n with
    | zero => intro x h2 h3; exact base x h2 (by simpa using h3)
    | succ n ih =>
      intro x h2 h3
      rcases le_total x 1 with h | h
      · exact base x h2 h
      · rw [comb_step c hb0 hs, tent_of_one_le t1 c.t_pos h, zero_add]
        refine ih _ (by linarith) ?_
        have : ((n + 1 : ℕ) : ℝ) / (a + d : ℕ) = n / (a + d : ℕ) + 1 / (a + d : ℕ) := by
          push_cast; ring
        linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((x - 1) * (a + d : ℕ))
  refine ind n x ?_ ?_
  · have : (0 : ℝ) < 1 / (a + d : ℕ) := by positivity
    linarith
  · have := (le_div_iff₀ hb).2 hn
    linarith

lemma window_rational (c : Consts p t s) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hco : a.Coprime (a + d)) (ht : t = d / (a + d : ℕ))
    (F : Filter ℝ) (M : ℝ) (hF : F.NeBot) (hle : F ≤ atTop)
    (h : ∀ k l : ℕ, Tendsto (fun x => gap p t (x - (k + l * (1 - t)))) F (𝓝 M)) :
    ((1 - p) + p * (1 - t)) * M = -((1 - t) * t ^ 2 / 2) := by
  have hb : (0 : ℝ) < (a + d : ℕ) := by positivity
  have hs : 1 - t = a / (a + d : ℕ) := by rw [ht]; field_simp; push_cast; ring
  set R : ℕ := (a - 1) * (a + d - 1) with hR
  have hsh : ∀ k : ℕ, Tendsto (fun x => gap p t (x - R / (a + d : ℕ) - k / (a + d : ℕ))) F (𝓝 M) := by
    intro k
    obtain ⟨u, v, huv⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le a (a + d) (R + k)
      (by rw [hco.gcd_eq_one]; exact one_dvd _) (by
        rw [hR]; simp only [Nat.pred_eq_sub_one]; omega)
    refine (h v u).congr fun x => ?_
    congr 1
    have : ((R : ℝ) + k) = u * a + v * (a + d : ℕ) := by exact_mod_cast huv.symm
    rw [hs, sub_sub, ← add_div, this]
    field_simp
    ring
  have lim : Tendsto (fun x => comb p t a (a + d) (x - R / (a + d : ℕ))) F
      (𝓝 ((1 - p) * ∑ _k ∈ Finset.range (a + d), M + p * ∑ _k ∈ Finset.range a, M)) :=
    ((tendsto_finsetSum _ fun k _ => hsh k).const_mul _).add
      ((tendsto_finsetSum _ fun k _ => hsh k).const_mul _)
  have ev : (fun x => comb p t a (a + d) (x - R / (a + d : ℕ))) =ᶠ[F]
      fun _ => -((a + d : ℕ) * ((1 - t) * t ^ 2 / 2)) := by
    filter_upwards [hle (eventually_ge_atTop (1 + (R : ℝ) / (a + d : ℕ)))] with x hx
    exact comb_eq c ha hd ht (by linarith)
  have := tendsto_nhds_unique lim (tendsto_const_nhds.congr' ev.symm)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  rw [hs] at this ⊢
  have e : (((1 - p) + p * (a / (a + d : ℕ))) * M) * (a + d : ℕ) =
      -((a / (a + d : ℕ)) * t ^ 2 / 2) * (a + d : ℕ) := by
    rw [show (((1 - p) + p * (a / ((a + d : ℕ) : ℝ))) * M) * (a + d : ℕ) =
      (1 - p) * ((a + d : ℕ) * M) + p * (a / ((a + d : ℕ) : ℝ) * (a + d : ℕ) * M) by ring,
      div_mul_cancel₀ _ hb.ne', this]
    ring
  exact mul_right_cancel₀ hb.ne' e

/-- The limit of `gap`. -/
theorem gap_tendsto (h0 : 0 < p) (h1 : p < 1 / 2) (c : Consts p t s) :
    Tendsto (gap p t) atTop (𝓝 (-((1 - t) * t ^ 2 / 2) * (1 + t ^ 2))) := by
  have t0 := c.t_pos
  have t1 := c.t_lt
  refine tendsto_of_window (s := 1 - t) (B := 2) h0 (by linarith) (fun x => ?_)
    (fun x hx => gap_avg c hx) fun F M hF hle h => ?_
  · rw [abs_le]; constructor
    · linarith [le_gap h0 h1 c x]
    · linarith [gap_nonpos h0 h1 c x]
  have hmu := c.mu_mul
  rw [c.s_eq] at hmu
  have key : ((1 - p) + p * (1 - t)) * M = -((1 - t) * t ^ 2 / 2) := by
    by_cases hirr : Irrational (1 - t)
    · exact window_irrational h0 h1 c hirr F M hF hle h
    · rw [Irrational, not_not] at hirr
      obtain ⟨r, hr⟩ := hirr
      have r0 : 0 < r := by
        have : (0 : ℝ) < r := by rw [hr]; linarith
        exact_mod_cast this
      have r1 : r < 1 := by
        have : (r : ℝ) < 1 := by rw [hr]; linarith
        exact_mod_cast this
      have hn : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_pos.2 r0).le
      have hlt : r.num.natAbs < r.den := by
        have := Rat.num_lt_denom_iff.2 r1
        omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      have hdr : (r : ℝ) = (r.num.natAbs : ℝ) / r.den := by
        have e : ((r.num.natAbs : ℤ) : ℝ) = (r.num : ℝ) := by rw [hn]
        rw [Rat.cast_def, ← e, Int.cast_natCast]
      refine window_rational c (a := r.num.natAbs) (d := d + 1)
        (Int.natAbs_pos.2 (Rat.num_pos.2 r0).ne') (Nat.succ_pos d) ?_ ?_ F M hF hle h
      · rw [← add_assoc, ← hd]; exact r.reduced
      · rw [← add_assoc, ← hd]
        have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
        have : (r.den : ℝ) = r.num.natAbs + (d + 1 : ℕ) := by exact_mod_cast hd
        rw [eq_div_iff hden.ne']
        have h2 : (1 - t) * r.den = r.num.natAbs := by rw [← hr, hdr, div_mul_cancel₀ _ hden.ne']
        linarith
  rw [← key]
  linear_combination -M * hmu

end

end OptimalSwitchingCurveForTwoQueuePolling
