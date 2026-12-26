/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import OptimalSwitchingCurveForTwoQueuePolling.Optimal

/-!
# The number of customers in time, and the excess cost of an arbitrary policy

Throughout `0 < p < 1/2`. The number of customers is a walk with a negative drift away from `0`,
whose law does not depend on the policy. This file proves:

* `lintegral_walk`: the number of customers after `n` events is independent of the time
  `eventTime ω n` at which `n` events have occurred, and its law is given by an operator `walkOp`;
* `moments_bounded`: every moment of the number of customers at time `T` is bounded uniformly in `T`
  and in the policy;
* `mean_converges`: the mean number of customers at time `T` converges as `T → ∞`, and the limit is
  the same for all initial states and all policies;
* `excess_identity`: for every policy, the expected integral of the busy queue up to time `T`
  exceeds `T` times the least average by a boundary term and the mean total excess, over the
  arrivals up to time `T`, of the chosen action over the better one.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

variable {p a : ℝ}

/-! ### The walk -/

/-- The mean of `f` after one step of the walk: up with probability `p`, down with probability
`1 - p`, where a step down from `0` stays at `0`. -/
noncomputable def walkOp (p : ℝ) (f : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal p * f (n + 1) + ENNReal.ofReal (1 - p) * f (n - 1)

lemma weights (h0 : 0 ≤ p) (h1 : p ≤ 1) : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
  rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

lemma walkOp_const (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : ℝ≥0∞) (n : ℕ) :
    (walkOp p)^[n] (fun _ => c) = fun _ => c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext k
    rw [walkOp, ← add_mul, weights h0 h1, one_mul]

lemma walkOp_mono {f g : ℕ → ℝ≥0∞} (h : ∀ k, f k ≤ g k) (n : ℕ) :
    ∀ k, (walkOp p)^[n] f k ≤ (walkOp p)^[n] g k := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', walkOp, walkOp]
    gcongr <;> exact ih _

lemma walkOp_mul (c : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (n : ℕ) :
    ∀ k, (walkOp p)^[n] (fun j => c * f j) k = c * (walkOp p)^[n] f k := by
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    simp only [Function.iterate_succ_apply', walkOp, ih]
    ring

lemma size_next (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀) (ω : ℕ → ℝ × Bool × ℝ) (n : ℕ) :
    size (stateAfter π x₀ ω (n + 1)) = if (ω n).2.1 = true then size (stateAfter π x₀ ω n) + 1
      else size (stateAfter π x₀ ω n) - 1 := by
  have hs := isState_stateAfter π hx ω n
  rw [stateAfter]
  split_ifs
  · exact size_arrive _ hs _
  · rcases size_serve_state hs with h | h
    · rw [h]; rfl
    · omega

lemma lintegral_split (h0 : 0 ≤ p) (h1 : p ≤ 1) (A B : ℝ≥0∞) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ e, (if e.2.1 = true then A else B) * φ e.1 ∂(eventLaw p) =
      (ENNReal.ofReal p * A + ENNReal.ofReal (1 - p) * B) * ∫⁻ x, φ x ∂(expMeasure 1) := by
  have := flagLaw_prob h0 h1
  have m3 : Measurable fun e : Bool × ℝ => if e.1 = true then A else B :=
    (measurable_of_finite fun b : Bool => if b = true then A else B).comp measurable_fst
  have key := lintegral_prod_mul (μ := expMeasure 1)
    (ν := (flagLaw p).prod (volume.restrict (Icc (0 : ℝ) 1))) hφ.aemeasurable m3.aemeasurable
  have flag : ∫⁻ y : Bool × ℝ, (if y.1 = true then A else B)
      ∂((flagLaw p).prod (volume.restrict (Icc (0 : ℝ) 1))) =
      ENNReal.ofReal p * A + ENNReal.ofReal (1 - p) * B := by
    rw [lintegral_prod _ m3.aemeasurable]
    rw [flagLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    simp
  rw [flag, mul_comm (∫⁻ x, φ x ∂(expMeasure 1))] at key
  rw [eventLaw_eq, ← key]
  exact lintegral_congr fun e => mul_comm _ _

/-- The number of customers after `n` events is independent of the time `eventTime ω n` at which `n`
events have occurred, and its law is that of the walk after `n` steps. In particular it does not
depend on the policy. -/
theorem lintegral_walk (h0 : 0 ≤ p) (h1 : p ≤ 1) (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀)
    (n : ℕ) : ∀ (f : ℕ → ℝ≥0∞) {ψ : ℝ → ℝ≥0∞}, Measurable ψ →
    ∫⁻ ω, f (size (stateAfter π x₀ ω n)) * ψ (eventTime ω n) ∂(pathLaw p) =
      (walkOp p)^[n] f (size x₀) * ∫⁻ ω, ψ (eventTime ω n) ∂(pathLaw p) := by
  have := pathLaw_prob h0 h1
  induction n with
  | zero => intro f ψ _; simp [stateAfter, eventTime_zero]
  | succ n ih =>
    intro f ψ hψ
    let ψ' : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ψ (t + x) ∂(expMeasure 1)
    have mψ' : Measurable ψ' :=
      Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ => ψ (z.1 + z.2))
        (hψ.comp (measurable_fst.add measurable_snd))
    have key : ∀ g : ℕ → ℝ≥0∞, ∫⁻ ω, g (size (stateAfter π x₀ ω (n + 1))) *
        ψ (eventTime ω (n + 1)) ∂(pathLaw p) =
        ∫⁻ ω, walkOp p g (size (stateAfter π x₀ ω n)) * ψ' (eventTime ω n) ∂(pathLaw p) := by
      intro g
      have mA : ∀ u : ℕ → ℕ, Measurable fun ω : ℕ → ℝ × Bool × ℝ =>
          g (u (size (stateAfter π x₀ ω n))) := fun u =>
        (measurable_of_countable fun y : ℕ × ℕ => g (u (size y))).comp (measurable_stateAfter π x₀ n)
      have mt := measurable_eventTime n
      have k := lintegral_next h0 h1 n (f := fun ω e => (if e.2.1 = true then
          g (size (stateAfter π x₀ ω n) + 1) else g (size (stateAfter π x₀ ω n) - 1)) *
            ψ (eventTime ω n + e.1))
        (Measurable.mul (Measurable.ite
          ((by fun_prop : Measurable fun z : (ℕ → ℝ × Bool × ℝ) × (ℝ × Bool × ℝ) => z.2.2.1)
            (measurableSet_singleton true)) ((mA fun k => k + 1).comp measurable_fst)
              ((mA fun k => k - 1).comp measurable_fst))
          (hψ.comp ((mt.comp measurable_fst).add (by fun_prop))))
        (fun ω ω' h => by
          have e1 := stateAfter_depends π x₀ n ω ω' h
          have e2 := eventTime_depends n ω ω' h
          dsimp only at e1 e2
          simp only [e1, e2])
      refine Eq.trans (lintegral_congr fun ω => ?_) (k.trans (lintegral_congr fun ω => ?_))
      · rw [size_next π hx, eventTime_succ]
        split_ifs <;> rfl
      · exact lintegral_split h0 h1 _ _ (hψ.comp (measurable_const_add (eventTime ω n)))
    have one := key fun _ => 1
    have w1 := walkOp_const h0 h1 1 1
    simp only [Function.iterate_one] at w1
    simp only [w1, one_mul] at one
    rw [key f, ih (walkOp p f) mψ', Function.iterate_succ_apply, one]

/-! ### The number of customers at a time -/

/-- The indicator that `n` events have occurred at time `T`, where `t` is the time of the last of
them and `x` the gap that follows. -/
noncomputable def during (T t x : ℝ) : ℝ≥0∞ := if t ≤ T ∧ T < t + x then 1 else 0

/-- The probability that exactly `n` events have occurred at time `T`. -/
noncomputable def stay (p T : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, during T (eventTime ω n) (ω n).1 ∂(pathLaw p)

lemma measurable_during (T : ℝ) : Measurable fun z : ℝ × ℝ => during T z.1 z.2 :=
  Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))
    measurable_const measurable_const

lemma lintegral_during (h0 : 0 ≤ p) (h1 : p ≤ 1) (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀)
    (T : ℝ) (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ ω, f (size (stateAfter π x₀ ω n)) * during T (eventTime ω n) (ω n).1 ∂(pathLaw p) =
      (walkOp p)^[n] f (size x₀) * stay p T n := by
  let ψ : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, during T t x ∂(expMeasure 1)
  have mψ : Measurable ψ := Measurable.lintegral_prod_right' (measurable_during T)
  have key : ∀ g : ℕ → ℝ≥0∞, ∫⁻ ω, g (size (stateAfter π x₀ ω n)) *
      during T (eventTime ω n) (ω n).1 ∂(pathLaw p) =
      ∫⁻ ω, g (size (stateAfter π x₀ ω n)) * ψ (eventTime ω n) ∂(pathLaw p) := by
    intro g
    have mA : Measurable fun ω : ℕ → ℝ × Bool × ℝ => g (size (stateAfter π x₀ ω n)) :=
      (measurable_of_countable fun y : ℕ × ℕ => g (size y)).comp (measurable_stateAfter π x₀ n)
    have mt := measurable_eventTime n
    have k := lintegral_next h0 h1 n (f := fun ω e => g (size (stateAfter π x₀ ω n)) *
        during T (eventTime ω n) e.1)
      ((mA.comp measurable_fst).mul ((measurable_during T).comp
        ((mt.comp measurable_fst).prodMk (by fun_prop))))
      (fun ω ω' h => by
        have e1 := stateAfter_depends π x₀ n ω ω' h
        have e2 := eventTime_depends n ω ω' h
        dsimp only at e1 e2
        simp only [e1, e2])
    refine k.trans (lintegral_congr fun ω => ?_)
    have s := lintegral_split h0 h1 (g (size (stateAfter π x₀ ω n)))
      (g (size (stateAfter π x₀ ω n))) (φ := fun x => during T (eventTime ω n) x)
      ((measurable_during T).comp (measurable_const.prodMk measurable_id))
    rw [← add_mul, weights h0 h1, one_mul] at s
    simpa only [ite_self] using s
  have one := key fun _ => 1
  simp only [one_mul] at one
  rw [key f, lintegral_walk h0 h1 π hx n f mψ, stay, one]

/-- The mean of a function of the number of customers at time `T`, as a mixture over the number of
events. -/
lemma lintegral_size (h0 : 0 ≤ p) (h1 : p ≤ 1) (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀)
    {T : ℝ} (hT : 0 ≤ T) (f : ℕ → ℝ≥0∞) :
    ∫⁻ ω, f (size (stateAt π x₀ ω T)) ∂(pathLaw p) =
      ∑' n, (walkOp p)^[n] f (size x₀) * stay p T n := by
  have e : ∀ᵐ ω ∂(pathLaw p), f (size (stateAt π x₀ ω T)) =
      ∑' n, f (size (stateAfter π x₀ ω n)) * during T (eventTime ω n) (ω n).1 := by
    filter_upwards [ae_good h0 h1] with ω hω
    obtain ⟨m, hm⟩ := hω.exists_interval hT
    rw [tsum_eq_single m]
    · have : during T (eventTime ω m) (ω m).1 = 1 := by
        rw [eventTime_succ] at hm
        simp only [during, hm.1, hm.2, and_self, ite_true]
      rw [this, mul_one, hω.stateAt_eq π x₀ hm]
    · intro n hn
      have : during T (eventTime ω n) (ω n).1 = 0 := by
        rw [during, ite_eq_right_iff]
        intro h
        rw [← eventTime_succ] at h
        exact absurd ((hω.eventCount_eq h).symm.trans (hω.eventCount_eq hm)) hn
      rw [this, mul_zero]
  have m : ∀ n, Measurable fun ω : ℕ → ℝ × Bool × ℝ =>
      f (size (stateAfter π x₀ ω n)) * during T (eventTime ω n) (ω n).1 := fun n =>
    ((measurable_of_countable fun y : ℕ × ℕ => f (size y)).comp (measurable_stateAfter π x₀ n)).mul
      ((measurable_during T).comp ((measurable_eventTime n).prodMk (by fun_prop)))
  rw [lintegral_congr_ae e, lintegral_tsum fun n => (m n).aemeasurable]
  exact tsum_congr fun n => lintegral_during h0 h1 π hx T n f

lemma tsum_stay (h0 : 0 ≤ p) (h1 : p ≤ 1) {T : ℝ} (hT : 0 ≤ T) : ∑' n, stay p T n = 1 := by
  have := pathLaw_prob h0 h1
  have key := lintegral_size h0 h1 (greedy fun _ => 0) (x₀ := (0, 0)) (fun _ => rfl) hT fun _ => 1
  simp only [walkOp_const h0 h1, one_mul, lintegral_const, measure_univ] at key
  exact key.symm

lemma stay_tendsto (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    Tendsto (fun T => stay p T n) atTop (𝓝 0) := by
  have := pathLaw_prob h0 h1
  have key := tendsto_lintegral_filter_of_dominated_convergence (μ := pathLaw p) (l := atTop)
    (F := fun (T : ℝ) ω => during T (eventTime ω n) (ω n).1) (f := fun _ => 0) (fun _ => 1)
    (Eventually.of_forall fun T => (measurable_during T).comp
      ((measurable_eventTime n).prodMk (by fun_prop)))
    (Eventually.of_forall fun T => Eventually.of_forall fun ω => by
      simp only [during]; split_ifs <;> simp)
    (by simp) (Eventually.of_forall fun ω => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (eventTime ω n + (ω n).1)] with T hT
      have : ¬ (eventTime ω n ≤ T ∧ T < eventTime ω n + (ω n).1) := fun h => not_lt.2 hT h.2
      simp only [during, this, ite_false])
  rwa [lintegral_zero] at key

/-- Averages of a convergent bounded sequence, with weights that escape to infinity, converge to the
same limit. -/
lemma tendsto_mixture {c : ℕ → ℝ≥0∞} {L M : ℝ≥0∞} (hM : M ≠ ⊤) (hL : L ≠ ⊤) (hc : ∀ n, c n ≤ M)
    (lim : Tendsto c atTop (𝓝 L)) {w : ℝ → ℕ → ℝ≥0∞} (hw : ∀ T, 0 ≤ T → ∑' n, w T n = 1)
    (hz : ∀ n, Tendsto (fun T => w T n) atTop (𝓝 0)) :
    Tendsto (fun T => ∑' n, c n * w T n) atTop (𝓝 L) := by
  rw [ENNReal.tendsto_nhds hL]
  intro ε hε
  have hδ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds hL).1 lim (ε / 2) hδ)
  have s0 : Tendsto (fun T => (M + L) * ∑ n ∈ Finset.range m, w T n) atTop (𝓝 0) := by
    have a : Tendsto (fun T => ∑ n ∈ Finset.range m, w T n) atTop
        (𝓝 (∑ n ∈ Finset.range m, (0 : ℝ≥0∞))) := tendsto_finsetSum _ fun n _ => hz n
    rw [Finset.sum_const_zero] at a
    have b := ENNReal.Tendsto.const_mul (a := M + L) a (Or.inr (ENNReal.add_ne_top.2 ⟨hM, hL⟩))
    rwa [mul_zero] at b
  have ev := (ENNReal.tendsto_nhds_zero.1 s0) (ε / 2) hδ
  filter_upwards [ev, eventually_ge_atTop 0] with T hT hT0
  have ind : ∀ d : ℝ≥0∞, ∑' n, (if n ∈ Finset.range m then d else 0) * w T n =
      d * ∑ n ∈ Finset.range m, w T n := by
    intro d
    rw [tsum_eq_sum (s := Finset.range m) (fun n hn => by simp only [hn, ite_false, zero_mul]),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn => by simp only [hn, ite_true]
  have bM : M * ∑ n ∈ Finset.range m, w T n ≤ ε / 2 :=
    (mul_le_mul_left le_self_add _).trans hT
  have bL : L * ∑ n ∈ Finset.range m, w T n ≤ ε / 2 :=
    (mul_le_mul_left le_add_self _).trans hT
  constructor
  · rw [tsub_le_iff_right]
    have pt : ∀ n, L ≤ c n + ε / 2 + (if n ∈ Finset.range m then L else 0) := by
      intro n
      by_cases hn : n ∈ Finset.range m
      · simp only [hn, ite_true]; exact le_add_self
      · have := (hm n (by simpa using hn)).1
        rw [tsub_le_iff_right] at this
        simpa only [hn, ite_false, add_zero] using this
    calc L = ∑' n, L * w T n := by rw [ENNReal.tsum_mul_left, hw T hT0, mul_one]
      _ ≤ ∑' n, (c n * w T n + ε / 2 * w T n +
          (if n ∈ Finset.range m then L else 0) * w T n) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [← add_mul, ← add_mul]
        exact mul_le_mul_left (pt n) _
      _ = ∑' n, c n * w T n + ε / 2 + L * ∑ n ∈ Finset.range m, w T n := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, hw T hT0, mul_one, ind]
      _ ≤ ∑' n, c n * w T n + ε / 2 + ε / 2 := add_le_add le_rfl bL
      _ = _ := by rw [add_assoc, ENNReal.add_halves]
  · have pt : ∀ n, c n ≤ L + ε / 2 + (if n ∈ Finset.range m then M else 0) := by
      intro n
      by_cases hn : n ∈ Finset.range m
      · simp only [hn, ite_true]; exact (hc n).trans le_add_self
      · have := (hm n (by simpa using hn)).2
        simpa only [hn, ite_false, add_zero] using this
    calc _ = ∑' n, c n * w T n := rfl
      _ ≤ ∑' n, (L * w T n + ε / 2 * w T n +
          (if n ∈ Finset.range m then M else 0) * w T n) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [← add_mul, ← add_mul]
        exact mul_le_mul_left (pt n) _
      _ = L + ε / 2 + M * ∑ n ∈ Finset.range m, w T n := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          hw T hT0, mul_one, mul_one, ind]
      _ ≤ L + ε / 2 + ε / 2 := add_le_add le_rfl bM
      _ = _ := by rw [add_assoc, ENNReal.add_halves]

/-! ### Bounds for the walk -/

/-- The factor by which the mean of `a ^ n` shrinks in one step away from `0`. -/
noncomputable def shrink (p a : ℝ) : ℝ := ((1 - p) + p * a ^ 2) / a

section bounds
variable (h0 : 0 < p) (h1 : p < 1 / 2) (B : Base p a)
include h0 h1 B

lemma shrink_mem : 0 < shrink p a ∧ shrink p a < 1 := by
  have a0 : 0 < a := by linarith [B.one_lt]
  have hq : 0 < 1 - p := by linarith
  exact ⟨by rw [shrink]; positivity, by rw [shrink, div_lt_one a0]; exact B.drift_neg⟩

lemma shrink_step (k : ℕ) : p * a ^ (k + 2) + (1 - p) * a ^ k = shrink p a * a ^ (k + 1) := by
  have a0 : a ≠ 0 := by linarith [B.one_lt]
  rw [shrink]
  field_simp
  ring

/-- The walk keeps the mean of `a ^ n` bounded. -/
lemma walk_exp (n : ℕ) : ∀ k, (walkOp p)^[n] (fun j => ENNReal.ofReal (a ^ j)) k ≤
    ENNReal.ofReal (shrink p a ^ n * a ^ k + ∑ m ∈ Finset.range n, shrink p a ^ m) := by
  have a1 := B.one_lt
  have hq : 0 < 1 - p := by linarith
  obtain ⟨r0, _⟩ := shrink_mem h0 h1 B
  induction n with
  | zero => intro k; simp
  | succ n ih =>
    intro k
    set r := shrink p a with hr
    have S0 : 0 ≤ ∑ m ∈ Finset.range n, r ^ m := Finset.sum_nonneg fun m _ => pow_nonneg r0.le m
    have a0 : 0 < a := by linarith
    rw [Function.iterate_succ_apply', walkOp]
    refine (add_le_add (mul_le_mul_right (ih _) _) (mul_le_mul_right (ih _) _)).trans ?_
    rw [← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul hq.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_range_succ]
    have st : p * a ^ (k + 1) + (1 - p) * a ^ (k - 1) ≤ r * a ^ k + 1 := by
      rcases k with _ | k
      · have e : r = (1 - p) / a + p * a := by rw [hr, shrink]; field_simp
        have : 0 < (1 - p) / a := by positivity
        simp only [zero_add, pow_one, zero_tsub, pow_zero, mul_one]
        linarith
      · have := shrink_step h0 h1 B k
        rw [Nat.add_sub_cancel]
        linarith
    have := mul_le_mul_of_nonneg_left st (pow_nonneg r0.le n)
    rw [pow_succ r n]
    nlinarith

lemma geom_le (n : ℕ) : ∑ m ∈ Finset.range n, shrink p a ^ m ≤ 1 / (1 - shrink p a) := by
  obtain ⟨r0, r1⟩ := shrink_mem h0 h1 B
  rw [one_div, ← tsum_geometric_of_lt_one r0.le r1]
  exact (summable_geometric_of_lt_one r0.le r1).sum_le_tsum _ fun m _ => pow_nonneg r0.le m

/-- Let `1 < a < 2` with `(1 - p) + p a ^ 2 < a`, as in `Base p a`. If `f k ≤ C a ^ k` for all `k`,
then from each starting position the means of `f` along the walk are bounded, uniformly in the
number of steps. -/
lemma walk_bound {f : ℕ → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ k, f k ≤ ENNReal.ofReal (C * a ^ k)) (n k : ℕ) :
    (walkOp p)^[n] f k ≤ ENNReal.ofReal (C * (a ^ k + 1 / (1 - shrink p a))) := by
  obtain ⟨r0, r1⟩ := shrink_mem h0 h1 B
  have a0 : 0 < a := by linarith [B.one_lt]
  calc _ ≤ (walkOp p)^[n] (fun j => ENNReal.ofReal C * ENNReal.ofReal (a ^ j)) k :=
        walkOp_mono (fun j => (hf j).trans_eq (ENNReal.ofReal_mul hC)) n k
    _ = ENNReal.ofReal C * _ := walkOp_mul _ _ n k
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (a ^ k + 1 / (1 - shrink p a)) := by
        refine mul_le_mul_right ((walk_exp h0 h1 B n k).trans (ENNReal.ofReal_le_ofReal ?_)) _
        refine add_le_add ?_ (geom_le h0 h1 B n)
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ r0.le r1.le)
    _ = _ := (ENNReal.ofReal_mul hC).symm

end bounds

lemma walk_monotone {f : ℕ → ℝ≥0∞} (hf : Monotone f) (n : ℕ) : Monotone ((walkOp p)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro j k hjk
    rw [Function.iterate_succ_apply', walkOp, walkOp]
    gcongr
    · exact ih (by omega)
    · exact ih (by omega)

/-- From `0` the means of a nondecreasing function increase along the walk. -/
lemma walk_zero_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℕ → ℝ≥0∞} (hf : Monotone f) :
    Monotone fun n => (walkOp p)^[n] f 0 := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [Function.iterate_succ_apply', walkOp]
  calc _ = (ENNReal.ofReal p + ENNReal.ofReal (1 - p)) * (walkOp p)^[n] f 0 := by
        rw [weights h0 h1, one_mul]
    _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_right (walk_monotone hf n (Nat.zero_le _)) _) le_rfl

/-- The influence of the initial position on the mean decays at a geometric rate. -/
lemma walk_increment (h0 : 0 < p) (h1 : p < 1 / 2) (B : Base p a) (n : ℕ) :
    ∀ k, (walkOp p)^[n] (fun j => (j : ℝ≥0∞)) (k + 1) ≤
      (walkOp p)^[n] (fun j => (j : ℝ≥0∞)) k + ENNReal.ofReal (shrink p a ^ n * a ^ (k + 1)) := by
  have a1 := B.one_lt
  have hq : 0 < 1 - p := by linarith
  have a0 : 0 < a := by linarith
  obtain ⟨r0, _⟩ := shrink_mem h0 h1 B
  induction n with
  | zero =>
    intro k
    simp only [Function.iterate_zero, id, pow_zero, one_mul]
    push_cast
    refine add_le_add le_rfl ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ a1.le)
  | succ n ih =>
    intro k
    simp only [Function.iterate_succ_apply', walkOp]
    set G := (walkOp p)^[n] fun j => (j : ℝ≥0∞) with hG
    set r := shrink p a with hr
    have up := mul_le_mul_right (ih (k + 1)) (ENNReal.ofReal p)
    have down : ENNReal.ofReal (1 - p) * G k ≤ ENNReal.ofReal (1 - p) * G (k - 1) +
        ENNReal.ofReal (1 - p) * ENNReal.ofReal (r ^ n * a ^ k) := by
      rcases k with _ | k
      · exact le_self_add
      · rw [← mul_add]; exact mul_le_mul_right (ih k) _
    rw [Nat.add_sub_cancel]
    refine (add_le_add up down).trans (le_of_eq ?_)
    have e : ENNReal.ofReal (r ^ (n + 1) * a ^ (k + 1)) =
        ENNReal.ofReal p * ENNReal.ofReal (r ^ n * a ^ (k + 1 + 1)) +
          ENNReal.ofReal (1 - p) * ENNReal.ofReal (r ^ n * a ^ k) := by
      rw [← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul hq.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [pow_succ, mul_assoc, ← shrink_step h0 h1 B k]
      ring
    rw [e, mul_add]
    ring

/-! ### Moments, and convergence of the mean -/

lemma endMean_eq (h0 : 0 ≤ p) (h1 : p ≤ 1) (B : Base p a) (π : Policy) {x₀ : ℕ × ℕ}
    {T : ℝ} (hT : 0 ≤ T) {F : ℕ × ℕ → ℝ} (hF : Grows a F) (h : ∀ x, 0 ≤ F x) :
    endMean p π x₀ T F = (∫⁻ ω, ENNReal.ofReal (F (stateAt π x₀ ω T)) ∂(pathLaw p)).toReal := by
  obtain ⟨C, hC, b⟩ := hF
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => h _)
    (end_integrable h0 h1 B.one_lt.le B.lt_two hC b π x₀ hT).1

/-- Every moment of the number of customers at time `T` is bounded, uniformly in `T` and in the
policy. -/
theorem moments_bounded (h0 : 0 < p) (h1 : p < 1 / 2) {x₀ : ℕ × ℕ} (hx : IsState x₀) (k : ℕ) :
    ∃ M : ℝ, ∀ (π : Policy) (T : ℝ), 0 ≤ T →
      endMean p π x₀ T (fun x => (size x : ℝ) ^ k) ≤ M := by
  obtain ⟨a, B⟩ := exists_base' h0 h1
  have g : Grows a fun x => (size x : ℝ) ^ k :=
    Grows.of_poly B.one_lt (C := 1) (k := k) zero_le_one fun x => by
      rw [abs_of_nonneg (by positivity), one_mul]
      gcongr
      linarith
  obtain ⟨C, hC, b⟩ := id g
  obtain ⟨r0, r1⟩ := shrink_mem h0 h1 B
  have a0 : 0 < a := by linarith [B.one_lt]
  have M0 : 0 ≤ C * (a ^ size x₀ + 1 / (1 - shrink p a)) := by
    have : 0 < 1 - shrink p a := by linarith
    positivity
  refine ⟨C * (a ^ size x₀ + 1 / (1 - shrink p a)), fun π T hT => ?_⟩
  rw [endMean_eq h0.le (by linarith) B π hT g fun x => by positivity]
  refine ENNReal.toReal_le_of_le_ofReal M0 ?_
  have e := lintegral_size h0.le (by linarith) π hx hT fun n => ENNReal.ofReal ((n : ℝ) ^ k)
  refine e.trans_le ?_
  calc _ ≤ ∑' n, ENNReal.ofReal (C * (a ^ size x₀ + 1 / (1 - shrink p a))) * stay p T n := by
        refine ENNReal.tsum_le_tsum fun n => mul_le_mul_left (walk_bound h0 h1 B hC (fun j => ?_) n _) _
        have := (le_abs_self _).trans (b (j, 0))
        exact ENNReal.ofReal_le_ofReal (by simpa only [size, add_zero] using this)
    _ = _ := by rw [ENNReal.tsum_mul_left, tsum_stay h0.le (by linarith) hT, mul_one]

/-- The mean number of customers at time `T` converges as `T → ∞`. The limit is the same for all
initial states and all policies. -/
theorem mean_converges (h0 : 0 < p) (h1 : p < 1 / 2) :
    ∃ ℓ : ℝ, ∀ (x₀ : ℕ × ℕ), IsState x₀ → ∀ π : Policy,
      Tendsto (fun T => endMean p π x₀ T (fun x => (size x : ℝ))) atTop (𝓝 ℓ) := by
  obtain ⟨a, B⟩ := exists_base' h0 h1
  have g := grows_size B
  obtain ⟨C, hC, b⟩ := id g
  obtain ⟨r0, r1⟩ := shrink_mem h0 h1 B
  have a0 : 0 < a := by linarith [B.one_lt]
  let f : ℕ → ℝ≥0∞ := fun j => (j : ℝ≥0∞)
  have hf : ∀ j, f j ≤ ENNReal.ofReal (C * a ^ j) := fun j => by
    have := (le_abs_self _).trans (b (j, 0))
    simp only [f]
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by simpa only [size, add_zero] using this)
  have mf : Monotone f := fun i j hij => by simp only [f]; exact_mod_cast hij
  have bd := walk_bound h0 h1 B hC hf
  set L := ⨆ n, (walkOp p)^[n] f 0 with hL
  have L0 : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun n => bd n 0)
  have lim0 : Tendsto (fun n => (walkOp p)^[n] f 0) atTop (𝓝 L) :=
    tendsto_atTop_iSup (walk_zero_mono h0.le (by linarith) mf)
  -- the same limit from every initial position
  have lim : ∀ k, Tendsto (fun n => (walkOp p)^[n] f k) atTop (𝓝 L) := by
    intro k
    induction k with
    | zero => exact lim0
    | succ k ih =>
      have e0 : Tendsto (fun n => ENNReal.ofReal (shrink p a ^ n * a ^ (k + 1))) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).mul_const (a ^ (k + 1))
        rw [zero_mul] at this
        simpa using ENNReal.tendsto_ofReal this
      have up := ih.add e0
      rw [add_zero] at up
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le ih up
        (fun n => walk_monotone mf n (Nat.le_succ k)) fun n => walk_increment h0 h1 B n k
  refine ⟨L.toReal, fun x₀ hx π => ?_⟩
  have mix := tendsto_mixture (M := ENNReal.ofReal (C * (a ^ size x₀ + 1 / (1 - shrink p a))))
    ENNReal.ofReal_ne_top L0 (fun n => bd n (size x₀)) (lim (size x₀)) (w := stay p)
    (fun T hT => tsum_stay h0.le (by linarith) hT) (stay_tendsto h0.le (by linarith))
  refine ((ENNReal.tendsto_toReal L0).comp mix).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [endMean_eq h0.le (by linarith) B π hT g fun x => Nat.cast_nonneg _]
  simp only [ENNReal.ofReal_natCast]
  exact congrArg ENNReal.toReal (lintegral_size h0.le (by linarith) π hx hT f).symm

/-! ### The excess of an arbitrary policy -/

/-- The excess of the action that a policy takes at event `n` over the better action, as measured by
`F`, if the event is an arrival at or before time `T`. It is zero otherwise. -/
noncomputable def arrivalExcess (F : ℕ × ℕ → ℝ) (π : Policy) (x₀ : ℕ × ℕ) (T : ℝ)
    (ω : ℕ → ℝ × Bool × ℝ) (n : ℕ) : ℝ :=
  if (ω n).2.1 = true ∧ eventTime ω (n + 1) ≤ T then
    F (arrive (stateAfter π x₀ ω n) (π.act n x₀ (stateAfter π x₀ ω n) fun k => ω k)) -
      min (F (arrive (stateAfter π x₀ ω n) true)) (F (arrive (stateAfter π x₀ ω n) false))
  else 0

lemma arrivalExcess_nonneg (F : ℕ × ℕ → ℝ) (π : Policy) (x₀ : ℕ × ℕ) (T : ℝ)
    (ω : ℕ → ℝ × Bool × ℝ) (n : ℕ) : 0 ≤ arrivalExcess F π x₀ T ω n := by
  rw [arrivalExcess]
  split_ifs
  · cases π.act n x₀ (stateAfter π x₀ ω n) fun k => ω k
    · exact sub_nonneg.2 (min_le_right _ _)
    · exact sub_nonneg.2 (min_le_left _ _)
  · exact le_rfl

/-- The drift identity for an arbitrary policy: the drift inequality `drift_min_le` with its
remainder, which is the mean total excess over the arrivals up to time `T`. -/
theorem drift_excess (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 1 ≤ a) (ha2 : a < 2) {F : ℕ × ℕ → ℝ}
    (hF : Grows a F) (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀) {T : ℝ} (hT : 0 ≤ T) :
    HasSum (fun n => ∫ ω, arrivalExcess F π x₀ T ω n ∂(pathLaw p))
      (endMean p π x₀ T F - F x₀ - pathMean p π x₀ T (drift p (minRule F) F)) := by
  have := markLaw_prob h0 h1
  have := pathLaw_prob h0 h1
  have a0 : 0 ≤ a := by linarith
  obtain ⟨C, hC, h⟩ := hF
  obtain ⟨D, hD, k⟩ := drift_grows h0 h1 ha (minRule_mem F) ⟨C, hC, h⟩
  let Ψ : ℕ × ℕ → Bool × ℝ → ℝ := fun x e =>
    if e.1 = true then min (F (arrive x true)) (F (arrive x false)) else F (serve x)
  have mΨ : ∀ x, Measurable (Ψ x) := fun x =>
    Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const measurable_const
  have bΨ : ∀ x e, |Ψ x e| ≤ (C + D) * a ^ (size x + 1) := by
    intro x e
    have m : C * a ^ (size x + 1) ≤ (C + D) * a ^ (size x + 1) := by gcongr; linarith
    have q : ∀ b, |F (arrive x b)| ≤ C * a ^ (size x + 1) := fun b => (h _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (size_arrive_le _ _)) hC)
    refine le_trans ?_ m
    simp only [Ψ]
    split_ifs
    · rcases min_choice (F (arrive x true)) (F (arrive x false)) with e | e <;> rw [e]
      · exact q true
      · exact q false
    · exact (h _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ha ((size_serve_le _).trans (Nat.le_succ _))) hC)
  have hF' : ∀ x, |F x| ≤ (C + D) * a ^ size x := fun x => (h x).trans (by gcongr; linarith)
  have hG' : ∀ x, |drift p (minRule F) F x| ≤ (C + D) * a ^ size x :=
    fun x => (k x).trans (by gcongr; linarith)
  have CD : 0 ≤ C + D := by positivity
  have mean : ∀ x, IsState x → ∫ e, Ψ x e ∂(markLaw p) = F x + drift p (minRule F) F x := by
    intro x _
    rw [mark_mean h0 h1 (Integrable.of_bound (mΨ x).aestronglyMeasurable _
      (Eventually.of_forall fun e => bΨ x e)), drift_minRule]
    simp only [Ψ, ite_true, Bool.false_eq_true, ite_false, integral_const, smul_eq_mul,
      measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul]
    ring
  obtain ⟨iF, iE, sF⟩ := jump_integrable h0 h1 ha ha2 CD hF' π x₀ hT
  obtain ⟨_, _, _, sG⟩ := path_integrable h0 h1 ha ha2 CD hG' π x₀ hT
  have key := sF.sub sG
  have iF2 : Integrable (fun ω => F (stateAt π x₀ ω T)) (pathLaw p) :=
    end_integrable h0 h1 ha ha2 CD hF' π x₀ hT
  rw [integral_sub iF2 (integrable_const _), integral_const, probReal_univ, one_smul] at key
  refine Eq.mpr (congrArg (fun f => HasSum f _) (funext fun n => ?_)) key
  obtain ⟨i, e⟩ := step_balance_eq h0 h1 ha ha2 CD hF' hG' mΨ bΨ π hx mean hT n
  rw [e, ← integral_sub (iF n) i]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [arrivalExcess, Ψ, stateAfter]
  by_cases c1 : (ω n).2.1 = true <;> by_cases c2 : eventTime ω (n + 1) ≤ T <;>
    simp only [c1, c2, true_and, false_and, and_false, ite_true, ite_false, mul_one, one_mul,
      mul_zero, zero_mul, Bool.false_eq_true, sub_self]
  ring

/-- The excess identity in the proof of Lemma 6 of the written proof, for an arbitrary policy. The
function `rel p` is `ω(i, j) = v(i, j) - γ (i + j) / h` and `leastAvg p` is `γ`. The mean total
excess of the chosen actions, over the arrivals up to time `T`, equals
`E ω(X_T) - ω(x₀) + E ∫_0^T (i_u - γ) du`. -/
theorem excess_identity (h0 : 0 < p) (h1 : p < 1 / 2) (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀)
    {T : ℝ} (hT : 0 ≤ T) :
    HasSum (fun n => ∫ ω, arrivalExcess (val p) π x₀ T ω n ∂(pathLaw p))
      (endMean p π x₀ T (rel p) - rel p x₀ +
        (pathMean p π x₀ T (fun x => (x.1 : ℝ)) - leastAvg p * T)) := by
  obtain ⟨a, B⟩ := exists_base' h0 h1
  have ha := B.one_lt.le
  have gr := rel_grows h0 h1 B
  have g1 := Grows.const ha (1 : ℝ)
  have gb := grows_busy B
  have key := drift_excess h0.le (by linarith) ha B.lt_two gr π hx hT
  have shift : ∀ x, IsState x → ∀ b, rel p (arrive x b) =
      val p (arrive x b) - leastAvg p / (1 - 2 * p) * (size x + 1 : ℕ) := fun x hs b => by
    rw [rel, size_arrive x hs b]
  have mins : ∀ x, IsState x → min (rel p (arrive x true)) (rel p (arrive x false)) =
      best p x - leastAvg p / (1 - 2 * p) * (size x + 1 : ℕ) := fun x hs => by
    rw [shift x hs, shift x hs, min_sub_sub_right, best]
  have d : pathMean p π x₀ T (drift p (minRule (rel p)) (rel p)) =
      leastAvg p * T - pathMean p π x₀ T (fun x => (x.1 : ℝ)) := by
    have c := pathMean_congr h0.le (by linarith) ha B.lt_two π hT hx
      (drift_grows h0.le (by linarith) ha (minRule_mem (rel p)) gr) (g1.lin gb (leastAvg p) (-1))
      fun x hs => by
        have := rel_drift h0 h1 hs (best p x)
        rw [drift_minRule, mins x hs]
        linarith
    rw [c, pathMean_lin h0.le (by linarith) ha B.lt_two π hT g1 gb,
      pathMean_const h0.le (by linarith) π]
    ring
  rw [d] at key
  have e : endMean p π x₀ T (rel p) - rel p x₀ + (pathMean p π x₀ T (fun x => (x.1 : ℝ)) -
      leastAvg p * T) = endMean p π x₀ T (rel p) - rel p x₀ -
        (leastAvg p * T - pathMean p π x₀ T (fun x => (x.1 : ℝ))) := by ring
  rw [e]
  refine Eq.mpr (congrArg (fun f => HasSum f _) (funext fun n => ?_)) key
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have hs := isState_stateAfter π hx ω n
  simp only [arrivalExcess]
  split_ifs
  · rw [mins _ hs, shift _ hs, best]; ring
  · rfl

end OptimalSwitchingCurveForTwoQueuePolling
