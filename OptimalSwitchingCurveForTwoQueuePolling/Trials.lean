/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import OptimalSwitchingCurveForTwoQueuePolling.Limit
public import OptimalSwitchingCurveForTwoQueuePolling.Value

/-!
# The sums `P` and the renewal functions as means over trials

The events of the model are independent trials: each is an arrival with probability `p` and a
service with probability `q = 1 - p`. Throughout `0 < p < 1/2`. Write `S n` and `A n` for the
numbers of services and arrivals among the first `n` trials, and `C(x) = min(1, max(0, x))`. This
file proves:

* the recursively defined `loss p w i j` is the mean of `∑ n, C(i - S n - w(j + A n))` for each
  curve `w`, and `ren p z x` is the mean of `∑ n, C(x - S n - z A n)` for `0 < z ≤ 1`;
* for `0 ≤ z ≤ z₀` this last mean differs from `x / (q + p z)` by at most `max(1, z₀) / q` when
  `x > 0`, and it vanishes when `x ≤ 0`. For `z = s` the difference converges as `x → ∞`;
* from an initial state with `n` customers, the mean number of events until the system is empty is
  `n / (1 - 2 p)` under every policy, and the probability that it exceeds `m` decays at a geometric
  rate in `m`.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

variable {p : ℝ}

/-! ### The numbers of services and arrivals -/

/-- The pair of the numbers of services and of arrivals among the first `n` events. -/
def counts (ω : ℕ → ℝ × Bool × ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => if (ω n).2.1 = true then ((counts ω n).1, (counts ω n).2 + 1)
      else ((counts ω n).1 + 1, (counts ω n).2)

lemma counts_depends (n : ℕ) : DependsBefore n fun ω => counts ω n := by
  induction n with
  | zero => intro ω ω' _; rfl
  | succ n ih =>
    intro ω ω' h
    have a := ih ω ω' fun k hk => h k (by omega)
    dsimp only at a ⊢
    rw [counts, counts, a, h n (by omega)]

lemma measurable_counts (n : ℕ) : Measurable fun ω => counts ω n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [counts]
    refine Measurable.ite ((by fun_prop : Measurable fun ω : ℕ → ℝ × Bool × ℝ => (ω n).2.1)
      (measurableSet_singleton true)) ?_ ?_
    · exact (measurable_of_countable fun x : ℕ × ℕ => (x.1, x.2 + 1)).comp ih
    · exact (measurable_of_countable fun x : ℕ × ℕ => (x.1 + 1, x.2)).comp ih

/-- The mean of `F` after one more trial. -/
noncomputable def trialOp (p : ℝ) (F : ℕ × ℕ → ℝ≥0∞) (x : ℕ × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal p * F (x.1, x.2 + 1) + ENNReal.ofReal (1 - p) * F (x.1 + 1, x.2)

lemma lintegral_counts (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) : ∀ (F : ℕ × ℕ → ℝ≥0∞) (x : ℕ × ℕ),
    ∫⁻ ω, F (x.1 + (counts ω n).1, x.2 + (counts ω n).2) ∂(pathLaw p) =
      (trialOp p)^[n] F x := by
  have := pathLaw_prob h0 h1
  induction n with
  | zero => intro F x; simp [counts]
  | succ n ih =>
    intro F x
    rw [Function.iterate_succ_apply, ← ih]
    have mA : Measurable fun ω : ℕ → ℝ × Bool × ℝ =>
        F (x.1 + (counts ω n).1, x.2 + (counts ω n).2 + 1) :=
      (measurable_of_countable fun y : ℕ × ℕ => F (x.1 + y.1, x.2 + y.2 + 1)).comp
        (measurable_counts n)
    have mB : Measurable fun ω : ℕ → ℝ × Bool × ℝ =>
        F (x.1 + (counts ω n).1 + 1, x.2 + (counts ω n).2) :=
      (measurable_of_countable fun y : ℕ × ℕ => F (x.1 + y.1 + 1, x.2 + y.2)).comp
        (measurable_counts n)
    have key := lintegral_next h0 h1 n (f := fun ω e => if e.2.1 = true then
        F (x.1 + (counts ω n).1, x.2 + (counts ω n).2 + 1) else
        F (x.1 + (counts ω n).1 + 1, x.2 + (counts ω n).2))
      (Measurable.ite ((by fun_prop : Measurable fun z : (ℕ → ℝ × Bool × ℝ) × (ℝ × Bool × ℝ) =>
        z.2.2.1) (measurableSet_singleton true)) (mA.comp measurable_fst) (mB.comp measurable_fst))
      (fun ω ω' h => by
        have a := counts_depends n ω ω' h
        dsimp only at a
        simp only [a])
    simp only [lintegral_event h0 h1] at key
    refine Eq.trans (lintegral_congr fun ω => ?_) key
    rw [counts]
    split_ifs <;> rfl

/-- The sum over all trials of the means of `F`. -/
noncomputable def trialSum (p : ℝ) (F : ℕ × ℕ → ℝ≥0∞) (x : ℕ × ℕ) : ℝ≥0∞ :=
  ∑' n, (trialOp p)^[n] F x

lemma lintegral_trials (h0 : 0 ≤ p) (h1 : p ≤ 1) (F : ℕ × ℕ → ℝ≥0∞) (x : ℕ × ℕ) :
    ∫⁻ ω, ∑' n, F (x.1 + (counts ω n).1, x.2 + (counts ω n).2) ∂(pathLaw p) =
      trialSum p F x := by
  have m : ∀ n, Measurable fun ω : ℕ → ℝ × Bool × ℝ =>
      F (x.1 + (counts ω n).1, x.2 + (counts ω n).2) := fun n =>
    (measurable_of_countable fun y : ℕ × ℕ => F (x.1 + y.1, x.2 + y.2)).comp (measurable_counts n)
  rw [lintegral_tsum fun n => (m n).aemeasurable]
  exact tsum_congr fun n => lintegral_counts h0 h1 n F x

/-! ### Comparison for the sums over trials -/

lemma trialOp_mono {F G : ℕ × ℕ → ℝ≥0∞} (h : ∀ x, F x ≤ G x) (n : ℕ) :
    ∀ x, (trialOp p)^[n] F x ≤ (trialOp p)^[n] G x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', trialOp, trialOp]
    gcongr <;> exact ih _

lemma trialOp_add (F G : ℕ × ℕ → ℝ≥0∞) (n : ℕ) :
    ∀ x, (trialOp p)^[n] (fun y => F y + G y) x = (trialOp p)^[n] F x + (trialOp p)^[n] G x := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simp only [Function.iterate_succ_apply', trialOp, ih]
    ring

lemma trialSum_partial (F G : ℕ × ℕ → ℝ≥0∞) (N : ℕ) (x : ℕ × ℕ) :
    ∑ n ∈ Finset.range (N + 1), (trialOp p)^[n] F x + (trialOp p)^[N + 1] G x =
      ∑ n ∈ Finset.range N, (trialOp p)^[n] F x +
        (trialOp p)^[N] (fun y => F y + trialOp p G y) x := by
  rw [Finset.sum_range_succ, add_assoc, trialOp_add, Function.iterate_succ_apply]

/-- A function that is at least `F` plus its own mean after one trial bounds the sum of the means
of `F`. -/
lemma trialSum_le {F v : ℕ × ℕ → ℝ≥0∞} (h : ∀ x, F x + trialOp p v x ≤ v x) (x : ℕ × ℕ) :
    trialSum p F x ≤ v x := by
  have key : ∀ N, ∑ n ∈ Finset.range N, (trialOp p)^[n] F x + (trialOp p)^[N] v x ≤ v x := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [trialSum_partial]
      exact (add_le_add le_rfl (trialOp_mono h N x)).trans ih
  exact ENNReal.tsum_le_of_sum_range_le fun N => le_self_add.trans (key N)

lemma trialOp_decay (h0 : 0 < p) (h1 : p < 1 / 2) {C : ℝ≥0∞} {l : ℕ × ℕ → ℝ≥0∞}
    (hl : ∀ x, l x ≤ C * ENNReal.ofReal ((1 / 2) ^ x.1)) (N : ℕ) : ∀ x, (trialOp p)^[N] l x ≤
      ENNReal.ofReal ((1 - p) / 2 + p) ^ N * (C * ENNReal.ofReal ((1 / 2) ^ x.1)) := by
  have hq : 0 < 1 - p := by linarith
  induction N with
  | zero => intro x; simpa using hl x
  | succ N ih =>
    intro x
    rw [Function.iterate_succ_apply', trialOp]
    refine (add_le_add (mul_le_mul_right (ih _) _) (mul_le_mul_right (ih _) _)).trans
      (le_of_eq ?_)
    have e : ENNReal.ofReal ((1 - p) / 2 + p) * ENNReal.ofReal ((1 / 2) ^ x.1) =
        ENNReal.ofReal p * ENNReal.ofReal ((1 / 2) ^ x.1) +
          ENNReal.ofReal (1 - p) * ENNReal.ofReal ((1 / 2) ^ (x.1 + 1)) := by
      rw [← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_mul
        (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    calc _ = ENNReal.ofReal ((1 - p) / 2 + p) ^ N * C *
          (ENNReal.ofReal p * ENNReal.ofReal ((1 / 2) ^ x.1) +
            ENNReal.ofReal (1 - p) * ENNReal.ofReal ((1 / 2) ^ (x.1 + 1))) := by ring
      _ = _ := by rw [← e, pow_succ]; ring

/-- A function that decays with the number of services and is at most `F` plus its own mean after
one trial is a lower bound for the sum of the means of `F`. -/
lemma le_trialSum (h0 : 0 < p) (h1 : p < 1 / 2) {F l : ℕ × ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hl : ∀ x, l x ≤ C * ENNReal.ofReal ((1 / 2) ^ x.1))
    (h : ∀ x, l x ≤ F x + trialOp p l x) (x : ℕ × ℕ) : l x ≤ trialSum p F x := by
  have key : ∀ N, l x ≤ ∑ n ∈ Finset.range N, (trialOp p)^[n] F x + (trialOp p)^[N] l x := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [trialSum_partial]
      exact ih.trans (add_le_add le_rfl (trialOp_mono h N x))
  have lim : Tendsto (fun N => trialSum p F x + ENNReal.ofReal ((1 - p) / 2 + p) ^ N *
      (C * ENNReal.ofReal ((1 / 2) ^ x.1))) atTop (𝓝 (trialSum p F x + 0)) := by
    refine tendsto_const_nhds.add ?_
    have a := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := ENNReal.ofReal ((1 - p) / 2 + p)) (by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith))
    have b := ENNReal.Tendsto.mul_const a
      (Or.inr (ENNReal.mul_ne_top hC (ENNReal.ofReal_ne_top (r := (1 / 2) ^ x.1))))
    rwa [zero_mul] at b
  rw [add_zero] at lim
  exact ge_of_tendsto' lim fun N => (key N).trans
    (add_le_add (ENNReal.sum_le_tsum _) (trialOp_decay h0 h1 hl N x))

/-- A bounded function that vanishes after `N` services decays with the number of services. -/
lemma decay_of_bound {l : ℕ × ℕ → ℝ} {B : ℝ} {N : ℕ} (hB : 0 ≤ B) (h : ∀ x, l x ≤ B)
    (hz : ∀ x : ℕ × ℕ, N ≤ x.1 → l x ≤ 0) (x : ℕ × ℕ) : ENNReal.ofReal (l x) ≤
      ENNReal.ofReal (B * 2 ^ N) * ENNReal.ofReal ((1 / 2) ^ x.1) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases Nat.lt_or_ge x.1 N with hx | hx
  · have a : (1 : ℝ) ≤ 2 ^ N * (1 / 2) ^ x.1 := by
      have : (1 / 2 : ℝ) ^ N ≤ (1 / 2) ^ x.1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hx.le
      calc (1 : ℝ) = 2 ^ N * (1 / 2) ^ N := by rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    rw [mul_assoc]
    exact (h x).trans (le_mul_of_one_le_right hB a)
  · exact (hz x hx).trans (by positivity)

lemma ofReal_step (h0 : 0 < p) (h1 : p < 1 / 2) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : ENNReal.ofReal a + (ENNReal.ofReal p * ENNReal.ofReal b +
      ENNReal.ofReal (1 - p) * ENNReal.ofReal c) = ENNReal.ofReal (a + (p * b + (1 - p) * c)) := by
  have hq : 0 < 1 - p := by linarith
  rw [← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul hq.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add ha (by positivity)]

/-! ### The sums `P` -/

/-- For a curve `w`, the number `loss p w i j` is the mean of the sum over all `n ≥ 0` of
`C(i - S n - w(j + A n))`, where `S n` and `A n` count the services and the arrivals among the
first `n` trials. -/
theorem loss_eq_trials (h0 : 0 < p) (h1 : p < 1 / 2) {w : ℕ → ℝ} (c : IsCurve w) (i j : ℕ) :
    ∫⁻ ω, ∑' n, ENNReal.ofReal (clip ((i : ℝ) - (counts ω n).1 - w (j + (counts ω n).2)))
      ∂(pathLaw p) = ENNReal.ofReal (loss p w i j) := by
  have hq : 0 < 1 - p := by linarith
  let F : ℕ × ℕ → ℝ≥0∞ := fun x => ENNReal.ofReal (clip ((i : ℝ) - x.1 - w (j + x.2)))
  let l : ℕ × ℕ → ℝ := fun x => loss p w (i - x.1) (j + x.2)
  have eq : ∀ x, F x + trialOp p (fun y => ENNReal.ofReal (l y)) x = ENNReal.ofReal (l x) := by
    rintro ⟨k, a⟩
    simp only [F, trialOp, l]
    rw [ofReal_step h0 h1 (clip_nonneg _) (loss_nonneg h0 h1 _ _ _) (loss_nonneg h0 h1 _ _ _)]
    congr 1
    rcases Nat.lt_or_ge k i with hk | hk
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
      rw [show k + m + 1 - k = m + 1 by omega, show k + m + 1 - (k + 1) = m by omega,
        loss_step h0 h1 w m (j + a), show ((k + m + 1 : ℕ) : ℝ) - k = (m + 1 : ℕ) by
          push_cast; ring, ← add_assoc j a 1]
      ring
    · rw [show i - k = 0 by omega, show i - (k + 1) = 0 by omega, clip_of_nonpos]
      · simp [loss]
      · have : (i : ℝ) ≤ k := by exact_mod_cast hk
        linarith [c.nonneg (j + a)]
  have key := lintegral_trials h0.le (by linarith) F (0, 0) (p := p)
  simp only [F, zero_add] at key
  rw [key]
  have e : ENNReal.ofReal (loss p w i j) = ENNReal.ofReal (l (0, 0)) := rfl
  rw [e]
  refine le_antisymm (trialSum_le (fun x => (eq x).le) _)
    (le_trialSum h0 h1 (C := ENNReal.ofReal (i / (1 - p) * 2 ^ i)) ENNReal.ofReal_ne_top
      (decay_of_bound (by positivity) (fun x => ?_) fun x hx => ?_) (fun x => (eq x).ge) _)
  · refine (loss_le h0 h1 w _ _).trans ?_
    gcongr
    exact Nat.sub_le _ _
  · simp [l, show i - x.1 = 0 by omega, loss]

/-! ### The renewal functions -/

/-- The mean of the sum over all `n ≥ 0` of `C(x - S n - z A n)`. -/
noncomputable def trialMean (p z x : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' n, ENNReal.ofReal (clip (x - (counts ω n).1 - z * (counts ω n).2)) ∂(pathLaw p)

lemma trialMean_eq (h0 : 0 < p) (h1 : p < 1 / 2) (z x : ℝ) : trialMean p z x =
    trialSum p (fun y => ENNReal.ofReal (clip (x - y.1 - z * y.2))) (0, 0) := by
  have key := lintegral_trials h0.le (by linarith)
    (fun y => ENNReal.ofReal (clip (x - y.1 - z * y.2))) (0, 0) (p := p)
  simp only [zero_add] at key
  exact key

/-- The function `ren p z` is this mean when `0 < z ≤ 1`. -/
theorem ren_eq_trials (h0 : 0 < p) (h1 : p < 1 / 2) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (x : ℝ) :
    trialMean p z x = ENNReal.ofReal (ren p z x) := by
  have hq : 0 < 1 - p := by linarith
  let l : ℕ × ℕ → ℝ := fun y => ren p z (x - y.1 - z * y.2)
  have eq : ∀ y : ℕ × ℕ, ENNReal.ofReal (clip (x - y.1 - z * y.2)) +
      trialOp p (fun y => ENNReal.ofReal (l y)) y = ENNReal.ofReal (l y) := by
    rintro ⟨k, a⟩
    simp only [trialOp, l]
    rw [ofReal_step h0 h1 (clip_nonneg _) (ren_nonneg h0 h1 hz hz1 _) (ren_nonneg h0 h1 hz hz1 _)]
    congr 1
    rw [ren_step hz hz1 (x - k - z * a)]
    push_cast
    rw [show x - (k + 1) - z * a = x - k - z * a - 1 by ring,
      show x - k - z * (a + 1) = x - k - z * a - z by ring]
    ring
  have e : ENNReal.ofReal (ren p z x) = ENNReal.ofReal (l (0, 0)) := by simp [l]
  rw [trialMean_eq h0 h1, e]
  refine le_antisymm (trialSum_le (fun y => (eq y).le) _)
    (le_trialSum h0 h1 (C := ENNReal.ofReal (⌈x⌉₊ / (1 - p) * 2 ^ ⌈x⌉₊)) ENNReal.ofReal_ne_top
      (decay_of_bound (by positivity) (fun y => ?_) fun y hy => ?_) (fun y => (eq y).ge) _)
  · have a := Nat.le_ceil x
    have b : 0 ≤ (⌈x⌉₊ : ℝ) - (x - y.1 - z * y.2) := by
      have : 0 ≤ z * (y.2 : ℝ) := by positivity
      have : (0 : ℝ) ≤ y.1 := y.1.cast_nonneg
      linarith
    have := ren_le_loss h0 h1 hz hz1
      (w := fun j => z * j + (⌈x⌉₊ - (x - y.1 - z * y.2))) b (fun j => le_rfl) ⌈x⌉₊ 0
    rw [Nat.cast_zero, mul_zero, zero_add, sub_sub_cancel] at this
    exact this.trans (loss_le h0 h1 _ _ _)
  · have a := Nat.le_ceil x
    have : (⌈x⌉₊ : ℝ) ≤ y.1 := by exact_mod_cast hy
    have : 0 ≤ z * (y.2 : ℝ) := by positivity
    exact (ren_of_nonpos hz (by linarith)).le

/-- At the slope `s` this mean equals `x / μ - p s t / (2 μ ^ 2) + o(1)` as `x → ∞`, where
`μ = (1 - p) + p s`. -/
theorem trialMean_tendsto (h0 : 0 < p) (h1 : p < 1 / 2) :
    Tendsto (fun x => (trialMean p (slopeS p) x).toReal - x / ((1 - p) + p * slopeS p)) atTop
      (𝓝 (-(p * slopeS p * rootT p) / (2 * ((1 - p) + p * slopeS p) ^ 2))) := by
  have c := consts h0 h1
  have hs := c.s_pos
  have hμ : 0 < (1 - p) + p * slopeS p := add_pos (by linarith) (mul_pos h0 hs)
  have e1 : 1 / ((1 - p) + p * slopeS p) = 1 + rootT p ^ 2 := by
    rw [div_eq_iff hμ.ne']; linarith [c.mu_mul]
  have e2 : p * (1 / ((1 - p) + p * slopeS p)) = rootT p := by rw [e1]; exact c.load
  have e3 : -(p * slopeS p * rootT p) / (2 * ((1 - p) + p * slopeS p) ^ 2) =
      -((1 - rootT p) * rootT p ^ 2 / 2) * (1 + rootT p ^ 2) := by
    have : -(p * slopeS p * rootT p) / (2 * ((1 - p) + p * slopeS p) ^ 2) =
        -(slopeS p * rootT p / 2) * (p * (1 / ((1 - p) + p * slopeS p))) *
          (1 / ((1 - p) + p * slopeS p)) := by field_simp
    rw [this, e2, e1, c.s_eq]; ring
  rw [e3]
  refine (gap_tendsto h0 h1 c).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [ren_eq_trials h0 h1 hs c.s_lt.le, ENNReal.toReal_ofReal (ren_nonneg h0 h1 hs c.s_lt.le x),
    gap, max_eq_left hx, ← e1, c.s_eq]
  ring

/-- The uniform linear bounds for the renewal functions (Lemma 4 of the written proof). They hold
for all slopes `0 ≤ z ≤ z₀`, with the constant `max(1, z₀) / (1 - p)`. -/
theorem trialMean_bounds (h0 : 0 < p) (h1 : p < 1 / 2) {z z₀ : ℝ} (hz : 0 ≤ z) (hz₀ : z ≤ z₀)
    (x : ℝ) : (x ≤ 0 → trialMean p z x = 0) ∧ (0 < x →
      ENNReal.ofReal (x / ((1 - p) + p * z) - max 1 z₀ / (1 - p)) ≤ trialMean p z x ∧
      trialMean p z x ≤ ENNReal.ofReal (x / ((1 - p) + p * z) + max 1 z₀ / (1 - p))) := by
  have hq : 0 < 1 - p := by linarith
  have hμ : 0 < (1 - p) + p * z := by positivity
  have hμq : 1 - p ≤ (1 - p) + p * z := by nlinarith [mul_nonneg h0.le hz]
  rw [trialMean_eq h0 h1]
  set μ := (1 - p) + p * z with hμd
  refine ⟨fun hx => ?_, fun hx => ⟨?_, ?_⟩⟩
  · refine le_antisymm ?_ zero_le
    refine trialSum_le (v := fun _ => 0) (fun y => ?_) _
    have : 0 ≤ z * (y.2 : ℝ) := by positivity
    have : (0 : ℝ) ≤ y.1 := y.1.cast_nonneg
    rw [clip_of_nonpos (by linarith)]
    simp [trialOp]
  · -- the lower bound `max(0, (x - 1) / μ)`
    let l : ℕ × ℕ → ℝ := fun y => max 0 ((x - y.1 - z * y.2 - 1) / μ)
    have low := le_trialSum h0 h1 (C := ENNReal.ofReal (x / μ * 2 ^ ⌈x⌉₊)) ENNReal.ofReal_ne_top
      (F := fun y => ENNReal.ofReal (clip (x - y.1 - z * y.2)))
      (decay_of_bound (l := l) (B := x / μ) (N := ⌈x⌉₊) (by positivity) (fun y => ?_)
        fun y hy => ?_) (fun y => ?_) (0, 0)
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) low
      have a : 1 / μ ≤ max 1 z₀ / (1 - p) := by
        gcongr
        exact le_max_left _ _
      refine le_trans ?_ (le_max_right _ _)
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      rw [sub_div]
      linarith
    · refine max_le (by positivity) ?_
      have : 0 ≤ z * (y.2 : ℝ) := by positivity
      have : (0 : ℝ) ≤ y.1 := y.1.cast_nonneg
      gcongr
      linarith
    · have a := Nat.le_ceil x
      have : (⌈x⌉₊ : ℝ) ≤ y.1 := by exact_mod_cast hy
      have : 0 ≤ z * (y.2 : ℝ) := by positivity
      exact max_le le_rfl (div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le)
    · obtain ⟨k, a⟩ := y
      simp only [trialOp, l]
      rw [ofReal_step h0 h1 (clip_nonneg _) (le_max_left _ _) (le_max_left _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      set y := x - k - z * a with hy
      rw [show x - k - z * (a + 1) - 1 = y - z - 1 by rw [hy]; ring,
        show x - (k + 1) - z * a - 1 = y - 1 - 1 by rw [hy]; ring]
      have b1 := mul_le_mul_of_nonneg_left (le_max_right 0 ((y - z - 1) / μ)) h0.le
      have b2 := mul_le_mul_of_nonneg_left (le_max_right 0 ((y - 1 - 1) / μ)) hq.le
      have b3 := mul_nonneg h0.le (le_max_left 0 ((y - z - 1) / μ))
      have b4 := mul_nonneg hq.le (le_max_left 0 ((y - 1 - 1) / μ))
      refine max_le (by linarith [clip_nonneg y]) ?_
      rcases le_total y 1 with h | h
      · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le).trans
          (by linarith [clip_nonneg y])
      · rw [clip_of_one_le h]
        have : (y - 1) / μ = 1 + (p * ((y - z - 1) / μ) + (1 - p) * ((y - 1 - 1) / μ)) := by
          field_simp; rw [hμd]; ring
        linarith
  · -- the upper bound `(x + m) / μ` at `x > 0`, with `m = max(1, z)`
    set m := max 1 z with hm
    have m1 : 1 ≤ m := le_max_left _ _
    have m2 : z ≤ m := le_max_right _ _
    let v : ℕ × ℕ → ℝ := fun y => if 0 < x - y.1 - z * y.2 then (x - y.1 - z * y.2 + m) / μ else 0
    have v0 : ∀ y, 0 ≤ v y := fun y => by
      simp only [v]; split_ifs
      · exact div_nonneg (by linarith) hμ.le
      · exact le_rfl
    have up := trialSum_le (p := p) (F := fun y => ENNReal.ofReal (clip (x - y.1 - z * y.2)))
      (v := fun y => ENNReal.ofReal (v y)) (fun y => ?_) (0, 0)
    · refine up.trans (ENNReal.ofReal_le_ofReal ?_)
      have : v (0, 0) = (x + m) / μ := by simp [v, hx]
      rw [this, add_div]
      have : m / μ ≤ max 1 z₀ / (1 - p) := by
        gcongr
        exact max_le_max_left _ hz₀
      linarith
    · obtain ⟨k, a⟩ := y
      simp only [trialOp]
      rw [ofReal_step h0 h1 (clip_nonneg _) (v0 _) (v0 _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [v]
      push_cast
      set y := x - k - z * a with hy
      rw [show x - k - z * (a + 1) = y - z by rw [hy]; ring,
        show x - (k + 1) - z * a = y - 1 by rw [hy]; ring]
      rcases le_or_gt y 0 with h | h
      · have c1 : ¬ 0 < y - z := by linarith
        have c2 : ¬ 0 < y - 1 := by linarith
        simp only [clip_of_nonpos h, c1, c2, not_lt.2 h, ite_false]
        linarith
      · have c1 : (if 0 < y - z then (y - z + m) / μ else 0) ≤ (y - z + m) / μ := by
          split_ifs
          · exact le_rfl
          · exact div_nonneg (by linarith) hμ.le
        have c2 : (if 0 < y - 1 then (y - 1 + m) / μ else 0) ≤ (y - 1 + m) / μ := by
          split_ifs
          · exact le_rfl
          · exact div_nonneg (by linarith) hμ.le
        have d1 := mul_le_mul_of_nonneg_left c1 h0.le
        have d2 := mul_le_mul_of_nonneg_left c2 hq.le
        have d3 := clip_le_one y
        simp only [h, ite_true]
        have : (y + m) / μ = 1 + (p * ((y - z + m) / μ) + (1 - p) * ((y - 1 + m) / μ)) := by
          field_simp; rw [hμd]; ring
        linarith

/-! ### The number of events until the system is empty -/

section emptying
variable (h0 : 0 < p) (h1 : p < 1 / 2) (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀)
include h0 h1 hx

lemma aliveMean_size_step (n : ℕ) :
    aliveMean p π x₀ (fun x => ENNReal.ofReal (size x / (1 - 2 * p))) n =
      aliveMean p π x₀ (fun _ => 1) n +
        aliveMean p π x₀ (fun x => ENNReal.ofReal (size x / (1 - 2 * p))) (n + 1) := by
  classical
  have hh : 0 < 1 - 2 * p := by linarith
  have hq : 0 < 1 - p := by linarith
  rw [aliveMean_succ π x₀ n (by simp [size])]
  have e : ∫⁻ ω, (if Alive π x₀ n ω then
      ENNReal.ofReal (size (stateAfter π x₀ ω (n + 1)) / (1 - 2 * p)) else 0) ∂(pathLaw p) =
      aliveMean p π x₀ (fun x => ENNReal.ofReal p *
        ENNReal.ofReal ((size x + 1 : ℕ) / (1 - 2 * p)) + ENNReal.ofReal (1 - p) *
          ENNReal.ofReal ((size x - 1 : ℕ) / (1 - 2 * p))) n := by
    rw [aliveMean_step h0.le (by linarith)]
    refine lintegral_congr fun ω => ?_
    by_cases hA : Alive π x₀ n ω
    · simp only [hA, ite_true]
      have hs := isState_stateAfter π hx ω n
      have hne := hA n le_rfl
      rw [stateAfter]
      generalize stateAfter π x₀ ω n = x at hs hne
      obtain ⟨i, j, rfl⟩ := (eq_zero_or hs).resolve_left hne
      split_ifs
      · rw [size_arrive _ hs]
      · rw [size_serve, show size (i + 1, j) - 1 = i + j by simp only [size]; omega]
    · simp only [hA, ite_false]
  rw [e, ← aliveMean_add]
  refine aliveMean_congr π hx n fun i j => ?_
  rw [show size (i + 1, j) - 1 = i + j by simp only [size]; omega,
    show size (i + 1, j) + 1 = i + j + 2 by simp only [size]; omega,
    show size (i + 1, j) = i + j + 1 by simp only [size]; omega, ← ENNReal.ofReal_one,
    ofReal_step h0 h1 zero_le_one (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

/-- Under every policy, the probability that the system is not empty at the start or after any of
the first `n` events decays at a geometric rate in `n`. -/
theorem alive_geometric : ∃ a ρ : ℝ, 1 < a ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n,
    pathLaw p {ω | Alive π x₀ n ω} ≤ ENNReal.ofReal (ρ ^ n * a ^ size x₀) := by
  classical
  obtain ⟨a, ha1, _, ha⟩ := exists_base h0 h1
  have a0 : 0 < a := by linarith
  have hq : 0 < 1 - p := by linarith
  refine ⟨a, ((1 - p) + p * a ^ 2) / a, ha1, by positivity, by rwa [div_lt_one a0], fun n => ?_⟩
  have e : pathLaw p {ω | Alive π x₀ n ω} = aliveMean p π x₀ (fun _ => 1) n := by
    rw [aliveMean, ← lintegral_indicator_one (measurableSet_alive π x₀ n)]
    refine lintegral_congr fun ω => ?_
    simp [indicator, mem_ofPred_eq]
  rw [e]
  by_cases hx0 : x₀ = (0, 0)
  · have : aliveMean p π x₀ (fun _ => 1) n = 0 := by
      rw [aliveMean]
      refine (lintegral_congr fun ω => ?_).trans lintegral_zero
      have : ¬ Alive π x₀ n ω := fun h => h 0 (Nat.zero_le n) hx0
      simp only [this, ite_false]
    rw [this]; exact zero_le
  · refine (aliveMean_mono π hx n (g := fun x => ENNReal.ofReal (a ^ size x)) fun i j => ?_).trans
      ((aliveMean_exp h0 h1 ha1 π hx hx0 n).trans (le_of_eq ?_))
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ ha1.le)
    · rw [← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity)]

/-- From an initial state with `n` customers, the mean number of events before the system is empty
is `n / (1 - 2 p)`, under every policy. -/
theorem mean_emptying : ∫⁻ ω, (∑' n, (open scoped Classical in
    if Alive π x₀ n ω then (1 : ℝ≥0∞) else 0)) ∂(pathLaw p) =
      ENNReal.ofReal (size x₀ / (1 - 2 * p)) := by
  classical
  have hh : 0 < 1 - 2 * p := by linarith
  have hq : 0 < 1 - p := by linarith
  rw [lintegral_tsum fun n => (measurable_aliveTerm π x₀ (fun _ => 1) n).aemeasurable]
  change ∑' n, aliveMean p π x₀ (fun _ => 1) n = _
  by_cases hx0 : x₀ = (0, 0)
  · have z : ∀ n, aliveMean p π x₀ (fun _ => 1) n = 0 := fun n => by
      rw [aliveMean]
      refine (lintegral_congr fun ω => ?_).trans lintegral_zero
      have : ¬ Alive π x₀ n ω := fun h => h 0 (Nat.zero_le n) hx0
      simp only [this, ite_false]
    subst hx0
    simp [z, size]
  obtain ⟨a, ha1, _, ha⟩ := exists_base h0 h1
  have a0 : 0 < a := by linarith
  set V : ℕ × ℕ → ℝ≥0∞ := fun x => ENNReal.ofReal (size x / (1 - 2 * p)) with hV
  have part : ∀ N, ∑ n ∈ Finset.range N, aliveMean p π x₀ (fun _ => 1) n + aliveMean p π x₀ V N =
      V x₀ := by
    intro N
    induction N with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, zero_add,
        aliveMean_zero h0.le (by linarith) π hx0]
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc, ← aliveMean_size_step h0 h1 π hx N]
      exact ih
  set lam := ((1 - p) + p * a ^ 2) / a with hl
  have hl0 : 0 ≤ lam := by positivity
  have hl1 : lam < 1 := by rwa [hl, div_lt_one a0]
  set D := 1 / ((a - 1) * (1 - 2 * p)) with hD
  have D0 : 0 ≤ D := by have : 0 < a - 1 := by linarith
                        positivity
  have bound : ∀ N, aliveMean p π x₀ V N ≤ ENNReal.ofReal (D * (lam ^ N * a ^ size x₀)) := by
    intro N
    calc _ ≤ aliveMean p π x₀ (fun x => ENNReal.ofReal D * ENNReal.ofReal (a ^ size x)) N := by
          refine aliveMean_mono π hx N fun i j => ?_
          rw [← ENNReal.ofReal_mul D0]
          refine ENNReal.ofReal_le_ofReal ?_
          generalize size (i + 1, j) = k
          have b := one_add_mul_le_pow (show (-2 : ℝ) ≤ a - 1 by linarith) k
          rw [add_sub_cancel] at b
          have c : 0 < a - 1 := by linarith
          rw [hD, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hh (by positivity)]
          nlinarith
      _ = ENNReal.ofReal D * _ := aliveMean_mul _ _ _ _ _
      _ ≤ ENNReal.ofReal D * (ENNReal.ofReal lam ^ N * ENNReal.ofReal (a ^ size x₀)) :=
          mul_le_mul_right (aliveMean_exp h0 h1 ha1 π hx hx0 N) _
      _ = _ := by
          rw [ENNReal.ofReal_mul D0, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hl0]
  have lim : Tendsto (fun N => ENNReal.ofReal (D * (lam ^ N * a ^ size x₀))) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hl0 hl1).mul_const (a ^ size x₀)).const_mul D
    rw [zero_mul, mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  have tail := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => zero_le) bound
  have := (ENNReal.summable (f := fun n => aliveMean p π x₀ (fun _ => 1) n)).hasSum.tendsto_sum_nat
  have t := this.add tail
  simp only [part, add_zero] at t
  exact (tendsto_nhds_unique t tendsto_const_nhds)

end emptying

end OptimalSwitchingCurveForTwoQueuePolling
