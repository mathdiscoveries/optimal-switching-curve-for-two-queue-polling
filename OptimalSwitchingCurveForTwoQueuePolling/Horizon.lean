/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Dynkin
public import OptimalSwitchingCurveForTwoQueuePolling.Iterate

/-!
# Stopping at a finite number of events

Section 12 starts the Bellman recursion at zero. We verify it against arbitrary
history-dependent policies and estimate the remainder uniformly on a load interval.
-/

@[expose] public section
namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

/-- Expected busy count up to emptying or the next n events, optimized with zero terminal cost. -/
def horizon (p : ℝ) : ℕ → ℕ × ℕ → ℝ
  | 0, _ => 0
  | n + 1, x => if x.1 = 0 then 0 else
      x.1 + (p * min (horizon p n (arrive x true)) (horizon p n (arrive x false)) +
        (1 - p) * horizon p n (serve x))

/-- At event n use the remaining number of events after this one. -/
def countdown (p : ℝ) (N : ℕ) : Policy where
  act n := (greedy (horizon p (N - (n+1)))).act n
  measurable_act n := (greedy (horizon p (N - (n+1)))).measurable_act n

variable {p : ℝ}

@[simp] lemma horizon_empty (n : ℕ) : horizon p n (0, 0) = 0 := by
  cases n <;> simp [horizon]

lemma horizon_nonneg (h0 : 0 < p) (h1 : p < 1/2) (n : ℕ) (x : ℕ × ℕ) :
    0 ≤ horizon p n x := by
  induction n generalizing x with
  | zero => simp [horizon]
  | succ n ih =>
    rw [horizon]
    split
    · exact le_rfl
    exact add_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg h0.le (le_min (ih _) (ih _)))
      (mul_nonneg (by linarith) (ih _)))

lemma horizon_eq_enn (h0 : 0 < p) (h1 : p < 1 / 2) (k : ℕ) (i j : ℕ) :
    ENNReal.ofReal (horizon p (k+1) (i + 1, j)) = ((i + 1 : ℕ) : ℝ≥0∞) +
      (ENNReal.ofReal p * min (ENNReal.ofReal (horizon p k (arrive (i + 1, j) true)))
        (ENNReal.ofReal (horizon p k (arrive (i + 1, j) false))) +
        ENNReal.ofReal (1 - p) * ENNReal.ofReal (horizon p k (serve (i + 1, j)))) := by
  have hq : 0 < 1 - p := by linarith
  have a := horizon_nonneg h0 h1 k (arrive (i+1,j) true)
  have b := horizon_nonneg h0 h1 k (arrive (i+1,j) false)
  have c := horizon_nonneg h0 h1 k (serve (i+1,j))
  rw [horizon, ite_eq_right (Nat.succ_ne_zero i), ← ENNReal.ofReal_min, ← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul hq.le,
    ← ENNReal.ofReal_add (mul_nonneg h0.le (le_min a b)) (mul_nonneg hq.le c),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg h0.le (le_min a b)) (mul_nonneg hq.le c))]

lemma horizon_step (h0 : 0 < p) (h1 : p < 1 / 2) (k : ℕ) (π : Policy)
    {x₀ : ℕ × ℕ} (hx : IsState x₀) (n : ℕ) :
    aliveMean p π x₀ (fun x => ENNReal.ofReal (horizon p (k+1) x)) n =
      aliveMean p π x₀ (fun x => (x.1 : ℝ≥0∞)) n +
        ∫⁻ ω, (open scoped Classical in if Alive π x₀ n ω then
          (if (ω n).2.1 = true then min (ENNReal.ofReal (horizon p k (arrive (stateAfter π x₀ ω n) true)))
            (ENNReal.ofReal (horizon p k (arrive (stateAfter π x₀ ω n) false)))
            else ENNReal.ofReal (horizon p k (serve (stateAfter π x₀ ω n)))) else 0) ∂(pathLaw p) := by
  rw [← aliveMean_step h0.le (by linarith) π x₀ n (fun x => min (ENNReal.ofReal (horizon p k (arrive x true)))
    (ENNReal.ofReal (horizon p k (arrive x false)))) (fun x => ENNReal.ofReal (horizon p k (serve x))), ← aliveMean_add]
  exact aliveMean_congr π hx n fun i j => horizon_eq_enn h0 h1 k i j

theorem horizon_lower (h0 : 0 < p) (h1 : p < 1/2) (N : ℕ) (π : Policy)
    {x₀ : ℕ × ℕ} (hx : IsState x₀) :
    ENNReal.ofReal (horizon p N x₀) ≤
      ∑ m ∈ Finset.range N, aliveMean p π x₀ (fun x => (x.1 : ℝ≥0∞)) m := by
  classical
  by_cases hx0 : x₀ = (0, 0)
  · have h : ∀ m ω, ¬ Alive π x₀ m ω := fun m ω ha => ha 0 (Nat.zero_le m) hx0
    simp [aliveMean, h, show horizon p N x₀ = 0 by rw [hx0, horizon_empty]]
  have hstep : ∀ n, n < N → aliveMean p π x₀ (fun x => ENNReal.ofReal (horizon p (N-n) x)) n ≤
      aliveMean p π x₀ (fun x => (x.1 : ℝ≥0∞)) n +
        aliveMean p π x₀ (fun x => ENNReal.ofReal (horizon p (N-(n+1)) x)) (n + 1) := by
    intro n hn
    rw [show N - n = (N - (n+1))+1 by omega, horizon_step h0 h1 (N - (n+1)) π hx n, aliveMean_succ π x₀ n (by simp)]
    refine add_le_add_right (lintegral_mono fun ω => ?_) _
    by_cases hal : Alive π x₀ n ω
    · simp only [hal, ite_true, stateAfter]
      split_ifs with hf
      · cases π.act n x₀ (stateAfter π x₀ ω n) fun k => ω k
        · exact min_le_right _ _
        · exact min_le_left _ _
      · exact le_rfl
    · simp only [hal, ite_false, le_refl]
  have hsum : ∀ n, n ≤ N → ENNReal.ofReal (horizon p N x₀) ≤ ∑ m ∈ Finset.range n,
      aliveMean p π x₀ (fun x => (x.1 : ℝ≥0∞)) m +
        aliveMean p π x₀ (fun x => ENNReal.ofReal (horizon p (N-n) x)) n := by
    intro n h
    induction n with
    | zero => rw [aliveMean_zero h0.le (by linarith) π hx0]; simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (ih (by omega)).trans (add_le_add_right (hstep n h) _)
  have hz : aliveMean p π x₀ (fun x => ENNReal.ofReal (horizon p (N-N) x)) N = 0 := by
    simp [aliveMean, horizon]
  simpa only [hz, add_zero] using hsum N le_rfl

theorem horizon_attain (h0 : 0 < p) (h1 : p < 1/2) (N : ℕ)
    {x₀ : ℕ × ℕ} (hx : IsState x₀) :
    ENNReal.ofReal (horizon p N x₀) =
      ∑ m ∈ Finset.range N, aliveMean p (countdown p N) x₀ (fun x => (x.1 : ℝ≥0∞)) m := by
  classical
  by_cases hx0 : x₀ = (0, 0)
  · have h : ∀ m ω, ¬ Alive (countdown p N) x₀ m ω := fun m ω ha => ha 0 (Nat.zero_le m) hx0
    simp [aliveMean, h, show horizon p N x₀ = 0 by rw [hx0, horizon_empty]]
  have hstep : ∀ n, n < N → aliveMean p (countdown p N) x₀ (fun x => ENNReal.ofReal (horizon p (N-n) x)) n =
      aliveMean p (countdown p N) x₀ (fun x => (x.1 : ℝ≥0∞)) n +
        aliveMean p (countdown p N) x₀ (fun x => ENNReal.ofReal (horizon p (N-(n+1)) x)) (n + 1) := by
    intro n hn
    rw [show N - n = (N - (n+1))+1 by omega, horizon_step h0 h1 (N - (n+1)) _ hx n, aliveMean_succ _ x₀ n (by simp)]
    congr 1
    refine lintegral_congr fun ω => ?_
    by_cases hal : Alive (countdown p N) x₀ n ω
    · simp only [hal, ite_true, stateAfter]
      split_ifs with hf
      · simp only [countdown, greedy]
        split_ifs with h2
        · exact min_eq_left (ENNReal.ofReal_le_ofReal h2)
        · exact min_eq_right (ENNReal.ofReal_le_ofReal (not_le.1 h2).le)
      · rfl
    · simp only [hal, ite_false]
  have hsum : ∀ n, n ≤ N → ∑ m ∈ Finset.range n, aliveMean p (countdown p N) x₀ (fun x => (x.1 : ℝ≥0∞)) m +
        aliveMean p (countdown p N) x₀ (fun x => ENNReal.ofReal (horizon p (N-n) x)) n = ENNReal.ofReal (horizon p N x₀) := by
    intro n h
    induction n with
    | zero => rw [aliveMean_zero h0.le (by linarith) _ hx0]; simp
    | succ n ih => rw [Finset.sum_range_succ, add_assoc, ← hstep n h, ih (by omega)]
  have hz : aliveMean p (countdown p N) x₀ (fun x => ENNReal.ofReal (horizon p (N-N) x)) N = 0 := by
    simp [aliveMean, horizon]
  simpa only [hz, add_zero] using (hsum N le_rfl).symm

/-- Closed form for the cost majorant starting at event n. -/
def remainder (a θ : ℝ) (N n : ℕ) : ℝ :=
  a ^ N * θ ^ n * (((N : ℝ) + n) / (1 - θ) + θ / (1 - θ)^2)

lemma remainder_sum {θ : ℝ} (ht : 0 ≤ θ) (ht' : θ < 1) (a : ℝ) (N n : ℕ) :
    HasSum (fun m : ℕ => ((N : ℝ) + ↑(m+n)) * (θ^(m+n) * a^N)) (remainder a θ N n) := by
  have h := (((hasSum_geometric_of_lt_one ht ht').mul_left ((N : ℝ) + n)).add
    (hasSum_coe_mul_geometric_of_norm_lt_one
      (show ‖θ‖ < 1 by rwa [Real.norm_of_nonneg ht]))).mul_left (a^N * θ^n)
  simp only [remainder, div_eq_mul_inv]
  convert h using 1
  · ext m
    simp only [Nat.cast_add, pow_add]
    ring
  · ring

lemma remainder_zero {θ : ℝ} (ht : 0 ≤ θ) (ht' : θ < 1) (a : ℝ) (N : ℕ) :
    Tendsto (remainder a θ N) atTop (𝓝 0) := by
  have h := remainder_sum ht ht' a N 0
  simp only [add_zero] at h
  have e (n : ℕ) : remainder a θ N n = remainder a θ N 0 -
      ∑ m ∈ Finset.range n, ((N : ℝ) + m) * (θ ^ m * a ^ N) := by
    rw [eq_sub_iff_add_eq, add_comm, ← (remainder_sum ht ht' a N n).tsum_eq,
      h.summable.sum_add_tsum_nat_add n, h.tsum_eq]
  rw [show remainder a θ N = _ from funext e]
  simpa using (tendsto_const_nhds (x := remainder a θ N 0)).sub h.tendsto_sum_nat

lemma busy_bound {a θ : ℝ} (h0 : 0 < p) (h1 : p < 1/2) (ha : 1 < a)
    (hθ : ((1-p) + p*a^2)/a ≤ θ) (π : Policy) {x : ℕ × ℕ} (hx : IsState x) (m : ℕ) :
    aliveMean p π x (fun z => (z.1 : ℝ≥0∞)) m ≤
      ENNReal.ofReal (((size x : ℝ) + m) * (θ^m * a^size x)) := by
  classical
  by_cases h : x = (0,0)
  · have dead : ∀ ω, ¬ Alive π x m ω := fun ω ha' => ha' 0 (Nat.zero_le m) h
    simp [aliveMean, dead]
  have a0 : 0 < a := by linarith
  have t0 : 0 ≤ θ := le_trans (div_nonneg (add_nonneg (by linarith) (by positivity)) a0.le) hθ
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow t0]
  refine le_trans ?_ (mul_le_mul_right ((aliveMean_exp h0 h1 ha π hx h m).trans
    (mul_le_mul_left (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hθ) m) _)) _)
  rw [← aliveMean_mul]
  refine lintegral_mono fun ω => ?_
  split
  · dsimp only
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha.le))
    have u := size_stateAfter_le π x ω m
    unfold size at *
    exact_mod_cast (Nat.le_add_right _ _).trans u
  · exact le_rfl

/-- Split the stopped cost before applying the tail majorant in Lemma 11. -/
private lemma cost_split (f : ℕ → ℝ≥0∞) (n : ℕ) {v r : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r)
    (head : ENNReal.ofReal v = ∑ k ∈ Finset.range n, f k)
    {g : ℕ → ℝ} (hg : HasSum g r) (hn : ∀ k, 0 ≤ g k)
    (tail : ∀ k, f (k+n) ≤ ENNReal.ofReal (g k)) :
    ∑' k, f k ≤ ENNReal.ofReal (v + r) := by
  have hf : Summable (fun k => f (k+n)) := ENNReal.summable
  refine (Summable.sum_add_tsum_nat_add' (f := f) (k := n) hf).symm.trans_le ?_
  rw [ENNReal.ofReal_add hv hr, head, ← hg.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hn hg.summable]
  exact add_le_add_right (ENNReal.tsum_le_tsum tail) _

/-- A version of Lemma 11 allowing a rational exponential majorant. -/
theorem horizon_error {a θ : ℝ} (h0 : 0 < p) (h1 : p < 1/2) (ha : 1 < a)
    (ht : 0 ≤ θ) (ht' : θ < 1) (hθ : ((1-p) + p*a^2)/a ≤ θ)
    {x : ℕ × ℕ} (hx : IsState x) (n : ℕ) :
    0 ≤ value p x - horizon p n x ∧ value p x - horizon p n x ≤ remainder a θ (size x) n := by
  have he (π : Policy) := emptyCost_eq h0.le (show p ≤ 1 by linarith) π x
  have hb := horizon_nonneg h0 h1 n x
  constructor
  · refine sub_nonneg.mpr ?_
    have h : ENNReal.ofReal (horizon p n x) ≤ optCost p x := by
      refine le_iInf fun π => ?_
      rw [he π]
      exact (horizon_lower h0 h1 n π hx).trans (ENNReal.sum_le_tsum _)
    simpa only [ENNReal.toReal_ofReal hb, value] using
      ENNReal.toReal_mono (optCost_ne_top h0 h1 hx) h
  · have hs := remainder_sum ht ht' a (size x) n
    have a0 : 0 < a := by linarith
    have hn : 0 ≤ remainder a θ (size x) n := hs.nonneg (fun _ => by positivity)
    have h : optCost p x ≤ ENNReal.ofReal (horizon p n x + remainder a θ (size x) n) := by
      refine (iInf_le (fun π => emptyCost p π x) (countdown p n)).trans ?_
      refine (he (countdown p n)).trans_le ?_
      exact cost_split (fun m => aliveMean p (countdown p n) x (fun z => (z.1 : ℝ≥0∞)) m)
        n hb hn (horizon_attain h0 h1 n hx) hs (fun _ => by positivity)
        (fun m => busy_bound h0 h1 ha hθ (countdown p n) hx (m+n))
    rw [sub_le_iff_le_add, add_comm]
    simpa only [ENNReal.toReal_ofReal (add_nonneg hb hn), value] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h

lemma uniform_factor {b a : ℝ} (hp : p ≤ b) (ha : 1 < a) :
    ((1-p) + p*a^2)/a ≤ ((1-b) + b*a^2)/a := by
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (one_le_pow₀ ha.le (n := 2)))]

/-- Lemma 11 with the square-root choice of the exponential base at the upper load. -/
theorem uniform_horizon_error {b : ℝ} (h0 : 0 < p) (hp : p ≤ b) (hb : b < 1/2)
    {x : ℕ × ℕ} (hx : IsState x) (n : ℕ) :
    let a := Real.sqrt ((1-b)/b)
    let θ := 2 * Real.sqrt (b*(1-b))
    1 < a ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 ≤ value p x - horizon p n x ∧
      value p x - horizon p n x ≤ remainder a θ (size x) n := by
  intro a θ
  have b0 := h0.trans_le hp
  have q0 : 0 < 1-b := by linarith
  have ha : 1 < a := by
    apply (Real.lt_sqrt zero_le_one).mpr
    rw [lt_div_iff₀ b0]; linarith
  have ht : θ < 1 := by
    unfold θ
    nlinarith [Real.sq_sqrt (mul_pos b0 q0).le, sq_pos_of_pos (show 0 < 1-2*b by linarith)]
  have hz : 0 ≤ θ := by unfold θ; positivity
  refine ⟨ha, hz, ht, horizon_error h0 (hp.trans_lt hb) ha hz ht
    ((uniform_factor hp ha).trans_eq ?_) hx n⟩
  rw [div_eq_iff (by linarith : a ≠ 0)]
  unfold a θ
  rw [Real.sq_sqrt (by positivity), mul_assoc, ← Real.sqrt_mul (by positivity),
    show b*(1-b)*((1-b)/b) = (1-b)^2 by field_simp, Real.sqrt_sq q0.le]
  field_simp
  ring

end
end OptimalSwitchingCurveForTwoQueuePolling
