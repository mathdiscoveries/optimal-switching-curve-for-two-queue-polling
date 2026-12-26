/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Gain
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The function `P` built from a curve

Let `0 < p < 1/2`. For a curve `w`, `P(i, j)` is the expected sum of `clip (i - S_n - w (j + A_n))`
over a sequence of trials, where `S_n` and `A_n` count the services and the arrivals. Here `P` is
defined by the recursion on `i` that conditions on the first service, and its properties are proved
by induction. The equality with the expected sum is `loss_eq_trials` in `Trials.lean`.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Set Filter
open scoped Topology

/-- `P(i, j)` for the curve `w`. The index `a` is the number of arrivals before the first
service. -/
noncomputable def loss (p : ℝ) (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | i + 1, j => ∑' a : ℕ, p ^ a * (clip ((i + 1 : ℕ) - w (j + a)) + (1 - p) * loss p w i (j + a))

section
variable {p : ℝ} {w w' : ℕ → ℝ}

lemma summable_geo (h0 : 0 < p) (h1 : p < 1 / 2) {f : ℕ → ℝ} {M : ℝ} (hf : ∀ a, |f a| ≤ M) :
    Summable fun a => p ^ a * f a := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one h0.le (by linarith)).mul_right M) fun a => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos h0 a)]
  exact mul_le_mul_of_nonneg_left (hf a) (pow_pos h0 a).le

lemma tsum_geo_le (h0 : 0 < p) (h1 : p < 1 / 2) {f : ℕ → ℝ} {M : ℝ} (hf0 : ∀ a, 0 ≤ f a)
    (hf : ∀ a, f a ≤ M) : ∑' a, p ^ a * f a ≤ M / (1 - p) := by
  have hs := summable_geo h0 h1 (fun a => by rw [abs_of_nonneg (hf0 a)]; exact hf a)
  have hg := summable_geometric_of_lt_one h0.le (by linarith : p < 1)
  calc _ ≤ ∑' a, p ^ a * M :=
        hs.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hf a) (pow_pos h0 a).le)
          (hg.mul_right M)
    _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one h0.le (by linarith)]; ring

lemma loss_bounds (h0 : 0 < p) (h1 : p < 1 / 2) (w : ℕ → ℝ) (i : ℕ) :
    ∀ j, 0 ≤ loss p w i j ∧ loss p w i j ≤ i / (1 - p) := by
  have hq : 0 < 1 - p := by linarith
  induction i with
  | zero => intro j; simp [loss]
  | succ i ih =>
    intro j
    rw [loss]
    refine ⟨tsum_nonneg fun a => mul_nonneg (pow_pos h0 a).le
      (add_nonneg (clip_nonneg _) (mul_nonneg hq.le (ih _).1)), ?_⟩
    refine tsum_geo_le h0 h1
      (fun a => add_nonneg (clip_nonneg _) (mul_nonneg hq.le (ih _).1)) fun a => ?_
    have := mul_le_mul_of_nonneg_left (ih (j + a)).2 hq.le
    rw [mul_div_cancel₀ _ hq.ne'] at this
    have := clip_le_one ((i + 1 : ℕ) - w (j + a))
    push_cast at *
    linarith

lemma loss_nonneg (h0 : 0 < p) (h1 : p < 1 / 2) (w : ℕ → ℝ) (i j : ℕ) : 0 ≤ loss p w i j :=
  (loss_bounds h0 h1 w i j).1

lemma loss_le (h0 : 0 < p) (h1 : p < 1 / 2) (w : ℕ → ℝ) (i j : ℕ) :
    loss p w i j ≤ i / (1 - p) := (loss_bounds h0 h1 w i j).2

lemma loss_term_nonneg (h0 : 0 < p) (h1 : p < 1 / 2) (w : ℕ → ℝ) (i j : ℕ) (x : ℝ) :
    0 ≤ clip x + (1 - p) * loss p w i j :=
  add_nonneg (clip_nonneg _) (mul_nonneg (by linarith) (loss_nonneg h0 h1 w i j))

lemma loss_term_le (h0 : 0 < p) (h1 : p < 1 / 2) (w : ℕ → ℝ) (i j : ℕ) (x : ℝ) :
    clip x + (1 - p) * loss p w i j ≤ 1 + i := by
  have hq : 0 < 1 - p := by linarith
  have := mul_le_mul_of_nonneg_left (loss_le h0 h1 w i j) hq.le
  rw [mul_div_cancel₀ _ hq.ne'] at this
  linarith [clip_le_one x]

lemma loss_summable (h0 : 0 < p) (h1 : p < 1 / 2) (w : ℕ → ℝ) (i j : ℕ) :
    Summable fun a : ℕ =>
      p ^ a * (clip ((i + 1 : ℕ) - w (j + a)) + (1 - p) * loss p w i (j + a)) :=
  summable_geo h0 h1 fun a => by
    rw [abs_of_nonneg (loss_term_nonneg h0 h1 w i _ _)]
    exact loss_term_le h0 h1 w i _ _

/-- Conditioning on the first trial. -/
lemma loss_step (h0 : 0 < p) (h1 : p < 1 / 2) (w : ℕ → ℝ) (i j : ℕ) :
    loss p w (i + 1) j =
      clip ((i + 1 : ℕ) - w j) + (1 - p) * loss p w i j + p * loss p w (i + 1) (j + 1) := by
  rw [loss, (loss_summable h0 h1 w i j).tsum_eq_zero_add, loss, ← tsum_mul_left]
  simp only [pow_zero, one_mul, add_zero]
  congr 1
  refine tsum_congr fun a => ?_
  rw [show j + (a + 1) = j + 1 + a by ring, pow_succ]
  ring

/-- `P` decreases when the curve goes up. -/
lemma loss_anti (h0 : 0 < p) (h1 : p < 1 / 2) (h : ∀ j, w j ≤ w' j) (i : ℕ) :
    ∀ j, loss p w' i j ≤ loss p w i j := by
  induction i with
  | zero => intro j; simp [loss]
  | succ i ih =>
    intro j
    rw [loss, loss]
    refine (loss_summable h0 h1 w' i j).tsum_le_tsum (fun a => ?_) (loss_summable h0 h1 w i j)
    refine mul_le_mul_of_nonneg_left (add_le_add (clip_mono (by linarith [h (j + a)]))
      (mul_le_mul_of_nonneg_left (ih _) (by linarith))) (pow_pos h0 a).le

lemma loss_anti_right (h0 : 0 < p) (h1 : p < 1 / 2) (hw : Monotone w) (i : ℕ) :
    ∀ j k, j ≤ k → loss p w i k ≤ loss p w i j := by
  induction i with
  | zero => intro j k _; simp [loss]
  | succ i ih =>
    intro j k hjk
    rw [loss, loss]
    refine (loss_summable h0 h1 w i k).tsum_le_tsum (fun a => ?_) (loss_summable h0 h1 w i j)
    have h2 : j + a ≤ k + a := by omega
    refine mul_le_mul_of_nonneg_left (add_le_add (clip_mono (by linarith [hw h2]))
      (mul_le_mul_of_nonneg_left (ih _ _ h2) (by linarith))) (pow_pos h0 a).le

lemma loss_succ_le (h0 : 0 < p) (h1 : p < 1 / 2) (hw : Monotone w) (i j : ℕ) :
    loss p w (i + 1) j ≤ 1 / (1 - p) + loss p w i j := by
  have hq : 0 < 1 - p := by linarith
  rw [loss]
  refine (tsum_geo_le h0 h1 (fun a => loss_term_nonneg h0 h1 w i _ _)
    (M := 1 + (1 - p) * loss p w i j) fun a => ?_).trans (le_of_eq (by field_simp))
  exact add_le_add (clip_le_one _)
    (mul_le_mul_of_nonneg_left (loss_anti_right h0 h1 hw i _ _ (by omega)) hq.le)

/-- `P(i, j)` vanishes on and below the curve. -/
lemma loss_eq_zero (hw : Monotone w) (i : ℕ) : ∀ j, (i : ℝ) ≤ w j → loss p w i j = 0 := by
  induction i with
  | zero => intro j _; simp [loss]
  | succ i ih =>
    intro j hj
    rw [loss]
    refine (tsum_congr fun a => ?_).trans tsum_zero
    have h2 := hw (show j ≤ j + a by omega)
    rw [clip_of_nonpos (by linarith), ih _ (by push_cast at hj; linarith)]
    ring

lemma loss_pos (h0 : 0 < p) (h1 : p < 1 / 2) {i j : ℕ} (hi : 1 ≤ i) (hj : w j < i) :
    0 < loss p w i j := by
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [loss_step h0 h1]
  have a := loss_nonneg h0 h1 w i j
  have b := loss_nonneg h0 h1 w (i + 1) (j + 1)
  have c := clip_pos (sub_pos.2 hj)
  have hq : 0 < 1 - p := by linarith
  positivity

/-- If one curve is eventually below another one, then `P` is eventually larger, up to a small
error, along the axis. -/
lemma loss_eventually (h0 : 0 < p) (h1 : p < 1 / 2) {J : ℕ} (h : ∀ j, J ≤ j → w j ≤ w' j)
    {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∀ᶠ i : ℕ in atTop, loss p w' i j ≤ loss p w i j + ε := by
  have hq : 0 < 1 - p := by linarith
  have large : ∀ k, ∀ j, J ≤ j + k →
      ∀ ε > 0, ∀ᶠ i : ℕ in atTop, loss p w' i j ≤ loss p w i j + ε := by
    intro k
    induction k with
    | zero =>
      intro j hj ε hε
      refine Eventually.of_forall fun i => ?_
      have : ∀ i, ∀ j, J ≤ j → loss p w' i j ≤ loss p w i j := by
        intro i
        induction i with
        | zero => intro j _; simp [loss]
        | succ i ih =>
          intro j hj
          rw [loss, loss]
          refine (loss_summable h0 h1 w' i j).tsum_le_tsum (fun a => ?_)
            (loss_summable h0 h1 w i j)
          refine mul_le_mul_of_nonneg_left
            (add_le_add (clip_mono (by linarith [h (j + a) (by omega)]))
              (mul_le_mul_of_nonneg_left (ih _ (by omega)) hq.le)) (pow_pos h0 a).le
      linarith [this i j (by omega)]
    | succ k ih =>
      intro j hj ε hε
      have hδ : 0 < ε * p / 2 := by positivity
      -- from some index on both clipped terms are one
      obtain ⟨I, hI⟩ := eventually_atTop.1 (ih (j + 1) (by omega) (ε / 2) (by positivity))
      obtain ⟨I', hI'⟩ := exists_nat_ge (max (w j) (w' j) + 1)
      set N := max I I' with hN
      have step : ∀ i, N ≤ i → loss p w' (i + 1) j - loss p w (i + 1) j ≤
          (1 - p) * (loss p w' i j - loss p w i j) + p * (ε / 2) := by
        intro i hi
        have e1 : I' ≤ i := (le_max_right _ _).trans hi
        have e2 : (I' : ℝ) ≤ i := by exact_mod_cast e1
        have e3 := le_max_left (w j) (w' j)
        have e4 := le_max_right (w j) (w' j)
        have e5 := hI (i + 1) (((le_max_left _ _).trans hi).trans (Nat.le_succ i))
        rw [loss_step h0 h1, loss_step h0 h1 w, clip_of_one_le (by push_cast; linarith),
          clip_of_one_le (by push_cast; linarith)]
        nlinarith
      have bound : ∀ n, loss p w' (N + n) j - loss p w (N + n) j ≤
          (1 - p) ^ n * (loss p w' N j - loss p w N j) + ε / 2 := by
        intro n
        induction n with
        | zero => simp; positivity
        | succ n ihn =>
          have a := step (N + n) (by omega)
          have b := mul_le_mul_of_nonneg_left ihn hq.le
          rw [← add_assoc, pow_succ]
          nlinarith
      have lim : Tendsto (fun n : ℕ => (1 - p) ^ n * (loss p w' N j - loss p w N j)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le (by linarith)).mul_const
          (loss p w' N j - loss p w N j)
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (half_pos hε)))
      filter_upwards [eventually_ge_atTop (N + n₀)] with i hi
      obtain ⟨n, rfl⟩ : ∃ n, i = N + n := ⟨i - N, by omega⟩
      have a := hn₀ n (by omega)
      have b := bound n
      linarith
  exact large J j (by omega) ε hε

end

end OptimalSwitchingCurveForTwoQueuePolling
