/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Horizon
public import OptimalSwitchingCurveForTwoQueuePolling.Tie
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# A tie and a limitation of finite observations

The uniform bound gives continuity in the load on compact subintervals.
At the first zero of D(2,3) on [3/10,2/5], every finite transcript of
strict approximations is also possible at a smaller load with negative sign.
-/

@[expose] public section
namespace OptimalSwitchingCurveForTwoQueuePolling
open Set Filter
open scoped Topology

lemma continuous_horizon (n : ℕ) (x : ℕ × ℕ) : Continuous fun p => horizon p n x := by
  induction n generalizing x with
  | zero => simp [horizon, continuous_const]
  | succ n ih =>
    by_cases h : x.1 = 0
    · simp [horizon, h, continuous_const]
    simp only [horizon, ite_eq_right h]
    exact continuous_const.add ((continuous_id.mul
      ((ih _).min (ih _))).add ((continuous_const.sub continuous_id).mul (ih _)))

theorem continuous_value {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1/2)
    {x : ℕ × ℕ} (hx : IsState x) : ContinuousOn (fun p => value p x) (Icc a b) := by
  have hu : TendstoUniformlyOn (fun n p => horizon p n x) (fun p => value p x) atTop
      (Icc a b) := by
    obtain ⟨_, ht, ht', _⟩ := uniform_horizon_error ha hab hb hx 0
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(remainder_zero ht ht' (Real.sqrt ((1-b)/b)) (size x)).eventually
      (gt_mem_nhds hε)] with n hn
    intro p hp
    obtain ⟨_, _, _, lo, hi⟩ := uniform_horizon_error (ha.trans_le hp.1) hp.2 hb hx n
    rw [Real.dist_eq, abs_of_nonneg lo]
    exact hi.trans_lt hn
  exact hu.continuousOn (Eventually.frequently (Eventually.of_forall fun n =>
    (continuous_horizon n x).continuousOn))

theorem first_tie : ∃ z ∈ Ioo (3/10 : ℝ) (2/5), diffD z 2 3 = 0 ∧
    ∀ p ∈ Ico (3/10) z, diffD p 2 3 < 0 := by
  let f := fun p => diffD p 2 3
  have hab : (3/10 : ℝ) ≤ 2/5 := by norm_num
  have hc : ContinuousOn f (Icc (3/10) (2/5)) :=
    (continuous_value (by norm_num) hab (by norm_num) (isState_succ 2 3)).sub
      (continuous_value (by norm_num) hab (by norm_num) (isState_succ 1 4))
  have hz := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
  obtain ⟨y, hy, ey⟩ := intermediate_value_Icc hab hc (show (0 : ℝ) ∈ Icc (f (3/10)) (f (2/5))
    from ⟨tie_left.le, tie_right.le⟩)
  obtain ⟨z, ⟨hz', ez⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset hz inter_subset_left).exists_isLeast
    ⟨y, hy, ey⟩
  change diffD z 2 3 = 0 at ez
  refine ⟨z, ⟨hz'.1.lt_of_ne ?_, hz'.2.lt_of_ne ?_⟩, ez, ?_⟩
  · intro h; rw [← h] at ez; exact tie_left.ne ez
  · intro h; rw [h] at ez; exact tie_right.ne' ez
  intro p hp
  by_contra! h
  have hsub : Icc (3/10) p ⊆ Icc (3/10) (2/5) := Icc_subset_Icc_right (hp.2.le.trans hz'.2)
  obtain ⟨u, hu, eu⟩ := intermediate_value_Icc hp.1 (hc.mono hsub)
    (show (0 : ℝ) ∈ Icc (f (3/10)) (f p) from ⟨tie_left.le, h⟩)
  have hzu : z ≤ u := hmin ⟨hsub hu, eu⟩
  exact hp.2.not_ge (hzu.trans hu.2)

/-- Each pair records a requested rational tolerance and the rational reply. -/
def Admissible (p : ℝ) (t : List (ℚ × ℚ)) : Prop :=
  ∀ r ∈ t, 0 < r.1 ∧ |p - (r.2 : ℝ)| < (r.1 : ℝ)

lemma Admissible.nearby {p : ℝ} {t : List (ℚ × ℚ)} (h : Admissible p t) :
    ∀ᶠ q in 𝓝 p, Admissible q t := by
  induction t with
  | nil => simp [Admissible]
  | cons r t ih =>
    have a := h r (by simp)
    have b : Continuous fun q : ℝ => |q - (r.2 : ℝ)| := by fun_prop
    filter_upwards [ih (fun s hs => h s (by simp [hs])), b.continuousAt.eventually
      (gt_mem_nhds a.2)] with q hq hq'
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨a.1, hq'⟩
    · exact hq s hs

/-- A procedure's possible terminating transcripts and answers form a relation independent
of the hidden load. Even requiring just one admissible termination per load is impossible
if every admissible termination must return the correct sign. -/
theorem no_finite_sign_test :
    ¬ ∃ runs : List (ℚ × ℚ) → ℝ → Prop, ∀ p ∈ Ioo (0 : ℝ) (1/2),
      (∃ t s, runs t s ∧ Admissible p t) ∧
      ∀ t s, runs t s → Admissible p t → s = Real.sign (diffD p 2 3) := by
  rintro ⟨runs, h⟩
  obtain ⟨z, ⟨hz, hz'⟩, ez, neg⟩ := first_tie
  obtain ⟨⟨t, s, ht, ha⟩, ok⟩ := h z ⟨by linarith, by linarith⟩
  obtain ⟨l, u, ⟨hl, hu⟩, sub⟩ := ha.nearby.exists_Ioo_subset
  obtain ⟨p, hp, hp'⟩ := _root_.exists_between (max_lt hl hz)
  have hpl := (le_max_left _ _).trans_lt hp
  have hp0 := (le_max_right _ _).trans_lt hp
  have e := ok t s ht ha
  have e' := (h p ⟨by linarith, by linarith⟩).2 t s ht
    (sub ⟨hpl, hp'.trans hu⟩)
  rw [ez, Real.sign_zero] at e
  rw [Real.sign_of_neg (neg p ⟨hp0.le, hp'⟩)] at e'
  linarith

end OptimalSwitchingCurveForTwoQueuePolling
