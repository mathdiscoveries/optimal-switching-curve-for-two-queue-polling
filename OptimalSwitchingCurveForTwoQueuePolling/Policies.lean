/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.PathLaw

/-!
# Examples of stationary policies

Constant policies and threshold policies with a given tie probability, and the probability with
which a stationary policy chooses busy.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The stationary policy that is busy with probability `θ` at every state. -/
def constStationary (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : StationaryPolicy where
  busyProb := fun _ => θ
  nonneg := fun _ => h0
  le_one := fun _ => h1

/-- The affine threshold policy with numbers `A` and `B` that is busy with probability `θ` at
every state of its line. -/
noncomputable def thresholdPolicy (A B θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : StationaryPolicy where
  busyProb := fun x => if A * x.1 + B < x.2 then 1 else if (x.2 : ℝ) < A * x.1 + B then 0 else θ
  nonneg := fun x => by split_ifs <;> linarith
  le_one := fun x => by split_ifs <;> linarith

/-- The policy that is busy exactly at the states with one customer in the busy queue. -/
def busyAtOne : StationaryPolicy where
  busyProb := fun x => if x.1 = 1 then 1 else 0
  nonneg := fun x => by split_ifs <;> norm_num
  le_one := fun x => by split_ifs <;> norm_num

lemma thresholdPolicy_isAffine (A B θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    IsAffineThreshold A B (thresholdPolicy A B θ h0 h1) := by
  intro i j _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [thresholdPolicy, h, ite_true]
  · simp only [thresholdPolicy, not_lt.2 h.le, h, ite_true, ite_false]

lemma thresholdPolicy_uniform (A B θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    HasUniformTieRule A B (thresholdPolicy A B θ h0 h1) := by
  refine ⟨θ, fun i j _ h => ?_⟩
  simp only [thresholdPolicy, h, lt_irrefl, ite_false]

/-- At every event, a stationary policy would choose busy in state `x` with probability
`busyProb x`. -/
lemma prob_toPolicy_busy {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (π : StationaryPolicy) (n : ℕ)
    (x₀ x : ℕ × ℕ) : pathLaw p {ω | π.toPolicy.act n x₀ x (fun k => ω k) = true} =
      ENNReal.ofReal (π.busyProb x) := by
  have := eventLaw_prob h0 h1
  have := flagLaw_prob h0 h1
  have hs : {ω : ℕ → ℝ × Bool × ℝ | π.toPolicy.act n x₀ x (fun k => ω k) = true} =
      (fun ω : ℕ → ℝ × Bool × ℝ => ω n) ⁻¹' (univ ×ˢ (univ ×ˢ Iio (π.busyProb x))) := by
    ext ω
    simp [StationaryPolicy.toPolicy]
  have hm : MeasurableSet ((univ : Set ℝ) ×ˢ ((univ : Set Bool) ×ˢ Iio (π.busyProb x))) :=
    MeasurableSet.univ.prod (MeasurableSet.univ.prod measurableSet_Iio)
  rw [hs, pathLaw, (measurePreserving_eval_infinitePi (fun _ : ℕ => eventLaw p) n).measure_preimage
    hm.nullMeasurableSet, eventLaw_eq, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, one_mul, one_mul, Measure.restrict_apply measurableSet_Iio]
  have : Iio (π.busyProb x) ∩ Icc 0 1 = Ico 0 (π.busyProb x) := by
    ext u
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans (π.le_one x)⟩⟩
  rw [this, Real.volume_Ico, sub_zero]

end OptimalSwitchingCurveForTwoQueuePolling
