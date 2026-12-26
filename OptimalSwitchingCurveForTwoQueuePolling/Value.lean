/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.PathLaw
public import OptimalSwitchingCurveForTwoQueuePolling.Potential

/-!
# The value of the control problem

Let `0 < p < 1/2`. A solution in the sense of `IsSolution` satisfies the optimality equation,
vanishes at the empty state, is nonnegative at the possible states and is polynomially bounded in
the number of customers. The next event is independent of the past. So, from every possible state,
such a solution is a lower bound for the expected cost of every policy until the system empties, and
it is the cost of the policy that always takes a minimizing action. This identifies the solution
with the value `v` at the possible states.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

/-! ### Independence of the next event -/

lemma measurable_update (n : ℕ) :
    Measurable fun z : (ℕ → ℝ × Bool × ℝ) × (ℝ × Bool × ℝ) => Function.update z.1 n z.2 := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases h : k = n
  · subst h; simpa using measurable_snd
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply k).comp measurable_fst

/-- Replacing one event of the sequence by a fresh one does not change the law. -/
lemma map_update {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    ((pathLaw p).prod (eventLaw p)).map (fun z => Function.update z.1 n z.2) = pathLaw p := by
  have := eventLaw_prob h0 h1
  have := pathLaw_prob h0 h1
  rw [pathLaw]
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_update n) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases hn : n ∈ s
  · have e : (fun z : (ℕ → ℝ × Bool × ℝ) × (ℝ × Bool × ℝ) => Function.update z.1 n z.2) ⁻¹'
        (Set.pi s t) = (Set.pi (s.erase n) t) ×ˢ t n := by
      ext ⟨ω, e⟩
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, by simpa using h n hn⟩
        simpa [Function.update_of_ne hi.1] using h i hi.2
      · rintro ⟨h, h'⟩ i hi
        by_cases hin : i = n
        · subst hin; simpa using h'
        · simpa [Function.update_of_ne hin] using h i ⟨hin, hi⟩
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i,
      Finset.prod_erase_mul _ _ hn]
  · have e : (fun z : (ℕ → ℝ × Bool × ℝ) × (ℝ × Bool × ℝ) => Function.update z.1 n z.2) ⁻¹'
        (Set.pi s t) = (Set.pi s t) ×ˢ univ := by
      ext ⟨ω, e⟩
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, mem_univ, and_true]
      refine forall₂_congr fun i hi => ?_
      rw [Function.update_of_ne (fun h : i = n => hn (by rwa [← h]))]
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i, measure_univ, mul_one]

/-- A function of the sequence depends only on the first `n` events. -/
def DependsBefore {β : Type} (n : ℕ) (f : (ℕ → ℝ × Bool × ℝ) → β) : Prop :=
  ∀ ω ω', (∀ k < n, ω k = ω' k) → f ω = f ω'

lemma DependsBefore.update {β : Type} {n : ℕ} {f : (ℕ → ℝ × Bool × ℝ) → β}
    (h : DependsBefore n f) (ω : ℕ → ℝ × Bool × ℝ) (e : ℝ × Bool × ℝ) :
    f (Function.update ω n e) = f ω :=
  h _ _ fun _ hk => Function.update_of_ne hk.ne _ _

/-- Integration over the next event, given the past. -/
lemma lintegral_next {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ)
    {f : (ℕ → ℝ × Bool × ℝ) → (ℝ × Bool × ℝ) → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (hd : DependsBefore n f) :
    ∫⁻ ω, f ω (ω n) ∂(pathLaw p) = ∫⁻ ω, ∫⁻ e, f ω e ∂(eventLaw p) ∂(pathLaw p) := by
  have := eventLaw_prob h0 h1
  have := pathLaw_prob h0 h1
  have hm : Measurable fun ω : ℕ → ℝ × Bool × ℝ => f ω (ω n) :=
    hf.comp (measurable_id.prodMk (measurable_pi_apply n))
  have hm2 : Measurable fun z : (ℕ → ℝ × Bool × ℝ) × (ℝ × Bool × ℝ) =>
      f (Function.update z.1 n z.2) (Function.update z.1 n z.2 n) := hm.comp (measurable_update n)
  conv_lhs => rw [← map_update h0 h1 n]
  rw [lintegral_map hm (measurable_update n), lintegral_prod _ hm2.aemeasurable]
  simp only [Function.update_self, hd.update]

lemma lintegral_event {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (A B : ℝ≥0∞) :
    ∫⁻ e, (if e.2.1 = true then A else B) ∂(eventLaw p) =
      ENNReal.ofReal p * A + ENNReal.ofReal (1 - p) * B := by
  have := flagLaw_prob h0 h1
  have m : Measurable fun b : Bool => if b = true then A else B := measurable_of_finite _
  have m2 : Measurable fun e : ℝ × Bool × ℝ => if e.2.1 = true then A else B :=
    m.comp (by fun_prop : Measurable fun e : ℝ × Bool × ℝ => e.2.1)
  have m3 : Measurable fun e : Bool × ℝ => if e.1 = true then A else B := m.comp measurable_fst
  rw [eventLaw_eq, lintegral_prod _ m2.aemeasurable]
  change ∫⁻ _ : ℝ, (∫⁻ y : Bool × ℝ, (if y.1 = true then A else B)
    ∂((flagLaw p).prod (volume.restrict (Icc (0 : ℝ) 1)))) ∂(expMeasure 1) = _
  rw [lintegral_const, measure_univ, mul_one, lintegral_prod _ m3.aemeasurable]
  rw [flagLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  simp

/-! ### The states along the sequence -/

lemma stateAfter_depends (π : Policy) (x₀ : ℕ × ℕ) (n : ℕ) :
    DependsBefore n fun ω => stateAfter π x₀ ω n := by
  induction n with
  | zero => intro ω ω' _; rfl
  | succ n ih =>
    intro ω ω' h
    have a := ih ω ω' fun k hk => h k (by omega)
    dsimp only at a
    have b : (fun k : Fin (n + 1) => ω k) = fun k : Fin (n + 1) => ω' k :=
      funext fun k => h k k.2
    simp only [stateAfter, a, b, h n (by omega)]

lemma measurable_choose {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
    {X : β → ℕ × ℕ} (hX : Measurable X) {G : ℕ × ℕ → β → γ} (hG : ∀ x, Measurable (G x)) :
    Measurable fun b => G (X b) b := by
  have : Measurable (Function.uncurry G) := measurable_from_prod_countable_right hG
  exact this.comp (hX.prodMk measurable_id)

lemma measurable_stateAfter (π : Policy) (x₀ : ℕ × ℕ) (n : ℕ) :
    Measurable fun ω => stateAfter π x₀ ω n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have := measurable_choose ih (G := fun x (ω : ℕ → ℝ × Bool × ℝ) =>
      if (ω n).2.1 = true then arrive x (π.act n x₀ x (fun k => ω k)) else serve x) (fun x => by
        refine Measurable.ite ?_ ?_ measurable_const
        · have : Measurable fun ω : ℕ → ℝ × Bool × ℝ => (ω n).2.1 := by fun_prop
          exact this (measurableSet_singleton true)
        · have a : Measurable fun ω : ℕ → ℝ × Bool × ℝ => π.act n x₀ x (fun k => ω k) :=
            (π.measurable_act n x₀ x).comp (by fun_prop)
          exact (measurable_of_finite (arrive x)).comp a)
    exact this

lemma isState_arrive {x : ℕ × ℕ} (b : Bool) : IsState (arrive x b) := by
  rw [arrive]
  split_ifs with h h'
  · simp [IsState]
  · simp [IsState]
  · intro h2; exact absurd h2 h

lemma isState_stateAfter (π : Policy) {x₀ : ℕ × ℕ} (h : IsState x₀) (ω : ℕ → ℝ × Bool × ℝ) (n : ℕ) :
    IsState (stateAfter π x₀ ω n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [stateAfter]
    split_ifs
    · exact isState_arrive _
    · exact isState_serve ih

lemma size_arrive (x : ℕ × ℕ) (hx : IsState x) (b : Bool) : size (arrive x b) = size x + 1 := by
  rw [arrive]
  split_ifs with h h'
  · have := hx h; simp [size, h, this]
  · simp only [size]; omega
  · simp only [size]; omega

lemma eq_zero_or {x : ℕ × ℕ} (hx : IsState x) : x = (0, 0) ∨ ∃ i j, x = (i + 1, j) := by
  obtain ⟨i, j⟩ := x
  rcases i with _ | i
  · have := hx rfl
    simp only at this
    exact Or.inl (by rw [this])
  · exact Or.inr ⟨i, j, rfl⟩

/-! ### The cost until the system empties, as a sum -/

/-- The system is not empty at the start or after any of the first `n` events. With events counted
from `0`, these are the events `0, …, n - 1`. -/
def Alive (π : Policy) (x₀ : ℕ × ℕ) (n : ℕ) (ω : ℕ → ℝ × Bool × ℝ) : Prop :=
  ∀ m ≤ n, stateAfter π x₀ ω m ≠ (0, 0)

open scoped Classical in
/-- The expectation of a function of the state after `n` events, while the system is not empty. -/
noncomputable def aliveMean (p : ℝ) (π : Policy) (x₀ : ℕ × ℕ) (f : ℕ × ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (if Alive π x₀ n ω then f (stateAfter π x₀ ω n) else 0) ∂(pathLaw p)

lemma measurableSet_alive (π : Policy) (x₀ : ℕ × ℕ) (n : ℕ) :
    MeasurableSet {ω | Alive π x₀ n ω} := by
  have : {ω | Alive π x₀ n ω} = ⋂ m ∈ Iic n, {ω | stateAfter π x₀ ω m ≠ (0, 0)} := by
    ext ω; simp [Alive]
  rw [this]
  exact MeasurableSet.biInter (to_countable _) fun m _ =>
    measurable_stateAfter π x₀ m (measurableSet_singleton _).compl

lemma alive_depends (π : Policy) (x₀ : ℕ × ℕ) (n : ℕ) : DependsBefore n (Alive π x₀ n) := by
  intro ω ω' h
  refine propext (forall₂_congr fun m hm => ?_)
  have := stateAfter_depends π x₀ m ω ω' fun k hk => h k (by omega)
  simp only at this
  rw [this]

open scoped Classical in
lemma measurable_aliveTerm (π : Policy) (x₀ : ℕ × ℕ) (f : ℕ × ℕ → ℝ≥0∞) (n : ℕ) :
    Measurable fun ω => if Alive π x₀ n ω then f (stateAfter π x₀ ω n) else 0 :=
  Measurable.ite (measurableSet_alive π x₀ n)
    ((measurable_of_countable f).comp (measurable_stateAfter π x₀ n)) measurable_const

lemma emptyCost_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (π : Policy) (x₀ : ℕ × ℕ) :
    emptyCost p π x₀ = ∑' n, aliveMean p π x₀ (fun x => (x.1 : ℝ≥0∞)) n := by
  classical
  have := eventLaw_prob h0 h1
  have hm := measurable_aliveTerm π x₀ (fun x => (x.1 : ℝ≥0∞))
  have hg : ∀ n : ℕ, Measurable fun ω : ℕ → ℝ × Bool × ℝ => ENNReal.ofReal (ω n).1 := fun n => by
    fun_prop
  have e : emptyCost p π x₀ = ∫⁻ ω, ∑' n, ENNReal.ofReal (ω n).1 *
      (if Alive π x₀ n ω then ((stateAfter π x₀ ω n).1 : ℝ≥0∞) else 0) ∂(pathLaw p) := by
    rw [emptyCost]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good h0 h1] with ω hω
    exact (hω.emptyIntegral_eq π x₀).trans (tsum_congr fun n => by unfold Alive; congr)
  have hgm : ∀ n : ℕ, Measurable fun ω : ℕ → ℝ × Bool × ℝ => ENNReal.ofReal (ω n).1 *
      (if Alive π x₀ n ω then ((stateAfter π x₀ ω n).1 : ℝ≥0∞) else 0) :=
    fun n => (hg n).mul (hm n)
  rw [e, lintegral_tsum fun n => (hgm n).aemeasurable]
  refine tsum_congr fun n => ?_
  have key := lintegral_next h0 h1 n (f := fun ω e => ENNReal.ofReal e.1 *
    (if Alive π x₀ n ω then ((stateAfter π x₀ ω n).1 : ℝ≥0∞) else 0))
    ((by fun_prop : Measurable fun z : (ℕ → ℝ × Bool × ℝ) × (ℝ × Bool × ℝ) =>
      ENNReal.ofReal z.2.1).mul ((hm n).comp measurable_fst)) (fun ω ω' h => by
        have a := stateAfter_depends π x₀ n ω ω' h
        have b := alive_depends π x₀ n ω ω' h
        dsimp only at a
        simp only [a, b])
  refine key.trans (lintegral_congr fun ω => ?_)
  rw [lintegral_mul_const _ (by fun_prop)]
  have g : ∫⁻ e, ENNReal.ofReal e.1 ∂(eventLaw p) = 1 := by
    rw [← lintegral_eval h0 h1 0 (f := fun e => ENNReal.ofReal e.1) (by fun_prop),
      lintegral_gap h0 h1 0 ENNReal.measurable_ofReal, lintegral_gap_exp]
  rw [g, one_mul]

/-! ### One step -/

/-- The mean over the next event of `A` at an arrival and `B` at a service. -/
lemma aliveMean_step {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (π : Policy) (x₀ : ℕ × ℕ) (n : ℕ)
    (A B : ℕ × ℕ → ℝ≥0∞) : aliveMean p π x₀
      (fun x => ENNReal.ofReal p * A x + ENNReal.ofReal (1 - p) * B x) n =
    ∫⁻ ω, (open scoped Classical in if Alive π x₀ n ω then
      (if (ω n).2.1 = true then A (stateAfter π x₀ ω n) else B (stateAfter π x₀ ω n)) else 0)
        ∂(pathLaw p) := by
  classical
  have mA := measurable_aliveTerm π x₀ A n
  have mB := measurable_aliveTerm π x₀ B n
  have key := lintegral_next h0 h1 n (f := fun ω e => if e.2.1 = true then
      (if Alive π x₀ n ω then A (stateAfter π x₀ ω n) else 0) else
      (if Alive π x₀ n ω then B (stateAfter π x₀ ω n) else 0))
    (Measurable.ite ((by fun_prop : Measurable fun z : (ℕ → ℝ × Bool × ℝ) × (ℝ × Bool × ℝ) =>
      z.2.2.1) (measurableSet_singleton true)) (mA.comp measurable_fst) (mB.comp measurable_fst))
    (fun ω ω' h => by
        have a := stateAfter_depends π x₀ n ω ω' h
        have b := alive_depends π x₀ n ω ω' h
        dsimp only at a
        simp only [a, b])
  simp only [lintegral_event h0 h1] at key
  rw [aliveMean]
  refine Eq.trans (lintegral_congr fun ω => ?_) (key.symm.trans (lintegral_congr fun ω => ?_))
  · split_ifs <;> simp
  · split_ifs <;> rfl

/-- If `f` vanishes at the empty state, the mean at time `n + 1` is a mean over the event `n`. -/
lemma aliveMean_succ {p : ℝ} (π : Policy) (x₀ : ℕ × ℕ) (n : ℕ) {f : ℕ × ℕ → ℝ≥0∞}
    (hf : f (0, 0) = 0) : aliveMean p π x₀ f (n + 1) =
    ∫⁻ ω, (open scoped Classical in if Alive π x₀ n ω then f (stateAfter π x₀ ω (n + 1)) else 0)
      ∂(pathLaw p) := by
  classical
  refine lintegral_congr fun ω => ?_
  by_cases h : Alive π x₀ n ω
  · by_cases h' : stateAfter π x₀ ω (n + 1) = (0, 0)
    · rw [h', hf]; simp
    · have : Alive π x₀ (n + 1) ω := fun m hm => by
        rcases Nat.lt_or_ge n m with h2 | h2
        · rwa [show m = n + 1 by omega]
        · exact h m h2
      simp only [h, this, ite_true]
  · have : ¬ Alive π x₀ (n + 1) ω := fun h2 => h fun m hm => h2 m (by omega)
    simp only [h, this, ite_false]

lemma aliveMean_succ_le {p : ℝ} (π : Policy) (x₀ : ℕ × ℕ) (n : ℕ) (f : ℕ × ℕ → ℝ≥0∞) :
    aliveMean p π x₀ f (n + 1) ≤
    ∫⁻ ω, (open scoped Classical in if Alive π x₀ n ω then f (stateAfter π x₀ ω (n + 1)) else 0)
      ∂(pathLaw p) := by
  classical
  refine lintegral_mono fun ω => ?_
  by_cases h : Alive π x₀ (n + 1) ω
  · have : Alive π x₀ n ω := fun m hm => h m (by omega)
    simp only [h, this, ite_true, le_refl]
  · simp only [h, ite_false, zero_le]

lemma aliveMean_zero {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (π : Policy) {x₀ : ℕ × ℕ}
    (hx : x₀ ≠ (0, 0)) (f : ℕ × ℕ → ℝ≥0∞) : aliveMean p π x₀ f 0 = f x₀ := by
  classical
  have := pathLaw_prob h0 h1
  have : ∀ ω, Alive π x₀ 0 ω := fun ω m hm => by rw [Nat.le_zero.1 hm]; exact hx
  simp only [aliveMean, this, ite_true, stateAfter, lintegral_const, measure_univ, mul_one]

lemma aliveMean_mono {p : ℝ} (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀) (n : ℕ)
    {f g : ℕ × ℕ → ℝ≥0∞} (h : ∀ i j, f (i + 1, j) ≤ g (i + 1, j)) :
    aliveMean p π x₀ f n ≤ aliveMean p π x₀ g n := by
  classical
  refine lintegral_mono fun ω => ?_
  by_cases ha : Alive π x₀ n ω
  · simp only [ha, ite_true]
    rcases eq_zero_or (isState_stateAfter π hx ω n) with e | ⟨i, j, e⟩
    · exact absurd e (ha n le_rfl)
    · rw [e]; exact h i j
  · simp only [ha, ite_false, le_refl]

lemma aliveMean_congr {p : ℝ} (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀) (n : ℕ)
    {f g : ℕ × ℕ → ℝ≥0∞} (h : ∀ i j, f (i + 1, j) = g (i + 1, j)) :
    aliveMean p π x₀ f n = aliveMean p π x₀ g n :=
  le_antisymm (aliveMean_mono π hx n fun i j => (h i j).le)
    (aliveMean_mono π hx n fun i j => (h i j).ge)

lemma aliveMean_add {p : ℝ} (π : Policy) (x₀ : ℕ × ℕ) (n : ℕ) (f g : ℕ × ℕ → ℝ≥0∞) :
    aliveMean p π x₀ (fun x => f x + g x) n = aliveMean p π x₀ f n + aliveMean p π x₀ g n := by
  classical
  rw [aliveMean, aliveMean, aliveMean, ← lintegral_add_left (measurable_aliveTerm π x₀ f n)]
  refine lintegral_congr fun ω => ?_
  split_ifs <;> simp

lemma aliveMean_mul {p : ℝ} (π : Policy) (x₀ : ℕ × ℕ) (n : ℕ) (c : ℝ≥0∞) (f : ℕ × ℕ → ℝ≥0∞) :
    aliveMean p π x₀ (fun x => c * f x) n = c * aliveMean p π x₀ f n := by
  classical
  rw [aliveMean, aliveMean, ← lintegral_const_mul _ (measurable_aliveTerm π x₀ f n)]
  refine lintegral_congr fun ω => ?_
  split_ifs <;> simp

/-! ### Exponential decay -/

lemma aliveMean_exp {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) {a : ℝ} (ha : 1 < a) (π : Policy)
    {x₀ : ℕ × ℕ} (hx : IsState x₀) (hx0 : x₀ ≠ (0, 0)) (n : ℕ) :
    aliveMean p π x₀ (fun x => ENNReal.ofReal (a ^ size x)) n ≤
      ENNReal.ofReal (((1 - p) + p * a ^ 2) / a) ^ n * ENNReal.ofReal (a ^ size x₀) := by
  classical
  have a0 : 0 < a := by linarith
  have hq : 0 < 1 - p := by linarith
  induction n with
  | zero => rw [aliveMean_zero h0.le (by linarith) π hx0]; simp
  | succ n ih =>
    have e : aliveMean p π x₀ (fun x => ENNReal.ofReal p * ENNReal.ofReal (a ^ (size x + 1)) +
        ENNReal.ofReal (1 - p) * ENNReal.ofReal (a ^ (size x - 1))) n =
        aliveMean p π x₀ (fun x => ENNReal.ofReal (((1 - p) + p * a ^ 2) / a) *
          ENNReal.ofReal (a ^ size x)) n := by
      refine aliveMean_congr π hx n fun i j => ?_
      rw [← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul hq.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have : size (i + 1, j) = i + j + 1 := by simp only [size]; ring
      rw [this, Nat.add_sub_cancel]
      field_simp
      ring
    calc _ ≤ _ := aliveMean_succ_le π x₀ n _
      _ = aliveMean p π x₀ (fun x => ENNReal.ofReal p * ENNReal.ofReal (a ^ (size x + 1)) +
        ENNReal.ofReal (1 - p) * ENNReal.ofReal (a ^ (size x - 1))) n := by
        rw [aliveMean_step h0.le (by linarith)]
        refine lintegral_congr fun ω => ?_
        by_cases hal : Alive π x₀ n ω
        · simp only [hal, ite_true, stateAfter]
          have hs := isState_stateAfter π hx ω n
          split_ifs with hf
          · rw [size_arrive _ hs]
          · rcases eq_zero_or hs with e | ⟨i, j, e⟩
            · exact absurd e (hal n le_rfl)
            · rw [e, size_serve, size]
              congr 2
              simp only
              omega
        · simp only [hal, ite_false]
      _ = _ := by rw [e, aliveMean_mul]
      _ ≤ _ := by
        rw [pow_succ' (ENNReal.ofReal _) n, mul_assoc]
        exact mul_le_mul_right ih _

/-! ### Verification -/

section
variable {p : ℝ} {U : ℕ × ℕ → ℝ}

lemma IsSolution.tendsto (h0 : 0 < p) (h1 : p < 1 / 2) (hU : IsSolution p U) (π : Policy)
    {x₀ : ℕ × ℕ} (hx : IsState x₀) (hx0 : x₀ ≠ (0, 0)) :
    Tendsto (aliveMean p π x₀ fun x => ENNReal.ofReal (U x)) atTop (𝓝 0) := by
  obtain ⟨a, ha1, _, ha⟩ := exists_base h0 h1
  obtain ⟨C, k, hC0, hC⟩ := hU.growth
  have a0 : 0 < a := by linarith
  obtain ⟨C', hC'0, hC'⟩ : ∃ C', 0 ≤ C' ∧ ∀ x, U x ≤ C' * a ^ size x := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (poly_le_exp k ha1 one_pos C)
    refine ⟨1 + C * ((N : ℝ) + 1) ^ k, by positivity, fun x => ?_⟩
    have h2 := (le_abs_self _).trans (hC x)
    have h3 : 1 ≤ a ^ size x := one_le_pow₀ ha1.le
    have h4 : 0 ≤ C * ((N : ℝ) + 1) ^ k := by positivity
    rcases le_total N (size x) with h | h
    · have := hN _ h
      nlinarith
    · have : C * ((size x : ℝ) + 1) ^ k ≤ C * ((N : ℝ) + 1) ^ k := by gcongr
      nlinarith
  set lam := ((1 - p) + p * a ^ 2) / a with hl
  have hl1 : lam < 1 := by rw [hl, div_lt_one a0]; exact ha
  have hq : 0 < 1 - p := by linarith
  have hl0 : 0 ≤ lam := by positivity
  have bound : ∀ n, aliveMean p π x₀ (fun x => ENNReal.ofReal (U x)) n ≤
      ENNReal.ofReal (C' * (lam ^ n * a ^ size x₀)) := by
    intro n
    calc _ ≤ aliveMean p π x₀ (fun x => ENNReal.ofReal C' * ENNReal.ofReal (a ^ size x)) n :=
          aliveMean_mono π hx n fun i j => by
            rw [← ENNReal.ofReal_mul hC'0]; exact ENNReal.ofReal_le_ofReal (hC' _)
      _ = ENNReal.ofReal C' * _ := aliveMean_mul _ _ _ _ _
      _ ≤ ENNReal.ofReal C' * (ENNReal.ofReal lam ^ n * ENNReal.ofReal (a ^ size x₀)) :=
          mul_le_mul_right (aliveMean_exp h0 h1 ha1 π hx hx0 n) _
      _ = _ := by
          rw [ENNReal.ofReal_mul hC'0, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hl0]
  have lim : Tendsto (fun n => ENNReal.ofReal (C' * (lam ^ n * a ^ size x₀))) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hl0 hl1).mul_const (a ^ size x₀)).const_mul C'
    rw [zero_mul, mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) bound

/-- The optimality equation in `[0, ∞]`. -/
lemma IsSolution.eq_enn (h0 : 0 < p) (h1 : p < 1 / 2) (hU : IsSolution p U) (i j : ℕ) :
    ENNReal.ofReal (U (i + 1, j)) = ((i + 1 : ℕ) : ℝ≥0∞) +
      (ENNReal.ofReal p * min (ENNReal.ofReal (U (arrive (i + 1, j) true)))
        (ENNReal.ofReal (U (arrive (i + 1, j) false))) +
        ENNReal.ofReal (1 - p) * ENNReal.ofReal (U (serve (i + 1, j)))) := by
  have hq : 0 < 1 - p := by linarith
  have e1 : arrive (i + 1, j) true = (i + 2, j) := by simp [arrive]
  have e2 : arrive (i + 1, j) false = (i + 1, j + 1) := by simp [arrive]
  have a := hU.nonneg (i + 2, j) (by simp [IsState])
  have b := hU.nonneg (i + 1, j + 1) (by simp [IsState])
  have c := hU.nonneg _ (isState_serve (x := (i + 1, j)) (by simp [IsState]))
  rw [e1, e2, ← ENNReal.ofReal_min, ← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul hq.le,
    ← ENNReal.ofReal_add (mul_nonneg h0.le (le_min a b)) (mul_nonneg hq.le c),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg h0.le (le_min a b)) (mul_nonneg hq.le c)), hU.eq]
  congr 1
  ring

lemma IsSolution.step (h0 : 0 < p) (h1 : p < 1 / 2) (hU : IsSolution p U) (π : Policy)
    {x₀ : ℕ × ℕ} (hx : IsState x₀) (n : ℕ) :
    aliveMean p π x₀ (fun x => ENNReal.ofReal (U x)) n =
      aliveMean p π x₀ (fun x => (x.1 : ℝ≥0∞)) n +
        ∫⁻ ω, (open scoped Classical in if Alive π x₀ n ω then
          (if (ω n).2.1 = true then min (ENNReal.ofReal (U (arrive (stateAfter π x₀ ω n) true)))
            (ENNReal.ofReal (U (arrive (stateAfter π x₀ ω n) false)))
            else ENNReal.ofReal (U (serve (stateAfter π x₀ ω n)))) else 0) ∂(pathLaw p) := by
  rw [← aliveMean_step h0.le (by linarith) π x₀ n (fun x => min (ENNReal.ofReal (U (arrive x true)))
    (ENNReal.ofReal (U (arrive x false)))) (fun x => ENNReal.ofReal (U (serve x))), ← aliveMean_add]
  exact aliveMean_congr π hx n fun i j => hU.eq_enn h0 h1 i j

/-- From every possible state, a solution in the sense of `IsSolution` is a lower bound for the
expected cost of every policy until the system empties. -/
theorem IsSolution.le_emptyCost (h0 : 0 < p) (h1 : p < 1 / 2) (hU : IsSolution p U) (π : Policy)
    {x₀ : ℕ × ℕ} (hx : IsState x₀) : ENNReal.ofReal (U x₀) ≤ emptyCost p π x₀ := by
  classical
  by_cases hx0 : x₀ = (0, 0)
  · rw [hx0, hU.zero]; simp
  have hstep : ∀ n, aliveMean p π x₀ (fun x => ENNReal.ofReal (U x)) n ≤
      aliveMean p π x₀ (fun x => (x.1 : ℝ≥0∞)) n +
        aliveMean p π x₀ (fun x => ENNReal.ofReal (U x)) (n + 1) := by
    intro n
    rw [hU.step h0 h1 π hx n, aliveMean_succ π x₀ n (by rw [hU.zero]; simp)]
    refine add_le_add_right (lintegral_mono fun ω => ?_) _
    by_cases hal : Alive π x₀ n ω
    · simp only [hal, ite_true, stateAfter]
      split_ifs with hf
      · cases π.act n x₀ (stateAfter π x₀ ω n) fun k => ω k
        · exact min_le_right _ _
        · exact min_le_left _ _
      · exact le_rfl
    · simp only [hal, ite_false, le_refl]
  have hsum : ∀ n, ENNReal.ofReal (U x₀) ≤ ∑ m ∈ Finset.range n,
      aliveMean p π x₀ (fun x => (x.1 : ℝ≥0∞)) m +
        aliveMean p π x₀ (fun x => ENNReal.ofReal (U x)) n := by
    intro n
    induction n with
    | zero => rw [aliveMean_zero h0.le (by linarith) π hx0]; simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact ih.trans (add_le_add_right (hstep n) _)
  rw [emptyCost_eq h0.le (by linarith)]
  have lim := (ENNReal.tendsto_nat_tsum
    (aliveMean p π x₀ (fun x => (x.1 : ℝ≥0∞)))).add (hU.tendsto h0 h1 π hx hx0)
  rw [add_zero] at lim
  exact ge_of_tendsto' lim hsum

/-- The policy that always takes a minimizing action. -/
noncomputable def greedy (U : ℕ × ℕ → ℝ) : Policy where
  act := fun _ _ x _ => if U (arrive x true) ≤ U (arrive x false) then true else false
  measurable_act := fun _ _ _ => measurable_const

theorem IsSolution.emptyCost_greedy (h0 : 0 < p) (h1 : p < 1 / 2) (hU : IsSolution p U)
    {x₀ : ℕ × ℕ} (hx : IsState x₀) : emptyCost p (greedy U) x₀ = ENNReal.ofReal (U x₀) := by
  classical
  refine le_antisymm ?_ (hU.le_emptyCost h0 h1 _ hx)
  rw [emptyCost_eq h0.le (by linarith)]
  by_cases hx0 : x₀ = (0, 0)
  · have : ∀ n, aliveMean p (greedy U) x₀ (fun x => (x.1 : ℝ≥0∞)) n = 0 := by
      intro n
      have : ∀ ω, ¬ Alive (greedy U) x₀ n ω := fun ω h => h 0 (Nat.zero_le n) hx0
      simp only [aliveMean, this, ite_false, lintegral_zero]
    simp [this]
  have hstep : ∀ n, aliveMean p (greedy U) x₀ (fun x => ENNReal.ofReal (U x)) n =
      aliveMean p (greedy U) x₀ (fun x => (x.1 : ℝ≥0∞)) n +
        aliveMean p (greedy U) x₀ (fun x => ENNReal.ofReal (U x)) (n + 1) := by
    intro n
    rw [hU.step h0 h1 _ hx n, aliveMean_succ _ x₀ n (by rw [hU.zero]; simp)]
    congr 1
    refine lintegral_congr fun ω => ?_
    by_cases hal : Alive (greedy U) x₀ n ω
    · simp only [hal, ite_true, stateAfter]
      split_ifs with hf
      · simp only [greedy]
        split_ifs with h2
        · exact min_eq_left (ENNReal.ofReal_le_ofReal h2)
        · exact min_eq_right (ENNReal.ofReal_le_ofReal (not_le.1 h2).le)
      · rfl
    · simp only [hal, ite_false]
  have hsum : ∀ n, ∑ m ∈ Finset.range n, aliveMean p (greedy U) x₀ (fun x => (x.1 : ℝ≥0∞)) m +
        aliveMean p (greedy U) x₀ (fun x => ENNReal.ofReal (U x)) n = ENNReal.ofReal (U x₀) := by
    intro n
    induction n with
    | zero => rw [aliveMean_zero h0.le (by linarith) _ hx0]; simp
    | succ n ih => rw [Finset.sum_range_succ, add_assoc, ← hstep n, ih]
  exact ENNReal.tsum_le_of_sum_range_le fun n => (le_add_right le_rfl).trans (hsum n).le

/-- A solution of the optimality equation is the value. -/
theorem IsSolution.optCost_eq (h0 : 0 < p) (h1 : p < 1 / 2) (hU : IsSolution p U)
    {x : ℕ × ℕ} (hx : IsState x) : optCost p x = ENNReal.ofReal (U x) :=
  le_antisymm ((iInf_le _ (greedy U)).trans (hU.emptyCost_greedy h0 h1 hx).le)
    (le_iInf fun π => hU.le_emptyCost h0 h1 π hx)

theorem IsSolution.value_eq (h0 : 0 < p) (h1 : p < 1 / 2) (hU : IsSolution p U)
    {x : ℕ × ℕ} (hx : IsState x) : value p x = U x := by
  rw [value, hU.optCost_eq h0 h1 hx, ENNReal.toReal_ofReal (hU.nonneg x hx)]

end

end OptimalSwitchingCurveForTwoQueuePolling
