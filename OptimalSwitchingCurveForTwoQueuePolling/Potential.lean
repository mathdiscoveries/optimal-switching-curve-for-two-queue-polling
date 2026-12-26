/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Curve

/-!
# From a fixed curve to a solution of the optimality equation

A solution `w` of the one-dimensional equation gives differences `dif i j`. Their sums along the
diagonals `i + j = n` vanish, by a maximum principle. So the differences come from a function on
the states, and after a correction that depends only on `i + j` this function solves the
optimality equation.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Set Filter
open scoped Topology

section
variable {p : ℝ}

/-! ### A maximum principle -/

/-- A base for exponential bounds that the population walk contracts. -/
lemma exists_base (h0 : 0 < p) (h1 : p < 1 / 2) :
    ∃ a : ℝ, 1 < a ∧ a < 2 ∧ (1 - p) + p * a ^ 2 < a := by
  refine ⟨1 + (1 - 2 * p) / 2, by linarith, by linarith, ?_⟩
  have a : 0 < 1 - 2 * p := by linarith
  have b : 0 < 1 - p / 2 := by linarith
  nlinarith [mul_pos (mul_pos a a) b]

lemma poly_le_exp (k : ℕ) {a : ℝ} (ha : 1 < a) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) + 1) ^ k ≤ δ * a ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt k ha
  have h2 := (h.comp (tendsto_add_atTop_nat 1)).const_mul (|C| * a)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds hδ)] with n hn
  have hp : 0 < a ^ n := by positivity
  simp only [Function.comp, Nat.cast_add, Nat.cast_one, pow_succ] at hn
  have e : |C| * a * (((n : ℝ) + 1) ^ k / (a ^ n * a)) = |C| * ((n : ℝ) + 1) ^ k / a ^ n := by
    field_simp
  rw [e, div_lt_iff₀ hp] at hn
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans hn.le

/-- Functions of polynomial growth that are subharmonic for the population walk and not positive
at zero are not positive anywhere. -/
theorem max_principle (h0 : 0 < p) (h1 : p < 1 / 2) {α : Type} {size : α → ℕ} {G : α → Prop}
    (hfin : ∀ N, {x | size x ≤ N}.Finite) {F : α → ℝ} {C : ℝ} {k : ℕ}
    (hC : ∀ x, G x → F x ≤ C * ((size x : ℝ) + 1) ^ k) (hz : ∀ x, G x → size x = 0 → F x ≤ 0)
    (hsub : ∀ x, G x → ∀ n, size x = n + 1 → ∃ y z, G y ∧ G z ∧ size y = n ∧ size z = n + 2 ∧
      F x ≤ (1 - p) * F y + p * F z) (x : α) (hx : G x) : F x ≤ 0 := by
  obtain ⟨a, ha1, _, ha⟩ := exists_base h0 h1
  have key : ∀ δ > 0, ∀ x, G x → F x ≤ δ * a ^ size x := by
    intro δ hδ x hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 (poly_le_exp k ha1 hδ C)
    by_contra hcon
    have hlt : size x < N := by
      by_contra hge
      exact hcon ((hC x hx).trans (hN _ (not_lt.1 hge)))
    let 𝒯 : Set α := {x | size x ≤ N ∧ G x}
    have hT : 𝒯.Finite := (hfin N).subset fun x hx => hx.1
    obtain ⟨m, hm, hmax⟩ := Set.exists_max_image 𝒯 (fun x => F x - δ * a ^ size x) hT
      ⟨x, hlt.le, hx⟩
    have hmpos : 0 < F m - δ * a ^ size m :=
      (sub_pos.2 (not_le.1 hcon)).trans_le (hmax x ⟨hlt.le, hx⟩)
    have hall : ∀ y, G y → F y - δ * a ^ size y ≤ F m - δ * a ^ size m := by
      intro y hy
      rcases le_total (size y) N with h | h
      · exact hmax y ⟨h, hy⟩
      · exact (sub_nonpos.2 ((hC y hy).trans (hN _ h))).trans hmpos.le
    rcases hs : size m with _ | n
    · have := hz m hm.2 hs
      rw [hs, pow_zero] at hmpos
      linarith
    · obtain ⟨y, z, gy, gz, sy, sz, hF⟩ := hsub m hm.2 n hs
      have a1 := hall y gy
      have a2 := hall z gz
      rw [sy, hs] at a1
      rw [sz, hs] at a2
      have hq : 0 < 1 - p := by linarith
      have b1 := mul_le_mul_of_nonneg_left a1 hq.le
      have b2 := mul_le_mul_of_nonneg_left a2 h0.le
      have hp : 0 < δ * a ^ n := by positivity
      have b3 := mul_lt_mul_of_pos_left ha hp
      have e1 : a ^ (n + 1) = a ^ n * a := pow_succ _ _
      have e2 : a ^ (n + 2) = a ^ n * a ^ 2 := pow_add _ _ _
      rw [e1] at b1 b2
      rw [e2] at b2
      nlinarith
  have hp : 0 < a ^ size x := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := key (ε / a ^ size x) (by positivity) x hx
  rw [div_mul_cancel₀ _ hp.ne'] at this
  linarith

lemma max_principle_nat (h0 : 0 < p) (h1 : p < 1 / 2) {R : ℕ → ℝ} {C : ℝ} {k : ℕ}
    (hC : ∀ n, R n ≤ C * ((n : ℝ) + 1) ^ k) (hz : R 0 ≤ 0)
    (hsub : ∀ n, R (n + 1) ≤ (1 - p) * R n + p * R (n + 2)) (n : ℕ) : R n ≤ 0 :=
  max_principle h0 h1 (size := id) (G := fun _ => True) (fun N => finite_Iic N)
    (fun x _ => hC x) (fun x _ h => by rw [id] at h; rw [h]; exact hz)
    (fun x _ n h => ⟨n, n + 2, trivial, trivial, rfl, rfl, by rw [id] at h; rw [h]; exact hsub n⟩)
    n trivial

/-! ### The differences -/

/-- The difference at `(i, j)` that belongs to the curve `w`. -/
noncomputable def dif (p : ℝ) (w : ℕ → ℝ) (i j : ℕ) : ℝ := loss p w i j - gainX p (w j - i)

variable {w : ℕ → ℝ}

lemma dif_nil (j : ℕ) : dif p w 0 j = -gainX p (w j) := by simp [dif, loss]

lemma dif_step (h0 : 0 < p) (h1 : p < 1 / 2) (i j : ℕ) : dif p w (i + 1) j =
    1 + (1 - p) * dif p w i j +
      p * (loss p w (i + 1) (j + 1) - gainX p (w j - (i + 2 : ℕ))) := by
  have a := loss_step h0 h1 w i j
  have b := gainX_equation h1 (w j - (i + 1 : ℕ))
  rw [show w j - ((i + 1 : ℕ) : ℝ) + 1 = w j - i by push_cast; ring,
    show w j - ((i + 1 : ℕ) : ℝ) - 1 = w j - (i + 2 : ℕ) by push_cast; ring, neg_sub] at b
  rw [dif, dif]
  linear_combination a + b

lemma dif_max (h0 : 0 < p) (h1 : p < 1 / 2) (hw : Monotone w) (i j : ℕ) :
    max (dif p w i j) 0 = loss p w i j ∧ min (dif p w i j) 0 = -gainX p (w j - i) := by
  rcases le_total (i : ℝ) (w j) with h | h
  · rw [dif, loss_eq_zero hw i j h]
    have := gainX_nonneg h0 h1 (w j - i)
    constructor
    · rw [max_eq_right (by linarith)]
    · rw [min_eq_left (by linarith)]; ring
  · rw [dif, gainX_of_nonpos (by linarith : w j - i ≤ 0)]
    have := loss_nonneg h0 h1 w i j
    constructor
    · rw [max_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith)]; ring

/-- The sum of the differences along a diagonal. -/
noncomputable def diag (p : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), dif p w i (n - i)

lemma diag_step (h0 : 0 < p) (h1 : p < 1 / 2) (n : ℕ) : diag p w (n + 1) =
    (1 - p) * diag p w n + p * diag p w (n + 2) + (upd p w (n + 1) - gainX p (w (n + 1))) := by
  have e1 : diag p w (n + 1) = ∑ i ∈ Finset.range (n + 1),
      (1 + (1 - p) * dif p w i (n - i) + p * (loss p w (i + 1) (n - i + 1) -
        gainX p (w (n - i) - (i + 2 : ℕ)))) - gainX p (w (n + 1)) := by
    rw [diag, Finset.sum_range_succ', dif_nil, Nat.sub_zero, ← sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right, dif_step h0 h1]
  have e2 : ∑ i ∈ Finset.range (n + 2 + 1), loss p w i (n + 2 - i) =
      ∑ i ∈ Finset.range (n + 1), loss p w (i + 1) (n - i + 1) + loss p w (n + 2) 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [loss, add_zero, Nat.sub_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [show n + 2 - (i + 1) = n - i + 1 by omega]
  have e3 : ∑ i ∈ Finset.range (n + 2 + 1), gainX p (w (n + 2 - i) - i) =
      ∑ i ∈ Finset.range (n + 1), gainX p (w (n - i) - (i + 2 : ℕ)) + gainX p (w (n + 1) - 1) +
        gainX p (w (n + 2)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, sub_zero, zero_add, Nat.cast_one, Nat.sub_zero]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show n + 2 - (i + 1 + 1) = n - i by omega]
  have e4 : diag p w (n + 2) = ∑ i ∈ Finset.range (n + 1), loss p w (i + 1) (n - i + 1) +
      loss p w (n + 2) 0 - (∑ i ∈ Finset.range (n + 1), gainX p (w (n - i) - (i + 2 : ℕ)) +
        gainX p (w (n + 1) - 1) + gainX p (w (n + 2))) := by
    rw [← e2, ← e3, ← Finset.sum_sub_distrib]; rfl
  rw [e1, e4, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← diag, upd]
  push_cast
  ring

lemma dif_abs_le (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsCurve w) :
    ∃ C, 0 ≤ C ∧ ∀ i j : ℕ, |dif p w i j| ≤ C * ((i : ℝ) + j + 1) := by
  obtain ⟨M, hM⟩ := hw.growth
  have hM0 : 0 ≤ M := by have := hM 0; rw [hw.zero] at this; simpa using this
  have hq : 0 < 1 - p := by linarith
  have hh : 0 < 1 - 2 * p := by linarith
  refine ⟨1 / (1 - p) + M / (1 - 2 * p), by positivity, fun i j => ?_⟩
  have a := loss_nonneg h0 h1 w i j
  have b := loss_le h0 h1 w i j
  have c := gainX_nonneg h0 h1 (w j - i)
  have d : gainX p (w j - i) ≤ M / (1 - 2 * p) * (j + 1) :=
    calc _ ≤ gainX p (w j) := gainX_mono h0 h1 (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
      _ ≤ w j / (1 - 2 * p) := gainX_le h0 h1 (hw.nonneg j)
      _ ≤ M * (j + 1) / (1 - 2 * p) := by gcongr; exact hM j
      _ = _ := by ring
  have e : (i : ℝ) / (1 - p) = 1 / (1 - p) * i := by ring
  have f1 : 0 ≤ 1 / (1 - p) * ((j : ℝ) + 1) := by positivity
  have f2 : 0 ≤ M / (1 - 2 * p) * (i : ℝ) := by positivity
  have f3 : 0 ≤ 1 / (1 - p) * (i : ℝ) := by positivity
  have f4 : 0 ≤ M / (1 - 2 * p) * ((j : ℝ) + 1) := by positivity
  rw [dif, abs_le]
  constructor <;> nlinarith

lemma diag_abs_le (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsCurve w) :
    ∃ C, ∀ n : ℕ, |diag p w n| ≤ C * ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨C, _, hC⟩ := dif_abs_le h0 h1 hw
  refine ⟨C, fun n => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (C * ((n : ℝ) + 1)) fun i hi => ?_).trans (le_of_eq ?_))
  · refine (hC _ _).trans (le_of_eq ?_)
    rw [Nat.cast_sub (by have := Finset.mem_range.1 hi; omega)]
    ring
  · rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-! ### No clipping -/

lemma diag_nil (hw : IsCurve w) : diag p w 0 = 0 := by
  rw [diag, zero_add, Finset.sum_range_one, dif_nil, hw.zero, gainX_of_nonpos le_rfl, neg_zero]

lemma diag_one (hw : IsCurve w) : diag p w 1 = loss p w 1 0 - gainX p (w 1) := by
  have a : gainX p ((0 : ℝ) - (1 : ℕ)) = 0 := gainX_of_nonpos (by norm_num)
  rw [diag, Finset.sum_range_succ, Finset.sum_range_one, dif_nil, dif, Nat.sub_self, hw.zero, a,
    Nat.sub_zero]
  ring

lemma one_le_loss (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsCurve w) : 1 ≤ loss p w 1 0 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, loss_step h0 h1, hw.zero, clip_of_one_le (by norm_num)]
  have a := loss_nonneg h0 h1 w (0 + 1) (0 + 1)
  simp only [loss, mul_zero, add_zero] at a ⊢
  nlinarith

lemma IsFixed.diag_nonpos (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) (n : ℕ) :
    diag p w n ≤ 0 := by
  obtain ⟨C, hC⟩ := diag_abs_le h0 h1 hw.toIsCurve
  refine max_principle_nat h0 h1 (fun n => (le_abs_self _).trans (hC n))
    (diag_nil hw.toIsCurve).le (fun n => ?_) n
  rw [diag_step h0 h1, hw.eq (n + 1) (by omega)]
  linarith [le_max_right 0 (upd p w (n + 1))]

lemma IsFixed.gain_one (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) :
    1 ≤ gainX p (w 1) := by
  have a := hw.diag_nonpos h0 h1 1
  rw [diag_one hw.toIsCurve] at a
  linarith [one_le_loss h0 h1 hw.toIsCurve]

lemma IsFixed.gain_eq (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) :
    ∀ j, 1 ≤ j → gainX p (w j) = upd p w j := by
  have hr := ratio_lt_one h0 h1
  have pos : ∀ j, 1 ≤ j → 0 < upd p w j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      have a := hw.gain_one h0 h1
      rw [hw.eq 1 le_rfl] at a
      rcases le_max_iff.1 a with h | h
      · norm_num at h
      · linarith
    | succ j _ ih => linarith [upd_succ h0 h1 hw.mono j]
  intro j hj
  rw [hw.eq j hj, max_eq_right (pos j hj).le]

lemma IsFixed.strictMono (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) : StrictMono w := by
  have hr := ratio_lt_one h0 h1
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [← gainX_lt_iff h0 h1 (hw.nonneg _) (hw.nonneg _)]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [hw.zero, gainX_of_nonpos le_rfl]
    linarith [hw.gain_one h0 h1]
  · rw [hw.gain_eq h0 h1 j hj, hw.gain_eq h0 h1 (j + 1) (by omega)]
    linarith [upd_succ h0 h1 hw.mono j]

lemma IsFixed.diag_eq (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) (n : ℕ) :
    diag p w n = 0 := by
  refine le_antisymm (hw.diag_nonpos h0 h1 n) ?_
  obtain ⟨C, hC⟩ := diag_abs_le h0 h1 hw.toIsCurve
  have := max_principle_nat h0 h1 (R := fun n => -diag p w n)
    (fun n => (neg_le_abs _).trans (hC n)) (by rw [diag_nil hw.toIsCurve, neg_zero])
    (fun n => by
      rw [diag_step h0 h1, hw.gain_eq h0 h1 (n + 1) (by omega)]
      linarith) n
  linarith

/-- The value of the curve at `1` is less than one. -/
lemma IsFixed.one_lt (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) : w 1 < 1 := by
  by_contra h
  have hq : 0 < 1 - p := by linarith
  have a := hw.diag_eq h0 h1 1
  rw [diag_one hw.toIsCurve, show (1 : ℕ) = 0 + 1 from rfl, loss_step h0 h1,
    loss_eq_zero hw.mono (0 + 1) (0 + 1) (by push_cast; simpa using not_lt.1 h)] at a
  have b := le_gainX h0 h1 (hw.nonneg 1)
  have c := clip_le_one (((0 + 1 : ℕ) : ℝ) - w 0)
  have d : 1 / (1 - p) ≤ w 1 / (1 - p) := by gcongr; exact not_lt.1 h
  have e : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ hq]; linarith
  simp only [loss, mul_zero, add_zero, zero_add] at a c
  linarith

/-! ### The potential of the differences -/

/-- A function on the states whose differences along the diagonals are `dif`. -/
noncomputable def pot (p : ℝ) (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | i, j + 1 => pot p w (i + 1) j - dif p w i j

lemma pot_eq (j : ℕ) : ∀ i, pot p w i j = -∑ m ∈ Finset.range j, dif p w (i + m) (j - 1 - m) := by
  induction j with
  | zero => intro i; simp [pot]
  | succ j ih =>
    intro i
    rw [pot, ih, Finset.sum_range_succ', neg_add, ← sub_eq_add_neg]
    congr 2
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show i + 1 + m = i + (m + 1) by ring, show j - 1 - m = j + 1 - 1 - (m + 1) by omega]

lemma IsFixed.pot_nil (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) (j : ℕ) :
    pot p w 0 j = 0 := by
  rcases j with _ | j
  · rfl
  · have := hw.diag_eq h0 h1 j
    rw [diag] at this
    rw [pot_eq]
    simpa using this

/-- The defect of the potential in the optimality equation at `(i + 1, j)` depends on `i + j` only,
if the service term is taken as `pot p w i j`. For `i ≥ 1` the service leads to `(i, j)`. For
`i = 0` it leads to `(j, 0)` instead, and there the potential is `0`, as is `pot p w 0 j` for a
fixed curve (`IsFixed.pot_nil`). -/
lemma pot_defect (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsCurve w) (j : ℕ) : ∀ i,
    pot p w (i + 1) j - (i + 1 : ℕ) - (1 - p) * pot p w i j -
      p * min (pot p w (i + 2) j) (pot p w (i + 1) (j + 1)) =
        p * loss p w (i + 1 + j) 0 - (i + 1 + j : ℕ) := by
  induction j with
  | zero =>
    intro i
    have a : dif p w (i + 1) 0 = loss p w (i + 1) 0 := by
      rw [dif, hw.zero, gainX_of_nonpos (by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])]
      ring
    simp only [pot, a, add_zero]
    rw [min_eq_right (by linarith [loss_nonneg h0 h1 w (i + 1) 0])]
    ring
  | succ j ih =>
    intro i
    have e := ih (i + 1)
    have a := (dif_max h0 h1 hw.mono (i + 1) (j + 1)).1
    have b := (dif_max h0 h1 hw.mono (i + 2) j).2
    have c := dif_step (w := w) h0 h1 i j
    have k1 : pot p w (i + 1) (j + 1) = pot p w (i + 2) j - dif p w (i + 1) j := rfl
    have k2 : pot p w i (j + 1) = pot p w (i + 1) j - dif p w i j := rfl
    have k3 : pot p w (i + 1) (j + 1 + 1) = pot p w (i + 2) (j + 1) - dif p w (i + 1) (j + 1) := rfl
    have k4 : pot p w (i + 2) (j + 1) = pot p w (i + 3) j - dif p w (i + 2) j := rfl
    have m1 : min (pot p w (i + 2) (j + 1)) (pot p w (i + 1) (j + 1 + 1)) =
        pot p w (i + 2) (j + 1) - loss p w (i + 1) (j + 1) := by
      rw [k3, ← a]
      rcases le_total (dif p w (i + 1) (j + 1)) 0 with h | h
      · rw [max_eq_right h, min_eq_left (by linarith)]; ring
      · rw [max_eq_left h, min_eq_right (by linarith)]
    have m2 : min (pot p w (i + 1 + 2) j) (pot p w (i + 1 + 1) (j + 1)) =
        pot p w (i + 2) (j + 1) - gainX p (w j - (i + 2 : ℕ)) := by
      rw [show i + 1 + 2 = i + 3 from rfl, show i + 1 + 1 = i + 2 from rfl, k4]
      rcases le_total (dif p w (i + 2) j) 0 with h | h
      · rw [min_eq_left h] at b
        rw [min_eq_left (by linarith), b]; ring
      · rw [min_eq_right h] at b
        rw [min_eq_right (by linarith)]; linarith
    rw [m1, k1, k2]
    rw [m2] at e
    rw [show i + 1 + (j + 1) = i + 1 + 1 + j by ring]
    push_cast at e ⊢
    rw [← e]
    push_cast at c
    linear_combination -c

/-! ### The correction along the diagonals -/

/-- The increments of the correction. -/
noncomputable def incr (p : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 / (1 - p) * ∑' k : ℕ, (p / (1 - p)) ^ k * ((n + 1 + k : ℕ) - p * loss p w (n + 1 + k) 0)

lemma defect_bounds (h0 : 0 < p) (h1 : p < 1 / 2) (n : ℕ) :
    0 ≤ (n : ℝ) - p * loss p w n 0 ∧ (n : ℝ) - p * loss p w n 0 ≤ n := by
  have hq : 0 < 1 - p := by linarith
  have a := loss_nonneg h0 h1 w n 0
  have b := mul_le_mul_of_nonneg_left (loss_le h0 h1 w n 0) h0.le
  have c : p * (n / (1 - p)) = p / (1 - p) * n := by ring
  have d := mul_le_mul_of_nonneg_right (ratio_lt_one h0 h1).le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  constructor
  · linarith
  · have := mul_nonneg h0.le a; linarith

lemma summable_mass (h0 : 0 < p) (h1 : p < 1 / 2) :
    Summable fun k : ℕ => (p / (1 - p)) ^ k * ((k : ℝ) + 1) := by
  have r0 := ratio_pos h0 h1
  have r1 := ratio_lt_one h0 h1
  have a := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖p / (1 - p)‖ < 1 by rwa [Real.norm_of_nonneg r0.le])
  refine (a.add (summable_geometric_of_lt_one r0.le r1)).congr fun k => ?_
  simp only [pow_one]
  ring

lemma incr_term_le (h0 : 0 < p) (h1 : p < 1 / 2) (n k : ℕ) :
    0 ≤ (p / (1 - p)) ^ k * ((n + 1 + k : ℕ) - p * loss p w (n + 1 + k) 0) ∧
    (p / (1 - p)) ^ k * ((n + 1 + k : ℕ) - p * loss p w (n + 1 + k) 0) ≤
      ((n : ℝ) + 1) * ((p / (1 - p)) ^ k * ((k : ℝ) + 1)) := by
  have hr := pow_pos (ratio_pos h0 h1) k
  obtain ⟨a, b⟩ := defect_bounds (w := w) h0 h1 (n + 1 + k)
  refine ⟨mul_nonneg hr.le a, ?_⟩
  calc _ ≤ (p / (1 - p)) ^ k * ((n + 1 + k : ℕ) : ℝ) := mul_le_mul_of_nonneg_left b hr.le
    _ ≤ (p / (1 - p)) ^ k * (((n : ℝ) + 1) * (k + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hr.le
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    _ = _ := by ring

lemma incr_summable (h0 : 0 < p) (h1 : p < 1 / 2) (n : ℕ) :
    Summable fun k : ℕ => (p / (1 - p)) ^ k * ((n + 1 + k : ℕ) - p * loss p w (n + 1 + k) 0) :=
  .of_nonneg_of_le (fun k => (incr_term_le h0 h1 n k).1) (fun k => (incr_term_le h0 h1 n k).2)
    ((summable_mass h0 h1).mul_left _)

lemma incr_step (h0 : 0 < p) (h1 : p < 1 / 2) (n : ℕ) :
    (1 - p) * incr p w n = ((n + 1 : ℕ) - p * loss p w (n + 1) 0) + p * incr p w (n + 1) := by
  have hq : 1 - p ≠ 0 := by linarith
  rw [incr, (incr_summable h0 h1 n).tsum_eq_zero_add, incr]
  have : ∑' k : ℕ, (p / (1 - p)) ^ (k + 1) *
      ((n + 1 + (k + 1) : ℕ) - p * loss p w (n + 1 + (k + 1)) 0) = p / (1 - p) *
      ∑' k : ℕ, (p / (1 - p)) ^ k * ((n + 1 + 1 + k : ℕ) - p * loss p w (n + 1 + 1 + k) 0) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [show n + 1 + (k + 1) = n + 1 + 1 + k by ring, pow_succ]
    ring
  rw [this]
  simp only [pow_zero, one_mul, add_zero]
  field_simp

lemma incr_bounds (h0 : 0 < p) (h1 : p < 1 / 2) :
    ∃ B, 0 ≤ B ∧ ∀ n : ℕ, |incr p w n| ≤ B * ((n : ℝ) + 1) := by
  have hq : 0 < 1 - p := by linarith
  have hr := ratio_pos h0 h1
  refine ⟨1 / (1 - p) * ∑' k : ℕ, (p / (1 - p)) ^ k * ((k : ℝ) + 1),
    mul_nonneg (by positivity) (tsum_nonneg fun k => by positivity), fun n => ?_⟩
  rw [incr, abs_of_nonneg (mul_nonneg (by positivity)
    (tsum_nonneg fun k => (incr_term_le h0 h1 n k).1)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm, ← tsum_mul_left]
  exact (incr_summable h0 h1 n).tsum_le_tsum (fun k => (incr_term_le h0 h1 n k).2)
    ((summable_mass h0 h1).mul_left _)

/-- The number of customers in a state. -/
def size (x : ℕ × ℕ) : ℕ := x.1 + x.2

/-- A solution of the optimality equation on the states. -/
structure IsSolution (p : ℝ) (U : ℕ × ℕ → ℝ) : Prop where
  zero : U (0, 0) = 0
  eq : ∀ i j : ℕ, U (i + 1, j) = (i + 1 : ℕ) + (1 - p) * U (serve (i + 1, j)) +
    p * min (U (i + 2, j)) (U (i + 1, j + 1))
  nonneg : ∀ x, IsState x → 0 ≤ U x
  growth : ∃ C, ∃ k : ℕ, 0 ≤ C ∧ ∀ x, |U x| ≤ C * ((size x : ℝ) + 1) ^ k

/-- The solution that belongs to the curve. -/
noncomputable def sol (p : ℝ) (w : ℕ → ℝ) (x : ℕ × ℕ) : ℝ :=
  pot p w x.1 x.2 + ∑ m ∈ Finset.range (size x), incr p w m

lemma isState_serve {x : ℕ × ℕ} (h : IsState x) : IsState (serve x) := by
  obtain ⟨i, j⟩ := x
  match i with
  | 0 => simp [serve, IsState]
  | 1 => simp [serve, IsState]
  | i + 2 => simp [serve, IsState]

lemma size_serve (i j : ℕ) : size (serve (i + 1, j)) = i + j := by
  match i with
  | 0 => simp [serve, size]
  | i + 1 => simp [serve, size]

lemma sol_growth (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsCurve w) :
    ∃ C, ∃ k : ℕ, 0 ≤ C ∧ ∀ x, |sol p w x| ≤ C * ((size x : ℝ) + 1) ^ k := by
  obtain ⟨C, hC0, hC⟩ := dif_abs_le h0 h1 hw
  obtain ⟨B, hB0, hB⟩ := incr_bounds (w := w) h0 h1
  refine ⟨C + B, 2, by positivity, fun x => ?_⟩
  obtain ⟨i, j⟩ := x
  have a : |pot p w i j| ≤ C * ((i : ℝ) + j + 1) ^ 2 := by
    rw [pot_eq, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (C * ((i : ℝ) + j + 1)) fun m hm => ?_).trans ?_)
    · refine (hC _ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      have := Finset.mem_range.1 hm
      have : i + m + (j - 1 - m) + 1 ≤ i + j + 1 := by omega
      exact_mod_cast this
    · rw [Finset.card_range, nsmul_eq_mul, sq]
      have : (0 : ℝ) ≤ C * ((i : ℝ) + j + 1) := by positivity
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith
  have b : |∑ m ∈ Finset.range (i + j), incr p w m| ≤ B * ((i : ℝ) + j + 1) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (B * ((i : ℝ) + j + 1)) fun m hm => ?_).trans ?_)
    · refine (hB _).trans (mul_le_mul_of_nonneg_left ?_ hB0)
      have := Finset.mem_range.1 hm
      have : m + 1 ≤ i + j + 1 := by omega
      exact_mod_cast this
    · rw [Finset.card_range, nsmul_eq_mul, sq]
      have : (0 : ℝ) ≤ B * ((i : ℝ) + j + 1) := by positivity
      push_cast
      nlinarith
  rw [sol, size]
  refine (abs_add_le _ _).trans ?_
  push_cast
  linarith

lemma sol_sub (i j : ℕ) : sol p w (i + 1, j) - sol p w (i, j + 1) = dif p w i j := by
  rw [sol, sol, size, size, show (i + 1, j).1 + (i + 1, j).2 = i + 1 + j from rfl,
    show (i, j + 1).1 + (i, j + 1).2 = i + 1 + j by simp only; ring]
  simp only [pot]
  ring

lemma IsFixed.sol_edge (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) (j : ℕ) :
    sol p w (0, j) = sol p w (j, 0) := by
  simp [sol, hw.pot_nil h0 h1, size, pot]

lemma IsFixed.sol_serve (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) (i j : ℕ) :
    sol p w (serve (i + 1, j)) = sol p w (i, j) := by
  match i with
  | 0 => rw [hw.sol_edge h0 h1]; rfl
  | i + 1 => rfl

theorem IsFixed.isSolution (h0 : 0 < p) (h1 : p < 1 / 2) (hw : IsFixed p w) :
    IsSolution p (sol p w) := by
  have eq : ∀ i j : ℕ, sol p w (i + 1, j) = (i + 1 : ℕ) + (1 - p) * sol p w (serve (i + 1, j)) +
      p * min (sol p w (i + 2, j)) (sol p w (i + 1, j + 1)) := by
    intro i j
    rw [hw.sol_serve h0 h1]
    have a := pot_defect h0 h1 hw.toIsCurve j i
    have b := incr_step (w := w) h0 h1 (i + j)
    simp only [sol, size]
    rw [show i + 2 + j = i + j + 1 + 1 by ring, show i + 1 + (j + 1) = i + j + 1 + 1 by ring,
      show i + 1 + j = i + j + 1 by ring, min_add_add_right]
    rw [show i + 1 + j = i + j + 1 by ring] at a
    simp only [Finset.sum_range_succ]
    linear_combination a + b
  have gr := sol_growth h0 h1 hw.toIsCurve
  refine ⟨by simp [sol, pot, size], eq, fun x hx => ?_, gr⟩
  obtain ⟨C, k, _, hC⟩ := gr
  have := max_principle h0 h1 (size := size) (G := IsState) (F := fun x => -sol p w x)
    (C := C) (k := k) (fun N => ?_) (fun x _ => (neg_le_abs _).trans (hC x)) ?_ ?_ x hx
  · linarith
  · refine ((finite_Iic N).prod (finite_Iic N)).subset fun x hx => ?_
    simp only [mem_ofPred_eq, size] at hx
    simp only [mem_prod, mem_Iic]
    omega
  · rintro ⟨i, j⟩ _ hs
    simp only [size] at hs
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp [sol, pot, size]
  · rintro ⟨i, j⟩ hx n hs
    rcases i with _ | i
    · have := hx rfl
      simp only [size] at hs this
      omega
    simp only [size] at hs
    have hi : (0 : ℝ) ≤ (i + 1 : ℕ) := Nat.cast_nonneg _
    rcases le_total (sol p w (i + 2, j)) (sol p w (i + 1, j + 1)) with h | h
    · refine ⟨serve (i + 1, j), (i + 2, j), isState_serve hx, by simp [IsState],
        by rw [size_serve]; omega, by simp only [size]; omega, ?_⟩
      rw [eq, min_eq_left h]; linarith
    · refine ⟨serve (i + 1, j), (i + 1, j + 1), isState_serve hx, by simp [IsState],
        by rw [size_serve]; omega, by simp only [size]; omega, ?_⟩
      rw [eq, min_eq_right h]; linarith

end

end OptimalSwitchingCurveForTwoQueuePolling
