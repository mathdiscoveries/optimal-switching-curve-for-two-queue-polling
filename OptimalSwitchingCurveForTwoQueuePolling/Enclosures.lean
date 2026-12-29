/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Approximation
public import OptimalSwitchingCurveForTwoQueuePolling.Horizon

/-!
# Effective enclosures for the polling problem

For 0 < p < 1/2 a rational approximation procedure for p gives rational
approximations to D, W, the displacement and its difference from K.
The truncation search uses a rational exponential factor so its stopping
criterion can be checked exactly.
-/

@[expose] public section
namespace OptimalSwitchingCurveForTwoQueuePolling
open Filter
open scoped Topology

namespace Approx
variable {p : ℝ}

/-- Evaluate a finite Bellman tree to the requested accuracy. -/
def finiteValue (P : Approx p) : (n : ℕ) → (x : ℕ × ℕ) → Approx (horizon p n x)
  | 0, _ => by rw [horizon]; exact zero
  | n+1, x => by
    rw [horizon]
    by_cases e : x.1 = 0
    · rw [ite_eq_left e]; exact zero
    rw [ite_eq_right e]
    exact (nat x.1).add ((P.mul ((finiteValue P n (arrive x true)).smaller
      (finiteValue P n (arrive x false)))).add ((one.sub P).mul (finiteValue P n (serve x))))

/-- Find a rational upper load strictly inside the stability interval. -/
def upperLoad (P : Approx p) (hp : p < 1/2) : {b : ℚ // p < (b : ℝ) ∧ b < 1/2} := by
  have ex : ∃ n, P.sample n + tick n < 1/2 := by
    have h := P.sample_lim.add tick_lim
    rw [add_zero] at h
    obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hp)).exists
    refine ⟨n, ?_⟩
    rw [lt_div_iff₀ (by norm_num)]
    exact_mod_cast (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hn
  let n := Nat.find ex
  refine ⟨P.sample n + tick n, ?_, Nat.find_spec ex⟩
  push_cast
  linarith [(abs_lt.mp (P.sample_spec n)).2]

/-- A rational majorant for all loads up to the chosen upper load. -/
def parameters (P : Approx p) (h0 : 0 < p) (h1 : p < 1/2) :
    {z : ℚ × ℚ // 1 < (z.1 : ℝ) ∧ 0 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) < 1 ∧
      ((1-p)+p*(z.1 : ℝ)^2)/(z.1 : ℝ) ≤ (z.2 : ℝ)} := by
  obtain ⟨b, hp, hb⟩ := P.upperLoad h1
  let a := 1/(2*b)
  refine ⟨(a, ((1-b)+b*a^2)/a), ?_⟩
  have b0 := h0.trans hp
  have b1 : (b : ℝ) < 1/2 := by
    rw [lt_div_iff₀ (by norm_num)]
    exact_mod_cast (lt_div_iff₀ (by norm_num : (0 : ℚ) < 2)).mp hb
  have e : (a : ℝ) * b = 1/2 := by unfold a; push_cast; field_simp
  have ha : 1 < (a : ℝ) := by nlinarith
  have a0 : 0 < (a : ℝ) := by linarith
  dsimp only
  push_cast
  refine ⟨ha, div_nonneg (add_nonneg (by linarith) (by positivity)) a0.le, ?_,
    uniform_factor hp.le ha⟩
  rw [div_lt_one a0]
  nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < 1/2-(b : ℝ) by linarith),
    congrArg (fun z : ℝ => z*(a : ℝ)) e]

/-- Evaluate the closed tail bound in rational arithmetic. -/
def tailQ (a t : ℚ) (N n : ℕ) : ℚ :=
  a^N * t^n * (((N : ℚ)+n)/(1-t) + t/(1-t)^2)

lemma cast_tailQ (a t : ℚ) (N n : ℕ) :
    (tailQ a t N n : ℝ) = remainder a t N n := by simp [tailQ, remainder]

/-- Split the requested error between truncation and evaluation of the tree. -/
def busyValue (P : Approx p) (h0 : 0 < p) (h1 : p < 1/2) {x : ℕ × ℕ}
    (hx : IsState x) : Approx (value p x) := by
  intro δ hδ
  obtain ⟨⟨a,t⟩, ha, hz, ht, hf⟩ := P.parameters h0 h1
  have ex : ∃ n, tailQ a t (size x) n < δ/2 := by
    have d : 0 < (δ : ℝ)/2 := by positivity
    obtain ⟨n, hn⟩ := ((remainder_zero hz ht a (size x)).eventually (gt_mem_nhds d)).exists
    rw [← cast_tailQ] at hn
    exact ⟨n, by exact_mod_cast hn⟩
  let n := Nat.find ex
  obtain ⟨q, hq⟩ := P.finiteValue n x (δ/2) (by positivity)
  refine ⟨q, ?_⟩
  have hs : (tailQ a t (size x) n : ℝ) < (δ : ℝ)/2 := by exact_mod_cast Nat.find_spec ex
  rw [cast_tailQ] at hs
  have h := horizon_error h0 h1 ha hz ht hf hx n
  push_cast at hq
  rw [abs_lt] at hq ⊢
  constructor <;> linarith

/-- The action difference at a nonempty state. -/
def difference (P : Approx p) (h0 : 0 < p) (h1 : p < 1/2) {i : ℕ} (hi : 1 ≤ i)
    (j : ℕ) : Approx (diffD p i j) :=
  (P.busyValue h0 h1 (isState_succ i j)).sub (P.busyValue h0 h1 (isState_of_pos hi))

def two : Approx 2 := by simpa using rat 2

def four : Approx 4 := by
  simpa using rat 4

def ratioPower (P : Approx p) (h1 : p < 1/2) : (k : ℕ) → Approx ((p/(1-p))^k)
  | 0 => by rw [pow_zero]; exact one
  | n+1 => by
    rw [pow_succ]
    exact (ratioPower P h1 n).mul (P.div (one.sub P) (by linarith))

def grid (P : Approx p) (h1 : p < 1/2) (k : ℕ) : Approx (gridH p k) := by
  have hh : 0 < 1-2*p := by linarith
  let H := one.sub (two.mul P)
  exact ((nat k).sub ((P.div H hh).mul (one.sub (P.ratioPower h1 k)))).div H hh

/-- Evaluate H at a rational argument, taking the floor in the rationals. -/
def gain (P : Approx p) (h1 : p < 1/2) (q : ℚ) : Approx (gainH p q) := by
  have ef : ⌊(q : ℝ)⌋₊ = ⌊q⌋₊ := by
    by_cases h : 0 ≤ q
    · rw [Nat.floor_eq_iff (by exact_mod_cast h : 0 ≤ (q : ℝ))]
      exact ⟨by exact_mod_cast Nat.floor_le h, by exact_mod_cast Nat.lt_floor_add_one q⟩
    · have hn : (q : ℝ) < 0 := by exact_mod_cast not_le.mp h
      rw [Nat.floor_of_nonpos hn.le, Nat.floor_of_nonpos (not_le.mp h).le]
  rw [gainH, ef]
  let k := ⌊q⌋₊
  exact (P.grid h1 k).add (((rat q).sub (nat k)).mul ((P.grid h1 (k+1)).sub (P.grid h1 k)))

/-- Invert H using strict comparisons on either side of the root. -/
def curve (P : Approx p) (h0 : 0 < p) (h1 : p < 1/2) (j : ℕ) : Approx (curveW p j) := by
  have hw := curveW_isFixed h0 h1
  let X := (P.busyValue h0 h1 (isState_succ j 0)).sub (P.busyValue h0 h1 (isState_succ 0 j))
  refine crossing (hw.nonneg j) (f := fun q => gainH p q - (value p (j+1,0) - value p (1,j)))
    (fun q => (P.gain h1 q).sub X) ?_ ?_
  · intro q hq
    have h : 0 ≤ (q : ℝ) := by exact_mod_cast hq
    rw [sub_neg, hw.gain_value h0 h1, ← gainX_of_nonneg h]
    exact gainX_lt_iff h0 h1 h (hw.nonneg j)
  · intro q hq
    have h : 0 ≤ (q : ℝ) := by exact_mod_cast hq
    rw [sub_pos, hw.gain_value h0 h1, ← gainX_of_nonneg h]
    exact gainX_lt_iff h0 h1 (hw.nonneg j) h

def root (P : Approx p) (h0 : 0 < p) (h1 : p < 1/2) : Approx (rootT p) :=
  (one.sub ((one.sub (four.mul (P.power 2))).sqrt (by nlinarith))).div
    (two.mul P) (by linarith)

@[macro_inline] def squared {x : ℝ} (X : Approx x) : Approx (x^2) := by
  rw [sq]
  exact X.mul X

@[macro_inline] def cubed {x : ℝ} (X : Approx x) : Approx (x^3) := by
  rw [pow_succ]
  exact X.squared.mul X

def offset (P : Approx p) (h0 : 0 < p) (h1 : p < 1/2) : Approx (interceptK p) := by
  let T := P.root h0 h1
  have hs := (consts h0 h1).s_pos
  exact (T.squared.div (one.sub T).squared (pow_pos hs _)).add
    (T.cubed.div two (by norm_num))

def displacement (P : Approx p) (h0 : 0 < p) (h1 : p < 1/2) (j : ℕ) :
    Approx (curveW p j - slopeS p * j) :=
  (P.curve h0 h1 j).sub ((one.sub (P.root h0 h1)).mul (nat j))

def comparison (P : Approx p) (h0 : 0 < p) (h1 : p < 1/2) (j : ℕ) :
    Approx (curveW p j - slopeS p * j - interceptK p) :=
  (P.displacement h0 h1 j).sub (P.offset h0 h1)

/-- Accuracy of the rational outputs for the two quantities and the comparison in §12. -/
theorem effective_enclosures (P : Approx p) (h0 : 0 < p) (h1 : p < 1/2) {i : ℕ}
    (hi : 1 ≤ i) (j : ℕ) (δ : ℚ) (hδ : 0 < δ) :
    |diffD p i j - ((P.difference h0 h1 hi j δ hδ).1 : ℝ)| < δ ∧
    |curveW p j - slopeS p * j - ((P.displacement h0 h1 j δ hδ).1 : ℝ)| < δ ∧
    |curveW p j - slopeS p * j - interceptK p - ((P.comparison h0 h1 j δ hδ).1 : ℝ)| < δ :=
  ⟨(P.difference h0 h1 hi j δ hδ).2, (P.displacement h0 h1 j δ hδ).2,
    (P.comparison h0 h1 j δ hδ).2⟩

theorem interval_sign {l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    (u - l < |x| → u < 0 ∨ 0 < l) ∧ (x = 0 → l ≤ 0 ∧ 0 ≤ u) := by
  constructor
  · intro h
    rcases le_total 0 x with h' | h'
    · rw [abs_of_nonneg h'] at h
      exact Or.inr (by linarith)
    · rw [abs_of_nonpos h'] at h
      exact Or.inl (by linarith)
  · rintro rfl
    exact ⟨hl, hu⟩

/-- At equality no valid enclosure can certify a strict sign. -/
theorem equality {x : ℝ} (X : Approx x) (hx : x = 0) (n : ℕ) :
    -tick n < X.sample n ∧ X.sample n < tick n := by
  subst x
  have h := X.sample_spec n
  rw [zero_sub, abs_neg, abs_lt] at h
  exact_mod_cast h

end Approx
end OptimalSwitchingCurveForTwoQueuePolling
