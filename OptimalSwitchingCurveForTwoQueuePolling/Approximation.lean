/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Defs
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Order.Group.MinMax

/-!
# Rational queries

An approximation procedure answers each positive rational tolerance with a
rational number strictly within that tolerance. Arithmetic uses only rational
data from such replies. For an increasing crossing, a search over pairs of
natural numbers refines the precision and explores the rational grid together.
-/

@[expose] public section
namespace OptimalSwitchingCurveForTwoQueuePolling
open Filter
open scoped Topology

/-- A load oracle or a derived approximation procedure. The real is the specification. -/
def Approx (x : ℝ) := ∀ δ : ℚ, 0 < δ → {r : ℚ // |x - (r : ℝ)| < (δ : ℝ)}

namespace Approx
variable {x y : ℝ}

def rat (q : ℚ) : Approx (q : ℝ) :=
  fun δ h => ⟨q, by simpa using (show (0 : ℝ) < δ by exact_mod_cast h)⟩

def nat (n : ℕ) : Approx (n : ℝ) := by
  simpa using rat n

def one : Approx 1 := by simpa using rat 1
def zero : Approx 0 := by simpa using rat 0

@[macro_inline] def add (X : Approx x) (Y : Approx y) : Approx (x+y) := by
  intro δ h
  obtain ⟨r, hr⟩ := X (δ/2) (by positivity)
  obtain ⟨s, hs⟩ := Y (δ/2) (by positivity)
  refine ⟨r+s, ?_⟩
  push_cast at *
  rw [abs_lt] at *
  constructor <;> linarith

@[macro_inline] def sub (X : Approx x) (Y : Approx y) : Approx (x-y) := by
  intro δ h
  obtain ⟨r, hr⟩ := X (δ/2) (by positivity)
  obtain ⟨s, hs⟩ := Y (δ/2) (by positivity)
  refine ⟨r-s, ?_⟩
  push_cast at *
  rw [abs_lt] at *
  constructor <;> linarith

@[macro_inline] def smaller (X : Approx x) (Y : Approx y) : Approx (min x y) := by
  intro δ h
  obtain ⟨r, hr⟩ := X δ h
  obtain ⟨s, hs⟩ := Y δ h
  refine ⟨min r s, ?_⟩
  rw [Rat.cast_min]
  exact (abs_min_sub_min_le_max _ _ _ _).trans_lt (max_lt hr hs)

@[macro_inline] def mul (X : Approx x) (Y : Approx y) : Approx (x*y) := by
  intro δ h
  obtain ⟨b, hb⟩ := Y 1 one_pos
  obtain ⟨r, hr⟩ := X (δ/2/(|b|+1)) (by positivity)
  obtain ⟨s, hs⟩ := Y (δ/2/(|r|+1)) (by positivity)
  refine ⟨r*s, ?_⟩
  push_cast at *
  rw [lt_div_iff₀ (by positivity)] at hr hs
  have hy : |y| ≤ |(b : ℝ)|+1 := by
    linarith [abs_sub_abs_le_abs_sub y (b : ℝ)]
  rw [show x*y - (r : ℝ)*s = (x-r)*y + (y-s)*r by ring]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul]
  have a := (mul_le_mul_of_nonneg_left hy (abs_nonneg (x-r))).trans_lt hr
  have c := (mul_le_mul_of_nonneg_left (show |(r : ℝ)| ≤ |(r : ℝ)|+1 by linarith)
    (abs_nonneg (y-s))).trans_lt hs
  linarith

def power (X : Approx x) : (n : ℕ) → Approx (x^n)
  | 0 => by rw [pow_zero]; exact one
  | n+1 => by rw [pow_succ]; exact (power X n).mul X

/-- Precision used in unbounded searches. -/
def tick (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)
lemma tick_pos (n : ℕ) : 0 < tick n := by unfold tick; positivity

lemma tick_lim : Tendsto (fun n => (tick n : ℝ)) atTop (𝓝 0) := by
  simpa [tick] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- At search stage n, positive and negative tests use the same tolerance. -/
@[macro_inline] def sample (X : Approx x) (n : ℕ) : ℚ := (X (tick n) (tick_pos n)).1

lemma sample_spec (X : Approx x) (n : ℕ) : |x - (X.sample n : ℝ)| < (tick n : ℝ) :=
  (X (tick n) (tick_pos n)).2

lemma sample_lim (X : Approx x) : Tendsto (fun n => (X.sample n : ℝ)) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tick_lim.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_comm, Real.dist_eq]
  exact (X.sample_spec n).trans hn

lemma positive (X : Approx x) (hx : 0 < x) :
    ∀ᶠ n in atTop, tick n < X.sample n := by
  filter_upwards [Filter.Tendsto.eventually_lt tick_lim X.sample_lim hx] with n hn
  exact_mod_cast hn

lemma negative (X : Approx x) (hx : x < 0) :
    ∀ᶠ n in atTop, X.sample n < -tick n := by
  filter_upwards [Filter.Tendsto.eventually_lt X.sample_lim tick_lim.neg
    (by simpa using hx)] with n hn
  exact_mod_cast hn

lemma certifies_pos (X : Approx x) {n : ℕ} (h : tick n < X.sample n) : 0 < x := by
  have : (tick n : ℝ) < X.sample n := by exact_mod_cast h
  linarith [(abs_lt.mp (X.sample_spec n)).1]

lemma certifies_neg (X : Approx x) {n : ℕ} (h : X.sample n < -tick n) : x < 0 := by
  have : (X.sample n : ℝ) < -(tick n : ℝ) := by exact_mod_cast h
  linarith [(abs_lt.mp (X.sample_spec n)).2]

/-- Search for a grid point whose two neighbours bracket the crossing.
At the left boundary nonnegativity takes the place of the lower test. -/
@[macro_inline] def crossing (hx : 0 ≤ x) {f : ℚ → ℝ} (F : ∀ q, Approx (f q))
    (lo : ∀ q : ℚ, 0 ≤ q → (f q < 0 ↔ (q : ℝ) < x))
    (hi : ∀ q : ℚ, 0 ≤ q → (0 < f q ↔ x < (q : ℝ))) : Approx x := by
  intro δ hδ
  let L (k : ℕ) := ((k : ℚ)-1)*δ
  let U (k : ℕ) := ((k : ℚ)+1)*δ
  let good (k n : ℕ) := (k = 0 ∨ (F (L k)).sample n < -tick n) ∧ tick n < (F (U k)).sample n
  have d : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have lp (k : ℕ) (hk : k ≠ 0) : 0 ≤ L k :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)) hδ.le
  have up (k : ℕ) : 0 ≤ U k := by unfold U; positivity
  have ex : ∃ m : ℕ, good (Nat.unpair m).1 (Nat.unpair m).2 := by
    let k := ⌊x / δ⌋₊
    have kl : (k : ℝ)*δ ≤ x := (le_div_iff₀ d).mp (Nat.floor_le (by positivity : 0 ≤ x/δ))
    have ku : x < ((k : ℝ)+1)*δ := (div_lt_iff₀ d).mp (Nat.lt_floor_add_one (x/δ))
    have l : ∀ᶠ n in atTop, k = 0 ∨ (F (L k)).sample n < -tick n := by
      by_cases hk : k = 0
      · exact Eventually.of_forall fun _ => Or.inl hk
      have a := (lo _ (lp k hk)).mpr (by unfold L; push_cast; linarith)
      exact ((F _).negative a).mono fun _ hn => Or.inr hn
    have u := (F (U k)).positive ((hi _ (up k)).mpr (by simpa [U] using ku))
    obtain ⟨n, hn⟩ := (l.and u).exists
    exact ⟨Nat.pair k n, by rw [Nat.unpair_pair]; exact hn⟩
  letI : DecidablePred (fun m => good (Nat.unpair m).1 (Nat.unpair m).2) :=
    fun m => by unfold good; infer_instance
  let k := (Nat.unpair (Nat.find ex)).1
  let n := (Nat.unpair (Nat.find ex)).2
  have g : good k n := Nat.find_spec ex
  refine ⟨k * δ, ?_⟩
  have a := (hi _ (up k)).mp ((F _).certifies_pos g.2)
  unfold U at a
  push_cast at a ⊢
  rw [abs_lt]
  refine ⟨?_, by linarith⟩
  by_cases hk : k = 0
  · rw [hk]; push_cast; linarith
  have b := (lo _ (lp k hk)).mp ((F _).certifies_neg (g.1.resolve_left hk))
  unfold L at b
  push_cast at b
  linarith

@[macro_inline] def reciprocal (X : Approx x) (hx : 0 < x) : Approx x⁻¹ :=
  crossing (by positivity) (f := fun q => (q : ℝ)*x-1)
    (fun q => ((rat q).mul X).sub one)
    (fun _ _ => by rw [sub_neg, ← one_div, lt_div_iff₀ hx])
    (fun _ _ => by rw [sub_pos, ← one_div, div_lt_iff₀ hx])

@[macro_inline] def div (X : Approx x) (Y : Approx y) (hy : 0 < y) : Approx (x/y) := by
  rw [div_eq_mul_inv]
  exact X.mul (Y.reciprocal hy)

@[macro_inline] def sqrt (X : Approx x) (hx : 0 ≤ x) : Approx (Real.sqrt x) :=
  crossing (Real.sqrt_nonneg x) (f := fun q => (q : ℝ)^2-x)
    (fun q => (rat (q^2) |> fun z => (show Approx ((q : ℝ)^2) by simpa using z)).sub X)
    (fun q h => by
      have hq : 0 ≤ (q : ℝ) := by exact_mod_cast h
      rw [sub_neg, Real.lt_sqrt hq])
    (fun q h => by
      have hq : 0 ≤ (q : ℝ) := by exact_mod_cast h
      rw [sub_pos, Real.sqrt_lt hx hq])

end Approx
end OptimalSwitchingCurveForTwoQueuePolling
