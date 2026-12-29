/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Bounds
public import Mathlib.Data.Rat.Encodable

/-!
# Soundness and termination of the certificate search

The proof first brackets the root and the switching curve. For fixed brackets
it then takes the event horizon large and the load tolerance sufficiently
small for that horizon. The search itself needs only rational arithmetic.
-/

@[expose] public section
namespace OptimalSwitchingCurveForTwoQueuePolling
open Filter
open scoped Topology
namespace Bounds

variable {p : ℝ}

lemma sound (h0 : 0 < p) (h1 : p < 1/2) {i j : ℕ} (hi : 1 ≤ i)
    {δ L U a θ : ℚ} {n : ℕ} {l u v w d y z : ℚ}
    (hl : (L : ℝ) ≤ p) (hu : p ≤ (U : ℝ))
    (test : pollingTest i j δ L U a θ n l u v w d y z = true) :
    Certified (diffD p i j) d δ ∧ Certified (curveW p j - slopeS p * j) y δ ∧
      Certified (curveW p j - slopeS p * j - interceptK p) z δ := by
  let lo := treeQ L (1-U) n
  let up := fun x : ℕ × ℕ => treeQ U (1-L) n x + Approx.tailQ a θ (x.1+x.2) n
  unfold pollingTest at test
  rw [decide_eq_true_eq] at test
  obtain ⟨hL, hU, ha, hz, ht, hf, hll, hlu, huu, hlt, hut, hv, hw, hv', hw', hd, hd',
    hy, hy', he, he'⟩ := test
  have bL : 0 < (L : ℝ) := by exact_mod_cast hL
  have bU : (U : ℝ) < 1/2 := by
    rw [lt_div_iff₀ (by norm_num)]
    exact_mod_cast (lt_div_iff₀ (by norm_num : (0:ℚ) < 2)).mp hU
  have ba : 1 < (a : ℝ) := by exact_mod_cast ha
  have bf : ((1-(U : ℝ))+U*(a : ℝ)^2)/a ≤ (θ : ℝ) := by exact_mod_cast hf
  have bounds (x : ℕ × ℕ) (hx : IsState x) : (lo x : ℝ) ≤ value p x ∧ value p x ≤ (up x : ℝ) := by
    have t := (trees bL hl hu bU n x).2
    have e := horizon_error h0 h1 ba (by exact_mod_cast hz) (by exact_mod_cast ht)
      ((uniform_factor hu ba).trans bf) hx n
    unfold lo up
    rw [Rat.cast_add, Approx.cast_tailQ]
    change _ ∧ _ ≤ _ + remainder a θ (size x) n
    constructor <;> linarith only [t.1, t.2, e.1, e.2]
  have vl : 0 ≤ (v : ℝ) := by exact_mod_cast hv
  have wl : 0 ≤ (w : ℝ) := by exact_mod_cast hw
  have fix := curveW_isFixed h0 h1
  have xv := bounds (j+1,0) (isState_succ j 0)
  have xw := bounds (1,j) (isState_succ 0 j)
  have eq := fix.gain_value h0 h1 j
  rw [gainX_of_nonneg (fix.nonneg j)] at eq
  have low : (v : ℝ) ≤ curveW p j := by
    rcases hv' with hv' | hv'
    · simpa [hv'] using fix.nonneg j
    have h : (gainQ U v : ℝ) < (lo (j+1,0) : ℝ) - up (1,j) := by exact_mod_cast hv'
    rw [cast_gain U v hv] at h
    apply le_of_lt
    rw [← gainX_lt_iff h0 h1 vl (fix.nonneg j), gainX_of_nonneg vl, gainX_of_nonneg (fix.nonneg j)]
    exact (gain_mono h0 hu bU vl).trans_lt (h.trans_le (eq ▸ sub_le_sub xv.1 xw.2))
  have high : curveW p j ≤ (w : ℝ) := by
    have h : (up (j+1,0) : ℝ) - lo (1,j) < (gainQ L w : ℝ) := by exact_mod_cast hw'
    rw [cast_gain L w hw] at h
    apply le_of_lt
    rw [← gainX_lt_iff h0 h1 (fix.nonneg j) wl, gainX_of_nonneg wl,
      gainX_of_nonneg (fix.nonneg j), ← eq]
    exact (sub_le_sub xv.2 xw.1).trans_lt (h.trans_le (gain_mono bL hl h1 wl))
  have l0 : 0 < (l : ℝ) := by exact_mod_cast hll
  have lu : (l : ℝ) < u := by exact_mod_cast hlu
  have u1 : (u : ℝ) < 1 := by exact_mod_cast huu
  have t0 := (consts h0 h1).t_pos
  have t1 := (consts h0 h1).t_lt
  have lt : (l : ℝ) < rootT p := by
    have h : (l : ℝ)/(1+(l : ℝ)^2) < (L : ℝ) := by exact_mod_cast hlt
    have e := h.trans_le hl
    rw [load_eq h0 h1] at e
    rcases lt_trichotomy (l : ℝ) (rootT p) with a' | a' | a'
    · exact a'
    · rw [a'] at e; exact absurd e (lt_irrefl _)
    · exact absurd e (load_lt t0 a' (lu.trans u1)).not_gt
  have tu : rootT p < (u : ℝ) := by
    have h : (U : ℝ) < (u : ℝ)/(1+(u : ℝ)^2) := by exact_mod_cast hut
    have e := hu.trans_lt h
    rw [load_eq h0 h1] at e
    rcases lt_trichotomy (rootT p) (u : ℝ) with a' | a' | a'
    · exact a'
    · rw [a'] at e; exact absurd e (lt_irrefl _)
    · exact absurd e (load_lt (l0.trans lu) a' t1).not_gt
  have yl : (y : ℝ) ≤ curveW p j - slopeS p * j := by
    rw [hy, slopeS]
    push_cast
    exact sub_le_sub low (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have yu : curveW p j - slopeS p * j ≤ (w : ℝ) - (1-(u : ℝ))*j :=
    sub_le_sub high (mul_le_mul_of_nonneg_right (by unfold slopeS; linarith) (Nat.cast_nonneg _))
  refine ⟨certified ?_ ?_, certified yl (yu.trans_lt (by exact_mod_cast hy')), certified ?_ ?_⟩
  · rw [hd, Rat.cast_sub]
    exact sub_le_sub (bounds _ (isState_succ i j)).1 (bounds _ (isState_of_pos hi)).2
  · have h : (up (i+1,j) : ℝ) - lo (i,j+1) < (d : ℝ) + δ := by exact_mod_cast hd'
    exact (sub_le_sub (bounds _ (isState_succ i j)).2 (bounds _ (isState_of_pos hi)).1).trans_lt h
  · rw [he, Rat.cast_sub]
    apply sub_le_sub yl
    unfold offsetQ
    push_cast
    exact offset_mono t0 tu u1
  · have h : (w : ℝ) - (1-(u : ℝ))*j - offsetQ l < (z : ℝ) + δ := by exact_mod_cast he'
    refine (sub_le_sub yu ?_).trans_lt h
    unfold offsetQ
    push_cast
    exact offset_mono l0 lt t1

open Approx

lemma offset_limit {f : ℕ → ℚ} {t : ℝ} (ht : t < 1)
    (hf : Tendsto (fun m => (f m : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun m => (offsetQ (f m) : ℝ)) atTop (𝓝 (t^2/(1-t)^2 + t^3/2)) := by
  unfold offsetQ
  push_cast
  exact ((hf.pow 2).div ((tendsto_const_nhds.sub hf).pow 2)
    (pow_ne_zero _ (by linarith))).add ((hf.pow 3).div_const _)

/-- Choose strict brackets before truncating. At zero the lower endpoint can be zero. -/
lemma brackets (h0 : 0 < p) (h1 : p < 1/2) (P : Approx p) (j : ℕ)
    (δ : ℚ) (hδ : 0 < δ) :
    ∃ l u v w : ℚ, 0 < l ∧ l < u ∧ u < 1 ∧ (l : ℝ) < rootT p ∧ rootT p < (u : ℝ) ∧
      0 ≤ v ∧ 0 ≤ w ∧ (v = 0 ∨ (v : ℝ) < curveW p j) ∧ curveW p j < (w : ℝ) ∧
      w - (1-u)*j < v - (1-l)*j + δ ∧
      w - (1-u)*j - offsetQ l < v - (1-l)*j - offsetQ u + δ := by
  let T := P.root h0 h1
  let W := P.curve h0 h1 j
  let l := fun n => T.sample n - tick n
  let u := fun n => T.sample n + tick n
  let v := fun n => max 0 (W.sample n - tick n)
  let w := fun n => W.sample n + tick n
  have t0 := (consts h0 h1).t_pos
  have t1 := (consts h0 h1).t_lt
  have w0 := (curveW_isFixed h0 h1).nonneg j
  have L : Tendsto (fun n => (l n : ℝ)) atTop (𝓝 (rootT p)) := by
    simpa [l] using T.sample_lim.sub tick_lim
  have U : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (rootT p)) := by
    simpa [u] using T.sample_lim.add tick_lim
  have V : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 (curveW p j)) := by
    simpa [v, max_eq_right w0] using
      (tendsto_const_nhds (x := (0:ℝ))).max (W.sample_lim.sub tick_lim)
  have R : Tendsto (fun n => (w n : ℝ)) atTop (𝓝 (curveW p j)) := by
    simpa [w] using W.sample_lim.add tick_lim
  have low := V.sub (((tendsto_const_nhds (x := (1:ℝ))).sub L).mul_const (j : ℝ))
  have high := R.sub (((tendsto_const_nhds (x := (1:ℝ))).sub U).mul_const (j : ℝ))
  have d : 0 < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨n, hL, hU, hy, hz⟩ := ((L.eventually (lt_mem_nhds t0)).and
    ((U.eventually (gt_mem_nhds t1)).and
      ((high.eventually_lt (low.add_const (δ : ℝ)) (lt_add_of_pos_right _ d)).and
        ((high.sub (offset_limit t1 L)).eventually_lt
          ((low.sub (offset_limit t1 U)).add_const (δ : ℝ)) (lt_add_of_pos_right _ d))))).exists
  have lt : (l n : ℝ) < rootT p := by
    unfold l; push_cast; linarith [(abs_lt.mp (T.sample_spec n)).1]
  have tu : rootT p < (u n : ℝ) := by
    unfold u; push_cast; linarith [(abs_lt.mp (T.sample_spec n)).2]
  have wr : curveW p j < (w n : ℝ) := by
    unfold w; push_cast; linarith [(abs_lt.mp (W.sample_spec n)).2]
  refine ⟨l n, u n, v n, w n, by exact_mod_cast hL, by exact_mod_cast lt.trans tu,
    by exact_mod_cast hU, lt, tu, le_max_left _ _, by exact_mod_cast w0.trans wr.le,
    ?_, wr, by exact_mod_cast hy, by exact_mod_cast hz⟩
  rcases le_total (W.sample n - tick n) 0 with h | h
  · exact Or.inl (max_eq_left h)
  · right
    unfold v
    rw [max_eq_right h]
    push_cast
    linarith [(abs_lt.mp (W.sample_spec n)).1]

/-- Refine the oracle precision after fixing the horizon. -/
lemma iterated {f : ℕ × ℕ → ℝ} {g : ℕ → ℝ} {x : ℝ}
    (h : ∀ n, Tendsto (fun m => f (n,m)) atTop (𝓝 (g n)))
    (hg : Tendsto g atTop (𝓝 x)) :
    Tendsto f ((atTop : Filter ℕ).curry atTop) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  rw [eventually_curry_iff]
  filter_upwards [Metric.tendsto_nhds.mp hg (ε/2) (by positivity)] with n hn
  filter_upwards [Metric.tendsto_nhds.mp (h n) (ε/2) (by positivity)] with m hm
  exact (dist_triangle _ (g n) _).trans_lt (by linarith)

lemma gain_limit {A : ℕ → ℚ} (h1 : p < 1/2)
    (ha : Tendsto (fun m => (A m : ℝ)) atTop (𝓝 p)) {q : ℚ} (hq : 0 ≤ q) :
    Tendsto (fun m => (gainQ (A m) q : ℝ)) atTop (𝓝 (gainH p q)) := by
  simp_rw [cast_gain _ _ hq]
  have hc : ContinuousAt (fun b => gainH b q) p := by
    unfold gainH gridH
    fun_prop (disch := linarith)
  exact hc.tendsto.comp ha

/-- The inner limit refines the load for a fixed tree. The outer limit removes truncation. -/
lemma complete (h0 : 0 < p) (h1 : p < 1/2) (P : Approx p) {i j : ℕ} (hi : 1 ≤ i)
    {δ : ℚ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (a θ : ℚ) (n : ℕ) (l u v w d y z : ℚ),
      pollingTest i j δ (P.sample m - tick m) (P.sample m + tick m) a θ n l u v w d y z = true := by
  obtain ⟨l,u,v,w,l0,lu,u1,lt,tu,hv,hw,vl,wu,hy,hz⟩ := brackets h0 h1 P j δ hδ
  obtain ⟨b, pb, b1⟩ := P.upperLoad h1
  have b1' : (b : ℝ) < 1/2 := by
    rw [lt_div_iff₀ (by norm_num)]
    exact_mod_cast (lt_div_iff₀ (by norm_num : (0:ℚ) < 2)).mp b1
  obtain ⟨⟨a,θ⟩, ha, hθ, ht, hf⟩ := (rat b).parameters (h0.trans pb) b1'
  dsimp only at ha hθ ht hf
  have hf' := (uniform_factor pb.le ha).trans hf
  let L := fun m => P.sample m - tick m
  let U := fun m => P.sample m + tick m
  have hL : Tendsto (fun m => (L m : ℝ)) atTop (𝓝 p) := by
    simpa [L] using P.sample_lim.sub tick_lim
  have hU : Tendsto (fun m => (U m : ℝ)) atTop (𝓝 p) := by
    simpa [U] using P.sample_lim.add tick_lim
  let F := (atTop : Filter ℕ).curry (atTop : Filter ℕ)
  let lo := fun (k : ℕ × ℕ) => treeQ (L k.2) (1-U k.2) k.1
  let up := fun (k x : ℕ × ℕ) =>
    treeQ (U k.2) (1-L k.2) k.1 x + tailQ a θ (size x) k.1
  have lim (x : ℕ × ℕ) (hx : IsState x) :
      Tendsto (fun k => (lo k x : ℝ)) F (𝓝 (value p x)) ∧
      Tendsto (fun k => (up k x : ℝ)) F (𝓝 (value p x)) := by
    have tail := remainder_zero hθ ht a (size x)
    have err := horizon_error h0 h1 ha hθ ht hf' hx
    have zero : Tendsto (fun n => value p x - horizon p n x) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tail
        (fun n => (err n).1) (fun n => (err n).2)
    have H : Tendsto (fun n => horizon p n x) atTop (𝓝 (value p x)) := by
      simpa using (tendsto_const_nhds (x := value p x)).sub zero
    refine ⟨iterated (fun n => tree_limit hL hU n x) H, ?_⟩
    apply iterated (g := fun n => horizon p n x + remainder a θ (size x) n)
    · intro n
      simp only [up, Rat.cast_add, cast_tailQ]
      exact (tree_limit hU hL n x).add_const _
    · simpa using H.add tail
  have ls : (l : ℝ)/(1+(l : ℝ)^2) < p :=
    (load_lt (by exact_mod_cast l0) lt (consts h0 h1).t_lt).trans_eq (load_eq h0 h1).symm
  have us : p < (u : ℝ)/(1+(u : ℝ)^2) :=
    (load_eq h0 h1).trans_lt (load_lt (consts h0 h1).t_pos tu (by exact_mod_cast u1))
  have setup : ∀ᶠ k in F, 0 < (L k.2 : ℝ) ∧ (U k.2 : ℝ) < b ∧
      (l : ℝ)/(1+(l : ℝ)^2) < L k.2 ∧ (U k.2 : ℝ) < (u : ℝ)/(1+(u : ℝ)^2) := by
    unfold F
    rw [eventually_curry_iff]
    exact Eventually.of_forall fun _ => (hL.eventually (lt_mem_nhds h0)).and
      ((hU.eventually (gt_mem_nhds pb)).and
        ((hL.eventually (lt_mem_nhds ls)).and (hU.eventually (gt_mem_nhds us))))
  have fix := curveW_isFixed h0 h1
  have eq := fix.gain_value h0 h1 j
  have A := lim (j+1,0) (isState_succ _ _)
  have B := lim (1,j) (isState_succ 0 _)
  have left : ∀ᶠ k in F, v = 0 ∨
      (gainQ (U k.2) v : ℝ) < (lo k (j+1,0) : ℝ) - up k (1,j) := by
    rcases vl with rfl | h
    · exact Eventually.of_forall fun _ => Or.inl rfl
    have g : Tendsto (fun k => (gainQ (U k.2) v : ℝ)) F (𝓝 (gainH p v)) :=
      iterated (fun _ => gain_limit h1 hU hv) tendsto_const_nhds
    have t : gainH p v < value p (j+1,0) - value p (1,j) := by
      have r : 0 ≤ (v : ℝ) := by exact_mod_cast hv
      rw [eq, ← gainX_of_nonneg r, gainX_lt_iff h0 h1 r (fix.nonneg j)]
      exact h
    exact (g.eventually_lt (A.1.sub B.2) t).mono fun _ h' => Or.inr h'
  have right : ∀ᶠ k in F, (up k (j+1,0) : ℝ) - lo k (1,j) < (gainQ (L k.2) w : ℝ) := by
    have g : Tendsto (fun k => (gainQ (L k.2) w : ℝ)) F (𝓝 (gainH p w)) :=
      iterated (fun _ => gain_limit h1 hL hw) tendsto_const_nhds
    apply (A.2.sub B.1).eventually_lt g
    have r : 0 ≤ (w : ℝ) := by exact_mod_cast hw
    rw [eq, ← gainX_of_nonneg r, gainX_lt_iff h0 h1 (fix.nonneg j) r]
    exact wu
  have C := lim (i+1,j) (isState_succ _ _)
  have D := lim (i,j+1) (isState_of_pos hi)
  have width := (C.2.sub D.1).eventually_lt ((C.1.sub D.2).add_const (δ : ℝ))
    (lt_add_of_pos_right _ (by exact_mod_cast hδ))
  obtain ⟨n, hn⟩ := (eventually_curry_iff.mp (setup.and (left.and (right.and width)))).exists
  obtain ⟨m, ⟨hL',hU',ls',us'⟩,hl,hr,hd⟩ := hn.exists
  have fac := (uniform_factor hU'.le ha).trans hf
  refine ⟨m, a, θ, n, l, u, v, w, lo (n,m) (i+1,j) - up (n,m) (i,j+1),
    v - (1-l)*j, v - (1-l)*j - offsetQ u, ?_⟩
  unfold pollingTest
  rw [decide_eq_true_eq]
  have ub : U m < b := by exact_mod_cast hU'
  refine ⟨by exact_mod_cast hL', ub.trans b1, by exact_mod_cast ha, by exact_mod_cast hθ,
    by exact_mod_cast ht, by exact_mod_cast fac, l0, lu, u1, by exact_mod_cast ls',
    by exact_mod_cast us', hv, hw, ?_, ?_, rfl, ?_, rfl, hy, rfl, hz⟩
  · exact_mod_cast hl
  · exact_mod_cast hr
  · exact_mod_cast hd

end Bounds

/-- Search step k. Decode a precision index, tail parameters, horizon, two brackets and
three outputs. Only a successful rational test returns the three lower endpoints. -/
def pollingTrial (oracle : ℚ → ℚ) (i j : ℕ) (δ : ℚ) (k : ℕ) : Option (ℚ × ℚ × ℚ) :=
  (@Encodable.decode ((ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ)) _ k).bind fun c =>
    let e := Approx.tick c.1.1
    let r := oracle e
    let b := c.2.1
    let o := c.2.2
    if pollingTest i j δ (r-e) (r+e) c.1.2.1 c.1.2.2.1 c.1.2.2.2
      b.1 b.2.1 b.2.2.1 b.2.2.2 o.1 o.2.1 o.2.2 then some o else none

end OptimalSwitchingCurveForTwoQueuePolling
