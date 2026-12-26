/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalSwitchingCurveForTwoQueuePolling.Drift
public import OptimalSwitchingCurveForTwoQueuePolling.Value

/-!
# Long-run averages, and only the busy queue matters

Let `0 < p < 1/2` and take a possible initial state. The mean number of customers has the long-run
time average `p / (1 - 2 p)` under every policy. So for `c > d` the long-run average cost at the
rate `c i + d j` is an increasing affine function of the long-run average cost at the rate `i`.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Limits superior of real functions -/

/-- `ℓ` is the limit superior of `f`. -/
def Level (f : ℝ → ℝ) (ℓ : ℝ) : Prop :=
  (∀ ε > 0, ∀ᶠ T in atTop, f T < ℓ + ε) ∧ ∀ ε > 0, ∃ᶠ T in atTop, ℓ - ε < f T

lemma Level.limsup_eq {f : ℝ → ℝ} {ℓ : ℝ} (h : Level f ℓ) :
    limsup (fun T => (f T : EReal)) atTop = ℓ := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_)
    (EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_)
  · have hz' : ℓ < z := EReal.coe_lt_coe_iff.1 hz
    refine limsup_le_of_le (h := (h.1 (z - ℓ) (by linarith)).mono fun T hT => ?_)
    exact EReal.coe_le_coe_iff.2 (by linarith)
  · have hz' : z < ℓ := EReal.coe_lt_coe_iff.1 hz
    refine le_limsup_of_frequently_le ((h.2 (ℓ - z) (by linarith)).mono fun T hT => ?_)
    exact EReal.coe_le_coe_iff.2 (by linarith)

lemma exists_level {f : ℝ → ℝ} {m M : ℝ} (h : ∀ᶠ T in atTop, m ≤ f T ∧ f T ≤ M) :
    ∃ ℓ, Level f ℓ := by
  have u : limsup (fun T => (f T : EReal)) atTop ≤ (M : EReal) :=
    limsup_le_of_le (h := h.mono fun T hT => EReal.coe_le_coe_iff.2 hT.2)
  have l : (m : EReal) ≤ limsup (fun T => (f T : EReal)) atTop :=
    le_limsup_of_frequently_le (h.mono fun T hT => EReal.coe_le_coe_iff.2 hT.1).frequently
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, limsup (fun T => (f T : EReal)) atTop = ℓ :=
    ⟨_, (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) u)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) l)).symm⟩
  refine ⟨ℓ, fun ε hε => ?_, fun ε hε => ?_⟩
  · have : limsup (fun T => (f T : EReal)) atTop < ((ℓ + ε : ℝ) : EReal) := by
      rw [hℓ]; exact EReal.coe_lt_coe_iff.2 (by linarith)
    exact (eventually_lt_of_limsup_lt this).mono fun T hT => EReal.coe_lt_coe_iff.1 hT
  · have : ((ℓ - ε : ℝ) : EReal) < limsup (fun T => (f T : EReal)) atTop := by
      rw [hℓ]; exact EReal.coe_lt_coe_iff.2 (by linarith)
    exact (frequently_lt_of_lt_limsup (by isBoundedDefault) this).mono
      fun T hT => EReal.coe_lt_coe_iff.1 hT

lemma Level.affine {f e : ℝ → ℝ} {ℓ k b : ℝ} (h : Level f ℓ) (hk : 0 < k)
    (he : Tendsto e atTop (𝓝 b)) : Level (fun T => k * f T + e T) (k * ℓ + b) := by
  have mul : ∀ ε x y : ℝ, x < y + ε / (2 * k) → k * x < k * y + ε / 2 := fun ε x y h => by
    have := mul_lt_mul_of_pos_left h hk
    have e : k * (y + ε / (2 * k)) = k * y + ε / 2 := by field_simp
    linarith
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [h.1 (ε / (2 * k)) (by positivity),
      he.eventually (gt_mem_nhds (show b < b + ε / 2 by linarith))] with T h1 h2
    linarith [mul ε _ _ h1]
  · refine ((h.2 (ε / (2 * k)) (by positivity)).and_eventually
      (he.eventually (lt_mem_nhds (show b - ε / 2 < b by linarith)))).mono fun T hT => ?_
    linarith [mul ε ℓ (f T) (by linarith [hT.1]), hT.2]

lemma Level.ge_of {f e : ℝ → ℝ} {ℓ b : ℝ} (h : Level f ℓ) (he : Tendsto e atTop (𝓝 b))
    (hle : ∀ᶠ T in atTop, e T ≤ f T) : b ≤ ℓ := by
  by_contra hlt
  have hε : 0 < (b - ℓ) / 2 := by linarith
  obtain ⟨T, h1, h2, h3⟩ := ((h.1 _ hε).and (hle.and
    (he.eventually (lt_mem_nhds (show b - (b - ℓ) / 2 < b by linarith))))).exists
  linarith

lemma level_of_tendsto {f : ℝ → ℝ} {ℓ : ℝ} (h : Tendsto f atTop (𝓝 ℓ)) : Level f ℓ :=
  ⟨fun ε hε => h.eventually (gt_mem_nhds (by linarith)),
    fun ε hε => (h.eventually (lt_mem_nhds (by linarith))).frequently⟩

/-! ### The size -/

variable {p a : ℝ} {F G : ℕ × ℕ → ℝ}

/-- A base for exponential bounds. -/
structure Base (p a : ℝ) : Prop where
  one_lt : 1 < a
  lt_two : a < 2
  drift_neg : (1 - p) + p * a ^ 2 < a

lemma size_serve_state {x : ℕ × ℕ} (hx : IsState x) :
    x = (0, 0) ∨ size (serve x) + 1 = size x := by
  rcases eq_zero_or hx with h | ⟨i, j, rfl⟩
  · exact Or.inl h
  · right; rw [size_serve]; simp only [size]; ring

section
variable (h0 : 0 < p) (h1 : p < 1 / 2) (B : Base p a) (π : Policy) {x₀ : ℕ × ℕ} (hx : IsState x₀)
include h0 h1 B hx

/-- The exponential moment grows at most linearly. -/
lemma endMean_exp_le {T : ℝ} (hT : 0 ≤ T) :
    endMean p π x₀ T (fun x => a ^ size x) ≤ a ^ size x₀ + p * (a - 1) * T := by
  have ha := B.one_lt
  have a0 : 0 < a := by linarith
  have := le_drift_max h0.le (by linarith) ha.le B.lt_two (F := fun x => a ^ size x)
    ⟨1, zero_le_one, fun x => by rw [one_mul, abs_of_nonneg (by positivity)]⟩ π hx hT
    (G := fun _ => p * (a - 1)) (Grows.const ha.le _) fun x hs b => ?_
  · rwa [pathMean_const h0.le (by linarith)] at this
  · rw [size_arrive x hs]
    rcases size_serve_state hs with rfl | h
    · simp only [serve, size, add_zero, pow_zero, zero_add, pow_one]; linarith
    · rw [← h]
      have k : 0 < a ^ size (serve x) := by positivity
      have m : 0 ≤ p * (a - 1) := mul_nonneg h0.le (by linarith)
      have e : p * a ^ (size (serve x) + 1 + 1) + (1 - p) * a ^ size (serve x) -
          a ^ (size (serve x) + 1) = a ^ size (serve x) * ((1 - p) + p * a ^ 2 - a) := by ring
      rw [e]
      nlinarith [B.drift_neg]

/-- The mean at time `T` of a function with polynomial growth is `o(T)`. -/
lemma endMean_div {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (h : ∀ x, |F x| ≤ C * ((size x : ℝ) + 1) ^ k) :
    Tendsto (fun T => endMean p π x₀ T F / T) atTop (𝓝 0) := by
  have ha := B.one_lt
  have a0 : 0 < a := by linarith
  have hφ : Grows a fun x => a ^ size x :=
    ⟨1, zero_le_one, fun x => by rw [one_mul, abs_of_nonneg (by positivity)]⟩
  have hK : 0 ≤ p * (a - 1) := mul_nonneg h0.le (by linarith)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K := p * (a - 1) with hKdef
  set δ := ε / (2 * (K + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (poly_le_exp k ha δ0 C)
  set D := C * ((N : ℝ) + 1) ^ k with hD
  have D0 : 0 ≤ D := by positivity
  have hF : ∀ x, |F x| ≤ δ * a ^ size x + D * 1 := fun x => by
    have h4 : 0 ≤ δ * a ^ size x := by positivity
    rcases le_total N (size x) with h' | h'
    · linarith [hN _ h', h x]
    · have : C * ((size x : ℝ) + 1) ^ k ≤ C * ((N : ℝ) + 1) ^ k := by gcongr
      linarith [h x]
  have gF : Grows a F := Grows.of_poly ha hC h
  have g1 := Grows.const ha.le (1 : ℝ)
  have gφ := hφ.lin g1 δ D
  set E := δ * a ^ size x₀ + D with hE
  have E0 : 0 ≤ E := by positivity
  refine ⟨2 * E / ε + 1, fun T hT => ?_⟩
  have T0 : 0 < T := by
    have : 0 ≤ 2 * E / ε := by positivity
    linarith
  have up : endMean p π x₀ T (fun x => δ * a ^ size x + D * 1) ≤ E + δ * K * T := by
    rw [endMean_lin h0.le (by linarith) ha.le B.lt_two π T0.le hφ g1,
      endMean_const h0.le (by linarith)]
    have := mul_le_mul_of_nonneg_left (endMean_exp_le h0 h1 B π hx T0.le) δ0.le
    rw [← hKdef] at this
    linarith
  have u := (endMean_mono h0.le (by linarith) ha.le B.lt_two π T0.le hx gF gφ
    fun x _ => (abs_le.1 (hF x)).2).trans up
  have l := (endMean_mono h0.le (by linarith) ha.le B.lt_two π T0.le hx (gF.lin g1 (-1) 0) gφ
    fun x _ => by linarith [(abs_le.1 (hF x)).1]).trans up
  rw [endMean_lin h0.le (by linarith) ha.le B.lt_two π T0.le gF g1] at l
  have hEε : E < ε / 2 * T := by
    have h2 : 2 * E / ε < T := by linarith
    rw [div_lt_iff₀ hε] at h2
    linarith
  have hKε : δ * K * T ≤ ε / 2 * T := by
    refine mul_le_mul_of_nonneg_right ?_ T0.le
    have : δ * (K + 1) = ε / 2 := by rw [hδ]; field_simp
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos T0, div_lt_iff₀ T0, abs_lt]
  constructor <;> linarith

/-- If the drift does not depend on the action, the drift identity holds for every policy. -/
lemma drift_eq_of_free (hF : Grows a F) (hG : Grows a G)
    (h : ∀ x, IsState x → ∀ b, p * F (arrive x b) + (1 - p) * F (serve x) - F x = G x)
    {T : ℝ} (hT : 0 ≤ T) : F x₀ + pathMean p π x₀ T G = endMean p π x₀ T F := by
  have ha := B.one_lt.le
  refine le_antisymm (le_trans ?_ (drift_min_le h0.le (by linarith) ha B.lt_two hF π hx hT))
    (le_drift_max h0.le (by linarith) ha B.lt_two hF π hx hT hG fun x hs b => (h x hs b).le)
  refine add_le_add_right (pathMean_mono h0.le (by linarith) ha B.lt_two π hT hx hG
    (drift_grows h0.le (by linarith) ha (minRule_mem F) hF) fun x hs => ?_) _
  rw [drift_minRule]
  rcases min_choice (F (arrive x true)) (F (arrive x false)) with e | e <;> rw [e]
  · exact (h x hs true).ge
  · exact (h x hs false).ge

omit h0 h1 hx in
lemma grows_size : Grows a fun x => (size x : ℝ) :=
  Grows.of_poly B.one_lt (C := 1) (k := 1) zero_le_one fun x => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith

omit h0 h1 hx in
lemma grows_busy : Grows a fun x => (x.1 : ℝ) :=
  Grows.of_poly B.one_lt (C := 1) (k := 1) zero_le_one fun x => by
    rw [abs_of_nonneg (Nat.cast_nonneg _), size]; push_cast
    linarith [(Nat.cast_nonneg x.2 : (0 : ℝ) ≤ x.2)]

/-- The long-run average number of customers. -/
theorem size_average :
    Tendsto (fun T => pathMean p π x₀ T (fun x => (size x : ℝ)) / T) atTop
      (𝓝 (p / (1 - 2 * p))) := by
  have hh : 0 < 1 - 2 * p := by linarith
  have ha := B.one_lt.le
  let F : ℕ × ℕ → ℝ := fun x => (size x : ℝ) ^ 2 + size x
  have bF : ∀ x, |F x| ≤ 1 * ((size x : ℝ) + 1) ^ 2 := fun x => by
    have : (0 : ℝ) ≤ size x := Nat.cast_nonneg _
    simp only [F]
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have gF : Grows a F := Grows.of_poly B.one_lt zero_le_one bF
  have g1 := Grows.const ha (1 : ℝ)
  have gs := grows_size B
  have id : ∀ T, 0 ≤ T → F x₀ + ((2 * p) * T + (-(2 * (1 - 2 * p))) *
      pathMean p π x₀ T (fun x => (size x : ℝ))) = endMean p π x₀ T F := by
    intro T hT
    rw [← drift_eq_of_free h0 h1 B π hx gF (g1.lin gs (2 * p) (-(2 * (1 - 2 * p)))) ?_ hT,
      pathMean_lin h0.le (by linarith) ha B.lt_two π hT g1 gs, pathMean_const h0.le (by linarith),
      one_mul]
    intro x hs b
    simp only [F, size_arrive x hs]
    rcases size_serve_state hs with rfl | h
    · simp [serve, size]; ring
    · rw [← h]; push_cast; ring
  have lim : Tendsto (fun T => p / (1 - 2 * p) + (F x₀ / (2 * (1 - 2 * p))) * T⁻¹ -
      (endMean p π x₀ T F / T) / (2 * (1 - 2 * p))) atTop (𝓝 (p / (1 - 2 * p))) := by
    have l1 := (endMean_div h0 h1 B π hx zero_le_one bF).div_const (2 * (1 - 2 * p))
    have l2 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (F x₀ / (2 * (1 - 2 * p)))
    simpa using (l2.const_add (p / (1 - 2 * p))).sub l1
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [← id T hT.le]
  generalize pathMean p π x₀ T (fun x => (size x : ℝ)) = P
  generalize F x₀ = f
  generalize 1 - 2 * p = h at hh
  field_simp
  ring

omit hx in
/-- The cost decomposes into the busy queue and the number of customers. -/
lemma expectedCost_eq (c d : ℝ) {T : ℝ} (hT : 0 ≤ T) : expectedCost p c d π x₀ T =
    (c - d) * pathMean p π x₀ T (fun x => (x.1 : ℝ)) +
      d * pathMean p π x₀ T (fun x => (size x : ℝ)) := by
  rw [← pathMean_lin h0.le (by linarith) B.one_lt.le B.lt_two π hT (grows_busy B) (grows_size B)]
  simp only [expectedCost, pathMean, size]
  congr 1; funext ω; congr 1; funext u; push_cast; ring

lemma busy_level : ∃ ℓ, Level (fun T => pathMean p π x₀ T (fun x => (x.1 : ℝ)) / T) ℓ := by
  have hs := size_average h0 h1 B π hx
  refine exists_level (m := 0) (M := p / (1 - 2 * p) + 1) ?_
  filter_upwards [hs.eventually (gt_mem_nhds (lt_add_one _)), eventually_gt_atTop 0] with T hT T0
  have a1 := pathMean_mono h0.le (by linarith) B.one_lt.le B.lt_two π T0.le hx
    (Grows.const B.one_lt.le 0) (grows_busy B) fun x _ => Nat.cast_nonneg _
  have a2 := pathMean_mono h0.le (by linarith) B.one_lt.le B.lt_two π T0.le hx
    (grows_busy B) (grows_size B) fun x _ => by
      rw [size]; push_cast; linarith [(Nat.cast_nonneg x.2 : (0 : ℝ) ≤ x.2)]
  rw [pathMean_const h0.le (by linarith), zero_mul] at a1
  exact ⟨by positivity, (div_le_div_of_nonneg_right a2 T0.le).trans hT.le⟩

/-- The long-run average cost at the rate `c i + d j`. -/
lemma averageCost_of_level {ℓ : ℝ}
    (h : Level (fun T => pathMean p π x₀ T (fun x => (x.1 : ℝ)) / T) ℓ) {c d : ℝ} (hcd : d < c) :
    averageCost p c d π x₀ = (((c - d) * ℓ + d * (p / (1 - 2 * p)) : ℝ) : EReal) := by
  have := (h.affine (sub_pos.2 hcd) ((size_average h0 h1 B π hx).const_mul d)).limsup_eq
  rw [← this, averageCost]
  refine limsup_congr ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [expectedCost_eq h0 h1 B π c d hT]
  congr 1; ring

end

lemma exists_base' (h0 : 0 < p) (h1 : p < 1 / 2) : ∃ a, Base p a := by
  obtain ⟨a, h2, h3, h4⟩ := exists_base h0 h1
  exact ⟨a, h2, h3, h4⟩

lemma averageCost_le_iff (h0 : 0 < p) (h1 : p < 1 / 2) {c d : ℝ} (hcd : d < c) {x₀ : ℕ × ℕ}
    (hx : IsState x₀) (π π' : Policy) : averageCost p c d π x₀ ≤ averageCost p c d π' x₀ ↔
      averageCost p 1 0 π x₀ ≤ averageCost p 1 0 π' x₀ := by
  obtain ⟨a, B⟩ := exists_base' h0 h1
  obtain ⟨ℓ, hℓ⟩ := busy_level h0 h1 B π hx
  obtain ⟨ℓ', hℓ'⟩ := busy_level h0 h1 B π' hx
  have k : 0 < c - d := sub_pos.2 hcd
  rw [averageCost_of_level h0 h1 B π hx hℓ hcd, averageCost_of_level h0 h1 B π' hx hℓ' hcd,
    averageCost_of_level h0 h1 B π hx hℓ one_pos, averageCost_of_level h0 h1 B π' hx hℓ' one_pos,
    EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, add_le_add_iff_right, add_le_add_iff_right,
    mul_le_mul_iff_right₀ k, mul_le_mul_iff_right₀ (by norm_num)]

lemma minimizesFrom_iff (h0 : 0 < p) (h1 : p < 1 / 2) {c d : ℝ} (hcd : d < c) {x₀ : ℕ × ℕ}
    (hx : IsState x₀) (π : Policy) : MinimizesFrom p c d π x₀ ↔ MinimizesFrom p 1 0 π x₀ :=
  forall_congr' fun π' => averageCost_le_iff h0 h1 hcd hx π π'

theorem expectedCost_size (h0 : 0 < p) (h1 : p < 1 / 2) {x₀ : ℕ × ℕ} (hx : IsState x₀)
    (π : Policy) :
    Tendsto (fun T : ℝ => expectedCost p 1 1 π x₀ T / T) atTop (𝓝 (p / (1 - 2 * p))) := by
  obtain ⟨a, B⟩ := exists_base' h0 h1
  refine (size_average h0 h1 B π hx).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [expectedCost_eq h0 h1 B π 1 1 hT]
  simp

end OptimalSwitchingCurveForTwoQueuePolling
