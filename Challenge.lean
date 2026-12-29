/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure

/-!
# Two-queue exhaustive polling with controlled arrivals: the statements

Two queues share one server. The queue being served is called busy and the other idle. Events occur
at the epochs of a Poisson process of rate one. Each event is, independently of the past, an
arrival with probability `p` or a service with probability `1 - p`. At an arrival a controller
sends the customer to the busy or to the idle queue. The server switches to the other queue exactly
when the queue it serves becomes empty. The cost rate is `c i + d j` with `i` customers in the busy
queue and `j` in the idle one, and `c > d`.

The file contains the definitions and then the statements. The main theorem is
`polling_switching_curve`, for `0 < p < 1/2` and real `c > d`: the optimal action is given by a
switching curve `W`, and `W(j) = s j + K + o(1)` with explicit constants `s` and `K`. Its last parts
give conditions under which some affine threshold policy is optimal, and conditions under which none
is.
-/

@[expose] public section

namespace OptimalSwitchingCurveForTwoQueuePolling

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### The states and the moves

A state is a pair `(i, j)`: the queue being served (busy) holds `i` customers and the other queue
(idle) holds `j`. -/

/-- The possible states are `(0, 0)` and all `(i, j)` with `i ≥ 1`. -/
def IsState (x : ℕ × ℕ) : Prop := x.1 = 0 → x.2 = 0

/-- A service event. It takes `(i, j)` with `i > 1` to `(i - 1, j)`. It takes `(1, j)` to `(j, 0)`,
because the server switches at once when the busy queue empties. It leaves `(0, 0)` unchanged. -/
def serve : ℕ × ℕ → ℕ × ℕ
  | (0, _) => (0, 0)
  | (1, j) => (j, 0)
  | (i + 2, j) => (i + 1, j)

/-- An arrival event, under the action `busy` (`true`) or `idle` (`false`). For `i ≥ 1` the action
busy takes `(i, j)` to `(i + 1, j)` and the action idle takes it to `(i, j + 1)`. From `(0, 0)`
both actions lead to `(1, 0)`. -/
def arrive (x : ℕ × ℕ) (busy : Bool) : ℕ × ℕ :=
  if x.1 = 0 then (1, 0) else if busy = true then (x.1 + 1, x.2) else (x.1, x.2 + 1)

/-! ### The randomness

The `n`-th event (`n = 0, 1, 2, …`) carries a triple: the time since the previous event, a flag
that is `true` for an arrival and `false` for a service, and a coin that the policy may use to
randomize. -/

/-- The law of one event at load `p`. The time since the previous event is exponential with rate
one, the event is an arrival with probability `p` and a service with probability `1 - p`, the coin
is uniform on `[0, 1]`, and the three are independent. -/
noncomputable def eventLaw (p : ℝ) : Measure (ℝ × Bool × ℝ) :=
  (ProbabilityTheory.expMeasure 1).prod
    ((ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false).prod
      (volume.restrict (Icc (0 : ℝ) 1)))

/-- The law of the whole sequence of events: they are independent, each with law `eventLaw p`. So
the event epochs form a Poisson process of rate one. -/
noncomputable def pathLaw (p : ℝ) : Measure (ℕ → ℝ × Bool × ℝ) :=
  Measure.infinitePi (fun _ : ℕ => eventLaw p)

/-- The epoch `eventTime ω n` at which `n` events have occurred, the sum of the first `n` gaps. So
`eventTime ω 0 = 0`, and event number `k` (counted from `0`) occurs at `eventTime ω (k + 1)`. -/
noncomputable def eventTime (ω : ℕ → ℝ × Bool × ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (ω k).1

/-- The number of events that occur up to and including time `u`, if it is finite. For `0 ≤ p ≤ 1`
it is finite for all `u` almost surely. If it is infinite, `Set.ncard` gives the value `0`. -/
noncomputable def eventCount (ω : ℕ → ℝ × Bool × ℝ) (u : ℝ) : ℕ :=
  Set.ncard {n : ℕ | eventTime ω (n + 1) ≤ u}

/-! ### Policies -/

/-- A policy: possibly randomized and history dependent, using only the present and the past. If
event `n` is an arrival, `act n x₀ x e` is the action chosen (`true` for busy), where `x₀` is the
initial state, `x` is the state just before the event, and `e` lists everything about the events
`0, …, n`: their times, their types and their coins. With `x₀` and `e` the policy knows the whole
history of states and actions. -/
structure Policy where
  /-- The action chosen if event `n` is an arrival. -/
  act : (n : ℕ) → (x₀ x : ℕ × ℕ) → (Fin (n + 1) → ℝ × Bool × ℝ) → Bool
  /-- The choice depends measurably on the history. -/
  measurable_act : ∀ (n : ℕ) (x₀ x : ℕ × ℕ), Measurable (act n x₀ x)

/-- A stationary policy, possibly randomized: the choice depends only on the current state. It is
given by the probability `busyProb x` of the action busy at each state `x`. -/
structure StationaryPolicy where
  /-- The probability of the action busy at each state. -/
  busyProb : ℕ × ℕ → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ x, 0 ≤ busyProb x
  /-- Probabilities are at most one. -/
  le_one : ∀ x, busyProb x ≤ 1

/-- A stationary policy as a policy: at an arrival in state `x` it chooses busy when the coin of
the present event is below `busyProb x`. Coins of different events are independent, so given the
past this has probability `busyProb x`. -/
noncomputable def StationaryPolicy.toPolicy (π : StationaryPolicy) : Policy where
  act := fun n _ x e => if (e (Fin.last n)).2.2 < π.busyProb x then true else false
  measurable_act := fun n _ _ => Measurable.ite
    (measurableSet_lt (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply (Fin.last n))))
      measurable_const) measurable_const measurable_const

/-- The state after `n` events, from the initial state `x₀` under the policy `π`. -/
def stateAfter (π : Policy) (x₀ : ℕ × ℕ) (ω : ℕ → ℝ × Bool × ℝ) : ℕ → ℕ × ℕ
  | 0 => x₀
  | n + 1 =>
    if (ω n).2.1 = true then
      arrive (stateAfter π x₀ ω n) (π.act n x₀ (stateAfter π x₀ ω n) (fun k => ω k))
    else serve (stateAfter π x₀ ω n)

/-- The state at time `u ≥ 0`. -/
noncomputable def stateAt (π : Policy) (x₀ : ℕ × ℕ) (ω : ℕ → ℝ × Bool × ℝ) (u : ℝ) : ℕ × ℕ :=
  stateAfter π x₀ ω (eventCount ω u)

/-! ### The cost until the system empties, and the optimal actions -/

/-- The expected integral of the busy-queue length from time `0` until the system first empties:
the time `u` counts as long as the state was never `(0, 0)` during `[0, u]`. The value lies in
`[0, ∞]`. -/
noncomputable def emptyCost (p : ℝ) (π : Policy) (x₀ : ℕ × ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ u in Ici (0 : ℝ),
    (open scoped Classical in
      if ∀ w ∈ Icc (0 : ℝ) u, stateAt π x₀ ω w ≠ (0, 0) then ((stateAt π x₀ ω u).1 : ℝ≥0∞)
      else 0)) ∂(pathLaw p)

/-- The infimum of `emptyCost` over all policies, as an element of `[0, ∞]`. -/
noncomputable def optCost (p : ℝ) (x : ℕ × ℕ) : ℝ≥0∞ := ⨅ π : Policy, emptyCost p π x

/-- The number `v(i, j)`. For `0 < p < 1/2` and `IsState x`, the main theorem gives finiteness
of `optCost p x`, so conversion to `ℝ` preserves its value. -/
noncomputable def value (p : ℝ) (x : ℕ × ℕ) : ℝ := (optCost p x).toReal

/-- The difference `D(i, j) = v(i + 1, j) - v(i, j + 1)`. -/
noncomputable def diffD (p : ℝ) (i j : ℕ) : ℝ := value p (i + 1, j) - value p (i, j + 1)

/-- The action `busy` is optimal at `x` if it attains the minimum of `v` over the two states to
which an arrival at `x` can lead. This is the minimum in the optimality equation. -/
def IsOptimalAction (p : ℝ) (x : ℕ × ℕ) (busy : Bool) : Prop :=
  ∀ other : Bool, value p (arrive x busy) ≤ value p (arrive x other)

/-- The stationary policy `π` takes an optimal action at `x`: each action that it chooses there
with positive probability is optimal. -/
def TakesOptimalAction (p : ℝ) (π : StationaryPolicy) (x : ℕ × ℕ) : Prop :=
  (0 < π.busyProb x → IsOptimalAction p x true) ∧ (π.busyProb x < 1 → IsOptimalAction p x false)

/-! ### The explicit constants and the switching curve

With `q = 1 - p`, the notation of the paper proof is `h = q - p = 1 - 2 p`, `r = p / q` and
`L = p / h`. -/

/-- `t = (1 - √(1 - 4 p²)) / (2 p)`. -/
noncomputable def rootT (p : ℝ) : ℝ := (1 - √(1 - 4 * p ^ 2)) / (2 * p)

/-- `s = 1 - t`. -/
noncomputable def slopeS (p : ℝ) : ℝ := 1 - rootT p

/-- `K = t² / s² + t³ / 2`. -/
noncomputable def interceptK (p : ℝ) : ℝ := rootT p ^ 2 / slopeS p ^ 2 + rootT p ^ 3 / 2

/-- `H(k) = (k - L (1 - r ^ k)) / h` at the integers `k ≥ 0`. -/
noncomputable def gridH (p : ℝ) (k : ℕ) : ℝ :=
  (k - p / (1 - 2 * p) * (1 - (p / (1 - p)) ^ k)) / (1 - 2 * p)

/-- `H(x)` for real `x ≥ 0`: linear between consecutive integers, with the values `gridH p k` at
the integers. -/
noncomputable def gainH (p x : ℝ) : ℝ :=
  gridH p ⌊x⌋₊ + (x - ⌊x⌋₊) * (gridH p (⌊x⌋₊ + 1) - gridH p ⌊x⌋₊)

/-- The switching curve `W(j) = H⁻¹(v(j + 1, 0) - v(1, j))`, where `H⁻¹` is the inverse of `H` on
`[0, ∞)`. The main theorem states that `H` is a bijection of `[0, ∞)` onto itself and that the
argument is nonnegative. -/
noncomputable def curveW (p : ℝ) (j : ℕ) : ℝ :=
  Function.invFunOn (gainH p) (Ici 0) (value p (j + 1, 0) - value p (1, j))

/-- The integer staircase: `N(j)` is the number of integers `i ≥ 1` with `D(i, j) < 0`. The main
theorem states that this set is finite. -/
noncomputable def staircase (p : ℝ) (j : ℕ) : ℕ := Set.ncard {i : ℕ | 1 ≤ i ∧ diffD p i j < 0}

/-- `N` is eventually periodic up to translation: `N(j + u) = N(j) + v₀` for all `j ≥ J`, for some
integers `u ≥ 1`, `v₀ ≥ 1` and `J ≥ 0`. -/
def IsEventuallyPeriodic (N : ℕ → ℕ) : Prop :=
  ∃ u v₀ J : ℕ, 1 ≤ u ∧ 1 ≤ v₀ ∧ ∀ j, J ≤ j → N (j + u) = N j + v₀

/-! ### Affine threshold policies -/

/-- The affine threshold policies with numbers `A` and `B`: for `i ≥ 1` the policy chooses busy
when `j > A i + B` and idle when `j < A i + B`. Nothing is required on the line `j = A i + B`. -/
def IsAffineThreshold (A B : ℝ) (π : StationaryPolicy) : Prop :=
  ∀ i j : ℕ, 1 ≤ i →
    (A * i + B < j → π.busyProb (i, j) = 1) ∧ ((j : ℝ) < A * i + B → π.busyProb (i, j) = 0)

/-- The tie rule is uniform: busy has one and the same probability at every state of the line
`j = A i + B` with `i ≥ 1`. -/
def HasUniformTieRule (A B : ℝ) (π : StationaryPolicy) : Prop :=
  ∃ θ : ℝ, ∀ i j : ℕ, 1 ≤ i → (j : ℝ) = A * i + B → π.busyProb (i, j) = θ

/-- The fluid rule: for `i ≥ 1` the policy chooses busy when `i < s j` and idle when `i > s j`.
Nothing is required on the line `i = s j`. -/
def IsFluidRule (p : ℝ) (π : StationaryPolicy) : Prop :=
  ∀ i j : ℕ, 1 ≤ i →
    ((i : ℝ) < slopeS p * j → π.busyProb (i, j) = 1) ∧
      (slopeS p * j < i → π.busyProb (i, j) = 0)

/-! ### Long-run average cost -/

/-- The expected cost accrued up to time `T`, when the cost rate in state `(i, j)` is
`c i + d j`. -/
noncomputable def expectedCost (p c d : ℝ) (π : Policy) (x₀ : ℕ × ℕ) (T : ℝ) : ℝ :=
  ∫ ω, (∫ u in (0 : ℝ)..T, (c * (stateAt π x₀ ω u).1 + d * (stateAt π x₀ ω u).2)) ∂(pathLaw p)

/-- The long-run average cost: the limit superior, as `T → ∞`, of the expected cost accrued up to
time `T` divided by `T`. -/
noncomputable def averageCost (p c d : ℝ) (π : Policy) (x₀ : ℕ × ℕ) : EReal :=
  limsup (fun T : ℝ => ((expectedCost p c d π x₀ T / T : ℝ) : EReal)) atTop

/-- The policy `π` minimizes long-run average cost from the initial state `x₀`: no policy at all
has a smaller long-run average cost from `x₀`. -/
def MinimizesFrom (p c d : ℝ) (π : Policy) (x₀ : ℕ × ℕ) : Prop :=
  ∀ π' : Policy, averageCost p c d π x₀ ≤ averageCost p c d π' x₀


/-! ### Rational certificate search -/

namespace Approx

/-- Precision used in unbounded searches. -/
def tick (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

/-- Evaluate the closed tail bound in rational arithmetic. -/
def tailQ (a t : ℚ) (N n : ℕ) : ℚ :=
  a^N * t^n * (((N : ℚ)+n)/(1-t) + t/(1-t)^2)

end Approx

/-- Bellman recursion with rational arrival and service weights and zero terminal cost. -/
def treeQ (a b : ℚ) : ℕ → ℕ × ℕ → ℚ
  | 0, _ => 0
  | n + 1, x => if x.1 = 0 then 0 else
      x.1 + (a * min (treeQ a b n (arrive x true)) (treeQ a b n (arrive x false)) +
        b * treeQ a b n (serve x))

/-- `gridH` at a rational load. -/
def gridQ (P : ℚ) (k : ℕ) : ℚ := (k - P / (1 - 2 * P) * (1 - (P / (1 - P)) ^ k)) / (1 - 2 * P)

/-- Rational interpolation for positive arguments, extended by zero on the left. -/
def gainQ (P x : ℚ) : ℚ :=
  if x ≤ 0 then 0 else (1 - (x - ⌊x⌋₊)) * gridQ P ⌊x⌋₊ + (x - ⌊x⌋₊) * gridQ P (⌊x⌋₊ + 1)

/-- The formula for K evaluated at a rational candidate for t. -/
def offsetQ (t : ℚ) : ℚ := t^2/(1-t)^2 + t^3/2

/-- A finite test with load bounds L and U, tail parameters a and θ, horizon n,
brackets [l,u] for t and [v,w] for W(j), and proposed lower endpoints d, y, z
for D, the displacement and the displacement minus K. Each output interval has width δ. -/
def pollingTest (i j : ℕ) (δ L U a θ : ℚ) (n : ℕ) (l u v w d y z : ℚ) : Bool :=
  let lo := treeQ L (1-U) n
  let hi := fun x : ℕ × ℕ => treeQ U (1-L) n x + Approx.tailQ a θ (x.1+x.2) n
  decide (0 < L ∧ U < 1/2 ∧ 1 < a ∧ 0 ≤ θ ∧ θ < 1 ∧ ((1-U)+U*a^2)/a ≤ θ ∧
    0 < l ∧ l < u ∧ u < 1 ∧ l/(1+l^2) < L ∧ U < u/(1+u^2) ∧ 0 ≤ v ∧ 0 ≤ w ∧
    (v = 0 ∨ gainQ U v < lo (j+1,0) - hi (1,j)) ∧ hi (j+1,0) - lo (1,j) < gainQ L w ∧
    d = lo (i+1,j) - hi (i,j+1) ∧ hi (i+1,j) - lo (i,j+1) < d + δ ∧
    y = v - (1-l)*j ∧ w - (1-u)*j < y + δ ∧
    z = y - offsetQ u ∧ w - (1-u)*j - offsetQ l < z + δ)

/-- A rational approximation from below, including strict sign certificates,
separation for sufficiently small width and nonseparation at equality. -/
def Certified (x : ℝ) (d δ : ℚ) : Prop :=
  (d : ℝ) ≤ x ∧ x < ↑(d+δ) ∧ |x - d| < δ ∧
    (d+δ < 0 → x < 0) ∧ (0 < d → 0 < x) ∧
    ((δ : ℝ) < |x| → d+δ < 0 ∨ 0 < d) ∧ (x = 0 → d ≤ 0 ∧ 0 ≤ d+δ)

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

/-! ### The results -/

/-- The number `i + j` of customers in the system does not depend on the policy, path by path. The
cost rate is `c i + d j = d (i + j) + (c - d) i`, so at each time the cost rates of two policies
differ by `c - d` times the difference of their busy queues. The theorem `averageCost_comparison`
draws the conclusion for long-run average cost. -/
theorem customers_policy_independent (c d : ℝ) (π π' : Policy) (x₀ : ℕ × ℕ)
    (ω : ℕ → ℝ × Bool × ℝ) (u : ℝ) :
    (stateAt π x₀ ω u).1 + (stateAt π x₀ ω u).2 = (stateAt π' x₀ ω u).1 + (stateAt π' x₀ ω u).2 ∧
      (c * (stateAt π x₀ ω u).1 + d * (stateAt π x₀ ω u).2) -
          (c * (stateAt π' x₀ ω u).1 + d * (stateAt π' x₀ ω u).2) =
        (c - d) * ((stateAt π x₀ ω u).1 - (stateAt π' x₀ ω u).1) := sorry

/-- For `0 ≤ p ≤ 1`, all real `c`, `d`, every policy and every horizon `T ≥ 0`, the two integrals in
`expectedCost` converge absolutely: the cost rate is integrable over `[0, T]` on almost every path,
and its integral over `[0, T]` is integrable over the paths. The long-run average cost `averageCost`
is the limit superior, as `T → ∞`, of these expected costs divided by `T`. -/
theorem expectedCost_integrable (p c d : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (π : Policy) (x₀ : ℕ × ℕ)
    (T : ℝ) (hT : 0 ≤ T) :
    (∀ᵐ ω ∂(pathLaw p), IntervalIntegrable
        (fun u : ℝ => c * (stateAt π x₀ ω u).1 + d * (stateAt π x₀ ω u).2) volume 0 T) ∧
      Integrable (fun ω => ∫ u in (0 : ℝ)..T,
        (c * (stateAt π x₀ ω u).1 + d * (stateAt π x₀ ω u).2)) (pathLaw p) := sorry

/-- Only the busy queue matters when two policies are compared by long-run average cost. Let
`0 < p < 1/2`, let `c > d` be real, and let `x₀` be a possible initial state. Under every policy
the expected time average of the number `i + j` of customers has the finite limit `p / (1 - 2 p)`.
So two policies are ordered by long-run average cost at the cost rate `c i + d j` exactly as they
are at the rate `i`, and a policy minimizes the one from `x₀` if and only if it minimizes the
other. -/
theorem averageCost_comparison (p c d : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1 / 2) (hcd : d < c)
    (x₀ : ℕ × ℕ) (hx₀ : IsState x₀) (π π' : Policy) :
    Tendsto (fun T : ℝ => expectedCost p 1 1 π x₀ T / T) atTop (𝓝 (p / (1 - 2 * p))) ∧
      (averageCost p c d π x₀ ≤ averageCost p c d π' x₀ ↔
        averageCost p 1 0 π x₀ ≤ averageCost p 1 0 π' x₀) ∧
      (MinimizesFrom p c d π x₀ ↔ MinimizesFrom p 1 0 π x₀) := sorry

/-- **The switching curve of two-queue exhaustive polling, and its consequences.** Let
`0 < p < 1/2` and let `c > d` be real. The theorem is one conjunction, and a comment before each
part says what the part states. -/
theorem polling_switching_curve (p c d : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1 / 2) (hcd : d < c) :
    -- `v` is finite, `v(0, 0) = 0`, and `v` satisfies the optimality equation when `i ≥ 1`.
    (∀ x, IsState x → optCost p x ≠ ⊤) ∧
    value p (0, 0) = 0 ∧
    (∀ i j : ℕ, 1 ≤ i → value p (i, j) =
      i + (1 - p) * value p (serve (i, j)) + p * min (value p (i + 1, j)) (value p (i, j + 1))) ∧
    -- `t` is the only root of `p x² - x + p` in `(0, 1)`, and `p = t / (1 + t²)`.
    (∀ x : ℝ, (0 < x ∧ x < 1 ∧ p * x ^ 2 - x + p = 0) ↔ x = rootT p) ∧
    p = rootT p / (1 + rootT p ^ 2) ∧
    -- `H` is a strictly increasing bijection of `[0, ∞)` onto itself, linear between consecutive
    -- integers, with the stated values at the integers.
    StrictMonoOn (gainH p) (Ici 0) ∧
    BijOn (gainH p) (Ici 0) (Ici 0) ∧
    (∀ k : ℕ, gainH p k = gridH p k) ∧
    (∀ (k : ℕ) (y : ℝ), 0 ≤ y → y ≤ 1 →
      gainH p (k + y) = (1 - y) * gridH p k + y * gridH p (k + 1)) ∧
    -- `v(j + 1, 0) - v(1, j) ≥ 0`, so `W(j)` is a well-defined element of `[0, ∞)`.
    (∀ j : ℕ, 0 ≤ value p (j + 1, 0) - value p (1, j) ∧ 0 ≤ curveW p j ∧
      gainH p (curveW p j) = value p (j + 1, 0) - value p (1, j)) ∧
    -- `0 = W(0) < W(1) < W(2) < ⋯`.
    curveW p 0 = 0 ∧
    StrictMono (curveW p) ∧
    -- Busy is the unique optimal action if `i < W(j)`, idle is the unique optimal action if
    -- `i > W(j)`, and both are optimal if `i = W(j)`. The sign of `D(i, j)` agrees.
    (∀ i j : ℕ, 1 ≤ i →
      ((i : ℝ) < curveW p j →
        diffD p i j < 0 ∧ IsOptimalAction p (i, j) true ∧ ¬ IsOptimalAction p (i, j) false) ∧
      (curveW p j < i →
        0 < diffD p i j ∧ ¬ IsOptimalAction p (i, j) true ∧ IsOptimalAction p (i, j) false) ∧
      ((i : ℝ) = curveW p j →
        diffD p i j = 0 ∧ IsOptimalAction p (i, j) true ∧ IsOptimalAction p (i, j) false)) ∧
    -- `W(j) = s j + K + o(1)` as `j → ∞`.
    Tendsto (fun j : ℕ => curveW p j - slopeS p * j) atTop (𝓝 (interceptK p)) ∧
    -- (a) The staircase counts finite sets. It is eventually periodic up to translation if and
    -- only if `s` is rational.
    (∀ j : ℕ, {i : ℕ | 1 ≤ i ∧ diffD p i j < 0}.Finite) ∧
    (IsEventuallyPeriodic (staircase p) ↔ ∃ r : ℚ, slopeS p = r) ∧
    -- (b) The fluid rule, with some choice of actions on the line `i = s j`, takes an optimal
    -- action at all but finitely many states if and only if `s = a / b` for coprime positive
    -- integers `a`, `b` with `b K < 1`.
    ((∃ π : StationaryPolicy, IsFluidRule p π ∧
        {x : ℕ × ℕ | IsState x ∧ ¬ TakesOptimalAction p π x}.Finite) ↔
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ slopeS p = a / b ∧ b * interceptK p < 1) ∧
    -- (c) If `K > t`, no affine threshold policy with a uniform tie rule minimizes long-run
    -- average cost, from any initial state.
    (rootT p < interceptK p → ∀ (A B : ℝ) (π : StationaryPolicy), IsAffineThreshold A B π →
      HasUniformTieRule A B π → ∀ x₀, IsState x₀ → ¬ MinimizesFrom p c d π.toPolicy x₀) ∧
    -- (c) If `K > t` and `s` is irrational, or `s = a / b` in lowest terms with `K > t + 1 / b`,
    -- then no affine threshold policy does, whatever its actions on its line.
    (rootT p < interceptK p →
      (Irrational (slopeS p) ∨ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ slopeS p = a / b ∧
        rootT p + 1 / b < interceptK p) →
      ∀ (A B : ℝ) (π : StationaryPolicy), IsAffineThreshold A B π →
        ∀ x₀, IsState x₀ → ¬ MinimizesFrom p c d π.toPolicy x₀) ∧
    -- (c) `K > t` holds exactly when `p > p* = τ / (1 + τ²) ≈ 0.3254`, where `τ ≈ 0.3699` is the
    -- only root of `x / (1 - x)² + x² / 2 = 1` in `(0, 1)`.
    (∃ τ : ℝ, (∀ x : ℝ, (0 < x ∧ x < 1 ∧ x / (1 - x) ^ 2 + x ^ 2 / 2 = 1) ↔ x = τ) ∧
      0.36985 < τ ∧ τ < 0.36995 ∧ 0.32535 < τ / (1 + τ ^ 2) ∧ τ / (1 + τ ^ 2) < 0.32545 ∧
      (rootT p < interceptK p ↔ τ / (1 + τ ^ 2) < p)) ∧
    -- (c) In the remaining range `t < K < t + 1 / b` both outcomes occur. At `p = 10/29`, where
    -- `s = 3/5`, take any policy that is busy if `5 i < 3 j + 2`, idle if `5 i > 3 j + 2`, and
    -- takes an optimal action at each state with `5 i = 3 j + 2`. There is one, it is an affine
    -- threshold policy, and it minimizes long-run average cost from every initial state.
    (p = 10 / 29 →
      slopeS p = 3 / 5 ∧ rootT p < interceptK p ∧ interceptK p < rootT p + 1 / 5 ∧
      (∃ π : StationaryPolicy, ∀ i j : ℕ, 1 ≤ i →
        (5 * i < 3 * j + 2 → π.busyProb (i, j) = 1) ∧
        (3 * j + 2 < 5 * i → π.busyProb (i, j) = 0) ∧
        (5 * i = 3 * j + 2 → TakesOptimalAction p π (i, j))) ∧
      ∀ π : StationaryPolicy, (∀ i j : ℕ, 1 ≤ i →
          (5 * i < 3 * j + 2 → π.busyProb (i, j) = 1) ∧
          (3 * j + 2 < 5 * i → π.busyProb (i, j) = 0) ∧
          (5 * i = 3 * j + 2 → TakesOptimalAction p π (i, j))) →
        IsAffineThreshold (5 / 3) (-2 / 3) π ∧
          ∀ x₀, IsState x₀ → MinimizesFrom p c d π.toPolicy x₀) ∧
    -- (c) At `p = 270/829`, where `s = 17/27`, no affine threshold policy minimizes long-run
    -- average cost, whatever its actions on its line.
    (p = 270 / 829 →
      slopeS p = 17 / 27 ∧ rootT p < interceptK p ∧ interceptK p < rootT p + 1 / 27 ∧
      ∀ (A B : ℝ) (π : StationaryPolicy), IsAffineThreshold A B π →
        ∀ x₀, IsState x₀ → ¬ MinimizesFrom p c d π.toPolicy x₀) ∧
    -- (d) If `s = 1 - k / b` for positive integers `k`, `b` with `b ≥ 3 k²`, then the fluid rule
    -- with busy at every state of the line `i = s j` takes an optimal action at every state, and
    -- it minimizes long-run average cost from every initial state.
    (∀ k b : ℕ, 0 < k → 0 < b → slopeS p = 1 - k / b → 3 * k ^ 2 ≤ b →
      ∀ π : StationaryPolicy, IsFluidRule p π →
        (∀ i j : ℕ, 1 ≤ i → (i : ℝ) = slopeS p * j → π.busyProb (i, j) = 1) →
        (∀ x, IsState x → TakesOptimalAction p π x) ∧
          ∀ x₀, IsState x₀ → MinimizesFrom p c d π.toPolicy x₀) ∧
    -- (d) For `p = m / (m² + 1)` with an integer `m ≥ 2`, some affine threshold policy minimizes
    -- long-run average cost if and only if `m ≥ 3`. This holds both when "minimizes" means from
    -- every initial state and when it means from at least one initial state.
    (∀ m : ℕ, 2 ≤ m → p = m / (m ^ 2 + 1) →
      ((∃ (A B : ℝ) (π : StationaryPolicy), IsAffineThreshold A B π ∧
          ∀ x₀, IsState x₀ → MinimizesFrom p c d π.toPolicy x₀) ↔ 3 ≤ m) ∧
      ((∃ (A B : ℝ) (π : StationaryPolicy), IsAffineThreshold A B π ∧
          ∃ x₀, IsState x₀ ∧ MinimizesFrom p c d π.toPolicy x₀) ↔ 3 ≤ m)) := sorry

/-- The average is the limit superior of the expected cost per unit time.
Minimization from a given initial pair means that no policy has smaller average cost there. -/
theorem averageCost_definition (p c d : ℝ) (π : Policy) (x₀ : ℕ × ℕ) :
    averageCost p c d π x₀ =
      limsup (fun T : ℝ => ((expectedCost p c d π x₀ T / T : ℝ) : EReal)) atTop ∧
    (MinimizesFrom p c d π x₀ ↔
      ¬ ∃ π' : Policy, averageCost p c d π' x₀ < averageCost p c d π x₀) := sorry

/-- For any load oracle answering positive rational tolerances, searching successive
indices terminates at every positive rational accuracy. Every successful trial certifies
D, W(j) − s j and W(j) − s j − K, including sign separation and the equality case. -/
theorem polling_approximation (p : ℝ) (h0 : 0 < p) (h1 : p < 1/2)
    (i j : ℕ) (hi : 1 ≤ i) (oracle : ℚ → ℚ)
    (ho : ∀ ε : ℚ, 0 < ε → |p - (oracle ε : ℝ)| < (ε : ℝ)) (δ : ℚ) (hδ : 0 < δ) :
    (∃ (k : ℕ) (d y z : ℚ), pollingTrial oracle i j δ k = some (d,y,z)) ∧
    (∀ (k : ℕ) (d y z : ℚ), pollingTrial oracle i j δ k = some (d,y,z) →
      Certified (diffD p i j) d δ ∧ Certified (curveW p j - slopeS p * j) y δ ∧
      Certified (curveW p j - slopeS p * j - interceptK p) z δ) := sorry

end OptimalSwitchingCurveForTwoQueuePolling
