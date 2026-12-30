/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure

/-!
# Two-queue exhaustive polling with controlled arrivals: the definitions

These are the 32 model definitions of `Challenge.lean`, repeated word for word so that the proofs can use
them. The comments there explain each one.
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

end OptimalSwitchingCurveForTwoQueuePolling
