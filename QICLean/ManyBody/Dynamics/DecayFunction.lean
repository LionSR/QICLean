/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Algebra.Order.Algebra

/-!
# Interactions with decaying tails on a graph

The propagation bounds for interactions of unbounded range are stated with a function `F` of the
graph distance that is summable over the sites, uniformly in the centre, and reproduces itself
under convolution. An interaction has decay `F` with bound `b` when the norms of the terms whose
supports contain two sites `x` and `y` sum to at most `b F(d(x, y))`. The constants `N`, `C` and
`b` are arguments, so that a statement can assert uniformity over a family of finite graphs.

## Main definitions

* `ManyBody.IsDecayFunction` — uniform summability and the convolution condition.
* `ManyBody.HasDecayBound` — the decay condition on a family of supports with weights.
* `ManyBody.stretchedDecayFunction` — the function `e^{-c d^α} (d + 1)^{-k}` of the distance.
* `ManyBody.HasStretchedRate` — the bound `|f r| ≤ C e^{-c r^α}` for some `C` and `c > 0`.
* `ManyBody.HasStretchedRate` — the same bound on `|f r|` for some constants.
* `ManyBody.HasRapidDecay` — decay faster than every power of the radius.
* `ManyBody.HasDecayRate` — the scale of rates `α ∈ [0, 1]`, where `0` stands for rapid decay.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, eqs. `eq:uniint`, `eq:convc` and
  `Fnorm`; Nachtergaele, Sims and Young, arXiv:1810.02428, Section 3.
-/

@[expose] public section

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A decay function on a finite graph.** `F` is nonnegative and nonincreasing in the distance,
its sum over the sites is at most `N` from every centre, and
`∑_z F(d(x, z)) F(d(z, y)) ≤ C F(d(x, y))`. Bachmann, Michalakis, Nachtergaele and Sims,
arXiv:1102.0842, eqs. `eq:uniint` and `eq:convc`. The value at distance `⊤`, between different
components, may be zero. -/
structure IsDecayFunction (G : SimpleGraph V) (F : ℕ∞ → ℝ) (N C : ℝ) : Prop where
  /-- `F` is nonnegative. -/
  nonneg : ∀ d, 0 ≤ F d
  /-- `F` is nonincreasing. -/
  antitone : Antitone F
  /-- Uniform summability. -/
  sum_le : ∀ x, ∑ y, F (G.edist x y) ≤ N
  /-- The convolution condition. -/
  sum_mul_le : ∀ x y, ∑ z, F (G.edist x z) * F (G.edist z y) ≤ C * F (G.edist x y)

/-- **Decay of a family of weighted supports.** The weights `β k` of the supports `T k` that
contain both `x` and `y` sum to at most `b F(d(x, y))`. With `β k = ‖Φ.term k‖`, or a bound on this
norm uniform in a parameter, it is the condition `‖Φ‖_F ≤ b` of Bachmann, Michalakis, Nachtergaele
and Sims, arXiv:1102.0842, eq. `Fnorm`. -/
def HasDecayBound {κ : Type*} [Fintype κ] (G : SimpleGraph V) (T : κ → Finset V) (β : κ → ℝ)
    (F : ℕ∞ → ℝ) (b : ℝ) : Prop :=
  ∀ x y, ∑ k with x ∈ T k ∧ y ∈ T k, β k ≤ b * F (G.edist x y)

/-- **The stretched-exponential decay function** `F(d) = e^{-c d^α} (d + 1)^{-k}`, with `F(⊤) = 0`.
For `0 ≤ c` and `0 < α ≤ 1` the first factor `g` satisfies `g(d + e) ≥ g(d) g(e)`, so that `F`
satisfies the convolution condition when the second factor does. Bachmann, Michalakis,
Nachtergaele and Sims, arXiv:1102.0842, the remarks after eq. `eq:Fgrowth` on `F_g = g F`. -/
noncomputable def stretchedDecayFunction (c α : ℝ) (k : ℕ) (d : ℕ∞) : ℝ :=
  if d = ⊤ then 0 else Real.exp (-(c * (d.toNat : ℝ) ^ α)) / ((d.toNat : ℝ) + 1) ^ k

/-- **Stretched-exponential rate**: `|f r| ≤ C e^{-c r^α}` for some `C` and some `c > 0`. -/
def HasStretchedRate (f : ℕ → ℝ) (α : ℝ) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ r : ℕ, |f r| ≤ C * Real.exp (-(c * (r : ℝ) ^ α))

/-- **Rapid decay**: `f` decreases faster than every power of the radius. Michalakis and Zwolak,
arXiv:1109.1588, leave the rate of a "rapidly decaying function" open after Definition
`defn:perturbation`; this is the reading used for the local indistinguishability. -/
def HasRapidDecay (f : ℕ → ℝ) : Prop :=
  ∀ q : ℕ, ∃ C : ℝ, ∀ r : ℕ, |f r| ≤ C / ((r : ℝ) + 1) ^ q

/-- **Decay with the rate `α ≥ 0`.** For `α > 0` this is a stretched exponential `C e^{-c r^α}`, and
the rate `0` stands for rapid decay. An argument that maps the exponent `α` to `α β` with a fixed
`β` treats the two cases at once. -/
def HasDecayRate (f : ℕ → ℝ) (α : ℝ) : Prop :=
  HasRapidDecay f ∧ (0 < α → HasStretchedRate f α)

end ManyBody
