/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Sites.GraphBall
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Uniformly local interactions

A bound on propagation, on the spectral flow or on the stability of a gap is useful when its
constants are the same for all systems of a family. `ManyBody.IsUniformlyLocal` collects the
parameters on which they may depend: the diameter and the size of the supports, the strength of the
interaction at one site, and the growth of the graph.

## Main definitions

* `ManyBody.IsUniformlyLocal` — the constants of a family of finite systems.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:ham`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V}

/-- **The constants of a family of finite systems.** The supports are nonempty, of graph diameter
at most `R` and of at most `vR` sites; the norms of the terms at one site sum to at most `b₀`; the
sphere of radius `d` has at most `Kg (d + 1) ^ kg` sites. Michalakis and Zwolak, arXiv:1109.1588,
Section `sec:ham`, item 1, for the balls of a lattice. -/
structure IsUniformlyLocal (G : SimpleGraph V) (Φ : Interaction X T) (R vR : ℕ) (b₀ Kg : ℝ)
    (kg : ℕ) : Prop where
  /-- The supports are nonempty. -/
  nonempty : ∀ i, (T i).Nonempty
  /-- The supports have graph diameter at most `R`. -/
  edist_le : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ R
  /-- The supports have at most `vR` sites. -/
  card_le : ∀ i, (T i).card ≤ vR
  /-- The norms of the terms at one site sum to at most `b₀`. -/
  sum_norm_le : ∀ x, ∑ i with x ∈ T i, ‖Φ.term i‖ ≤ b₀
  /-- The spheres of the graph grow polynomially. -/
  card_sphere_le : ∀ x (d : ℕ),
    ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤ Kg * ((d : ℝ) + 1) ^ kg

end ManyBody
