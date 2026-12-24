/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.Spectral.Projection.KernelCompletion

/-!
# The hypotheses of the stability theorem for frustration-free Hamiltonians

Michalakis and Zwolak prove that the spectral gap of a frustration-free Hamiltonian is stable under
quasi-local perturbations when the ground spaces of the Hamiltonians of balls are locally
indistinguishable and the Hamiltonians of balls have gaps that do not close too fast. This module
states these hypotheses for an interaction with positive semidefinite terms on a finite graph.
The Hamiltonian of a region is the sum of the terms supported in it, acting on all sites.

The source takes the terms to be projections supported on balls of radius one of a periodic lattice
and remarks that neither restriction matters. Here the supports have bounded diameter and
cardinality, and the spheres of the graph have polynomial size.

## Main definitions

* `ManyBody.Interaction.regionGroundProjection` — the projection `P_B` onto the kernel of `H_B`.
* `ManyBody.IsUniformlyLocal` — the constants of a family of finite systems.
* `ManyBody.Interaction.HasLocalTQO` — local topological quantum order up to a scale.
* `ManyBody.Interaction.HasLocalGap` — the local gaps up to a scale.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:ham`, Definitions `defn:local_gs`,
  `def:local_tqo` and `def:local_gap`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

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

namespace Interaction

/-- **The ground projection of a region**, the projection `P_B` onto the kernel of
`H_B = ∑_{T i ⊆ B} hᵢ`. Michalakis and Zwolak, arXiv:1109.1588, Definition `defn:local_gs`, with
`ε = 0`. -/
noncomputable def regionGroundProjection (Φ : Interaction X T) (B : Finset V) :
    Matrix (Config X) (Config X) ℂ :=
  kernelProjection (Φ.partialHamiltonian {i | T i ⊆ B})

/-- **Local topological quantum order up to the scale `M`.** For `r ≤ M`, `1 ≤ l ≤ M` and an
operator `O` supported on the ball of radius `r` about `u`, with `P` the ground projection of the
ball of radius `r + l`, `‖P O P - (Tr(P O) / Tr P) P‖ ≤ ‖O‖ Δ l`. Michalakis and Zwolak,
arXiv:1109.1588, Definition `def:local_tqo`. The cut-off `L*` of the source and the range
`l ≤ L - r` are replaced by the one scale `M`; the source needs the condition up to a power of the
linear size. -/
def HasLocalTQO (Φ : Interaction X T) (G : SimpleGraph V) (Δ : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ (u : V) (r l : ℕ), r ≤ M → 1 ≤ l → l ≤ M → ∀ O ∈ supportedOperators X (graphBall G u r),
    let P := Φ.regionGroundProjection (graphBall G u (r + l))
    ‖P * O * P - ((P * O).trace / P.trace) • P‖ ≤ ‖O‖ * Δ l

/-- **Local gaps up to the scale `M`.** For `r ≤ M` the Hamiltonian of the ball `B` of radius `r`
about `u` satisfies `g r (1 - P_B) ≤ H_B`. Michalakis and Zwolak, arXiv:1109.1588,
Definition `def:local_gap`, where `g` decays at most polynomially. -/
def HasLocalGap (Φ : Interaction X T) (G : SimpleGraph V) (g : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ (u : V) (r : ℕ), r ≤ M →
    (g r : ℂ) • (1 - Φ.regionGroundProjection (graphBall G u r)) ≤
      Φ.partialHamiltonian {i | T i ⊆ graphBall G u r}

end Interaction

end ManyBody
