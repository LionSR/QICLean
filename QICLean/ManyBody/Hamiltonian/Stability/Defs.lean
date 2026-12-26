/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.Spectral.Projection.KernelCompletion
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.Algebra.Kronecker.PiKronecker

/-!
# The hypotheses of the stability theorem for frustration-free Hamiltonians

Michalakis and Zwolak prove that the spectral gap of a frustration-free Hamiltonian is stable under
quasi-local perturbations when the ground spaces of the Hamiltonians of balls are locally
indistinguishable and the Hamiltonians of balls have gaps that do not close too fast. This module
states these hypotheses for an interaction with positive semidefinite terms on a finite graph.
The Hamiltonian of a region is the sum of the terms supported in it, acting on all sites.

The source takes the terms to be projections supported on balls of radius one of a periodic lattice
and remarks that neither restriction matters. Here the supports have bounded diameter and
cardinality, and the spheres of the graph have polynomial size (`ManyBody.IsUniformlyLocal`).

## Main definitions

* `ManyBody.Interaction.regionGroundProjection` — the projection `P_B` onto the kernel of `H_B`.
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

/-- **Local topological quantum order for symmetric operators.** The condition of `HasLocalTQO` for
the operators that commute with the products `⊗_v w v` of on-site matrices, `w ∈ 𝒮`. Michalakis and
Zwolak, arXiv:1109.1588, Section `sec:discussion`: this is what the stability under perturbations
with the symmetries `𝒮` requires. -/
def HasSymmetricLocalTQO (Φ : Interaction X T) (𝒮 : Set ((v : V) → Matrix (X v) (X v) ℂ))
    (G : SimpleGraph V) (Δ : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ (u : V) (r l : ℕ), r ≤ M → 1 ≤ l → l ≤ M → ∀ O ∈ supportedOperators X (graphBall G u r),
    (∀ w ∈ 𝒮, Commute (piKronecker w) O) →
    let P := Φ.regionGroundProjection (graphBall G u (r + l))
    ‖P * O * P - ((P * O).trace / P.trace) • P‖ ≤ ‖O‖ * Δ l

theorem HasLocalTQO.hasSymmetricLocalTQO {Φ : Interaction X T} {G : SimpleGraph V} {Δ : ℕ → ℝ}
    {M : ℕ} (h : Φ.HasLocalTQO G Δ M) (𝒮 : Set ((v : V) → Matrix (X v) (X v) ℂ)) :
    Φ.HasSymmetricLocalTQO 𝒮 G Δ M :=
  fun u r l hr hl hlM O hO _ ↦ h u r l hr hl hlM O hO

/-- **Local gaps up to the scale `M`.** For `r ≤ M` the Hamiltonian of the ball `B` of radius `r`
about `u` satisfies `g r (1 - P_B) ≤ H_B`. Michalakis and Zwolak, arXiv:1109.1588,
Definition `def:local_gap`, where `g` decays at most polynomially. -/
def HasLocalGap (Φ : Interaction X T) (G : SimpleGraph V) (g : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ (u : V) (r : ℕ), r ≤ M →
    (g r : ℂ) • (1 - Φ.regionGroundProjection (graphBall G u r)) ≤
      Φ.partialHamiltonian {i | T i ⊆ graphBall G u r}

end Interaction

end ManyBody
