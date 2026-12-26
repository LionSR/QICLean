/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Spectral.Projection.KernelProjection
import QICLean.ManyBody.Sites.Twirl

/-!
# The ground projections of regions

For an interaction with positive semidefinite terms, the ground projection `P_B` of a region `B` is
the orthogonal projection onto the common kernel of the terms supported in `B`. It is supported
on `B`, the projections decrease as the region grows, and on the set of all sites it is the
projection onto the zero space of the interaction.

## Main results

* `ManyBody.Interaction.isStarProjection_regionGroundProjection`
* `ManyBody.Interaction.regionGroundProjection_mem_supportedOperators`
* `ManyBody.Interaction.regionGroundProjection_mulVec_eq_self_iff` — the range of `P_B` is the
  common kernel of the terms in `B`.
* `ManyBody.Interaction.regionGroundProjection_mul_of_subset` — `P_B P_{B'} = P_{B'}` for
  `B ⊆ B'`.
* `ManyBody.Interaction.regionGroundProjection_univ_mulVec_eq_self_iff` — on all sites the range is
  the zero space.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Definition `defn:local_gs`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V}

namespace Interaction

/-- The ground projection of a region is an orthogonal projection. -/
theorem isStarProjection_regionGroundProjection (Φ : Interaction X T) (B : Finset V) :
    IsStarProjection (Φ.regionGroundProjection B) :=
  isStarProjection_kernelProjection _

/-- The ground projection of a region is supported on the region. -/
theorem regionGroundProjection_mem_supportedOperators (Φ : Interaction X T) (B : Finset V) :
    Φ.regionGroundProjection B ∈ supportedOperators X B :=
  cfc_mem_supportedOperators _ (Φ.partialHamiltonian_mem_supportedOperators fun i hi ↦ by
    simpa using hi)

/-- On the set of all sites the ground projection is the kernel projection of the Hamiltonian. -/
theorem regionGroundProjection_univ (Φ : Interaction X T) :
    Φ.regionGroundProjection Finset.univ = kernelProjection Φ.hamiltonian := by
  simp [regionGroundProjection]

variable {Φ : Interaction X T}

/-- The Hamiltonian of a region annihilates the ground projection of the region. -/
theorem partialHamiltonian_mul_regionGroundProjection (hΦ : ∀ i, (Φ.term i).PosSemidef)
    (B : Finset V) :
    Φ.partialHamiltonian {i | T i ⊆ B} * Φ.regionGroundProjection B = 0 :=
  mul_kernelProjection_self (Φ.isHermitian_partialHamiltonian fun i _ ↦ (hΦ i).isHermitian)

/-- **The range of the ground projection of a region** is the common kernel of the terms supported
in the region. Michalakis and Zwolak, arXiv:1109.1588, Definition `defn:local_gs`. -/
theorem regionGroundProjection_mulVec_eq_self_iff (hΦ : ∀ i, (Φ.term i).PosSemidef)
    {B : Finset V} {v : Config X → ℂ} :
    Φ.regionGroundProjection B *ᵥ v = v ↔ ∀ i, T i ⊆ B → Φ.term i *ᵥ v = 0 := by
  rw [regionGroundProjection, kernelProjection_mulVec_eq_self_iff
    (Φ.isHermitian_partialHamiltonian fun i _ ↦ (hΦ i).isHermitian)]
  refine ⟨fun h i hi ↦ PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero_of_mem
    (fun i _ ↦ hΦ i) h (by simpa using hi), fun h ↦ ?_⟩
  rw [LocalInteraction.partialHamiltonian, sum_mulVec]
  exact Finset.sum_eq_zero fun i hi ↦ h i (by simpa using hi)

/-- The ground projections decrease as the region grows: `P_B P_{B'} = P_{B'}` for `B ⊆ B'`. -/
theorem regionGroundProjection_mul_of_subset (hΦ : ∀ i, (Φ.term i).PosSemidef) {B B' : Finset V}
    (h : B ⊆ B') :
    Φ.regionGroundProjection B * Φ.regionGroundProjection B' = Φ.regionGroundProjection B' := by
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [← mulVec_mulVec, regionGroundProjection_mulVec_eq_self_iff hΦ]
  refine fun i hi ↦ (regionGroundProjection_mulVec_eq_self_iff hΦ).mp ?_ i (hi.trans h)
  rw [mulVec_mulVec, (Φ.isStarProjection_regionGroundProjection B').isIdempotentElem.eq]

/-- The ground projections decrease as the region grows: `P_{B'} P_B = P_{B'}` for `B ⊆ B'`. -/
theorem regionGroundProjection_mul_of_superset (hΦ : ∀ i, (Φ.term i).PosSemidef) {B B' : Finset V}
    (h : B ⊆ B') :
    Φ.regionGroundProjection B' * Φ.regionGroundProjection B = Φ.regionGroundProjection B' := by
  have h1 := congrArg star (regionGroundProjection_mul_of_subset hΦ h)
  rwa [star_mul, (Φ.isStarProjection_regionGroundProjection B).isSelfAdjoint.star_eq,
    (Φ.isStarProjection_regionGroundProjection B').isSelfAdjoint.star_eq] at h1

/-- On the set of all sites the range of the ground projection is the zero space. -/
theorem regionGroundProjection_univ_mulVec_eq_self_iff (hΦ : ∀ i, (Φ.term i).PosSemidef)
    {ψ : EuclideanSpace ℂ (Config X)} :
    Φ.regionGroundProjection Finset.univ *ᵥ WithLp.ofLp ψ = WithLp.ofLp ψ ↔ ψ ∈ Φ.zeroSpace := by
  simp [regionGroundProjection_mulVec_eq_self_iff hΦ, mem_zeroSpace_iff]

/-- The ground projection of all sites is nonzero when the zero space is. -/
theorem regionGroundProjection_univ_ne_zero (hΦ : ∀ i, (Φ.term i).PosSemidef)
    (h : Φ.zeroSpace ≠ ⊥) : Φ.regionGroundProjection Finset.univ ≠ 0 := by
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  intro h0
  have h1 := (regionGroundProjection_univ_mulVec_eq_self_iff hΦ).mpr hψ
  rw [h0, zero_mulVec] at h1
  exact hψ0 (WithLp.ofLp_injective 2 h1.symm)

end Interaction

end ManyBody
