/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.Permutation.PermutationRepresentation
import QICLean.Algebra.StarSubalgebra.BlockForm

/-!
# The double commutant of the permutation operators

A matrix commuting with every matrix that commutes with the permutation operators `permOp φ g` of
a group action on a finite set is a linear combination of them
(`PermutationRepresentation.mem_span_permOp`). The span of the permutation operators is the
star-subalgebra they generate, since they form a group closed under the adjoint, so this is the
double commutant theorem `StarSubalgebra.mem_of_forall_commute`. The group need not be finite.

Adapted from LGTLean, `LGTLean/Rep/UnitaryTensorInvariants.lean` at commit `6286afc`. The proof
there used Maschke's theorem and the Jacobson density theorem for a finite group; here it is the
double commutant theorem for star-subalgebras, and the finiteness hypothesis is dropped.
-/

@[expose] public section

open scoped Pointwise

namespace PermutationRepresentation

variable {G Y : Type*} [Group G] [Fintype Y] [DecidableEq Y]

/-- **The double commutant of the permutation operators of a group**: a matrix commuting with
every matrix that commutes with the permutation operators is a combination of them. -/
theorem mem_span_permOp (φ : G →* Equiv.Perm Y) {X : Matrix Y Y ℂ}
    (hX : ∀ Z : Matrix Y Y ℂ, (∀ g, Commute (permOp φ g) Z) → Commute X Z) :
    X ∈ Submodule.span ℂ (Set.range (permOp φ)) := by
  let S := StarAlgebra.adjoin ℂ (Set.range (permOp φ))
  have hS : X ∈ S := S.mem_of_forall_commute fun Z hZ ↦
    hX Z fun g ↦ hZ _ (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)
  have hle : Submonoid.closure (Set.range (permOp φ) ∪ star (Set.range (permOp φ))) ≤
      MonoidHom.mrange (permOp φ) := by
    refine Submonoid.closure_le.mpr (Set.union_subset (fun _ h ↦ h) ?_)
    intro A hA
    obtain ⟨g, hg⟩ := Set.mem_star.mp hA
    exact ⟨g⁻¹, by rw [← conjTranspose_permOp, hg, ← Matrix.star_eq_conjTranspose, star_star]⟩
  have h : X ∈ Subalgebra.toSubmodule S.toSubalgebra := hS
  rw [StarAlgebra.adjoin_eq_span] at h
  exact Submodule.span_mono (le_trans hle (by rintro _ ⟨g, rfl⟩; exact ⟨g, rfl⟩)) h

end PermutationRepresentation
