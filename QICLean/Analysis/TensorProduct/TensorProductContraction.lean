/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import QICLean.Init.Irreducible

/-!
# Contractions and tensor products of inner product spaces

Bookkeeping for compositions of contractions between tensor products of complex inner product
spaces: appending a fixed vector and the canonical reassociation and exchange isometries.
The rescaling of an operator close to a contraction is in
`QICLean.Analysis.Norm.ExpectationOverlap`.

## Main definitions

* `ContinuousLinearMap.appendRight`, `ContinuousLinearMap.appendLeft` : `x ↦ x ⊗ v`, `x ↦ v ⊗ x`.
* `ContinuousLinearMap.leftCommL` : `E ⊗ (F ⊗ G) → F ⊗ (E ⊗ G)`.
* `ContinuousLinearMap.assocL` : `(E ⊗ F) ⊗ G → E ⊗ (F ⊗ G)`.

Moved from TNLean, `TNLean/Algebra/TensorProductContraction.lean` at commit
`49b78ed821` (Apache-2.0).
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace ContinuousLinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Appending a fixed vector `v` on the right: `x ↦ x ⊗ v`. -/
def appendRight (v : F) : E →L[ℂ] E ⊗[ℂ] F :=
  (TensorProduct.mkL ℂ E F).flip v

/-- Appending a fixed vector `v` on the left: `x ↦ v ⊗ x`. -/
def appendLeft (v : F) : E →L[ℂ] F ⊗[ℂ] E :=
  TensorProduct.mkL ℂ F E v

@[simp]
theorem appendRight_apply (v : F) (x : E) : appendRight v x = x ⊗ₜ[ℂ] v := rfl

@[simp]
theorem appendLeft_apply (v : F) (x : E) : appendLeft (E := E) v x = v ⊗ₜ[ℂ] x := rfl

variable (E F G) in
/-- The isometry `E ⊗ (F ⊗ G) ≅ F ⊗ (E ⊗ G)` exchanging the first two factors. -/
def leftCommIso : E ⊗[ℂ] (F ⊗[ℂ] G) ≃ₗᵢ[ℂ] F ⊗[ℂ] (E ⊗[ℂ] G) :=
  (TensorProduct.assocIsometry ℂ E F G).symm.trans
    (((TensorProduct.commIsometry ℂ E F).rTensor G).trans (TensorProduct.assocIsometry ℂ F E G))

@[simp]
theorem leftCommIso_tmul (x : E) (y : F) (z : G) :
    leftCommIso E F G (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) = y ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] z) := by
  simp [leftCommIso, LinearIsometryEquiv.rTensor]

variable (E F G) in
/-- `E ⊗ (F ⊗ G) → F ⊗ (E ⊗ G)` as a continuous linear map. -/
def leftCommL : E ⊗[ℂ] (F ⊗[ℂ] G) →L[ℂ] F ⊗[ℂ] (E ⊗[ℂ] G) :=
  (leftCommIso E F G).toLinearIsometry.toContinuousLinearMap

variable (E F G) in
/-- `(E ⊗ F) ⊗ G → E ⊗ (F ⊗ G)` as a continuous linear map. -/
def assocL : E ⊗[ℂ] F ⊗[ℂ] G →L[ℂ] E ⊗[ℂ] (F ⊗[ℂ] G) :=
  (TensorProduct.assocIsometry ℂ E F G).toLinearIsometry.toContinuousLinearMap

@[simp]
theorem leftCommL_tmul (x : E) (y : F) (z : G) :
    leftCommL E F G (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) = y ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] z) := by
  simp [leftCommL]

@[simp]
theorem assocL_tmul (x : E) (y : F) (z : G) :
    assocL E F G ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z) := by
  simp [assocL]

end ContinuousLinearMap
