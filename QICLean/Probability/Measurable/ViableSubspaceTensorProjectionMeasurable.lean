/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Subspace.ViableSubspaceCoordinates
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import QICLean.Analysis.TensorProduct.MatrixTensorCoordinates
import QICLean.Analysis.Subspace.ViableSubspaceMeasurable
import QICLean.Probability.Measurable.MatrixRangeFrameMeasurable

/-!
# True viability events in tensor projection coordinates

The actual projection of a tensor product of subspaces is represented by
the Kronecker product of their actual projection matrices in the fixed
product coordinates. This identifies Borel events for the original
viability predicate with the fixed target and its entire exterior space.
No gap, rank or nonempty-space hypothesis is needed.

Source: ALVV, arXiv:1602.08828v2, Definition `d:vs`, lines 433–440, and
Lemma `l:t`, lines 500–523. These are geometric and measurability
auxiliaries, not an adaptive probability theorem.
-/

@[expose] public section

section ViableSubspaceProjectionEvent

/-!
# Borel closeness events for constructed subspaces

A Borel actual orthogonal projection gives a Borel event for the original
subspace-closeness predicate. This is a direct pullback of the closed test,
not an assumption that the success event is measurable. Source: ALVV,
arXiv:1602.08828v2, Definition `d:close`, lines 469–474.
-/

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Submodule

/-- A constructed subspace with Borel actual orthogonal projection has
a Borel true-closeness event for every fixed target and error. -/
theorem measurableSet_isCloseTo_of_measurable_projectionMatrix
    {X n : Type*} [MeasurableSpace X] [Fintype n] [DecidableEq n]
    (S : X → Submodule ℂ (EuclideanSpace ℂ n))
    (hS : Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      (S x).starProjection)) (delta : ℝ) (T : Submodule ℂ (EuclideanSpace ℂ n)) :
    MeasurableSet {x : X | IsCloseTo delta (S x) T} := by
  let P := fun x ↦ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (S x).starProjection
  have hP (x : X) : IsStarProjection (P x) :=
    isStarProjection_starProjection.map (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
  have hm : Measurable (fun x ↦ (⟨P x, hP x⟩ :
      {P : Matrix n n ℂ // IsStarProjection P})) := hS.subtype_mk
  have hrange (x : X) : LinearMap.range (Matrix.toEuclideanLin (P x)) = S x := by
    change LinearMap.range
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (P x)).toLinearMap = S x
    rw [StarAlgEquiv.apply_symm_apply]
    exact range_starProjection _
  have h := (isClosed_setOf_isCloseTo_projectionRange delta T).measurableSet.preimage hm
  change MeasurableSet {x : X | IsCloseTo delta (Matrix.toEuclideanLin (P x)).range T} at h
  simpa only [hrange] using h

end Submodule

end ViableSubspaceProjectionEvent

open MeasureTheory
open scoped TensorProduct Matrix.Norms.L2Operator Kronecker

namespace Submodule

variable {σ β : Type*} [Fintype σ] [Fintype β] [DecidableEq σ] [DecidableEq β]

/-- Relabeling coordinates relabels the actual subspace projection by
the same row and column equivalence. -/
theorem projectionMatrix_map_piLpCongrLeft (e : σ ≃ β)
    (S : Submodule ℂ (EuclideanSpace ℂ σ)) :
    (Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ)).symm
      (S.map (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap).starProjection =
      ((Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm S.starProjection).reindex e e := by
  apply (Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ)).symm_apply_eq.mpr
  apply ContinuousLinearMap.ext
  intro x
  rw [starProjection_map_apply]
  have h := congrArg (fun f ↦ f x)
    (Matrix.toEuclideanCLM_submatrix_intertwining e.symm
      ((Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm S.starProjection))
  have h' := congrArg (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e) h
  simp only [StarAlgEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_coe''] at h'
  rw [← LinearIsometryEquiv.piLpCongrLeft_symm (p := 2) (𝕜 := ℂ) (E := ℂ) e] at h'
  simpa only [LinearIsometryEquiv.apply_symm_apply, Matrix.reindex_apply] using h'.symm

/-- The matrix of a projection in relabeled coordinates has the dimension of the subspace as its
rank, and its range is the subspace after undoing the relabeling. -/
theorem map_range_projectionMatrix_reindex {d : ℕ} (e : Fin d ≃ σ)
    (W : Submodule ℂ (EuclideanSpace ℂ σ)) :
    let P := ((Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm W.starProjection).reindex
      e.symm e.symm
    P.rank = Module.finrank ℂ W ∧
    (Matrix.toEuclideanLin P).range.map
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap = W := by
  intro P
  let I := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hproj : P = (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).symm
      (W.map I.symm.toLinearMap).starProjection := by
    simpa only [P, I, LinearIsometryEquiv.piLpCongrLeft_symm] using
      (projectionMatrix_map_piLpCongrLeft e.symm W).symm
  have hrange : (Matrix.toEuclideanLin P).range = W.map I.symm.toLinearMap := by
    rw [hproj]
    change ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) ((Matrix.toEuclideanCLM (n := Fin d)
      (𝕜 := ℂ)).symm (W.map I.symm.toLinearMap).starProjection)).toLinearMap.range = _
    rw [StarAlgEquiv.apply_symm_apply, range_starProjection]
  have hmap : (Matrix.toEuclideanLin P).range.map I.toLinearMap = W := by
    rw [hrange, ← map_comp]
    have hid : I.toLinearMap.comp I.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ I.apply_symm_apply x
    rw [hid, map_id]
  have hdim := Module.finrank_eq_card_basis (Matrix.rangeOrthonormalBasis ⟨P, rfl⟩).toBasis
  rw [hrange, I.symm.toLinearEquiv.finrank_map_eq] at hdim
  exact ⟨by simpa only [Fintype.card_fin] using hdim.symm, hmap⟩

/-- A fixed finite relabeling preserves Borel dependence of the actual
orthogonal projection of a constructed subspace. -/
theorem measurable_projectionMatrix_map_piLpCongrLeft
    {X : Type*} [MeasurableSpace X] (e : σ ≃ β)
    (S : X → Submodule ℂ (EuclideanSpace ℂ σ))
    (hS : Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm
      (S x).starProjection)) :
    Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ)).symm
      ((S x).map (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap).starProjection) := by
  have hreindex : Continuous (fun P : Matrix σ σ ℂ ↦ P.reindex e e) := by
    change Continuous (fun P : Matrix σ σ ℂ ↦ fun i j ↦ P (e.symm i) (e.symm j))
    fun_prop
  simpa only [projectionMatrix_map_piLpCongrLeft, Function.comp_def] using
    hreindex.measurable.comp hS

/-- The actual tensor-product subspace has the Kronecker product of the
actual factor projections as its matrix in the fixed product coordinates. -/
theorem projectionMatrix_tensorProd_coordinates
    (S : Submodule ℂ (EuclideanSpace ℂ σ))
    (R : Submodule ℂ (EuclideanSpace ℂ β)) :
    (Matrix.toEuclideanCLM (n := σ × β) (𝕜 := ℂ)).symm
      ((S.tensorProd R).map (euclideanTensorEquiv σ β).symm.toLinearMap).starProjection =
      (Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm S.starProjection ⊗ₖ
        (Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ)).symm R.starProjection := by
  apply (Matrix.toEuclideanCLM (n := σ × β) (𝕜 := ℂ)).symm_apply_eq.mpr
  apply ContinuousLinearMap.ext
  intro x
  rw [starProjection_map_apply, starProjection_tensorProd]
  have h := congrArg (fun f ↦ f (euclideanTensorEquiv σ β x))
    (Matrix.toEuclideanCLM_kronecker_intertwining
      ((Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm S.starProjection)
      ((Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ)).symm R.starProjection))
  simpa only [StarAlgEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_coe'', euclideanTensorEquiv,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply] using h

/-- Borel actual factor projections give a Borel actual tensor-product
projection in the fixed product coordinates. -/
theorem measurable_projectionMatrix_tensorProd_coordinates
    {X : Type*} [MeasurableSpace X]
    (S : X → Submodule ℂ (EuclideanSpace ℂ σ))
    (R : X → Submodule ℂ (EuclideanSpace ℂ β))
    (hS : Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm
      (S x).starProjection))
    (hR : Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ)).symm
      (R x).starProjection)) :
    Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := σ × β) (𝕜 := ℂ)).symm
      (((S x).tensorProd (R x)).map
        (euclideanTensorEquiv σ β).symm.toLinearMap).starProjection) := by
  have hmul : Continuous (fun p : Matrix σ σ ℂ × Matrix β β ℂ ↦ p.1 ⊗ₖ p.2) := by
    unfold Matrix.kroneckerMap
    fun_prop
  simpa only [projectionMatrix_tensorProd_coordinates, Function.comp_def] using
    hmul.measurable.comp (hS.prodMk hR)

omit [DecidableEq β] in
/-- The original viability event is Borel for every fixed target in the
full local-space/exterior-space tensor product, whenever the constructed
local subspace has a Borel actual orthogonal projection. -/
theorem measurableSet_isViable_of_measurable_projectionMatrix
    {X : Type*} [MeasurableSpace X]
    (S : X → Submodule ℂ (EuclideanSpace ℂ σ))
    (hS : Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm
      (S x).starProjection)) (delta : ℝ)
    (T : Submodule ℂ (EuclideanSpace ℂ σ ⊗[ℂ] EuclideanSpace ℂ β)) :
    MeasurableSet {x : X | IsViable delta (S x) T} := by
  let : DecidableEq β := Classical.decEq β
  let U := fun x ↦ ((S x).tensorProd (⊤ : Submodule ℂ (EuclideanSpace ℂ β))).map
    (euclideanTensorEquiv σ β).symm.toLinearMap
  have hU := measurable_projectionMatrix_tensorProd_coordinates S
    (fun _ ↦ (⊤ : Submodule ℂ (EuclideanSpace ℂ β))) hS measurable_const
  have h := measurableSet_isCloseTo_of_measurable_projectionMatrix U hU delta
    (T.map (euclideanTensorEquiv σ β).symm.toLinearMap)
  convert h using 1
  ext x
  exact (isCloseTo_map_iff (euclideanTensorEquiv σ β).symm).symm

end Submodule
