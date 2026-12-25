/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.TensorMap
public import QICLean.Channel.Basic
import QICLean.Channel.KrausMap.KrausCPTP

/-!
# Localized trace-preserving completely positive maps

This file proves that a rectangular trace-preserving completely positive map
remains trace-preserving and completely positive after tensoring it with the
identity map on a finite matrix factor.

## Main results

* `Matrix.tensorMapId_krausForm`, `Matrix.idTensorMap_krausForm`: Kraus operators of `S ⊗ id`
  and `id ⊗ S`.
* `Matrix.idTensorMap_posSemidef_of_isCPMap`: `id ⊗ S` preserves positivity when `S` is
  completely positive.
* `Matrix.tensorMapIdLM_isCPMap`: tensoring a Kraus-form completely positive map with the
  identity preserves complete positivity.
* `Matrix.tensorMapIdLM_isChannel`: tensoring a Kraus-form channel with the
  identity on the second factor preserves its Kraus-form channel structure.
* `Matrix.idTensorMapLM_isChannel`: tensoring the identity on the first factor
  with a Kraus-form channel preserves its Kraus-form channel structure.

This is the finite-dimensional localization operation used when a physical
channel acts on one site of a blocked matrix-product density operator while
the neighboring site is left unchanged.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Definition 4.1 and Appendix C.2, Proposition C.7
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace Matrix

variable {α β δ : Type*}
variable [Fintype α] [Fintype β] [Fintype δ]

omit [Fintype β] in
/-- If `S X = ∑ i, A i * X * (A i)ᴴ`, then `S ⊗ id` has the Kraus operators `A i ⊗ 1`. -/
theorem tensorMapId_krausForm [DecidableEq δ]
    {S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} {r : ℕ} (A : Fin r → Matrix β α ℂ)
    (hAform : ∀ X, S X = ∑ i, A i * X * (A i)ᴴ) (X : Matrix (α × δ) (α × δ) ℂ) :
    tensorMapId S X = ∑ i, Matrix.kroneckerMap (· * ·) (A i) 1 * X *
      (Matrix.kroneckerMap (· * ·) (A i) 1)ᴴ := by
  classical
  ext ⟨b, u⟩ ⟨c, v⟩
  rw [tensorMapId_apply, hAform, Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
  simp [bipartiteSlice]

omit [Fintype β] in
/-- If `S X = ∑ i, A i * X * (A i)ᴴ`, then `id ⊗ S` has the Kraus operators `1 ⊗ A i`. -/
theorem idTensorMap_krausForm [DecidableEq δ]
    {S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} {r : ℕ} (A : Fin r → Matrix β α ℂ)
    (hAform : ∀ X, S X = ∑ i, A i * X * (A i)ᴴ) (X : Matrix (δ × α) (δ × α) ℂ) :
    idTensorMap S X = ∑ i, Matrix.kroneckerMap (· * ·) 1 (A i) * X *
      (Matrix.kroneckerMap (· * ·) 1 (A i))ᴴ := by
  classical
  ext ⟨u, b⟩ ⟨v, c⟩
  rw [idTensorMap_apply, hAform, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
  simp

omit [Fintype β] in
/-- Tensoring a completely positive matrix map with the identity on a finite matrix factor
preserves complete positivity. Its Kraus operators are $A_i \otimes I$. -/
theorem tensorMapIdLM_isCPMap
    {S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hS : IsCPMap S) :
    IsCPMap (tensorMapIdLM (δ := δ) S) := by
  classical
  obtain ⟨r, A, hAform⟩ := hS
  exact ⟨r, fun i => Matrix.kroneckerMap (· * ·) (A i) 1,
    tensorMapId_krausForm A hAform⟩

/-- Tensoring a Kraus completely positive map with the identity on a finite matrix factor
preserves positive semidefiniteness. -/
theorem tensorMapId_posSemidef_of_isCPMap {α β δ : Type*} [Fintype α] [Finite δ]
    {S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hS : IsCPMap S)
    {X : Matrix (α × δ) (α × δ) ℂ} (hX : X.PosSemidef) :
    (Matrix.tensorMapId S X).PosSemidef := by
  classical
  let := Fintype.ofFinite δ
  have hkraus := (tensorMapIdLM_isCPMap (δ := δ) hS).map_posSemidef hX
  rwa [Matrix.tensorMapIdLM_apply] at hkraus

/-- Applying a completely positive map to the second tensor factor preserves positive
semidefiniteness. -/
theorem idTensorMap_posSemidef_of_isCPMap {α β δ : Type*} [Fintype α] [Finite δ]
    {S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hS : IsCPMap S)
    {X : Matrix (δ × α) (δ × α) ℂ} (hX : X.PosSemidef) :
    (Matrix.idTensorMap S X).PosSemidef :=
  (tensorMapId_posSemidef_of_isCPMap hS (hX.submatrix Prod.swap)).submatrix Prod.swap

/-- Tensoring a quantum channel with the identity on a finite matrix factor
preserves the quantum-channel property. Its Kraus operators are $A_i \otimes I$,
where $A_i$ are Kraus operators for the original map. -/
theorem tensorMapIdLM_isChannel
    {S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hS : IsChannel S) :
    IsChannel (tensorMapIdLM (δ := δ) S) := by
  classical
  obtain ⟨r, A, hAform, hAtp⟩ := hS.exists_kraus_normalized
  rw [isChannel_iff_exists_kraus_normalized]
  refine ⟨r, fun i => Matrix.kroneckerMap (· * ·) (A i) 1,
    tensorMapId_krausForm A hAform, ?_⟩
  simp_rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul]
  change ∑ i, ((Matrix.kroneckerBilinear (R := ℂ)).flip
    (1 : Matrix δ δ ℂ)) ((A i)ᴴ * A i) = 1
  rw [← map_sum ((Matrix.kroneckerBilinear (R := ℂ)).flip
    (1 : Matrix δ δ ℂ)), hAtp]
  exact Matrix.one_kronecker_one (α := ℂ) (m := α) (n := δ)

/-- Tensoring the identity on a finite matrix factor with a quantum channel
preserves the quantum-channel property. -/
theorem idTensorMapLM_isChannel
    {S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hS : IsChannel S) :
    IsChannel (idTensorMapLM (δ := δ) S) := by
  change IsChannel
    (equivReindexMap (Equiv.prodComm β δ) ∘ₗ tensorMapIdLM S ∘ₗ
      equivReindexMap (Equiv.prodComm δ α))
  exact isChannel_comp
    (isChannel_comp
      (equivReindexMap_isChannel (Equiv.prodComm δ α))
      (tensorMapIdLM_isChannel hS))
    (equivReindexMap_isChannel (Equiv.prodComm β δ))

end Matrix
