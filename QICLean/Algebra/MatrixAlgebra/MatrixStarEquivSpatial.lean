/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv

/-!
# Star-algebra equivalences of full matrix algebras and rectangular unitaries

A matrix unitary between two finite coordinate spaces induces a
star-algebra equivalence of their full matrix algebras by conjugation
(`Matrix.IsUnitaryBetween.conjStarAlgEquiv`); the index types need not be equal.
Conversely, every star-algebra equivalence between full complex matrix algebras on two
finite coordinate types is conjugation by such a unitary
(`Matrix.exists_unitary_conj_of_starAlgEquiv_matrix_between`).

Moved from TNLean, `TNLean/Algebra/RectangularUnitaryConjugation.lean` and
`TNLean/Algebra/MatrixStarEquivSpatial.lean` at commit `49b78ed821` (Apache-2.0),
merged into one file.

## Conjugation by a rectangular unitary
-/

@[expose] public section

open scoped Matrix

namespace Matrix.IsUnitaryBetween

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Conjugation by a unitary between finite coordinate spaces, as an
actual star-algebra equivalence of their full matrix algebras. -/
noncomputable def conjStarAlgEquiv (U : Matrix m n ℂ) (hU : U.IsUnitaryBetween) :
    Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix m m ℂ where
  toFun A := U * A * Uᴴ
  invFun B := Uᴴ * B * U
  left_inv A := by
    change Uᴴ * (U * A * Uᴴ) * U = A
    have h : Uᴴ * (U * A * Uᴴ) * U = (Uᴴ * U) * A * (Uᴴ * U) := by
      simp only [Matrix.mul_assoc]
    rw [h, hU.1, Matrix.one_mul, Matrix.mul_one]
  right_inv B := by
    change U * (Uᴴ * B * U) * Uᴴ = B
    have h : U * (Uᴴ * B * U) * Uᴴ = (U * Uᴴ) * B * (U * Uᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [h, hU.2, Matrix.one_mul, Matrix.mul_one]
  map_mul' A B := by
    have h : U * (A * B) * Uᴴ = U * A * (Uᴴ * U) * B * Uᴴ := by
      rw [hU.1]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    rw [h]; simp only [Matrix.mul_assoc]
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_star' A := by simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  map_smul' c A := by simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- The coordinate formula for this star-algebra equivalence. -/
@[simp] theorem conjStarAlgEquiv_apply (U : Matrix m n ℂ) (hU : U.IsUnitaryBetween)
    (A : Matrix n n ℂ) : conjStarAlgEquiv U hU A = U * A * Uᴴ := rfl

end Matrix.IsUnitaryBetween

/-!
## Spatial implementation between finite full matrix algebras

A star-algebra equivalence between full complex matrix algebras on two
finite coordinate types is conjugation by a unitary between the two
coordinate spaces, by the corresponding theorem of Mathlib for bounded
operators on Hilbert spaces. Equality of the dimensions follows.

This is the finite spatial step in Schumacher--Werner,
arXiv:quant-ph/0405174, equations bruleU and bruleV, lines 980--1001.
The input is a star-algebra equivalence of full matrix algebras.
-/

open scoped Matrix

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Every star-algebra equivalence of two finite full complex
matrix algebras is implemented by an actual rectangular unitary.
Its coordinate spaces need not have the same index type. Their equal
cardinalities and the implementing unitary are both derived.
Source: Schumacher--Werner, bruleU and bruleV, lines 980--1001;
Skolem--Noether in CPSV16, Appendix C.4. -/
theorem exists_unitary_conj_of_starAlgEquiv_matrix_between
    (f : Matrix m m ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ) :
    ∃ U : Matrix n m ℂ, U.IsUnitaryBetween ∧
      ∀ A : Matrix m m ℂ, f A = U * A * Uᴴ := by
  let F := (toEuclideanCLM (n := m) (𝕜 := ℂ)).symm.trans
    (f.trans (toEuclideanCLM (n := n) (𝕜 := ℂ)))
  obtain ⟨V, hV⟩ := F.eq_linearIsometryEquivConjStarAlgEquiv
    F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  let U : Matrix n m ℂ := toEuclideanLin.symm V.toLinearEquiv.toLinearMap
  have hU : toEuclideanLin U = V.toLinearEquiv.toLinearMap := toEuclideanLin.apply_symm_apply _
  have hUstar : toEuclideanLin Uᴴ = V.symm.toLinearEquiv.toLinearMap := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, hU]
    exact V.adjoint_toLinearMap_eq_symm
  refine ⟨U, ⟨toEuclideanLin.injective ?_, toEuclideanLin.injective ?_⟩,
    fun A ↦ toEuclideanLin.injective ?_⟩
  · rw [toLpLin_mul_same, hUstar, hU, toLpLin_one]
    exact LinearMap.ext fun x ↦ V.symm_apply_apply x
  · rw [toLpLin_mul_same, hUstar, hU, toLpLin_one]
    exact LinearMap.ext fun x ↦ V.apply_symm_apply x
  · rw [toLpLin_mul_same, toLpLin_mul_same, hUstar, hU]
    have h : toEuclideanCLM (𝕜 := ℂ) (f A) = V.conjStarAlgEquiv (toEuclideanCLM (𝕜 := ℂ) A) := by
      rw [← hV]
      simp [F]
    exact congrArg ContinuousLinearMap.toLinearMap h

end Matrix
