/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import QICLean.Analysis.Optimization.HermitianMatrixCone

/-!
# Unitary transport of the Hermitian PSD cone

A unitary change of coordinates is a continuous real-linear equivalence
on Hermitian matrices, with inverse given by the adjoint. Both directions
preserve positive semidefiniteness even for matrices with a kernel.
-/

open Matrix
open scoped ComplexOrder Matrix

namespace SemidefiniteProgram.HermitianMatrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private noncomputable def congruenceLinearMap (U : Matrix m n ℂ) :
    HermitianMatrix n →ₗ[ℝ] HermitianMatrix m where
  toFun X := ofMatrix m (U * toMatrix n X * Uᴴ)
    (Matrix.isHermitian_mul_mul_conjTranspose U (toMatrix_isHermitian n X))
  map_add' X Y := toMatrix_injective (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' t X := toMatrix_injective (by simp [Matrix.mul_smul, Matrix.smul_mul])

omit [DecidableEq m] [DecidableEq n] in
private theorem toMatrix_congruenceLinearMap (U : Matrix m n ℂ) (X : HermitianMatrix n) :
    toMatrix m (congruenceLinearMap U X) = U * toMatrix n X * Uᴴ := by
  simp [congruenceLinearMap]

/-- Hermitian conjugation by a unitary between finite coordinate spaces. -/
noncomputable def unitaryBetweenCongr (U : Matrix m n ℂ) (hU : U.IsUnitaryBetween) :
    HermitianMatrix n ≃L[ℝ] HermitianMatrix m := by
  let e : HermitianMatrix n ≃ₗ[ℝ] HermitianMatrix m :=
    { congruenceLinearMap U with
      invFun := congruenceLinearMap Uᴴ
      left_inv := fun X => toMatrix_injective (by
        change toMatrix n (congruenceLinearMap Uᴴ (congruenceLinearMap U X)) = toMatrix n X
        rw [toMatrix_congruenceLinearMap, toMatrix_congruenceLinearMap,
          Matrix.conjTranspose_conjTranspose]
        have h : Uᴴ * (U * toMatrix n X * Uᴴ) * U =
            (Uᴴ * U) * toMatrix n X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        rw [h, hU.1, Matrix.one_mul, Matrix.mul_one])
      right_inv := fun Y => toMatrix_injective (by
        change toMatrix m (congruenceLinearMap U (congruenceLinearMap Uᴴ Y)) = toMatrix m Y
        rw [toMatrix_congruenceLinearMap, toMatrix_congruenceLinearMap,
          Matrix.conjTranspose_conjTranspose]
        have h : U * (Uᴴ * toMatrix m Y * U) * Uᴴ =
            (U * Uᴴ) * toMatrix m Y * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        rw [h, hU.2, Matrix.one_mul, Matrix.mul_one]) }
  exact e.toContinuousLinearEquiv

/-- The matrix entries of the Hermitian transport are those of ordinary conjugation. -/
theorem toMatrix_unitaryBetweenCongr (U : Matrix m n ℂ) (hU : U.IsUnitaryBetween)
    (X : HermitianMatrix n) :
    toMatrix m (unitaryBetweenCongr U hU X) = U * toMatrix n X * Uᴴ :=
  toMatrix_congruenceLinearMap U X

/-- Unitary transport preserves and reflects membership in the PSD cone. -/
theorem unitaryBetweenCongr_mem_psdCone_iff (U : Matrix m n ℂ) (hU : U.IsUnitaryBetween)
    (X : HermitianMatrix n) : unitaryBetweenCongr U hU X ∈ psdCone m ↔ X ∈ psdCone n := by
  have he (Y : HermitianMatrix m) :
      toMatrix n ((unitaryBetweenCongr U hU).symm Y) = Uᴴ * toMatrix m Y * U := by
    change toMatrix n (congruenceLinearMap Uᴴ Y) = _
    rw [toMatrix_congruenceLinearMap, Matrix.conjTranspose_conjTranspose]
  constructor
  · intro h
    have h' := (mem_psdCone_iff m _).mp h
    have hh := h'.mul_mul_conjTranspose_same Uᴴ
    rw [Matrix.conjTranspose_conjTranspose, ← he,
      ContinuousLinearEquiv.symm_apply_apply] at hh
    exact (mem_psdCone_iff n _).mpr hh
  · intro h
    rw [mem_psdCone_iff, toMatrix_unitaryBetweenCongr]
    exact ((mem_psdCone_iff n _).mp h).mul_mul_conjTranspose_same U

end SemidefiniteProgram.HermitianMatrix
