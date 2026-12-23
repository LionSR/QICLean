/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.Analysis.Complex.Order
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Analysis.Optimization.HermitianMatrixCone
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar

/-!
# Unitary transport of the Hermitian PSD cone

A unitary change of coordinates is a continuous real-linear equivalence
on Hermitian matrices, with inverse given by the adjoint. Both directions
preserve positive semidefiniteness even for matrices with a kernel.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Matrix

namespace SemidefiniteProgram.HermitianMatrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Rectangular congruence as a real-linear map on Hermitian matrices. -/
noncomputable def congruenceLinearMap (U : Matrix m n ℂ) :
    HermitianMatrix n →ₗ[ℝ] HermitianMatrix m where
  toFun X := ofMatrix m (U * toMatrix n X * Uᴴ)
    (Matrix.isHermitian_mul_mul_conjTranspose U (toMatrix_isHermitian n X))
  map_add' X Y := toMatrix_injective (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' t X := toMatrix_injective (by simp [Matrix.mul_smul, Matrix.smul_mul])

omit [DecidableEq m] [DecidableEq n] in
/-- The matrix of a Hermitian congruence is the ordinary rectangular product. -/
theorem toMatrix_congruenceLinearMap (U : Matrix m n ℂ) (X : HermitianMatrix n) :
    toMatrix m (congruenceLinearMap U X) = U * toMatrix n X * Uᴴ := by
  simp [congruenceLinearMap]

omit [DecidableEq m] in
/-- Compression by the adjoint undoes congruence by an isometry. The
range projection is not required to be the identity. -/
theorem congruenceLinearMap_adjoint_leftInverse (W : Matrix m n ℂ) (hW : Wᴴ * W = 1) :
    Function.LeftInverse (congruenceLinearMap Wᴴ) (congruenceLinearMap W) := by
  intro X
  apply toMatrix_injective
  rw [toMatrix_congruenceLinearMap, toMatrix_congruenceLinearMap,
    Matrix.conjTranspose_conjTranspose]
  calc
    Wᴴ * (W * toMatrix n X * Wᴴ) * W =
        (Wᴴ * W) * toMatrix n X * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
    _ = toMatrix n X := by rw [hW, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq m] in
/-- Isometric congruence preserves and reflects positive semidefiniteness,
even when the embedded output is supported on a proper subspace. -/
theorem congruenceLinearMap_mem_psdCone_iff_of_isometry
    (W : Matrix m n ℂ) (hW : Wᴴ * W = 1) (X : HermitianMatrix n) :
    congruenceLinearMap W X ∈ psdCone m ↔ X ∈ psdCone n := by
  constructor
  · intro h
    have hh := ((mem_psdCone_iff m _).mp h).mul_mul_conjTranspose_same Wᴴ
    rw [← toMatrix_congruenceLinearMap, congruenceLinearMap_adjoint_leftInverse W hW X] at hh
    exact (mem_psdCone_iff n _).mpr hh
  · intro h
    rw [mem_psdCone_iff, toMatrix_congruenceLinearMap]
    exact ((mem_psdCone_iff n _).mp h).mul_mul_conjTranspose_same W

/-- Hermitian conjugation by a unitary between finite coordinate spaces. -/
noncomputable def unitaryBetweenCongr (U : Matrix m n ℂ) (hU : U.IsUnitaryBetween) :
    HermitianMatrix n ≃L[ℝ] HermitianMatrix m := by
  let e : HermitianMatrix n ≃ₗ[ℝ] HermitianMatrix m :=
    { congruenceLinearMap U with
      invFun := congruenceLinearMap Uᴴ
      left_inv := congruenceLinearMap_adjoint_leftInverse U hU.1
      right_inv := by
        intro Y
        change congruenceLinearMap U (congruenceLinearMap Uᴴ Y) = Y
        have h : U * Uᴴ = 1 := hU.2
        have h' : Uᴴᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, h]
        have hY := congruenceLinearMap_adjoint_leftInverse Uᴴ h' Y
        simpa only [Matrix.conjTranspose_conjTranspose] using hY }
  exact e.toContinuousLinearEquiv

/-- The matrix entries of the Hermitian transport are those of ordinary conjugation. -/
theorem toMatrix_unitaryBetweenCongr (U : Matrix m n ℂ) (hU : U.IsUnitaryBetween)
    (X : HermitianMatrix n) :
    toMatrix m (unitaryBetweenCongr U hU X) = U * toMatrix n X * Uᴴ :=
  toMatrix_congruenceLinearMap U X

/-- Unitary transport preserves and reflects membership in the PSD cone. -/
theorem unitaryBetweenCongr_mem_psdCone_iff (U : Matrix m n ℂ) (hU : U.IsUnitaryBetween)
    (X : HermitianMatrix n) : unitaryBetweenCongr U hU X ∈ psdCone m ↔ X ∈ psdCone n :=
  congruenceLinearMap_mem_psdCone_iff_of_isometry U hU.1 X

end SemidefiniteProgram.HermitianMatrix
