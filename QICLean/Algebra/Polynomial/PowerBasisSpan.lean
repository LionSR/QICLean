/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.IntegralRemainder
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Power-basis evaluation matrices of full row rank

An integer right inverse modulo any modulus greater than one
certifies surjectivity in characteristic zero. Evaluating at
distinct points then amounts to an invertible Vandermonde change
of basis. The certificate only involves small residue data.
-/

@[expose] public section

open Matrix

namespace Polynomial.IntHorner

variable {m n : ℕ} {K : Type*} [Field K]

/-- A right inverse after reduction certifies full row rank before reduction. -/
theorem surjective_of_mod_rightInverse [CharZero K] {S : Type*} [CommRing S] [Nontrivial S]
    (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin m) ℤ)
    (h : (A * B).map (Int.castRingHom S) = 1) :
    Function.Surjective (A.map (Int.castRingHom K)).mulVec := by
  have ht : (A * B).det ≠ 0 := by
    intro hz
    have he := congrArg (Int.castRingHom S) hz
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h, det_one, map_zero] at he
    exact one_ne_zero he
  have hu : IsUnit ((A * B).map (Int.castRingHom K)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    rw [Int.coe_castRingHom]
    exact_mod_cast ht
  intro x
  obtain ⟨y, hy⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu x
  refine ⟨B.map (Int.castRingHom K) *ᵥ y, ?_⟩
  rw [mulVec_mulVec, ← hy]
  congr 1
  ext i j
  exact ((Int.castRingHom K).map_matrix_mul A B i j).symm

/-- Matrix of the first `n` coefficients with zero padding. -/
def coefficientMatrix (n : ℕ) (f : Fin m → List ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j => (f i)[j.val]?.getD 0

/-- The matrix of values factors as the coefficient matrix times
a transposed Vandermonde matrix. -/
theorem evaluation_eq_mul (t : Fin n → K) (f : Fin m → List ℤ)
    (h : ∀ i, (f i).length ≤ n) :
    (fun i j => value (t j) (f i) : Matrix (Fin m) (Fin n) K) =
      (coefficientMatrix n f).map (Int.castRingHom K) * (vandermonde t)ᵀ := by
  ext i j
  rw [value_eq_sum (t j) (h i)]
  simp only [Matrix.mul_apply, coefficientMatrix, Matrix.map_apply, transpose_apply,
    vandermonde_apply, Int.coe_castRingHom]

/-- Full row rank of the value matrix, certified by a single modular product.
A common scalar multiple of the target values is enough. -/
theorem surjective_evaluation [CharZero K] {S : Type*} [CommRing S] [Nontrivial S]
    {t : Fin n → K} (ht : Function.Injective t)
    (f : Fin m → List ℤ) (h : ∀ i, (f i).length ≤ n)
    (B : Matrix (Fin n) (Fin m) ℤ)
    (hB : (coefficientMatrix n f * B).map (Int.castRingHom S) = 1)
    {a : K} {A : Matrix (Fin m) (Fin n) K} (he : ∀ i j, value (t j) (f i) = a * A i j) :
    Function.Surjective A.mulVec := by
  have hv : Function.Surjective (vandermonde t)ᵀ.mulVec := by
    rw [mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero]
    exact det_vandermonde_ne_zero_iff.mpr ht
  have hA : a • A = (coefficientMatrix n f).map (Int.castRingHom K) * (vandermonde t)ᵀ :=
    (Matrix.ext fun i j => (he i j).symm).trans (evaluation_eq_mul t f h)
  intro x
  obtain ⟨y, hy⟩ := surjective_of_mod_rightInverse (coefficientMatrix n f) B hB x
  obtain ⟨w, hw⟩ := hv y
  exact ⟨a • w, by rw [mulVec_smul, ← smul_mulVec, hA, ← mulVec_mulVec, hw, hy]⟩

end Polynomial.IntHorner
