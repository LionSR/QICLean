/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Init.Irreducible
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FieldSimp

/-!
# Exact completion of a seed-kernel constraint

Project a matrix difference onto the complement of prescribed seed columns.
If a Hermitian difference already annihilates the columns, completion leaves it unchanged.
-/

open scoped Matrix

namespace Matrix

variable {α β K : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Field K] [StarRing K]

/-- The complementary projector before division by the common squared column norm. -/
def seedComplement (V : Matrix α β K) (a : K) : Matrix α α K :=
  a • 1 - V * Vᴴ

theorem seedComplement_mul (V : Matrix α β K) (a : K) (h : Vᴴ * V = a • 1) :
    seedComplement V a * V = 0 := by
  simp [seedComplement, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, h]

/-- Keep the seed columns of the base matrix, and retain the difference from the candidate
on the orthogonal complement of the seed columns. -/
def completeSeedKernel (J Q : Matrix α α K) (V : Matrix α β K) (a : K) : Matrix α α K :=
  J - (a⁻¹) ^ 2 • (seedComplement V a * (J - Q) * seedComplement V a)

/-- The completed difference annihilates all prescribed columns. -/
theorem sub_completeSeedKernel_mul (J Q : Matrix α α K) (V : Matrix α β K) (a : K)
    (h : Vᴴ * V = a • 1) : (J - completeSeedKernel J Q V a) * V = 0 := by
  simp only [completeSeedKernel, sub_sub_cancel, Matrix.smul_mul, Matrix.mul_assoc,
    seedComplement_mul V a h, Matrix.mul_zero, smul_zero]

omit [DecidableEq β] in
/-- Completion fixes a candidate whose Hermitian difference already annihilates the seed. -/
theorem completeSeedKernel_eq (J Q : Matrix α α K) (V : Matrix α β K) {a : K}
    (ha : a ≠ 0) (hHerm : (J - Q).IsHermitian) (hker : (J - Q) * V = 0) :
    completeSeedKernel J Q V a = Q := by
  have hleft : Vᴴ * (J - Q) = 0 := by
    simpa only [Matrix.conjTranspose_mul, hHerm.eq, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hker
  have hl : seedComplement V a * (J - Q) = a • (J - Q) := by
    simp [seedComplement, Matrix.sub_mul, Matrix.mul_assoc, hleft]
  have hr : (J - Q) * seedComplement V a = a • (J - Q) := by
    simp [seedComplement, Matrix.mul_sub, ← Matrix.mul_assoc, hker]
  rw [completeSeedKernel, hl, Matrix.smul_mul, hr, smul_smul, smul_smul]
  have hscalar : (a⁻¹) ^ 2 * a * a = 1 := by field_simp
  rw [hscalar, one_smul, sub_sub_cancel]

end Matrix
