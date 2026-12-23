/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Submodules of matrices containing every matrix unit

A submodule of the matrices over a semiring that contains every matrix unit `E_{ij}` is the
whole space, because every matrix is the sum of its entries times the matrix units. This is the
last step of a proof that a family of matrices spans the full matrix algebra: once every matrix
unit lies in the span, the span is everything.

## Main results

* `Submodule.eq_top_of_forall_single_mem`: a submodule containing every matrix unit is `⊤`.

Moved from TNLean, `TNLean/Algebra/MatrixSingleSpan.lean` at commit `49b78ed821`
(Apache-2.0). Changes: the motivating sentence is phrased for an arbitrary spanning family.

Also includes the merged declarations for: Exact completion of a seed-kernel constraint.
-/

@[expose] public section

section MatrixSingleSpanSection

namespace Submodule

/-- A submodule of matrices containing every matrix unit `E_{ij}` is the whole space. -/
theorem eq_top_of_forall_single_mem {R m n : Type*} [Semiring R] [Finite m] [Finite n]
    [DecidableEq m] [DecidableEq n] (T : Submodule R (Matrix m n R))
    (h : ∀ i j, Matrix.single i j (1 : R) ∈ T) : T = ⊤ := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine top_unique fun X _ => ?_
  rw [Matrix.matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using T.smul_mem (X i j) (h i j)

end Submodule

end MatrixSingleSpanSection

section SeedKernelCompletionSection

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

end SeedKernelCompletionSection
