/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import Mathlib.Data.Matrix.Block

/-!
# Off-diagonal Hermitization and trace norms

Putting a rectangular matrix and its adjoint in the two off-diagonal blocks
gives a Hermitian matrix of exactly twice the original trace norm. The positive
Gram square root is block diagonal, with entries the two square roots of
the original Gram matrices. This is the norm calculation in Watrous,
*The Theory of Quantum Information*, Lemma 3.50 and Equation (3.284).

A separate normalization argument shows that any complex-linear map bounded
on density inputs obeys the corresponding homogeneous bound on Hermitian
inputs. Neither the matrix construction nor the normalization argument assumes
that the map is positive.
-/

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

namespace Matrix

variable {m n o p : Type*} [Fintype m] [Fintype n] [Fintype o] [Fintype p]

omit [Fintype m] [Fintype n] in
/-- Put a matrix in the upper-right block and its adjoint in the lower-left
block. The diagonal blocks vanish, also for unequal block sizes. -/
def hermitianDouble (A : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  fromBlocks 0 A Aᴴ 0

omit [Fintype m] [Fintype n] in
/-- The off-diagonal double is Hermitian. -/
theorem isHermitian_hermitianDouble (A : Matrix m n ℂ) : A.hermitianDouble.IsHermitian := by
  simp [IsHermitian, hermitianDouble, fromBlocks_conjTranspose]

/-- Squaring the Hermitian double produces the two Gram matrices. -/
theorem hermitianDouble_mul_self (A : Matrix m n ℂ) :
    A.hermitianDouble * A.hermitianDouble = fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A) := by
  simp [hermitianDouble, fromBlocks_multiply]

private theorem posSemidef_diagonalBlocks_of_square {i j : Type*} [Finite i] [Finite j]
    {P : Matrix i i ℂ} {Q : Matrix j j ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (fromBlocks P 0 0 Q).PosSemidef := by
  classical
  let := Fintype.ofFinite i
  let := Fintype.ofFinite j
  let R := fromBlocks (CFC.sqrt P) 0 0 (CFC.sqrt Q)
  have heq : Rᴴ * R = fromBlocks P 0 0 Q := by
    have hPs : (CFC.sqrt P).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
    have hQs : (CFC.sqrt Q).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
    simp [R, fromBlocks_conjTranspose, fromBlocks_multiply,
      hPs.isHermitian.eq, hQs.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self P hP.nonneg, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  exact heq ▸ posSemidef_conjTranspose_mul_self R

open scoped Classical in
/-- The positive Gram square root of the double is assembled from the two
positive Gram square roots of the input. -/
theorem sqrt_gram_hermitianDouble (A : Matrix m n ℂ) :
    CFC.sqrt (A.hermitianDoubleᴴ * A.hermitianDouble) =
      fromBlocks (CFC.sqrt (A * Aᴴ)) 0 0 (CFC.sqrt (Aᴴ * A)) := by
  classical
  rw [(isHermitian_hermitianDouble A).eq, hermitianDouble_mul_self]
  apply CFC.sqrt_unique
  · have hL : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
    have hR : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
    simp [fromBlocks_multiply, CFC.sqrt_mul_sqrt_self _ hL.nonneg,
      CFC.sqrt_mul_sqrt_self _ hR.nonneg]
  · have hL : (CFC.sqrt (A * Aᴴ)).PosSemidef :=
      nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A * Aᴴ))
    have hR : (CFC.sqrt (Aᴴ * A)).PosSemidef :=
      nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
    exact (posSemidef_diagonalBlocks_of_square hL hR).nonneg

/-- The Hermitian double has exactly twice the nuclear norm, with no rank,
shape or nonzero hypothesis. -/
theorem rectangularTraceNorm_hermitianDouble [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) :
    rectangularTraceNorm A.hermitianDouble = 2 * rectangularTraceNorm A := by
  rw [rectangularTraceNorm_eq_re_trace_sqrt_gram, sqrt_gram_hermitianDouble]
  have htrace (P : Matrix m m ℂ) (Q : Matrix n n ℂ) :
      (fromBlocks P 0 0 Q).trace = P.trace + Q.trace := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  rw [htrace, Complex.add_re]
  have hL : (CFC.sqrt (A * Aᴴ)).trace.re = rectangularTraceNorm A := by
    rw [← rectangularTraceNorm_conjTranspose A, rectangularTraceNorm_eq_re_trace_sqrt_gram,
      conjTranspose_conjTranspose]
  rw [hL, ← rectangularTraceNorm_eq_re_trace_sqrt_gram]
  ring

variable [DecidableEq p]

/-- A bound for the outputs on normalized positive inputs gives a
homogeneous bound for all positive inputs. This includes the zero input
and zero-dimensional input algebras. -/
theorem rectangularTraceNorm_map_le_of_density_bound_posSemidef
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ) {c : ℝ}
    (h : ∀ X : Matrix n n ℂ, X.PosSemidef → X.trace = 1 →
      rectangularTraceNorm (T X) ≤ c) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    rectangularTraceNorm (T X) ≤ c * X.trace.re := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · have hzero : X = 0 := Subsingleton.elim _ _
    simp [hzero, rectangularTraceNorm_zero]
  · let i := Classical.choice hn
    let Y := normalizePosSemidef i X
    have hY := h Y (normalizePosSemidef_posSemidef i hX) (normalizePosSemidef_trace i hX)
    have hscale : (X.trace.re : ℂ) • Y = X := trace_re_smul_normalizePosSemidef i hX
    have hnonneg : 0 ≤ X.trace.re := (Complex.nonneg_iff.mp hX.trace_nonneg).1
    calc
      rectangularTraceNorm (T X) =
          X.trace.re * rectangularTraceNorm (T Y) := by
        conv_lhs => rw [← hscale]
        rw [map_smul, rectangularTraceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      _ ≤ c * X.trace.re := by
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left hY hnonneg

/-- A trace-norm bound tested on density inputs gives a homogeneous bound
on all Hermitian inputs, even if the linear map does not preserve Hermiticity. -/
theorem rectangularTraceNorm_map_le_mul_of_density_bound_isHermitian [DecidableEq n]
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ) {c : ℝ}
    (h : ∀ X : Matrix n n ℂ, X.PosSemidef → X.trace = 1 →
      rectangularTraceNorm (T X) ≤ c) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    rectangularTraceNorm (T X) ≤ c * rectangularTraceNorm X := by
  let P := X⁺
  let N := X⁻
  have hP : P.PosSemidef := nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)
  have hN : N.PosSemidef := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X)
  have hp : rectangularTraceNorm (T P) ≤ c * P.trace.re :=
    rectangularTraceNorm_map_le_of_density_bound_posSemidef T h hP
  have hn : rectangularTraceNorm (T N) ≤ c * N.trace.re :=
    rectangularTraceNorm_map_le_of_density_bound_posSemidef T h hN
  have hdecomp : X = P - N := (CFC.posPart_sub_negPart X hX).symm
  have hnorm : rectangularTraceNorm X = P.trace.re + N.trace.re :=
    hX.rectangularTraceNorm_eq_re_trace_posPart_add_negPart
  have hmap : T X = T P + -(T N) := by
    rw [hdecomp, map_sub, sub_eq_add_neg]
  have hneg : rectangularTraceNorm (-(T N)) = rectangularTraceNorm (T N) := by
    rw [show -(T N) = (-1 : ℂ) • T N from (neg_one_smul ℂ _).symm,
      rectangularTraceNorm_smul, norm_neg, norm_one, one_mul]
  calc
    rectangularTraceNorm (T X) = rectangularTraceNorm (T P + -(T N)) := congrArg _ hmap
    _ ≤ rectangularTraceNorm (T P) + rectangularTraceNorm (-(T N)) :=
      rectangularTraceNorm_add_le _ _
    _ ≤ c * P.trace.re + c * N.trace.re := by rw [hneg]; exact add_le_add hp hn
    _ = c * rectangularTraceNorm X := by rw [hnorm, mul_add]

end Matrix
