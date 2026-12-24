/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import QICLean.Algebra.Hermitian.HermitianDilation
public import Mathlib.Analysis.Matrix.Order
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Analysis.TraceNorm.JordanSupport
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs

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

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

namespace Matrix

variable {m n o p : Type*} [Fintype m] [Fintype n] [Fintype o] [Fintype p]

open scoped Classical in
/-- The positive Gram square root of the Hermitian dilation is assembled from the two
positive Gram square roots of the input. -/
theorem sqrt_gram_hermitianDilation (A : Matrix m n ℂ) :
    CFC.sqrt (A.hermitianDilationᴴ * A.hermitianDilation) =
      fromBlocks (CFC.sqrt (A * Aᴴ)) 0 0 (CFC.sqrt (Aᴴ * A)) := by
  classical
  rw [(isHermitian_hermitianDilation A).eq, hermitianDilation_mul_self]
  apply CFC.sqrt_unique
  · have hL : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
    have hR : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
    simp [fromBlocks_multiply, CFC.sqrt_mul_sqrt_self _ hL.nonneg,
      CFC.sqrt_mul_sqrt_self _ hR.nonneg]
  · have hL : (CFC.sqrt (A * Aᴴ)).PosSemidef :=
      nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A * Aᴴ))
    have hR : (CFC.sqrt (Aᴴ * A)).PosSemidef :=
      nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
    exact (PosSemidef.fromBlocks_diag hL hR).nonneg

/-- The Hermitian dilation has exactly twice the nuclear norm, with no rank,
shape or nonzero hypothesis. -/
theorem traceNorm_hermitianDilation [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) :
    traceNorm A.hermitianDilation = 2 * traceNorm A := by
  rw [traceNorm_eq_re_trace_sqrt_gram, sqrt_gram_hermitianDilation]
  have htrace (P : Matrix m m ℂ) (Q : Matrix n n ℂ) :
      (fromBlocks P 0 0 Q).trace = P.trace + Q.trace := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  rw [htrace, Complex.add_re]
  have hL : (CFC.sqrt (A * Aᴴ)).trace.re = traceNorm A := by
    rw [← traceNorm_conjTranspose A, traceNorm_eq_re_trace_sqrt_gram,
      conjTranspose_conjTranspose]
  rw [hL, ← traceNorm_eq_re_trace_sqrt_gram]
  ring

variable [DecidableEq p]

/-- A bound for the outputs on normalized positive inputs gives a
homogeneous bound for all positive inputs. This includes the zero input
and zero-dimensional input algebras. -/
theorem traceNorm_map_le_of_density_bound_posSemidef
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ) {c : ℝ}
    (h : ∀ X : Matrix n n ℂ, X.PosSemidef → X.trace = 1 →
      traceNorm (T X) ≤ c) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    traceNorm (T X) ≤ c * X.trace.re := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · have hzero : X = 0 := Subsingleton.elim _ _
    simp [hzero, traceNorm_zero]
  · let i := Classical.choice hn
    let Y := normalizePosSemidef i X
    have hY := h Y (normalizePosSemidef_posSemidef i hX) (normalizePosSemidef_trace i hX)
    have hscale : (X.trace.re : ℂ) • Y = X := trace_re_smul_normalizePosSemidef i hX
    have hnonneg : 0 ≤ X.trace.re := (Complex.nonneg_iff.mp hX.trace_nonneg).1
    calc
      traceNorm (T X) =
          X.trace.re * traceNorm (T Y) := by
        conv_lhs => rw [← hscale]
        rw [map_smul, traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      _ ≤ c * X.trace.re := by
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left hY hnonneg

/-- A trace-norm bound tested on density inputs gives a homogeneous bound
on all Hermitian inputs, even if the linear map does not preserve Hermiticity. -/
theorem traceNorm_map_le_mul_of_density_bound_isHermitian [DecidableEq n]
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ) {c : ℝ}
    (h : ∀ X : Matrix n n ℂ, X.PosSemidef → X.trace = 1 →
      traceNorm (T X) ≤ c) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    traceNorm (T X) ≤ c * traceNorm X := by
  let P := X⁺
  let N := X⁻
  have hP : P.PosSemidef := nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)
  have hN : N.PosSemidef := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X)
  have hp : traceNorm (T P) ≤ c * P.trace.re :=
    traceNorm_map_le_of_density_bound_posSemidef T h hP
  have hn : traceNorm (T N) ≤ c * N.trace.re :=
    traceNorm_map_le_of_density_bound_posSemidef T h hN
  have hdecomp : X = P - N := (CFC.posPart_sub_negPart X hX).symm
  have hnorm : traceNorm X = P.trace.re + N.trace.re :=
    hX.traceNorm_eq_re_trace_posPart_add_negPart
  have hmap : T X = T P + -(T N) := by
    rw [hdecomp, map_sub, sub_eq_add_neg]
  have hneg : traceNorm (-(T N)) = traceNorm (T N) := by
    rw [show -(T N) = (-1 : ℂ) • T N from (neg_one_smul ℂ _).symm,
      traceNorm_smul, norm_neg, norm_one, one_mul]
  calc
    traceNorm (T X) = traceNorm (T P + -(T N)) := congrArg _ hmap
    _ ≤ traceNorm (T P) + traceNorm (-(T N)) :=
      traceNorm_add_le _ _
    _ ≤ c * P.trace.re + c * N.trace.re := by rw [hneg]; exact add_le_add hp hn
    _ = c * traceNorm X := by rw [hnorm, mul_add]

end Matrix
