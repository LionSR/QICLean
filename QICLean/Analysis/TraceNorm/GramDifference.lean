/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.FrobeniusHilbert
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Analysis.TraceNorm.Variational
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs
import Mathlib.Tactic.Linarith

/-!
# Trace distance between Gram matrices

Polarizing the two factors and using Hilbert–Schmidt Cauchy–Schwarz
retains the second factor in the bound. This works for rectangular
factors of different masses, including zero.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Euclidean coordinates recover the Frobenius norm. -/
theorem norm_frobeniusEquivEuclidean_eq_sqrt (X : Matrix m n ℂ) :
    ‖frobeniusEquivEuclidean m n X‖ = √(frobeniusNormSq X) := by
  rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose, trace_mul_comm,
    ← inner_frobeniusEquivEuclidean, inner_self_eq_norm_sq_to_K]
  change _ = √(((‖frobeniusEquivEuclidean m n X‖ : ℂ) ^ 2).re)
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

variable [DecidableEq m]

/-- Hilbert–Schmidt product estimate, including rectangular matrices. -/
theorem traceNorm_mul_conjTranspose_le_sqrt (X Y : Matrix m n ℂ) :
    traceNorm (X * Yᴴ) ≤ √(frobeniusNormSq X) * √(frobeniusNormSq Y) := by
  obtain ⟨U, hu, he⟩ := exists_mem_unitaryGroup_trace_conjTranspose_mul_eq (X * Yᴴ)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, ← inner_frobeniusEquivEuclidean] at he
  have h := norm_inner_le_norm (𝕜 := ℂ) (frobeniusEquivEuclidean m n X)
    (frobeniusEquivEuclidean m n (U * Y))
  rwa [he, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _),
    norm_frobeniusEquivEuclidean_eq_sqrt, norm_frobeniusEquivEuclidean_eq_sqrt,
    frobeniusNormSq_unitary_mul _ _ hu] at h

/-- **Polarized Gram bound.** The estimate is invariant under joint
scaling and exact for parallel or orthogonal unit vectors. -/
theorem traceNorm_sub_gram_sq_le (X Y : Matrix m n ℂ) :
    traceNorm (X * Xᴴ - Y * Yᴴ) ^ 2 ≤
      frobeniusNormSq (X + Y) * frobeniusNormSq (X - Y) := by
  have he : (X + Y) * (X - Y)ᴴ + (X - Y) * (X + Y)ᴴ =
      (2 : ℂ) • (X * Xᴴ - Y * Yᴴ) := by
    rw [two_smul, conjTranspose_sub, conjTranspose_add]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub]
    abel
  have h := (traceNorm_add_le _ _).trans
    (add_le_add (traceNorm_mul_conjTranspose_le_sqrt (X + Y) (X - Y))
      (traceNorm_mul_conjTranspose_le_sqrt (X - Y) (X + Y)))
  rw [he, traceNorm_smul, Complex.norm_ofNat, mul_comm (√(frobeniusNormSq (X - Y))),
    ← two_mul] at h
  have hh := pow_le_pow_left₀ (traceNorm_nonneg _) (le_of_mul_le_mul_left h two_pos) 2
  rwa [mul_pow, Real.sq_sqrt (frobeniusNormSq_nonneg _),
    Real.sq_sqrt (frobeniusNormSq_nonneg _)] at hh

/-- Equivalent form retaining the real overlap between the two factors. -/
theorem traceNorm_sub_gram_sq_add_overlap_le (X Y : Matrix m n ℂ) :
    traceNorm (X * Xᴴ - Y * Yᴴ) ^ 2 + 4 * (Yᴴ * X).trace.re ^ 2 ≤
      (frobeniusNormSq X + frobeniusNormSq Y) ^ 2 := by
  have h := traceNorm_sub_gram_sq_le X Y
  have he : (Y * Xᴴ).trace.re = (X * Yᴴ).trace.re := by
    rw [← conjTranspose_conjTranspose Y, ← conjTranspose_mul, trace_conjTranspose]
    simp
  simp only [frobeniusNormSq_eq_re_trace_mul_conjTranspose, conjTranspose_add, conjTranspose_sub,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub,
    Complex.add_re, Complex.sub_re, he] at h ⊢
  rw [trace_mul_comm Yᴴ]
  linarith only [h]

end Matrix
