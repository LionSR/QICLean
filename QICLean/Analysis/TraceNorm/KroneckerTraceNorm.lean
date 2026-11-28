/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity

/-!
# Multiplicativity of the nuclear norm

The positive square root of a Kronecker product of positive matrices is the
Kronecker product of their positive square roots. Applying this to the Gram
matrices proves nuclear-norm multiplicativity without invertibility or
squareness assumptions, including empty coordinate spaces.
-/

open scoped MatrixOrder ComplexOrder Kronecker

noncomputable section

namespace Matrix

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq n] [DecidableEq q]

/-- The rectangular nuclear norm is the real trace of the positive Gram square root. -/
theorem rectangularTraceNorm_eq_re_trace_sqrt_gram (A : Matrix m n ℂ) :
    rectangularTraceNorm A = (CFC.sqrt (Aᴴ * A)).trace.re := by
  rw [rectangularTraceNorm_eq_sum_sqrt_eigenvalues,
    (posSemidef_conjTranspose_mul_self A).sqrt_eq_cfc_real_sqrt]
  exact ((posSemidef_conjTranspose_mul_self A).isHermitian.trace_cfc_eq_sum_re
    Real.sqrt).symm

/-- Positive square roots commute with binary Kronecker products. -/
theorem sqrt_kronecker {A : Matrix n n ℂ} {B : Matrix q q ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B := by
  apply CFC.sqrt_unique
  · rw [← mul_kronecker_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg,
      CFC.sqrt_mul_sqrt_self B hB.nonneg]
  · exact ((nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).kronecker
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B))).nonneg

/-- Absolute values commute with binary Kronecker products. -/
theorem abs_kronecker (A : Matrix n n ℂ) (B : Matrix q q ℂ) :
    CFC.abs (A ⊗ₖ B) = CFC.abs A ⊗ₖ CFC.abs B := by
  change CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) = _
  rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  exact sqrt_kronecker (posSemidef_conjTranspose_mul_self A)
    (posSemidef_conjTranspose_mul_self B)

/-- Nuclear norms multiply under Kronecker products of arbitrary rectangular matrices. -/
theorem rectangularTraceNorm_kronecker (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    rectangularTraceNorm (A ⊗ₖ B) = rectangularTraceNorm A * rectangularTraceNorm B := by
  rw [rectangularTraceNorm_eq_re_trace_sqrt_gram,
    conjTranspose_kronecker, ← mul_kronecker_mul,
    sqrt_kronecker (posSemidef_conjTranspose_mul_self A)
      (posSemidef_conjTranspose_mul_self B), trace_kronecker,
    rectangularTraceNorm_eq_re_trace_sqrt_gram A,
    rectangularTraceNorm_eq_re_trace_sqrt_gram B, Complex.mul_re]
  have hIm : (CFC.sqrt (Aᴴ * A)).trace.im = 0 :=
    (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg (Aᴴ * A))).trace_nonneg).2.symm
  rw [hIm, zero_mul, sub_zero]

section FiniteFamily

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {ι κ : ν → Type*}
  [∀ k, Fintype (ι k)] [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]

/-- Positivity of heterogeneous Kronecker products over any finite site type. -/
theorem PosSemidef.piKronecker {H : (k : ν) → Matrix (κ k) (κ k) ℂ}
    (hH : ∀ k, (H k).PosSemidef) : (piKronecker H).PosSemidef := by
  classical
  let S := fun k ↦ CFC.sqrt (H k)
  have hS : ∀ k, (S k)ᴴ = S k := fun k ↦
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (H k))).isHermitian
  have hgram : (Matrix.piKronecker S)ᴴ * Matrix.piKronecker S = Matrix.piKronecker H := by
    rw [conjTranspose_piKronecker, piKronecker_mul]
    congr 1
    funext k
    rw [hS k]
    exact CFC.sqrt_mul_sqrt_self (H k) (hH k).nonneg
  rw [← hgram]
  exact posSemidef_conjTranspose_mul_self _

/-- Positive square roots commute with arbitrary finite Kronecker products. -/
theorem sqrt_piKronecker {H : (k : ν) → Matrix (κ k) (κ k) ℂ}
    (hH : ∀ k, (H k).PosSemidef) :
    CFC.sqrt (piKronecker H) = piKronecker (fun k ↦ CFC.sqrt (H k)) := by
  classical
  apply CFC.sqrt_unique
  · rw [piKronecker_mul]
    congr 1
    funext k
    exact CFC.sqrt_mul_sqrt_self (H k) (hH k).nonneg
  · exact (PosSemidef.piKronecker fun k ↦
      nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (H k))).nonneg

/-- Absolute values commute with arbitrary finite Kronecker products. -/
theorem abs_piKronecker (A : (k : ν) → Matrix (κ k) (κ k) ℂ) :
    CFC.abs (piKronecker A) = piKronecker (fun k ↦ CFC.abs (A k)) := by
  classical
  change CFC.sqrt ((piKronecker A)ᴴ * piKronecker A) = _
  rw [conjTranspose_piKronecker, piKronecker_mul]
  exact sqrt_piKronecker fun k ↦ posSemidef_conjTranspose_mul_self (A k)

/-- Nuclear norms multiply for any finite family of heterogeneous rectangular
matrices. The empty family has norm one; empty coordinate spaces are allowed. -/
theorem rectangularTraceNorm_piKronecker (A : (k : ν) → Matrix (ι k) (κ k) ℂ) :
    rectangularTraceNorm (piKronecker A) = ∏ k, rectangularTraceNorm (A k) := by
  classical
  rw [rectangularTraceNorm_eq_re_trace_sqrt_gram, conjTranspose_piKronecker,
    piKronecker_mul, sqrt_piKronecker (fun k ↦ posSemidef_conjTranspose_mul_self (A k)),
    trace_piKronecker]
  have htrace : ∀ k, (CFC.sqrt ((A k)ᴴ * A k)).trace =
      (rectangularTraceNorm (A k) : ℂ) := by
    intro k
    apply Complex.ext
    · simp only [Complex.ofReal_re, rectangularTraceNorm_eq_re_trace_sqrt_gram]
    · exact (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp
        (CFC.sqrt_nonneg ((A k)ᴴ * A k))).trace_nonneg).2.symm
  simp_rw [htrace]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

end FiniteFamily

end Matrix
