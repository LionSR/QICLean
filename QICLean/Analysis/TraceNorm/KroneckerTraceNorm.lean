/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Order
public import QICLean.Algebra.Kronecker.PiKronecker
public import QICLean.Analysis.Norm.SchattenNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Multiplicativity of the nuclear norm

The positive square root of a Kronecker product of positive matrices is the
Kronecker product of their positive square roots. Applying this to the Gram
matrices proves nuclear-norm multiplicativity without invertibility or
squareness assumptions, including empty coordinate spaces.
-/

@[expose] public section

open scoped MatrixOrder ComplexOrder Kronecker

noncomputable section

namespace Matrix

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- Trace norms multiply under Kronecker products of arbitrary rectangular matrices. -/
theorem traceNorm_kronecker [DecidableEq n] [DecidableEq q]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    traceNorm (A ⊗ₖ B) = traceNorm A * traceNorm B := by
  rw [traceNorm_eq_re_trace_sqrt_gram,
    conjTranspose_kronecker, ← mul_kronecker_mul,
    (posSemidef_conjTranspose_mul_self A).sqrt_kronecker
      (posSemidef_conjTranspose_mul_self B), trace_kronecker,
    traceNorm_eq_re_trace_sqrt_gram A,
    traceNorm_eq_re_trace_sqrt_gram B, Complex.mul_re]
  have hIm : (CFC.sqrt (Aᴴ * A)).trace.im = 0 :=
    (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg (Aᴴ * A))).trace_nonneg).2.symm
  rw [hIm, zero_mul, sub_zero]

section FiniteFamily

variable {ν : Type*} [Fintype ν] {ι κ : ν → Type*}
  [∀ k, Fintype (ι k)] [∀ k, Fintype (κ k)]

omit [∀ k, Fintype (κ k)] in
/-- Positivity of heterogeneous Kronecker products over any finite site type. -/
theorem PosSemidef.piKronecker [∀ k, Finite (κ k)] {H : (k : ν) → Matrix (κ k) (κ k) ℂ}
    (hH : ∀ k, (H k).PosSemidef) : (piKronecker H).PosSemidef := by
  classical
  let (k : ν) : Fintype (κ k) := Fintype.ofFinite _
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

open Classical in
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

/-- Trace norms multiply for any finite family of heterogeneous rectangular
matrices. The empty family has norm one; empty coordinate spaces are allowed. -/
theorem traceNorm_piKronecker [DecidableEq ν] [∀ k, DecidableEq (κ k)]
    (A : (k : ν) → Matrix (ι k) (κ k) ℂ) :
    traceNorm (piKronecker A) = ∏ k, traceNorm (A k) := by
  classical
  let G := fun k ↦ (A k)ᴴ * A k
  have hs : CFC.sqrt (piKronecker G) = piKronecker (fun k ↦ CFC.sqrt (G k)) := by
    apply CFC.sqrt_unique
    · rw [piKronecker_mul]
      congr 1
      funext k
      exact CFC.sqrt_mul_sqrt_self (G k) (posSemidef_conjTranspose_mul_self (A k)).nonneg
    · exact (PosSemidef.piKronecker fun k ↦
        nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (G k))).nonneg
  rw [traceNorm_eq_re_trace_sqrt_gram, conjTranspose_piKronecker,
    piKronecker_mul, hs, trace_piKronecker]
  dsimp only [G]
  have htrace : ∀ k, (CFC.sqrt ((A k)ᴴ * A k)).trace =
      (traceNorm (A k) : ℂ) := by
    intro k
    apply Complex.ext
    · simp only [Complex.ofReal_re, traceNorm_eq_re_trace_sqrt_gram]
    · exact (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp
        (CFC.sqrt_nonneg ((A k)ᴴ * A k))).trace_nonneg).2.symm
  simp_rw [htrace]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

end FiniteFamily

end Matrix
