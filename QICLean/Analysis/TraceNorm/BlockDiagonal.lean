/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Order
public import QICLean.Analysis.Norm.SchattenNorm
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Matrix.InvariantBlocks
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Trace norms of block diagonals and transposed observables

The nuclear norm of a block diagonal is the sum of the nuclear norms
of its blocks. A Hermitian matrix and its ordinary transpose also have
the same nuclear norm. Both results follow from uniqueness of positive
square roots and hold without invertibility hypotheses.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

namespace Matrix

variable {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]

set_option linter.unusedDecidableInType false in
/-- The positive square root commutes with finite block-diagonal assembly. -/
theorem sqrt_blockDiagonal [DecidableEq n] [DecidableEq o]
    {A : o → Matrix n n ℂ} (hA : ∀ i, (A i).PosSemidef) :
    CFC.sqrt (blockDiagonal A) = blockDiagonal (fun i ↦ CFC.sqrt (A i)) := by
  apply CFC.sqrt_unique
  · rw [← blockDiagonal_mul]
    congr 1
    funext i
    exact CFC.sqrt_mul_sqrt_self _ (hA i).nonneg
  · exact ((posSemidef_blockDiagonal_iff _).2 fun i ↦
      nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A i))).nonneg

/-- The nuclear norm adds over finite block diagonals, also for
rectangular blocks and empty coordinate types. -/
theorem traceNorm_blockDiagonal [DecidableEq n] [DecidableEq o]
    (A : o → Matrix m n ℂ) :
    traceNorm (blockDiagonal A) = ∑ i, traceNorm (A i) := by
  rw [traceNorm_eq_re_trace_sqrt_gram, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul, sqrt_blockDiagonal (fun i ↦ posSemidef_conjTranspose_mul_self (A i)),
    trace_blockDiagonal]
  simp only [traceNorm_eq_re_trace_sqrt_gram, Complex.re_sum]

omit [Fintype m] [Fintype o] in
/-- Transposing a Hermitian observable preserves its nuclear norm. -/
theorem IsHermitian.traceNorm_transpose [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : traceNorm Aᵀ = traceNorm A := by
  have ht : Aᵀ.IsHermitian := hA.transpose
  have hp : (A * A).PosSemidef := by
    simpa only [hA.eq] using posSemidef_conjTranspose_mul_self A
  rw [traceNorm_eq_re_trace_sqrt_gram, traceNorm_eq_re_trace_sqrt_gram,
    ht.eq, hA.eq, ← transpose_mul, hp.sqrt_transpose, trace_transpose]

end Matrix
