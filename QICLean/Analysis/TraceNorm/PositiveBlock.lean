/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.Matrix.Order
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.RectangularTraceNormTruncation

/-!
# The nuclear norm of a positive block matrix's off-diagonal block

A Gram factorization and rectangular Hölder bound give the product of the
square roots of the two diagonal traces. The blocks can be singular and their
sizes need not agree.
-/

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Matrix

/-- The off-diagonal block of a positive block matrix obeys a dimension-free trace bound. -/
theorem rectangularTraceNorm_le_sqrt_trace_of_fromBlocks_posSemidef
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix m n ℂ} {C : Matrix n n ℂ}
    (h : (fromBlocks A B Bᴴ C).PosSemidef) :
    rectangularTraceNorm B ≤ Real.sqrt A.trace.re * Real.sqrt C.trace.re := by
  let M := fromBlocks A B Bᴴ C
  let S : Matrix (m ⊕ n) (m ⊕ n) ℂ := CFC.sqrt M
  have hS : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hM : S * Sᴴ = M := by
    rw [hS]
    exact CFC.sqrt_mul_sqrt_self M h.nonneg
  let L : Matrix m (m ⊕ n) ℂ := S.submatrix Sum.inl id
  let R : Matrix n (m ⊕ n) ℂ := S.submatrix Sum.inr id
  have hL : L * Lᴴ = A := by
    ext i j
    exact congrFun (congrFun hM (Sum.inl i)) (Sum.inl j)
  have hR : R * Rᴴ = C := by
    ext i j
    exact congrFun (congrFun hM (Sum.inr i)) (Sum.inr j)
  have hB : L * Rᴴ = B := by
    ext i j
    exact congrFun (congrFun hM (Sum.inl i)) (Sum.inr j)
  have hl : Real.sqrt A.trace.re = ‖L‖ := by
    rw [← hL, trace_mul_comm, trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hr : Real.sqrt C.trace.re = ‖R‖ := by
    rw [← hR, trace_mul_comm, trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hnorm := rectangularTraceNorm_mul_transpose_le L (Rᴴ)ᵀ
  rw [Matrix.transpose_transpose, hB, frobenius_norm_transpose,
    frobenius_norm_conjTranspose] at hnorm
  simpa only [hl, hr] using hnorm

end Matrix
