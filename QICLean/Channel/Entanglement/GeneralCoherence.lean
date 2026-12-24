/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormTruncation
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Filtered positive-block trace-norm Cauchy--Schwarz

The block bound applies after separate congruences by arbitrary filter
factors. No inverse is used: singular filters and zero populations are
included. This is the block estimate in Appendix B.1 of
Faisal, arXiv:2611.34921v1.

For tensor amplification one can retain arbitrary factors `Tᵢⱼ` with
`Tᵢⱼᴴ * Tᵢⱼ = Dᵢⱼ`, and specialize to positive square roots only at the
end; tensor factors then multiply directly, without a square-root tensor
identity. `QICLean.Analysis.TraceNorm.KroneckerTraceNorm` supplies the
nuclear-norm tensor identity.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

/-- Dimension-free block Cauchy--Schwarz with arbitrary square filters.
No positivity or invertibility of the filters is required. -/
theorem traceNorm_sandwich_le_sqrt_of_fromBlocks_posSemidef
    {β : Type*} [Fintype β] [DecidableEq β]
    {G₁₁ G₁₂ G₂₁ G₂₂ : Matrix β β ℂ}
    (h : (fromBlocks G₁₁ G₁₂ G₂₁ G₂₂).PosSemidef)
    (A B : Matrix β β ℂ) :
    traceNorm (A * G₁₂ * Bᴴ) ≤
      Real.sqrt ((A * G₁₁ * Aᴴ).trace.re * (B * G₂₂ * Bᴴ).trace.re) := by
  have h21 : G₂₁ = G₁₂ᴴ := by
    ext i j
    have hh := congrFun (congrFun h.isHermitian.eq (Sum.inr i)) (Sum.inl j)
    simpa using hh.symm
  let T : Matrix (β ⊕ β) (β ⊕ β) ℂ := fromBlocks A 0 0 B
  have hc := h.mul_mul_conjTranspose_same T
  have heq : T * fromBlocks G₁₁ G₁₂ G₂₁ G₂₂ * Tᴴ =
      fromBlocks (A * G₁₁ * Aᴴ) (A * G₁₂ * Bᴴ)
        (A * G₁₂ * Bᴴ)ᴴ (B * G₂₂ * Bᴴ) := by
    simp [T, fromBlocks_multiply, fromBlocks_conjTranspose, h21,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [heq] at hc
  have ha : 0 ≤ (A * G₁₁ * Aᴴ).trace.re :=
    (Complex.nonneg_iff.mp (hc.submatrix Sum.inl |>.trace_nonneg)).1
  simpa only [← Real.sqrt_mul ha] using
    traceNorm_le_sqrt_trace_of_fromBlocks_posSemidef hc

end Matrix
