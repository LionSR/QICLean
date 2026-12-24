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

/-- The positive-filter formulation of block Cauchy--Schwarz, with the
populations written as traces against the filters themselves. This includes
zero filters and singular diagonal blocks. -/
theorem traceNorm_sqrt_sandwich_le_sqrt_of_fromBlocks_posSemidef
    {β : Type*} [Fintype β] [DecidableEq β]
    {G₁₁ G₁₂ G₂₁ G₂₂ X Y : Matrix β β ℂ}
    (h : (fromBlocks G₁₁ G₁₂ G₂₁ G₂₂).PosSemidef)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    traceNorm (CFC.sqrt X * G₁₂ * CFC.sqrt Y) ≤
      Real.sqrt ((X * G₁₁).trace.re * (Y * G₂₂).trace.re) := by
  have hx : (CFC.sqrt X)ᴴ = CFC.sqrt X :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  have hy : (CFC.sqrt Y)ᴴ = CFC.sqrt Y :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.eq
  have htrace (D G : Matrix β β ℂ) (hD : D.PosSemidef) :
      (CFC.sqrt D * G * CFC.sqrt D).trace = (D * G).trace := by
    rw [trace_mul_comm (CFC.sqrt D * G), ← Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self D hD.nonneg]
  simpa only [hx, hy, htrace X G₁₁ hX, htrace Y G₂₂ hY] using
    traceNorm_sandwich_le_sqrt_of_fromBlocks_posSemidef h
      (CFC.sqrt X) (CFC.sqrt Y)

/-- Transfer a fourth-power coherence inequality through nonnegative
rescaling of the underlying operator. The zero scale is included, so this
also applies to subnormalized and zero states without division by trace. -/
theorem traceNorm_sandwich_pow_four_le_of_smul
    {β : Type*} [Fintype β] [DecidableEq β]
    (R T₀₀ T₀₁ T₁₀ T₁₁ : Matrix β β ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : traceNorm (T₀₀ * R * T₁₁ᴴ) ^ 4 ≤
      (T₀₀ * R * T₀₀ᴴ).trace.re * (T₀₁ * R * T₀₁ᴴ).trace.re *
        (T₁₀ * R * T₁₀ᴴ).trace.re * (T₁₁ * R * T₁₁ᴴ).trace.re) :
    traceNorm (T₀₀ * ((c : ℂ) • R) * T₁₁ᴴ) ^ 4 ≤
      (T₀₀ * ((c : ℂ) • R) * T₀₀ᴴ).trace.re *
        (T₀₁ * ((c : ℂ) • R) * T₀₁ᴴ).trace.re *
        (T₁₀ * ((c : ℂ) • R) * T₁₀ᴴ).trace.re *
        (T₁₁ * ((c : ℂ) • R) * T₁₁ᴴ).trace.re := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, traceNorm_smul,
    Complex.norm_real, Real.norm_of_nonneg hc, Matrix.trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_pow]
  convert mul_le_mul_of_nonneg_left h (pow_nonneg hc 4) using 1; ring

end Matrix
