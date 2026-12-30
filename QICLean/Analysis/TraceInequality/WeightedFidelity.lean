/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.RootFidelity
import QICLean.Analysis.TraceNorm.GramDifference
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Weighted Fuchs–van de Graaf inequality

The Gram bound with aligned square roots handles arbitrary masses.
In particular, it yields the trace-norm estimate for discrimination
with unequal prior probabilities without a normalization step.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)

include hρ hσ

/-- Independent rescaling of the two weights in the fidelity. -/
theorem rootFidelity_smul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    rootFidelity (p • ρ) (q • σ) = √p * √q * rootFidelity ρ σ := by
  rw [rootFidelity, rootFidelity, traceNorm_reindex, traceNorm_reindex, hρ.sqrt_smul hp,
    hσ.sqrt_smul hq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.coe_smul,
    traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Upper Fuchs–van de Graaf inequality with arbitrary masses.**
Optimizing the Gram factor overlap gives the root fidelity. -/
theorem traceNorm_sub_sq_add_four_mul_rootFidelity_sq_le :
    traceNorm (ρ - σ) ^ 2 + 4 * rootFidelity ρ σ ^ 2 ≤ (ρ.trace.re + σ.trace.re) ^ 2 := by
  obtain ⟨U, hu, he⟩ := exists_mem_unitaryGroup_trace_eq_rootFidelity ρ σ
  have huu : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have hr := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hs := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  rw [conjTranspose_mul, hr, Matrix.mul_assoc] at he
  have ha : CFC.sqrt ρ * U * (CFC.sqrt ρ * U)ᴴ = ρ := by
    rw [conjTranspose_mul, hr, Matrix.mul_assoc, ← Matrix.mul_assoc U, huu,
      Matrix.one_mul, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  have hb : CFC.sqrt σ * (CFC.sqrt σ)ᴴ = σ := by
    rw [hs, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
  have h := traceNorm_sub_gram_sq_add_overlap_le (CFC.sqrt ρ * U) (CFC.sqrt σ)
  rwa [frobeniusNormSq_eq_re_trace_mul_conjTranspose,
    frobeniusNormSq_eq_re_trace_mul_conjTranspose, ha, hb, he, Complex.ofReal_re] at h

/-- The weighted discrimination operator has an explicit upper bound
depending on the prior and the fidelity. -/
theorem traceNorm_weighted_sub_sq_le (ht : ρ.trace = 1) (hu : σ.trace = 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    traceNorm (p • ρ - (1 - p) • σ) ^ 2 ≤ 1 - 4 * p * (1 - p) * rootFidelity ρ σ ^ 2 := by
  have hq := sub_nonneg.mpr hp.2
  have h := traceNorm_sub_sq_add_four_mul_rootFidelity_sq_le (hρ.smul hp.1) (hσ.smul hq)
  rw [rootFidelity_smul hρ hσ hp.1 hq, trace_smul, trace_smul, ht, hu,
    Complex.smul_re, Complex.smul_re, Complex.one_re, smul_eq_mul, smul_eq_mul,
    mul_pow, mul_pow, Real.sq_sqrt hp.1, Real.sq_sqrt hq] at h
  linarith only [h]

end Matrix
