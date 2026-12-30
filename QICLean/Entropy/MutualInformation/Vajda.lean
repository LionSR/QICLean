/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MutualInformation.CorrelationBound
public import QICLean.Entropy.Relative.PinskerCurve
import QICLean.Entropy.MutualInformation.ProductMarginals
import QICLean.Channel.PartialTrace.MarginalSupportAbsorption
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Nonquadratic correlation bounds

Apply the sharp trace-norm inequality to a bipartite state and the
product of its marginals. A normalized connected correlation gives a
lower estimate of this trace norm, for arbitrary complex test matrices.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

namespace Matrix

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
  {ρ : Matrix (L × R) (L × R) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)

include hρ ht

/-- The full trace norm to independence lies in the domain of Vajda's
function, and the resulting information lower bound holds. -/
theorem vajda_le_mutualInformation :
    let d := traceNorm (ρ - partialTraceRight ρ ⊗ₖ partialTraceLeft ρ)
    d ∈ Set.Ico (0 : ℝ) 2 ∧ Real.vajda d ≤
      vonNeumannEntropy (partialTraceRight ρ) hρ.partialTraceRight.isHermitian +
        vonNeumannEntropy (partialTraceLeft ρ) hρ.partialTraceLeft.isHermitian -
        vonNeumannEntropy ρ hρ.isHermitian := by
  have h := hρ.partialTraceRight.kronecker hρ.partialTraceLeft
  have hs : (partialTraceRight ρ ⊗ₖ partialTraceLeft ρ).trace = 1 := by
    rw [trace_kronecker, trace_partialTraceRight, trace_partialTraceLeft, ht, one_mul]
  rw [← quantumRelativeEntropy_product_marginals hρ]
  exact ⟨⟨traceNorm_nonneg _, traceNorm_sub_lt_two_of_support hρ ht h hs
    hρ.productMarginals_kernel_le⟩, vajda_le_quantumRelativeEntropy hρ ht h hs
      hρ.productMarginals_kernel_le⟩

/-- The connected correlation may be tested with non-Hermitian matrices.
The zero-observable case uses the convention `0 / 0 = 0`. -/
theorem vajda_correlation_le_mutualInformation (A : Matrix L L ℂ) (B : Matrix R R ℂ) :
    Real.vajda (‖(ρ * (A ⊗ₖ B)).trace - (partialTraceRight ρ * A).trace *
        (partialTraceLeft ρ * B).trace‖ / (‖A‖ * ‖B‖)) ≤
      vonNeumannEntropy (partialTraceRight ρ) hρ.partialTraceRight.isHermitian +
        vonNeumannEntropy (partialTraceLeft ρ) hρ.partialTraceLeft.isHermitian -
        vonNeumannEntropy ρ hρ.isHermitian := by
  obtain ⟨hd, hv⟩ := vajda_le_mutualInformation hρ ht
  rw [← trace_kronecker, mul_kronecker_mul, ← trace_sub, ← Matrix.sub_mul]
  have h := norm_trace_mul_le_l2_opNorm_mul_traceNorm
    (ρ - partialTraceRight ρ ⊗ₖ partialTraceLeft ρ) (A ⊗ₖ B)
  rw [l2_opNorm_kronecker, mul_comm (‖A‖ * ‖B‖)] at h
  have hh := div_le_of_le_mul₀ (mul_nonneg (norm_nonneg A) (norm_nonneg B))
    (traceNorm_nonneg _) h
  exact (Real.strictMonoOn_vajda.monotoneOn ⟨by positivity, hh.trans_lt hd.2⟩ hd hh).trans hv

end Matrix
