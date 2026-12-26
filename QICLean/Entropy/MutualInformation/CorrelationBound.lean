/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.SchattenNorm
public import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Entropy.MutualInformation.ProductMarginals
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Channel.PartialTrace.MarginalSupportAbsorption
import QICLean.Entropy.Relative.Pinsker
import QICLean.Entropy.VonNeumann.EntropyDecomposition

/-!
# Correlations bounded by the mutual information

Pinsker's inequality for a bipartite state and the product of its marginals bounds the connected
correlation of any two observables by the mutual information.

## Main results

* `Entropy.mutualInformation_nonneg`: the mutual information of a state is nonnegative.
* `Matrix.half_mul_traceNorm_sub_sq_le_mutualInformation`: the distance to the product of the
  marginals.
* `Matrix.mutualInformation_eq_zero_iff`: it vanishes exactly in a product state.
* `Matrix.norm_correlation_sq_le_mutualInformation`: the bound of correlations (arXiv:0704.3906,
  eq. `twopoint`).

## References

* M. M. Wolf, F. Verstraete, M. B. Hastings, J. I. Cirac, *Area laws in quantum systems: mutual
  information and correlations*, arXiv:0704.3906.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

namespace Matrix

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- **Distance to the product of the marginals.** A bipartite state satisfies
`½ ‖ρ - ρ_L ⊗ ρ_R‖₁² ≤ S(ρ_L) + S(ρ_R) - S(ρ)` (arXiv:0704.3906, before eq. `twopoint`). -/
theorem half_mul_traceNorm_sub_sq_le_mutualInformation {ρ : Matrix (L × R) (L × R) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    1 / 2 * traceNorm (ρ - partialTraceRight ρ ⊗ₖ partialTraceLeft ρ) ^ 2 ≤
      vonNeumannEntropy (partialTraceRight ρ) hρ.partialTraceRight.isHermitian +
        vonNeumannEntropy (partialTraceLeft ρ) hρ.partialTraceLeft.isHermitian -
        vonNeumannEntropy ρ hρ.isHermitian := by
  rw [← quantumRelativeEntropy_product_marginals hρ]
  exact half_mul_traceNorm_sub_sq_le_quantumRelativeEntropy hρ hρ1
    (hρ.partialTraceRight.kronecker hρ.partialTraceLeft)
    (by rw [trace_kronecker, trace_partialTraceRight, trace_partialTraceLeft, hρ1, one_mul])
    hρ.productMarginals_kernel_le

/-- **The mutual information vanishes exactly in a product state** (arXiv:0704.3906, after eq.
`MIdef`): `S(ρ_L) + S(ρ_R) - S(ρ) = 0` if and only if `ρ = ρ_L ⊗ ρ_R`. -/
theorem mutualInformation_eq_zero_iff {ρ : Matrix (L × R) (L × R) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    vonNeumannEntropy (partialTraceRight ρ) hρ.partialTraceRight.isHermitian +
        vonNeumannEntropy (partialTraceLeft ρ) hρ.partialTraceLeft.isHermitian -
        vonNeumannEntropy ρ hρ.isHermitian = 0 ↔
      ρ = partialTraceRight ρ ⊗ₖ partialTraceLeft ρ := by
  constructor
  · intro h
    have hI := half_mul_traceNorm_sub_sq_le_mutualInformation hρ hρ1
    rw [h] at hI
    have h0 : traceNorm (ρ - partialTraceRight ρ ⊗ₖ partialTraceLeft ρ) = 0 := by
      nlinarith [sq_nonneg (traceNorm (ρ - partialTraceRight ρ ⊗ₖ partialTraceLeft ρ))]
    exact sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp h0)
  · intro h
    rw [vonNeumannEntropy_congr h hρ.isHermitian
        (hρ.partialTraceRight.kronecker hρ.partialTraceLeft).isHermitian,
      vonNeumannEntropy_kronecker hρ.partialTraceRight hρ.partialTraceLeft
        ((trace_partialTraceRight ρ).trans hρ1) ((trace_partialTraceLeft ρ).trans hρ1), sub_self]

/-- **Correlations are bounded by the mutual information** (arXiv:0704.3906, eq. `twopoint`).
For a bipartite state and any matrices `M_L`, `M_R`, the connected correlation
`C = ⟨M_L ⊗ M_R⟩ - ⟨M_L⟩ ⟨M_R⟩` satisfies `|C|² ≤ 2 ‖M_L‖² ‖M_R‖² (S(ρ_L) + S(ρ_R) - S(ρ))`. -/
theorem norm_correlation_sq_le_mutualInformation {ρ : Matrix (L × R) (L × R) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (ML : Matrix L L ℂ) (MR : Matrix R R ℂ) :
    ‖(ρ * (ML ⊗ₖ MR)).trace - (partialTraceRight ρ * ML).trace *
        (partialTraceLeft ρ * MR).trace‖ ^ 2 ≤
      2 * ‖ML‖ ^ 2 * ‖MR‖ ^ 2 *
        (vonNeumannEntropy (partialTraceRight ρ) hρ.partialTraceRight.isHermitian +
          vonNeumannEntropy (partialTraceLeft ρ) hρ.partialTraceLeft.isHermitian -
          vonNeumannEntropy ρ hρ.isHermitian) := by
  have hI := half_mul_traceNorm_sub_sq_le_mutualInformation hρ hρ1
  rw [← trace_kronecker, mul_kronecker_mul, ← trace_sub, ← Matrix.sub_mul]
  have h1 := norm_trace_mul_le_l2_opNorm_mul_traceNorm
    (ρ - partialTraceRight ρ ⊗ₖ partialTraceLeft ρ) (ML ⊗ₖ MR)
  have h2 : ‖ML ⊗ₖ MR‖ ≤ ‖ML‖ * ‖MR‖ := (l2_opNorm_kronecker ML MR).le
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (traceNorm_nonneg _))
  calc _ ≤ (‖ML‖ * ‖MR‖ * traceNorm (ρ - partialTraceRight ρ ⊗ₖ partialTraceLeft ρ)) ^ 2 := by
        gcongr
    _ = 2 * ‖ML‖ ^ 2 * ‖MR‖ ^ 2 *
        (1 / 2 * traceNorm (ρ - partialTraceRight ρ ⊗ₖ partialTraceLeft ρ) ^ 2) := by ring
    _ ≤ _ := by gcongr

end Matrix

/-- **Nonnegativity of the mutual information.** For every density matrix `ρ_AB`,
`I(A:B) = S(ρ_A) + S(ρ_B) - S(ρ_AB) ≥ 0`. -/
theorem Entropy.mutualInformation_nonneg {dA dB : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    0 ≤ mutualInformation ρ hρ.isHermitian :=
  le_trans (by positivity) (Matrix.half_mul_traceNorm_sub_sq_le_mutualInformation hρ hρ1)
