/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.AreaLaw
public import QICLean.Entropy.Relative.PinskerCurve
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Channel.PartialTrace.MarginalSupportAbsorption
import QICLean.Entropy.MutualInformation.ProductMarginals
import QICLean.Entropy.Relative.RelativeEntropyUnitaryInvariance
import QICLean.ManyBody.Entropy.MixedRegionEntropy

/-!
# Distance from the product of the marginals

The two tensor factors are arbitrary complementary regions. Transporting
the product, the support inclusion and the logarithms through the cut
equivalence gives the full information curve, including rank-deficient
states.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open Finset Matrix ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ρ : Matrix (Config X) (Config X) ℂ}

/-- In cut coordinates the product of regional states is the
Kronecker product of the two partial traces. -/
theorem productOfMarginals_compl_eq (ρ : Matrix (Config X) (Config X) ℂ) (A : Finset V) :
    let e := (cutEquiv X A).symm
    let ω := ρ.submatrix e e
    productOfMarginals ρ A Aᶜ =
      (partialTraceRight ω ⊗ₖ partialTraceLeft ω).reindex e e := by
  rw [productOfMarginals, regionMatrix_compl_eq_partialTraceLeft,
    place_mul_place_compl_reindex]
  rfl

/-- Faithfulness is inherited by the product of complementary marginals. -/
theorem productOfMarginals_posDef [∀ v, Nonempty (X v)]
    (hρ : ρ.PosDef) (A : Finset V) : (productOfMarginals ρ A Aᶜ).PosDef := by
  let e := (cutEquiv X A).symm
  have hw := hρ.submatrix e.injective
  rw [productOfMarginals_compl_eq]
  exact (hw.partialTraceRight.kronecker hw.partialTraceLeft).reindex e

/-- The support of a state is contained in the product of the marginal supports. -/
theorem productOfMarginals_kernel_le (hρ : ρ.PosSemidef) (A : Finset V)
    (v : Config X → ℂ) (hv : productOfMarginals ρ A Aᶜ *ᵥ v = 0) : ρ *ᵥ v = 0 := by
  let e := (cutEquiv X A).symm
  let ω := ρ.submatrix e e
  have hω : ω.PosSemidef := hρ.submatrix e
  have hk : (partialTraceRight ω ⊗ₖ partialTraceLeft ω) *ᵥ (v ∘ e) = 0 := by
    rw [productOfMarginals_compl_eq] at hv
    change (partialTraceRight ω ⊗ₖ partialTraceLeft ω).submatrix e.symm e.symm *ᵥ v = 0 at hv
    rw [submatrix_mulVec_equiv] at hv
    ext i
    simpa [Function.comp_def] using congrFun hv (e i)
  have he := hω.productMarginals_kernel_le _ hk
  unfold ω at he
  rw [submatrix_mulVec_equiv] at he
  ext i
  simpa [Function.comp_def] using congrFun he (e.symm i)

/-- Regional mutual information is the relative entropy to the product
of the two marginals in the original configuration space. -/
theorem stateMutualInformation_eq_quantumRelativeEntropy
    (hρ : ρ.PosSemidef) (A : Finset V) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ =
      quantumRelativeEntropy ρ (productOfMarginals ρ A Aᶜ) := by
  let e := (cutEquiv X A).symm
  let ω := ρ.submatrix e e
  let τ := partialTraceRight ω ⊗ₖ partialTraceLeft ω
  have hω : ω.PosSemidef := hρ.submatrix e
  have ht : τ.PosSemidef := hω.partialTraceRight.kronecker hω.partialTraceLeft
  have he : ω.reindex e e = ρ := by ext; simp [ω]
  have hq : quantumRelativeEntropy ρ (productOfMarginals ρ A Aᶜ) =
      quantumRelativeEntropy ω τ := by
    have h := quantumRelativeEntropy_submatrix_equiv hω.isHermitian ht.isHermitian e
    change quantumRelativeEntropy (ω.reindex e e) (τ.reindex e e) = _ at h
    rw [he] at h
    rw [productOfMarginals_compl_eq]
    exact h
  have hc : regionEntropyOf ρ hρ.isHermitian Aᶜ =
      vonNeumannEntropy (partialTraceLeft ω) hω.partialTraceLeft.isHermitian := by
    have h := regionMatrix_compl_eq_partialTraceLeft X ρ A
    exact (vonNeumannEntropy_congr (h.trans (Matrix.reindex_apply _ _ _)) _
      ((isHermitian_submatrix_equiv _).mpr hω.partialTraceLeft.isHermitian)).trans
        (vonNeumannEntropy_submatrix_equiv _ _ _)
  rw [hq, show τ = partialTraceRight ω ⊗ₖ partialTraceLeft ω from rfl,
    quantumRelativeEntropy_product_marginals hω, stateMutualInformation, union_compl,
    regionEntropyOf_univ, hc]
  rw [vonNeumannEntropy_submatrix_equiv e ρ hρ.isHermitian]
  rfl

/-- The full trace norm to the product is strictly smaller than two. -/
theorem traceNorm_productOfMarginals_sub_lt_two
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (A : Finset V) :
    traceNorm (productOfMarginals ρ A Aᶜ - ρ) < 2 := by
  rw [traceNorm_sub_comm]
  exact traceNorm_sub_lt_two_of_support hρ ht
    (productOfMarginals_posSemidef disjoint_compl_right (union_compl A) hρ)
    (trace_productOfMarginals disjoint_compl_right (union_compl A) ht)
    (productOfMarginals_kernel_le hρ A)

/-- Vajda's function lower bounds the information across every cut. -/
theorem vajda_le_stateMutualInformation (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (A : Finset V) :
    Real.vajda (traceNorm (productOfMarginals ρ A Aᶜ - ρ)) ≤
      stateMutualInformation ρ hρ.isHermitian A Aᶜ := by
  rw [stateMutualInformation_eq_quantumRelativeEntropy hρ A, traceNorm_sub_comm]
  exact vajda_le_quantumRelativeEntropy hρ ht
    (productOfMarginals_posSemidef disjoint_compl_right (union_compl A) hρ)
    (trace_productOfMarginals disjoint_compl_right (union_compl A) ht)
    (productOfMarginals_kernel_le hρ A)

/-- Pinsker's inequality for the correlations across a region cut. -/
theorem half_traceNorm_sq_le_stateMutualInformation (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (A : Finset V) :
    1 / 2 * traceNorm (productOfMarginals ρ A Aᶜ - ρ) ^ 2 ≤
      stateMutualInformation ρ hρ.isHermitian A Aᶜ := by
  rw [stateMutualInformation_eq_quantumRelativeEntropy hρ A, traceNorm_sub_comm]
  exact half_mul_traceNorm_sub_sq_le_quantumRelativeEntropy hρ hρ1
    (productOfMarginals_posSemidef disjoint_compl_right (union_compl A) hρ)
    (trace_productOfMarginals disjoint_compl_right (union_compl A) hρ1)
    (productOfMarginals_kernel_le hρ A)

end ManyBody
