/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
public import QICLean.Entropy.Relative.GoldenThompson
import QICLean.ManyBody.Entropy.GibbsMarkov.ComplexPower
import QICLean.Entropy.Relative.RelativeEntropyDataProcessing
import QICLean.Entropy.Relative.RelativeEntropyUnitaryInvariance

/-!
# A partition function bound on the Markov entropy decomposition

The two local Gibbs weights restrict to positive definite weights on
the overlap. Data processing to that overlap, followed by the relative
entropy bound for two weights, gives a lower bound on the free energy
of *any* consistent pair. The pair need not have a joint extension.
This bounds the full relaxation error by a logarithmic Golden–Thompson
gap without any dimension, range or temperature restriction.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

/-- Relative entropy contracts when a factor is traced out after relabeling.
The reference can be any positive definite weight. -/
theorem dpi_relabel {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] [Nonempty k]
    {ρ σ : Matrix m m ℂ} (e : m ≃ n × k) (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    quantumRelativeEntropy (partialTraceRight (ρ.submatrix e.symm e.symm))
      (partialTraceRight (σ.submatrix e.symm e.symm)) ≤ quantumRelativeEntropy ρ σ := by
  classical
  have ht := hσ.submatrix e.symm.injective
  refine (quantumRelativeEntropy_partialTraceRight_le_support (hρ.submatrix _)
    ht.posSemidef ?_).trans_eq (quantumRelativeEntropy_submatrix_equiv
      hρ.isHermitian hσ.isHermitian e)
  intro v hv
  rw [eq_zero_of_mulVec_eq_zero ht.det_pos.ne' hv, mulVec_zero]

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A B C : Finset V}
    {L R H ρ : Matrix (Config X) (Config X) ℂ}
local notation "Mat" D => Matrix (RegionConfig X D) (RegionConfig X D) ℂ

/-- The overlap costs at most the two relative entropies plus the
entropy of the shared marginal. The reference weights may have
different traces. -/
theorem IsConsistentMarginals.neg_log_trace_mul_le
    {hAB : Disjoint A B} {hBC : Disjoint B C}
    {U M : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {W N : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}
    (h : IsConsistentMarginals hAB hBC U W) (hM : M.PosDef) (hN : N.PosDef) :
    -Real.log (restrictRight hAB M * restrictLeft hBC N).trace.re ≤
      quantumRelativeEntropy U M + quantumRelativeEntropy W N +
        vonNeumannEntropy (restrictRight hAB U)
          (partialTraceLeft_isHermitian (h.1.1.isHermitian.submatrix _)) := by
  have hU : (restrictRight hAB U).PosSemidef := (h.1.1.submatrix _).partialTraceLeft
  have ht : (restrictRight hAB U).trace = 1 := by
    rw [restrictRight, trace_partialTraceLeft, trace_submatrix_equiv, h.1.2]
  have hl : (restrictRight hAB M).PosDef :=
    (hM.submatrix (regionUnionEquiv hAB).symm.injective).partialTraceLeft
  have hr : (restrictLeft hBC N).PosDef :=
    (hN.submatrix (regionUnionEquiv hBC).symm.injective).partialTraceRight
  refine (neg_log_trace_mul_le_relativeEntropies hU ht hl hr).trans
    (add_le_add (add_le_add ?_ ?_) le_rfl)
  · exact dpi_relabel ((regionUnionEquiv hAB).trans (Equiv.prodComm _ _)) h.1.1 hM
  rw [h.2.2]
  exact dpi_relabel (regionUnionEquiv hBC) h.2.1.1 hN

private theorem local_weight {D : Finset V} {U M : Matrix (RegionConfig X D) (RegionConfig X D) ℂ}
    (β : ℝ) (hM : M.IsHermitian) (hU : U.IsHermitian) :
    quantumRelativeEntropy U (exp ((-β) • M)) =
      β * regionExpect D U (place D M) - vonNeumannEntropy U hU := by
  rw [quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log hU,
    CFC.log_exp _ (hM.smul (IsSelfAdjoint.all _)).isSelfAdjoint, Matrix.mul_smul,
    trace_smul, Complex.real_smul, Complex.re_ofReal_mul, regionExpect, trace_place_mul_place]
  ring

omit [∀ v, Nonempty (X v)] in
private theorem place_weight (D : Finset V) (M : Mat D) (β : ℝ) :
    exp ((-β) • place D M) = place D (exp ((-β) • M)) := by
  rw [place_exp, ← Complex.coe_smul, ← Complex.coe_smul (-β) M, place_smul]

/-- A lower bound on MED free energy at any consistent pair,
even when there is no joint state having these marginals. -/
theorem neg_log_trace_exp_mul_le_medFreeEnergy (hpart : IsTripartition A B C)
    (hL : L.IsHermitian) (hR : R.IsHermitian) (hl : L ∈ supportedOperators X (A ∪ B))
    (hr : R ∈ supportedOperators X (B ∪ C)) (β : ℝ)
    {U : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {W : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}
    (hw : IsConsistentMarginals hpart.disjoint_AB hpart.disjoint_BC U W) :
    -Real.log (exp ((-β) • L) * exp ((-β) • R)).trace.re ≤
      medFreeEnergy β L R hpart.disjoint_AB U W hw.1.1.isHermitian hw.2.1.1.isHermitian := by
  obtain ⟨M, rfl⟩ := exists_eq_place_of_mem_supportedOperators hl
  obtain ⟨N, rfl⟩ := exists_eq_place_of_mem_supportedOperators hr
  have hm : M.IsHermitian := place_injective (A ∪ B) (by rw [place_conjTranspose, hL.eq])
  have hn : N.IsHermitian := place_injective (B ∪ C) (by rw [place_conjTranspose, hR.eq])
  have hb := hw.neg_log_trace_mul_le (hm.smul (IsSelfAdjoint.all (-β))).posDef_exp
    (hn.smul (IsSelfAdjoint.all (-β))).posDef_exp
  rw [local_weight β hm hw.1.1.isHermitian, local_weight β hn hw.2.1.1.isHermitian] at hb
  rw [place_weight, place_weight, trace_place_AB_mul_place_BC hpart]
  refine hb.trans_eq ?_
  unfold medFreeEnergy
  ring

/-- **Golden–Thompson bound for the full MED relaxation gap.** -/
theorem med_gap_le_goldenThompsonGap (hpart : IsTripartition A B C)
    (hL : L.IsHermitian) (hR : R.IsHermitian) (hl : L ∈ supportedOperators X (A ∪ B))
    (hr : R ∈ supportedOperators X (B ∪ C)) (β : ℝ) :
    optimalFreeEnergy β (L + R) -
        optimalMedFreeEnergy β L R hpart.disjoint_AB hpart.disjoint_BC ≤
      goldenThompsonGap ((-β) • L) ((-β) • R) := by
  rw [optimalFreeEnergy_sub_optimalMedFreeEnergy_le_iff]
  intro U W hw
  rw [optimalFreeEnergy_eq_neg_log_trace_exp β (hL.add hR), smul_add, goldenThompsonGap]
  linarith only [neg_log_trace_exp_mul_le_medFreeEnergy hpart hL hR hl hr β hw]

/-- The same partition function bound controls the excess conditional
mutual information of every state over its relative entropy to equilibrium. -/
theorem mixedCMI_sub_relativeEntropy_le_goldenThompsonGap (hpart : IsTripartition A B C)
    (hL : L.IsHermitian) (hR : R.IsHermitian) (hl : L ∈ supportedOperators X (A ∪ B))
    (hr : R ∈ supportedOperators X (B ∪ C)) (β : ℝ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    mixedCMI ρ hρ.isHermitian A B C - quantumRelativeEntropy ρ (gibbsState β (L + R)) ≤
      goldenThompsonGap ((-β) • L) ((-β) • R) :=
  (mixedCMI_sub_relativeEntropy_le_med_gap hpart.disjoint_AB hpart.disjoint_BC β
    (hL.add hR) hl hr hρ ht).trans (med_gap_le_goldenThompsonGap hpart hL hR hl hr β)

end ManyBody.GlobalMarkov
