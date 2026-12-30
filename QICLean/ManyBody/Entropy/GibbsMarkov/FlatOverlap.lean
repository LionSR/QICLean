/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.ExpectedEntropy
public import QICLean.ManyBody.Entropy.GibbsMarkov.EntropySplit
import QICLean.ManyBody.Entropy.GibbsMarkov.MarginalExtension
import QICLean.Entropy.VonNeumann.EntropyDecomposition

/-!
# Exact Markov entropy relaxation at flat overlap

When each of the separate thermal states is maximally mixed on the
intersection, their marginals attain the relaxed optimum. The relaxation
gap equals the full Golden–Thompson gap even for noncommuting terms.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A B C : Finset V}
    {L R H ρ : Matrix (Config X) (Config X) ℂ}
local notation "Mat" D => Matrix (RegionConfig X D) (RegionConfig X D) ℂ
local notation "Op" => Matrix (Config X) (Config X) ℂ

omit [∀ v, Nonempty (X v)] in
/-- A thermal state belongs to the same local algebra as its Hamiltonian. -/
theorem gibbsState_mem_supportedOperators {D : Finset V} (hl : H ∈ supportedOperators X D)
    (β : ℝ) : gibbsState β H ∈ supportedOperators X D := by
  unfold gibbsState
  dsimp only
  rw [← Complex.coe_smul]
  apply SMulMemClass.smul_mem
  apply exp_mem_supportedOperators
  rw [← Complex.coe_smul]
  exact SMulMemClass.smul_mem _ hl

local notation "d" => (Fintype.card (Config X) : ℝ)

variable (hp : IsTripartition A B C) (hL : L.IsHermitian) (hR : R.IsHermitian)
    (hl : L ∈ supportedOperators X (A ∪ B)) (hr : R ∈ supportedOperators X (B ∪ C))
    (β : ℝ) (hf : regionExpectation B (gibbsState β L) =
      (Fintype.card (Config X) : ℝ)⁻¹ • (1 : Matrix (Config X) (Config X) ℂ))
    (hg : regionExpectation B (gibbsState β R) =
      (Fintype.card (Config X) : ℝ)⁻¹ • (1 : Matrix (Config X) (Config X) ℂ))

include hp hL hR hl hr hf in
/-- A flat left overlap alone suffices to factor the product partition function. -/
theorem trace_exp_mul_exp_of_flat :
    (exp ((-β) • L) * exp ((-β) • R)).trace.re =
      (exp ((-β) • L)).trace.re * (exp ((-β) • R)).trace.re / d := by
  have he : regionExpectation (B ∪ C) (gibbsState β L) = d⁻¹ • (1 : Op) := by
    have h := regionExpectation_of_mem_supportedOperators (gibbsState_mem_supportedOperators hl β)
    rw [← h, regionExpectation_inter, Finset.inter_comm, hp.inter, hf]
  have hR' := regionExpectation_of_mem_supportedOperators (gibbsState_mem_supportedOperators hr β)
  have ht := trace_regionExpectation_mul_eq (B ∪ C) (gibbsState β L) (gibbsState β R)
  rw [he, hR', Matrix.smul_mul, Matrix.one_mul, trace_smul, gibbsState_trace β hR] at ht
  have ht' := congrArg Complex.re ht.symm
  unfold gibbsState at ht'
  dsimp only at ht'
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul] at ht'
  simp only [Complex.smul_re, smul_eq_mul, Complex.one_re, mul_one] at ht'
  have hu := (Complex.pos_iff.mp (hL.smul (IsSelfAdjoint.all (-β))).posDef_exp.trace_pos).1
  have hv := (Complex.pos_iff.mp (hR.smul (IsSelfAdjoint.all (-β))).posDef_exp.trace_pos).1
  field_simp at ht'
  field_simp
  linarith

include hp hL hR hl hr hf hg in
/-- The exact optimum of the two-cluster entropy relaxation with maximally mixed overlap. -/
theorem optimalMedFreeEnergy_of_flat :
    optimalMedFreeEnergy β L R hp.disjoint_AB hp.disjoint_BC =
      optimalFreeEnergy β L + optimalFreeEnergy β R + Real.log d := by
  have hd : 0 < d := by positivity
  have hu := (Complex.pos_iff.mp (hL.smul (IsSelfAdjoint.all (-β))).posDef_exp.trace_pos).1
  have hv := (Complex.pos_iff.mp (hR.smul (IsSelfAdjoint.all (-β))).posDef_exp.trace_pos).1
  rw [optimalFreeEnergy_eq_neg_log_trace_exp β hL, optimalFreeEnergy_eq_neg_log_trace_exp β hR]
  refine le_antisymm ?_ ?_
  · have h₁ := gibbsState_posSemidef β hL
    have h₂ := gibbsState_posSemidef β hR
    have ht := gibbsState_trace β hL
    have hs := gibbsState_trace β hR
    have hcons : IsConsistentMarginals hp.disjoint_AB hp.disjoint_BC
        (regionMatrix (gibbsState β L) (A ∪ B)) (regionMatrix (gibbsState β R) (B ∪ C)) := by
      refine ⟨(regionMatrix_isConsistentMarginals hp.disjoint_AB hp.disjoint_BC h₁ ht).1,
        (regionMatrix_isConsistentMarginals hp.disjoint_AB hp.disjoint_BC h₂ hs).2.1, ?_⟩
      unfold restrictRight restrictLeft
      rw [partialTraceLeft_regionMatrix_union X _ A B hp.disjoint_AB,
        partialTraceRight_regionMatrix_union X _ B C hp.disjoint_BC,
        ← regionMatrix_regionExpectation B (gibbsState β L), hf,
        ← regionMatrix_regionExpectation B (gibbsState β R), hg]
    refine (optimalMedFreeEnergy_le β L R hcons).trans_eq ?_
    have h₃ := vonNeumannEntropy_regionExpectation h₁ ht (A ∪ B)
    have h₄ := vonNeumannEntropy_regionExpectation h₂ hs (B ∪ C)
    have h₅ := vonNeumannEntropy_regionExpectation h₁ ht B
    rw [vonNeumannEntropy_congr (regionExpectation_of_mem_supportedOperators
      (gibbsState_mem_supportedOperators hl β)) _ h₁.isHermitian] at h₃
    rw [vonNeumannEntropy_congr (regionExpectation_of_mem_supportedOperators
      (gibbsState_mem_supportedOperators hr β)) _ h₂.isHermitian] at h₄
    have hflat : regionExpectation B (gibbsState β L) =
        (Fintype.card (Config X) : ℂ)⁻¹ • (1 : Op) := by
      rw [hf, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    have hh := isHermitian_regionExpectation (D := B) h₁.isHermitian
    rw [hflat] at hh
    rw [vonNeumannEntropy_congr hflat _ hh,
      vonNeumannEntropy_inv_card_smul_one _ rfl Fintype.card_pos hh,
      ← log_compl_add (X := X) hp] at h₅
    unfold regionEntropyOf at h₃ h₄ h₅
    unfold medFreeEnergy regionExpect restrictRight
    rw [trace_place_mul_of_mem_supportedOperators _ _ hl,
      trace_place_mul_of_mem_supportedOperators _ _ hr,
      vonNeumannEntropy_congr (partialTraceLeft_regionMatrix_union X _ A B hp.disjoint_AB) _
        (regionMatrix_posSemidef X h₁ B).isHermitian, ← freeEnergy_gibbsState_eq_neg_log β hL,
      ← freeEnergy_gibbsState_eq_neg_log β hR]
    unfold freeEnergy
    linarith
  · have h := med_gap_le_goldenThompsonGap hp hL hR hl hr β
    rw [optimalFreeEnergy_eq_neg_log_trace_exp β (hL.add hR), goldenThompsonGap, smul_add,
      trace_exp_mul_exp_of_flat hp hL hR hl hr β hf, Real.log_div (mul_pos hu hv).ne' hd.ne',
      Real.log_mul hu.ne' hv.ne'] at h
    linarith

include hp hL hR hl hr hf hg in
/-- Flat overlaps give equality in the Golden–Thompson upper bound. -/
theorem med_gap_eq_goldenThompsonGap_of_flat :
    optimalFreeEnergy β (L + R) - optimalMedFreeEnergy β L R hp.disjoint_AB hp.disjoint_BC =
      goldenThompsonGap ((-β) • L) ((-β) • R) := by
  have hd : 0 < d := by positivity
  have hu := (Complex.pos_iff.mp (hL.smul (IsSelfAdjoint.all (-β))).posDef_exp.trace_pos).1
  have hv := (Complex.pos_iff.mp (hR.smul (IsSelfAdjoint.all (-β))).posDef_exp.trace_pos).1
  rw [optimalMedFreeEnergy_of_flat hp hL hR hl hr β hf hg,
    optimalFreeEnergy_eq_neg_log_trace_exp β (hL.add hR),
    optimalFreeEnergy_eq_neg_log_trace_exp β hL, optimalFreeEnergy_eq_neg_log_trace_exp β hR,
    goldenThompsonGap, smul_add,
    trace_exp_mul_exp_of_flat hp hL hR hl hr β hf, Real.log_div (mul_pos hu hv).ne' hd.ne',
    Real.log_mul hu.ne' hv.ne']
  ring

end ManyBody.GlobalMarkov
