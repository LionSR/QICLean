/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.RegionalLog
public import QICLean.ManyBody.Entropy.GibbsMarkov.EntropySplit
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Entropy.Relative.Pinsker

/-!
# Error of the Markov relaxation relative to Gibbs conditional information

A consistent pair determines a Hermitian extension `ρ`. For a split
exponent the excess objective over its Gibbs value has linear part
given by the log residual. The remaining relative entropy penalty
dominates all three squared marginal trace distances. Completing the
square costs at most `9/2` times the squared norm of the residual.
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
/-- The two regional relative entropies less that of the shared overlap. -/
noncomputable def marginalPenalty (A B C : Finset V) (ρ σ : Op) : ℝ :=
  quantumRelativeEntropy (regionMatrix ρ (A ∪ B)) (regionMatrix σ (A ∪ B)) +
    quantumRelativeEntropy (regionMatrix ρ (B ∪ C)) (regionMatrix σ (B ∪ C)) -
    quantumRelativeEntropy (regionMatrix ρ B) (regionMatrix σ B)

private theorem regional_pairing_le {σ : Matrix (Config X) (Config X) ℂ} (D : Finset V)
    (hρ : (regionMatrix ρ D).PosSemidef) (ht : ρ.trace = 1)
    (hσ : σ.PosDef) (hs : σ.trace = 1) (G : Op) :
    |((ρ - σ) * regionExpectation D G).trace.re| ≤
      quantumRelativeEntropy (regionMatrix ρ D) (regionMatrix σ D) / 3 + 3 / 2 * ‖G‖ ^ 2 := by
  have hq := regionMatrix_posDef hσ D
  have hp := half_mul_traceNorm_sub_sq_le_quantumRelativeEntropy hρ
    ((trace_regionMatrix X ρ D).trans ht) hq.posSemidef ((trace_regionMatrix X σ D).trans hs)
    (fun v hv ↦ by rw [eq_zero_of_mulVec_eq_zero hq.det_pos.ne' hv, mulVec_zero])
  obtain ⟨K, hk⟩ := exists_eq_place_of_mem_supportedOperators
    (regionExpectation_mem_supportedOperators D G)
  have hn : ‖K‖ ≤ ‖G‖ := by
    rw [← norm_place (D := D), ← hk]
    exact norm_regionExpectation_le _
  rw [hk, sub_mul, trace_sub, trace_mul_place, trace_mul_place, ← trace_sub, ← sub_mul]
  refine (Complex.abs_re_le_norm _).trans
    ((norm_trace_mul_le_l2_opNorm_mul_traceNorm _ K).trans
      ((mul_le_mul_of_nonneg_right hn (traceNorm_nonneg _)).trans ?_))
  nlinarith [sq_nonneg (traceNorm (regionMatrix ρ D - regionMatrix σ D) - 3 * ‖G‖)]

/-- A dual bound on the full space from positive marginals only. The
signed matrix `ρ` can have negative eigenvalues. -/
theorem trace_sub_mul_le_marginalPenalty {σ : Matrix (Config X) (Config X) ℂ}
    (hp : IsTripartition A B C) (ht : ρ.trace = 1)
    (hu : (regionMatrix ρ (A ∪ B)).PosSemidef) (hw : (regionMatrix ρ (B ∪ C)).PosSemidef)
    (hσ : σ.PosDef) (hs : σ.trace = 1) {G : Matrix (Config X) (Config X) ℂ}
    (hg : jointFluctuation (A ∪ B) (B ∪ C) G = 0) :
    |((ρ - σ) * G).trace.re| ≤ marginalPenalty A B C ρ σ + 9 / 2 * ‖G‖ ^ 2 := by
  have hv : (regionMatrix ρ B).PosSemidef := by
    rw [← partialTraceLeft_regionMatrix_union X ρ A B hp.disjoint_AB]
    exact (hu.submatrix _).partialTraceLeft
  have h₁ : quantumRelativeEntropy (regionMatrix ρ B) (regionMatrix σ B) ≤
      quantumRelativeEntropy (regionMatrix ρ (A ∪ B)) (regionMatrix σ (A ∪ B)) := by
    rw [← partialTraceLeft_regionMatrix_union X ρ A B hp.disjoint_AB,
      ← partialTraceLeft_regionMatrix_union X σ A B hp.disjoint_AB]
    exact dpi_relabel ((regionUnionEquiv hp.disjoint_AB).trans (Equiv.prodComm _ _))
      hu (regionMatrix_posDef hσ _)
  have h₂ : quantumRelativeEntropy (regionMatrix ρ B) (regionMatrix σ B) ≤
      quantumRelativeEntropy (regionMatrix ρ (B ∪ C)) (regionMatrix σ (B ∪ C)) := by
    rw [← partialTraceRight_regionMatrix_union X ρ B C hp.disjoint_BC,
      ← partialTraceRight_regionMatrix_union X σ B C hp.disjoint_BC]
    exact dpi_relabel (regionUnionEquiv hp.disjoint_BC) hw (regionMatrix_posDef hσ _)
  have ha := regional_pairing_le _ hu ht hσ hs G
  have hb := regional_pairing_le _ hv ht hσ hs G
  have hc := regional_pairing_le _ hw ht hσ hs G
  have he : G = regionExpectation (A ∪ B) G + regionExpectation (B ∪ C) G -
      regionExpectation B G := by
    rw [jointFluctuation, hp.inter] at hg
    rw [← sub_eq_zero]
    convert hg using 1
    abel
  conv_lhs => rw [he, mul_sub, mul_add, trace_sub, trace_add, Complex.sub_re, Complex.add_re]
  unfold marginalPenalty
  exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))

variable (hp : IsTripartition A B C)
    (hh : (L + R).IsHermitian)
    (hl : L ∈ supportedOperators X (A ∪ B)) (hr : R ∈ supportedOperators X (B ∪ C))

include hp hh hl hr

/-- The exact objective for any trace-one Hermitian extension. -/
theorem med_gap_at_extension (β : ℝ) (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    optimalFreeEnergy β (L + R) -
      medFreeEnergy β L R hp.disjoint_AB (regionMatrix ρ (A ∪ B)) (regionMatrix ρ (B ∪ C))
        (partialTraceRight_isHermitian (hρ.submatrix _))
        (partialTraceRight_isHermitian (hρ.submatrix _)) =
    (ρ * logResidual (A ∪ B) (B ∪ C) ((-β) • (L + R))).trace.re -
      marginalPenalty A B C ρ (gibbsState β (L + R)) := by
  have h0 := medFreeEnergy_regionMatrix_eq hp.disjoint_AB β hh hl hr
    (gibbsState_posSemidef β hh) (gibbsState_trace β hh)
  rw [quantumRelativeEntropy_self, sub_zero,
    gibbsState_mixedCMI_eq_trace_logResidual hp hh] at h0
  have he (M : Op) (hm : M.IsHermitian) :
      medFreeEnergy β L R hp.disjoint_AB (regionMatrix M (A ∪ B)) (regionMatrix M (B ∪ C))
        (partialTraceRight_isHermitian (hm.submatrix _))
        (partialTraceRight_isHermitian (hm.submatrix _)) =
      β * (M * (L + R)).trace.re -
        (regionEntropyOf M hm (A ∪ B) + regionEntropyOf M hm (B ∪ C) - regionEntropyOf M hm B) := by
    unfold medFreeEnergy regionEntropyOf regionExpect restrictRight
    rw [trace_place_mul_of_mem_supportedOperators M _ hl,
      trace_place_mul_of_mem_supportedOperators M _ hr, Matrix.mul_add, trace_add, Complex.add_re,
      vonNeumannEntropy_congr (partialTraceLeft_regionMatrix_union X M A B hp.disjoint_AB) _
        (partialTraceRight_isHermitian (hm.submatrix (cutEquiv X B).symm))]
  rw [he _ (gibbsState_isHermitian β hh)] at h0
  rw [he _ hρ]
  have hD := regionEntropyOf_sub_eq hh β (A ∪ B) hρ ht
  have hE := regionEntropyOf_sub_eq hh β (B ∪ C) hρ ht
  have hT := regionEntropyOf_sub_eq hh β B hρ ht
  simp only [logResidual, hp.inter, marginalPenalty, sub_mul, mul_add, mul_sub, Matrix.mul_smul,
    trace_smul, Complex.real_smul, Complex.re_ofReal_mul, trace_add, trace_sub, Complex.add_re,
    Complex.sub_re] at h0 hD hE hT ⊢
  linarith only [h0, hD, hE, hT]

/-- **A posteriori relaxation certificate.** The improvement over the
actual Gibbs conditional information is at most quadratic in the
residual. The scalar shift can be chosen at the spectral midpoint. -/
theorem med_gap_le_mixedCMI_add_residual (β c : ℝ) :
    optimalFreeEnergy β (L + R) -
        optimalMedFreeEnergy β L R hp.disjoint_AB hp.disjoint_BC ≤
      mixedCMI (gibbsState β (L + R)) (gibbsState_isHermitian β hh) A B C +
      9 / 2 * ‖logResidual (A ∪ B) (B ∪ C) ((-β) • (L + R)) - c • (1 : Op)‖ ^ 2 := by
  rw [optimalFreeEnergy_sub_optimalMedFreeEnergy_le_iff,
    gibbsState_mixedCMI_eq_trace_logResidual hp hh]
  intro U W hw
  obtain ⟨M, ⟨hm, ht, hu, hv, _⟩, _⟩ := hw.existsUnique_extension hp
  have hmu := hw.1.1
  have hmv := hw.2.1.1
  rw [← hu] at hmu
  rw [← hv] at hmv
  let G := logResidual (A ∪ B) (B ∪ C) ((-β) • (L + R))
  have hG : jointFluctuation (A ∪ B) (B ∪ C) G = 0 := by
    apply jointFluctuation_logResidual
    rw [smul_add, ← Complex.coe_smul, ← Complex.coe_smul (-β) R]
    exact jointFluctuation_eq_zero_iff.mpr
      ⟨_, Subalgebra.smul_mem _ hl _, _, Subalgebra.smul_mem _ hr _, rfl⟩
  have hs : jointFluctuation (A ∪ B) (B ∪ C) (G - c • 1) = 0 := by
    obtain ⟨P, hP, Q, hQ, he⟩ := jointFluctuation_eq_zero_iff.mp hG
    rw [he, ← Complex.coe_smul]
    exact jointFluctuation_eq_zero_iff.mpr ⟨P, hP, _,
      sub_mem hQ (Subalgebra.smul_mem _ (one_mem _) _), add_sub_assoc ..⟩
  have hb := (le_abs_self _).trans (trace_sub_mul_le_marginalPenalty hp ht hmu hmv
    (gibbsState_posDef β hh) (gibbsState_trace β hh) hs)
  rw [mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul,
    trace_sub, ht, gibbsState_trace β hh, sub_self, smul_zero, sub_zero, sub_mul,
    trace_sub, Complex.sub_re] at hb
  have he := med_gap_at_extension hp hh hl hr β hm ht
  have heu : medFreeEnergy β L R hp.disjoint_AB U W hw.1.1.isHermitian hw.2.1.1.isHermitian =
      medFreeEnergy β L R hp.disjoint_AB (regionMatrix M (A ∪ B)) (regionMatrix M (B ∪ C))
        hmu.isHermitian hmv.isHermitian := by
    congr 1
    exacts [hu.symm, hv.symm]
  rw [heu, he]
  change (M * G).trace.re - _ ≤ (gibbsState β (L + R) * G).trace.re + _
  linarith only [hb]

/-- A certificate using only the difference of four logarithms. -/
theorem med_gap_sub_mixedCMI_bounds (β : ℝ) :
    let δ := optimalFreeEnergy β (L + R) -
      optimalMedFreeEnergy β L R hp.disjoint_AB hp.disjoint_BC -
      mixedCMI (gibbsState β (L + R)) (gibbsState_isHermitian β hh) A B C
    0 ≤ δ ∧ δ ≤ 9 / 2 * ‖logResidual (A ∪ B) (B ∪ C) ((-β) • (L + R))‖ ^ 2 := by
  have hlo := mixedCMI_sub_relativeEntropy_le_med_gap hp.disjoint_AB hp.disjoint_BC
    β hh hl hr (gibbsState_posSemidef β hh) (gibbsState_trace β hh)
  rw [quantumRelativeEntropy_self, sub_zero] at hlo
  have hhi := med_gap_le_mixedCMI_add_residual hp hh hl hr β 0
  rw [zero_smul, sub_zero, add_comm (mixedCMI _ _ _ _ _)] at hhi
  exact ⟨sub_nonneg.mpr hlo, sub_le_iff_le_add.mpr hhi⟩

end ManyBody.GlobalMarkov
