/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
public import QICLean.ManyBody.Entropy.GibbsMarkov.StripFunction
public import QICLean.ManyBody.Dynamics.OrderedLocality.ProfileInteraction
public import QICLean.Analysis.Real.PathEstimate
import QICLean.Analysis.Complex.StripPoisson

/-!
# Global Markov bounds from the interaction hypergraph

Kim's strip argument applies to any split Hamiltonian. A potential
that changes by at most one across each support provides the
separation for a quantitative estimate. The bounds apply at any
signed inverse temperature and do not require a lattice.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Real

namespace ManyBody.GlobalMarkov

/-! ### Proposition 1: Free-energy gap via the strip Poisson integral -/

/-- **Proposition 1** (`prop:free-energy`) of Isaac H. Kim: for any tripartition `A, B, C` of a
finite site system and split Hermitian Hamiltonian `H = H_L + H_R` with `H_L ∈ Alg_{AB}` and
`H_R ∈ Alg_{BC}`, the Markov entropy decomposition free-energy gap satisfies
`F⋆ - F⋆_{A:C|B} ≤ ∫ (π / sinh²(π t)) log ‖e^{-i β t (H_L + H_R)}‖_{A:C|B} dt`. -/
theorem med_freeEnergy_gap_le_sinh_integral
    {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
    {A B C : Finset V} (hpart : IsTripartition A B C)
    (β : ℝ) {H_L H_R : Matrix (Config X) (Config X) ℂ}
    (hHL : H_L ∈ supportedOperators X (A ∪ B)) (hHR : H_R ∈ supportedOperators X (B ∪ C))
    (hHL_herm : H_L.IsHermitian) (hHR_herm : H_R.IsHermitian) :
    optimalFreeEnergy β (H_L + H_R) -
        optimalMedFreeEnergy β H_L H_R hpart.disjoint_AB hpart.disjoint_BC ≤
      ∫ t : ℝ, (Real.pi / Real.sinh (Real.pi * t) ^ 2) *
        Real.log (orderedNorm A B C
          (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • (H_L + H_R)))) := by
  let H := H_L + H_R
  have hH : H.IsHermitian := hHL_herm.add hHR_herm
  let g : ℝ → ℝ := fun t ↦ Real.log (orderedNorm A B C
    (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H)))
  refine optimalFreeEnergy_sub_optimalMedFreeEnergy_le_of_posDef β H_L H_R
    hpart.disjoint_AB hpart.disjoint_BC _ fun ω_AB ω_BC hcons hω_AB hω_BC ↦ ?_
  obtain ⟨K, hK, hquad⟩ :=
    log_orderedNorm_exp_quadratic_near_zero hpart β hHL hHR hHL_herm hHR_herm
  have hdiff := differentiable_medStripFun (C := C) hpart.disjoint_AB β H ω_AB ω_BC
  have hleft : ∀ t : ℝ,
      ‖medStripFun (C := C) hpart.disjoint_AB β H ω_AB ω_BC (t * Complex.I)‖ ≤
        Real.exp (g t) := by
    intro t
    have hpos : 0 < orderedNorm A B C
        (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H)) :=
      lt_of_lt_of_le zero_lt_one (one_le_orderedNorm_exp hpart β hH t)
    simpa only [g, Real.exp_log hpos] using
      norm_medStripFun_im_le hpart β hH hcons hω_AB hω_BC t
  have hbound := Complex.strip_deriv_le_sinh_integral
    (f := medStripFun (C := C) hpart.disjoint_AB β H ω_AB ω_BC) (g := g)
    (d := ((optimalFreeEnergy β H -
      medFreeEnergy β H_L H_R hpart.disjoint_AB ω_AB ω_BC
        hω_AB.isHermitian hω_BC.isHermitian : ℝ) : ℂ))
    hdiff.differentiableOn hdiff.continuous.continuousOn
    (medStripFun_bounded_on_strip (C := C) hpart.disjoint_AB β H ω_AB ω_BC)
    (norm_medStripFun_half_add_im_le hpart β hH hcons hω_AB hω_BC) hleft
    (continuous_log_orderedNorm_exp hpart β hH)
    (log_orderedNorm_exp_nonneg hpart β hH)
    (log_orderedNorm_exp_bddAbove hpart β hH)
    (medStripFun_zero hpart β H hcons hω_AB hω_BC)
    (hasDerivAt_medStripFun_zero hpart β hHL hHR hHL_herm hHR_herm hcons hω_AB hω_BC)
    ⟨K, hK, 1, zero_lt_one, hquad⟩
  simpa only [Complex.ofReal_re] using hbound

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
    {ι : Type*} [Fintype ι] {S : ι → Finset Ω} {Φ : Interaction X S} {w : ι → ℝ}
    {A B C : Finset Ω} {p : Ω → ℕ} {m : ℕ} {L b β : ℝ}

/-- The MED relaxation error at the canonical cut of an interaction,
assigning every term supported in `A ∪ B` to the left Hamiltonian. -/
noncomputable def medGap (hpart : IsTripartition A B C) (β : ℝ) (Φ : Interaction X S) : ℝ :=
  let H_L := Φ.partialHamiltonian (Finset.univ.filter fun i ↦ S i ⊆ A ∪ B)
  let H_R := Φ.hamiltonian - H_L
  optimalFreeEnergy β Φ.hamiltonian -
    optimalMedFreeEnergy β H_L H_R hpart.disjoint_AB hpart.disjoint_BC

omit [∀ x, Nonempty (X x)] in
theorem medGap_neg (hpart : IsTripartition A B C) (β : ℝ) (Φ : Interaction X S) :
    medGap hpart (-β) (-Φ) = medGap hpart β Φ := by
  have hp (s : Finset ι) : (-Φ).partialHamiltonian s = -Φ.partialHamiltonian s := by
    simp [LocalInteraction.partialHamiltonian]
  have hminus (H K : Matrix (Config X) (Config X) ℂ) : -H - -K = -(H - K) := by abel
  simp only [medGap, hp, LocalInteraction.hamiltonian_neg, hminus,
    optimalFreeEnergy, freeEnergy, optimalMedFreeEnergy, medFreeEnergy, regionExpect,
    Matrix.trace_neg, mul_neg, Complex.neg_re, ← neg_add, neg_mul, neg_neg]

omit [∀ x, Nonempty (X x)] in
/-- The canonical assignment of terms to the left whenever possible
preserves support and Hermiticity on both sides. -/
theorem split_hamiltonian_props (Φ : Interaction X S)
    (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hsplit : ∀ i, S i ⊆ A ∪ B ∨ S i ⊆ B ∪ C) :
    let H_L := Φ.partialHamiltonian (Finset.univ.filter fun i ↦ S i ⊆ A ∪ B)
    let H_R := Φ.hamiltonian - H_L
    H_L + H_R = Φ.hamiltonian ∧
    H_L ∈ supportedOperators X (A ∪ B) ∧ H_R ∈ supportedOperators X (B ∪ C) ∧
    H_L.IsHermitian ∧ H_R.IsHermitian := by
  intro H_L H_R
  have hL : H_L.IsHermitian := Φ.isHermitian_partialHamiltonian fun i _ ↦ hHerm i
  refine ⟨add_sub_cancel H_L Φ.hamiltonian, Φ.partialHamiltonian_mem fun i hi ↦
    (Finset.mem_filter.mp hi).2, ?_, hL, (Φ.isHermitian_hamiltonian hHerm).sub hL⟩
  unfold H_R H_L
  rw [← Φ.partialHamiltonian_filter_add_filter_not (fun i ↦ S i ⊆ A ∪ B), add_sub_cancel_left]
  exact Φ.partialHamiltonian_mem fun i hi ↦ (hsplit i).resolve_left (Finset.mem_filter.mp hi).2

omit [∀ x, Nonempty (X x)] in
private theorem crossing_le (h : Interaction.PathBound Φ.couplings w A C p m L b) (hβ : 0 ≤ β) :
    2 * β * ∑ i with (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A), ‖Φ.term i‖ ≤
      b * (β * L) :=
  (mul_le_mul_of_nonneg_left (Interaction.crossing_le_of_couplings h)
    (by positivity : 0 ≤ 2 * β)).trans_eq (by ring)

private theorem medGap_estimate_nonneg (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (h : Interaction.PathBound Φ.couplings w A C p m L b)
    (hβ : 0 ≤ β) : Real.PathEstimate (medGap hpart β Φ) (β * L) b m where
  rate_nonneg := mul_nonneg hβ h.site_nonneg
  boundary_nonneg := h.cut_nonneg
  area := by
    let H_L := Φ.partialHamiltonian (Finset.univ.filter fun i ↦ S i ⊆ A ∪ B)
    have hsum : H_L + (Φ.hamiltonian - H_L) = Φ.hamiltonian := add_sub_cancel _ _
    unfold medGap
    dsimp only
    conv_lhs => lhs; rw [← hsum]
    rw [optimalFreeEnergy_sub_optimalMedFreeEnergy_le_iff, hsum]
    intro ω_AB ω_BC hcons
    exact (optimalFreeEnergy_sub_medFreeEnergy_le_crossing hpart Φ
      (Φ.isHermitian_hamiltonian hHerm) rfl rfl hβ hcons).trans (crossing_le h hβ)
  far hm := by
    have henv := Interaction.localityEnvelope_of_couplings h hpart.union_eq_univ
      (Finset.disjoint_union_right.mpr ⟨hpart.disjoint_AB, hpart.disjoint_AC⟩) hm hHerm hβ
    refine ⟨_, henv, log_orderedNorm_exp_nonneg hpart β (Φ.isHermitian_hamiltonian hHerm), ?_⟩
    obtain ⟨he, hl, hr, hhl, hhr⟩ :=
      split_hamiltonian_props Φ hHerm (h.split hpart.union_eq_univ hm)
    have hgap := med_freeEnergy_gap_le_sinh_integral hpart β hl hr hhl hhr
    rw [he] at hgap
    exact hgap

/-- **MED error on an arbitrary interaction hypergraph.** This gives
the area, moment, factorial and uniform estimates simultaneously.
Only the terms on at least two sites contribute to the budget. -/
theorem medGap_couplingEstimate (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (h : Interaction.PathBound Φ.couplings w A C p m L b)
    (β : ℝ) : Real.PathEstimate (medGap hpart β Φ) (|β| * L) b m := by
  rcases le_total 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ]
    exact medGap_estimate_nonneg hpart hHerm h hβ
  rw [abs_of_nonpos hβ, ← medGap_neg hpart β Φ]
  exact medGap_estimate_nonneg hpart (fun i ↦ (hHerm i).neg)
    (by rw [Interaction.couplings_neg]; exact h.neg)
    (neg_nonneg.mpr hβ)

/-- Whenever no interaction directly joins the two outer regions,
the excess over relative entropy is bounded by the MED gap. -/
theorem mixedCMI_sub_relativeEntropy_le_medGap (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (hsplit : ∀ i, S i ⊆ A ∪ B ∨ S i ⊆ B ∪ C)
    (β : ℝ) {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    mixedCMI ρ hρ.isHermitian A B C - quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian) ≤
      medGap hpart β Φ := by
  obtain ⟨hsum, hl, hr, _, _⟩ := split_hamiltonian_props Φ hHerm hsplit
  have hH := Φ.isHermitian_hamiltonian hHerm
  have hmed := mixedCMI_sub_relativeEntropy_le_med_gap hpart.disjoint_AB hpart.disjoint_BC β
    (hsum.symm ▸ hH) hl hr hρ hρ1
  rw [hsum] at hmed
  exact hmed

/-- The Gibbs-state conditional mutual information is at most the MED gap. -/
theorem gibbsState_mixedCMI_le_medGap (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (hsplit : ∀ i, S i ⊆ A ∪ B ∨ S i ⊆ B ∪ C)
    (β : ℝ) :
    mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C ≤ medGap hpart β Φ := by
  have hH := Φ.isHermitian_hamiltonian hHerm
  have h := mixedCMI_sub_relativeEntropy_le_medGap hpart hHerm hsplit β
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH)
  rwa [quantumRelativeEntropy_self, sub_zero] at h

private theorem excess_le_of_nonneg (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (h : Interaction.PathBound Φ.couplings w A C p m L b)
    (hβ : 0 ≤ β) {ρ : Matrix (Config X) (Config X) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    Real.PathEstimate (mixedCMI ρ hρ.isHermitian A B C -
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)) (β * L) b m := by
  have hH := Φ.isHermitian_hamiltonian hHerm
  by_cases hm : 2 ≤ m
  · exact (medGap_estimate_nonneg hpart hHerm h hβ).mono
      (mixedCMI_sub_relativeEntropy_le_medGap hpart hHerm
        (h.split hpart.union_eq_univ hm) β hρ hρ1)
  refine ⟨mul_nonneg hβ h.site_nonneg, h.cut_nonneg, ?_, fun h' ↦ (hm h').elim⟩
  exact (sub_le_iff_le_add'.mpr (mixedCMI_le_relativeEntropy_add_crossing
    hpart Φ hH hβ hρ hρ1)).trans (crossing_le h hβ)

/-- **Global Markov property for arbitrary states.** The excess over
relative entropy to the Gibbs state obeys the same estimates. -/
theorem mixedCMI_sub_relativeEntropy_couplingEstimate (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (h : Interaction.PathBound Φ.couplings w A C p m L b)
    (β : ℝ) {ρ : Matrix (Config X) (Config X) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    Real.PathEstimate (mixedCMI ρ hρ.isHermitian A B C -
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)) (|β| * L) b m := by
  rcases le_total 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ]
    exact excess_le_of_nonneg hpart hHerm h hβ hρ hρ1
  rw [abs_of_nonpos hβ]
  have he : gibbsState β Φ.hamiltonian = gibbsState (-β) (-Φ).hamiltonian := by
    simp [gibbsState, LocalInteraction.hamiltonian_neg]
  rw [he]
  exact excess_le_of_nonneg hpart (fun i ↦ (hHerm i).neg)
    (by rw [Interaction.couplings_neg]; exact h.neg)
    (neg_nonneg.mpr hβ) hρ hρ1

/-- **Global Markov property of Gibbs states** with the number of
interaction steps in the exponent and no growth hypothesis. -/
theorem gibbsState_mixedCMI_couplingEstimate (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (h : Interaction.PathBound Φ.couplings w A C p m L b)
    (β : ℝ) :
    Real.PathEstimate (mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C) (|β| * L) b m := by
  have hHam := Φ.isHermitian_hamiltonian hHerm
  have hi := mixedCMI_sub_relativeEntropy_couplingEstimate hpart hHerm h β
    (gibbsState_posSemidef β hHam) (gibbsState_trace β hHam)
  rwa [quantumRelativeEntropy_self, sub_zero] at hi

/-! ### Consequences for a profile of the whole interaction -/

/-- **MED error on an arbitrary interaction hypergraph.** This gives
the area, moment, factorial and uniform estimates simultaneously. -/
theorem medGap_pathEstimate (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (h : Interaction.PathBound Φ w A C p m L b)
    (β : ℝ) : Real.PathEstimate (medGap hpart β Φ) (|β| * L) b m :=
  medGap_couplingEstimate hpart hHerm h.couplings β

/-- **Global Markov property for arbitrary states.** The excess over
relative entropy to the Gibbs state obeys the same estimates. -/
theorem mixedCMI_sub_relativeEntropy_pathEstimate (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (h : Interaction.PathBound Φ w A C p m L b)
    (β : ℝ) {ρ : Matrix (Config X) (Config X) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    Real.PathEstimate (mixedCMI ρ hρ.isHermitian A B C -
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)) (|β| * L) b m :=
  mixedCMI_sub_relativeEntropy_couplingEstimate hpart hHerm h.couplings β hρ hρ1

/-- **Global Markov property of Gibbs states** with the number of
interaction steps in the exponent and no growth hypothesis. -/
theorem gibbsState_mixedCMI_pathEstimate (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (h : Interaction.PathBound Φ w A C p m L b)
    (β : ℝ) :
    Real.PathEstimate (mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C) (|β| * L) b m :=
  gibbsState_mixedCMI_couplingEstimate hpart hHerm h.couplings β

end ManyBody.GlobalMarkov
