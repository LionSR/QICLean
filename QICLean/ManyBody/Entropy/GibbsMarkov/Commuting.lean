/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.EntropySplit
public import QICLean.ManyBody.Entropy.GibbsMarkov.ProfileDecay
import QICLean.ManyBody.Entropy.GibbsMarkov.RegionEntropy

/-!
# Exact quantum Markov property of commuting splits

Only the two *sums* need commute. Within either piece the interactions
may be fully noncommuting. The relaxation is exact, and the conditional
mutual information of every input state is bounded by its relative
entropy to the Gibbs state.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A B C : Finset V}
    {L R H ρ : Matrix (Config X) (Config X) ℂ}
    (hpart : IsTripartition A B C)

section Split

variable (hL : L.IsHermitian) (hR : R.IsHermitian)
    (hl : L ∈ supportedOperators X (A ∪ B)) (hr : R ∈ supportedOperators X (B ∪ C))
include hpart hL hR hl hr

/-- Conditional mutual information is bounded by the logarithmic
Golden–Thompson gap of the two Boltzmann exponents. -/
theorem gibbsState_mixedCMI_le_goldenThompsonGap (β : ℝ) :
    mixedCMI (gibbsState β (L + R)) (gibbsState_isHermitian β (hL.add hR)) A B C ≤
      goldenThompsonGap ((-β) • L) ((-β) • R) := by
  have h := mixedCMI_sub_relativeEntropy_le_goldenThompsonGap hpart hL hR hl hr β
    (gibbsState_posSemidef β (hL.add hR)) (gibbsState_trace β (hL.add hR))
  rwa [quantumRelativeEntropy_self, sub_zero] at h

variable (hc : Commute L R)
include hc

/-- For commuting pieces, relative entropy controls conditional mutual
information with coefficient one and no additive error. -/
theorem mixedCMI_le_relativeEntropy_of_commute (β : ℝ) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) :
    mixedCMI ρ hρ.isHermitian A B C ≤ quantumRelativeEntropy ρ (gibbsState β (L + R)) := by
  have h := mixedCMI_sub_relativeEntropy_le_goldenThompsonGap hpart hL hR hl hr β hρ ht
  rwa [goldenThompsonGap_eq_zero ((hc.smul_left _).smul_right _), sub_nonpos] at h

/-- **Exact quantum Markov property** for two commuting pieces at any real
inverse temperature. The overlap can have arbitrary dimension. -/
theorem gibbsState_mixedCMI_eq_zero_of_commute (β : ℝ) :
    mixedCMI (gibbsState β (L + R)) (gibbsState_isHermitian β (hL.add hR)) A B C = 0 :=
  le_antisymm ((gibbsState_mixedCMI_le_goldenThompsonGap hpart hL hR hl hr β).trans_eq
    (goldenThompsonGap_eq_zero ((hc.smul_left _).smul_right _)))
      (mixedCMI_nonneg hpart (gibbsState_posSemidef β (hL.add hR)))

/-- The relaxation over all consistent marginal pairs is exact for a
commuting split, including at negative inverse temperature. -/
theorem optimalMedFreeEnergy_eq_of_commute (β : ℝ) :
    optimalMedFreeEnergy β L R hpart.disjoint_AB hpart.disjoint_BC =
      optimalFreeEnergy β (L + R) := by
  have hp := gibbsState_posSemidef β (hL.add hR)
  have h := mixedCMI_sub_relativeEntropy_le_med_gap hpart.disjoint_AB hpart.disjoint_BC
    β (hL.add hR) hl hr hp (gibbsState_trace β (hL.add hR))
  rw [quantumRelativeEntropy_self, sub_zero] at h
  exact le_antisymm (sub_nonneg.mp ((mixedCMI_nonneg hpart hp).trans h))
    (sub_nonpos.mp ((med_gap_le_goldenThompsonGap hpart hL hR hl hr β).trans_eq
      (goldenThompsonGap_eq_zero ((hc.smul_left _).smul_right _))))

end Split

variable {ι : Type*} [Fintype ι] {S : ι → Finset V} {Φ : Interaction X S}
    (hh : ∀ i, (Φ.term i).IsHermitian) (hsplit : ∀ i, S i ⊆ A ∪ B ∨ S i ⊆ B ∪ C)
include hpart hh hsplit

/-- The canonical interaction split also admits the partition function bound. -/
theorem medGap_le_goldenThompsonGap (β : ℝ) :
    let L := Φ.partialHamiltonian (univ.filter fun i ↦ S i ⊆ A ∪ B)
    medGap hpart β Φ ≤ goldenThompsonGap ((-β) • L) ((-β) • (Φ.hamiltonian - L)) := by
  obtain ⟨he, hl, hr, hL, hR⟩ := split_hamiltonian_props Φ hh hsplit
  have h := med_gap_le_goldenThompsonGap hpart hL hR hl hr β
  rw [he] at h
  exact h

/-- Only terms on opposite sides of the assignment need commute. -/
theorem medGap_eq_zero_of_commute_across
    (hc : ∀ i j, S i ⊆ A ∪ B → ¬S j ⊆ A ∪ B → Commute (Φ.term i) (Φ.term j))
    (β : ℝ) : medGap hpart β Φ = 0 := by
  let L := Φ.partialHamiltonian (univ.filter fun i ↦ S i ⊆ A ∪ B)
  have he : Φ.hamiltonian - L =
      Φ.partialHamiltonian (univ.filter fun i ↦ ¬S i ⊆ A ∪ B) := by
    rw [← Φ.partialHamiltonian_filter_add_filter_not (fun i ↦ S i ⊆ A ∪ B)]
    exact add_sub_cancel_left _ _
  have hcomm : Commute L (Φ.hamiltonian - L) := by
    rw [he]
    exact Commute.sum_left _ _ _ fun i hi ↦ Commute.sum_right _ _ _ fun j hj ↦
      hc i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  obtain ⟨heq, hl, hr, hL, hR⟩ := split_hamiltonian_props Φ hh hsplit
  have h := optimalMedFreeEnergy_eq_of_commute hpart hL hR hl hr hcomm β
  rw [heq] at h
  exact sub_eq_zero.mpr h.symm

variable (hc : Pairwise fun i j ↦ Commute (Φ.term i) (Φ.term j))
include hc

/-- Exactness of MED on any commuting interaction hypergraph separated by `B`. -/
theorem medGap_eq_zero_of_pairwise_commute (β : ℝ) : medGap hpart β Φ = 0 :=
  medGap_eq_zero_of_commute_across hpart hh hsplit
    (fun _ _ hi hj ↦ hc fun he ↦ hj (he ▸ hi)) β

/-- Conditional information in a nonequilibrium state of a commuting model. -/
theorem mixedCMI_le_relativeEntropy_of_pairwise_commute (β : ℝ) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) :
    mixedCMI ρ hρ.isHermitian A B C ≤ quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian) :=
  sub_nonpos.mp ((mixedCMI_sub_relativeEntropy_le_medGap hpart hh hsplit β hρ ht).trans_eq
    (medGap_eq_zero_of_pairwise_commute hpart hh hsplit hc β))

/-- A commuting Gibbs state is exactly Markov across every separating region. -/
theorem gibbsState_mixedCMI_eq_zero_of_pairwise_commute (β : ℝ) :
    mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A B C = 0 :=
  le_antisymm ((gibbsState_mixedCMI_le_medGap hpart hh hsplit β).trans_eq
    (medGap_eq_zero_of_pairwise_commute hpart hh hsplit hc β))
      (mixedCMI_nonneg hpart (gibbsState_posSemidef β (Φ.isHermitian_hamiltonian hh)))

end ManyBody.GlobalMarkov
