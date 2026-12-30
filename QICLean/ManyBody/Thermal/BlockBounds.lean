/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.IndependentBlocks

/-!
# Thermal area laws for independent blocks

For disjoint supports one can take the smaller of the linear and
quadratic estimates term by term. Thus the high-temperature cost is
half the sum of squared strengths, with no maximum site strength,
support size or dimension penalty. Conditional information sees only
blocks that meet both end regions.
-/

@[expose] public section

open Matrix Finset ManyBody.GlobalMarkov
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {A B C P Q : Finset V} {ρ H K : Matrix (Config X) (Config X) ℂ}

variable [∀ x, Nonempty (X x)]

/-- Cost of an individual boundary coupling at a given inverse temperature. -/
noncomputable def thermalBlockCost (β w : ℝ) : ℝ :=
  min (2 * |β| * w) ((β * w) ^ 2 / 2)

/-- Terms on either side of the cut may be arbitrarily large. -/
theorem stateMutualInformation_le_blockCost (hH : H.IsHermitian)
    (h : ∃ L ∈ supportedOperators X A, ∃ R ∈ supportedOperators X Aᶜ, H = L + K + R)
    (β : ℝ) :
    stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH) A Aᶜ ≤
      thermalBlockCost β ‖K‖ := by
  obtain ⟨L, hl, R, hr, he⟩ := h
  refine le_min (stateMutualInformation_gibbsState_le_norm disjoint_compl_right (union_compl A)
    hl hr hH he β) ?_
  simpa only [mul_pow, sq_abs] using stateMutualInformation_gibbsState_le_sq hl hr hH he β

namespace Interaction

variable {ι : Type*} [Fintype ι] {S : ι → Finset V} (Φ : Interaction X S)
    (hH : ∀ i, (Φ.term i).IsHermitian) (hs : Pairwise (fun i j ↦ Disjoint (S i) (S j)))

private theorem zero_of_not_crossing (β : ℝ) {i : ι} (hi : i ∉ crossingTerms S A) :
    stateMutualInformation (gibbsState β (Φ.term i))
      (gibbsState_isHermitian β (hH i)) A Aᶜ = 0 := by
  refine stateMutualInformation_gibbsState_eq_zero_of_one_side (hH i) ?_ β
  by_cases h : S i ⊆ A
  · exact Or.inl (supportedOperators_mono h (Φ.mem i))
  obtain ⟨y, hy, hn⟩ := not_subset.mp h
  have ht : S i ⊆ Aᶜ := fun x hx ↦ mem_compl.mpr fun ha ↦
    hi (mem_crossingTerms.mpr ⟨⟨x, hx, ha⟩, y, hy, hn⟩)
  exact Or.inr (supportedOperators_mono ht (Φ.mem i))

include hs

/-- Exactly the crossing blocks contribute. -/
theorem stateMutualInformation_gibbsState_eq_sum_crossing (β : ℝ) (A : Finset V) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hH)) A Aᶜ =
      ∑ i ∈ crossingTerms S A, stateMutualInformation (gibbsState β (Φ.term i))
        (gibbsState_isHermitian β (hH i)) A Aᶜ := by
  rw [Φ.stateMutualInformation_gibbsState_sum hH hs disjoint_compl_right]
  exact (sum_subset (subset_univ _) fun _ _ hi ↦ zero_of_not_crossing Φ hH β hi).symm

/-- Only blocks meeting both end regions contribute to conditional
mutual information. They may also meet the middle region. -/
theorem mixedCMI_gibbsState_eq_sum_crossing [DecidableEq ι] (hpart : IsTripartition A B C) (β : ℝ) :
    mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hH)) A B C =
      ∑ i ∈ crossingTerms S A ∩ crossingTerms S C, mixedCMI (gibbsState β (Φ.term i))
        (gibbsState_isHermitian β (hH i)) A B C := by
  rw [Φ.mixedCMI_gibbsState_sum hH hs hpart]
  symm
  refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
  have hp := gibbsState_posSemidef β (hH i)
  have ht := gibbsState_trace β (hH i)
  refine le_antisymm ?_ (mixedCMI_nonneg hpart hp)
  by_cases ha : i ∈ crossingTerms S A
  · rw [mixedCMI_comm]
    exact (mixedCMI_le_stateMutualInformation hp ht hpart.swap).trans_eq
      (zero_of_not_crossing Φ hH β fun hc ↦ hi (mem_inter.mpr ⟨ha, hc⟩))
  exact (mixedCMI_le_stateMutualInformation hp ht hpart).trans_eq (zero_of_not_crossing Φ hH β ha)

/-- The residual of each crossing block after subtracting two
one-sided operators suffices in the bound. -/
theorem stateMutualInformation_gibbsState_le_blockCost (β : ℝ) (A : Finset V)
    (W : ι → Matrix (Config X) (Config X) ℂ)
    (hw : ∀ i ∈ crossingTerms S A, ∃ L ∈ supportedOperators X A,
      ∃ R ∈ supportedOperators X Aᶜ, Φ.term i = L + W i + R) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hH)) A Aᶜ ≤
      ∑ i ∈ crossingTerms S A, thermalBlockCost β ‖W i‖ := by
  rw [Φ.stateMutualInformation_gibbsState_eq_sum_crossing hH hs]
  exact sum_le_sum fun i hi ↦ stateMutualInformation_le_blockCost (hH i) (hw i hi) β

/-- The quadratic coefficient is one half of the sum of squared
coupling strengths, for any signed temperature and any local dimension. -/
theorem stateMutualInformation_gibbsState_le_sum_sq (β : ℝ) (A : Finset V) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hH)) A Aᶜ ≤
      β ^ 2 / 2 * ∑ i ∈ crossingTerms S A, ‖Φ.term i‖ ^ 2 := by
  refine (Φ.stateMutualInformation_gibbsState_le_blockCost hH hs β A Φ.term
    (fun _ _ ↦ ⟨0, zero_mem _, 0, zero_mem _, by simp⟩)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ (min_le_right _ _).trans_eq (by ring)

/-- Linear or quadratic cost per block connecting the two ends. -/
theorem mixedCMI_gibbsState_le_blockCost [DecidableEq ι] (hpart : IsTripartition A B C) (β : ℝ) :
    mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hH)) A B C ≤
      ∑ i ∈ crossingTerms S A ∩ crossingTerms S C, thermalBlockCost β ‖Φ.term i‖ := by
  rw [Φ.mixedCMI_gibbsState_eq_sum_crossing hH hs hpart]
  refine sum_le_sum fun i _ ↦ (mixedCMI_le_stateMutualInformation
    (gibbsState_posSemidef β (hH i)) (gibbsState_trace β (hH i)) hpart).trans ?_
  exact stateMutualInformation_le_blockCost (hH i) ⟨0, zero_mem _, 0, zero_mem _, by simp⟩ β

end Interaction
end ManyBody
