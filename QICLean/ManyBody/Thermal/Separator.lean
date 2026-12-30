/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.MutualInformation
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# Information crossing a separator

Moving a block into the conditioning region costs at most its
information with its complement. This permits charging individual
sites of a separator, even when they belong to different sides of
the cut. The remaining term is conditional information between the
interiors given the entire separator.
-/

@[expose] public section

open Finset Matrix ManyBody.GlobalMarkov
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {ρ : Matrix (Config X) (Config X) ℂ}
    {A B C W : Finset V}

/-- Removing a buffer from both sides of a cut gives a tripartition. -/
theorem cut_tripartition (A U : Finset V) : IsTripartition (A \ U) U (Aᶜ \ U) where
  disjoint_AB := sdiff_disjoint
  disjoint_AC := disjoint_compl_right.mono sdiff_subset sdiff_subset
  disjoint_BC := sdiff_disjoint.symm
  union_eq_univ := by
    ext x
    simp only [mem_sdiff, mem_union, mem_compl, mem_univ, iff_true]
    tauto

/-- Entropy of the empty marginal of a state. -/
theorem regionEntropyOf_empty (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    regionEntropyOf ρ hρ.isHermitian ∅ = 0 := by
  refine le_antisymm ?_ ?_
  · simpa using regionEntropyOf_le_card_mul_log hρ ht (d := 1) ∅ (by simp)
  have h := stateMutualInformation_nonneg hρ ht (show Disjoint (∅ : Finset V) ∅ by simp)
  simpa [stateMutualInformation] using h

/-- Moving any part of the left end into the conditioning region costs at most
its mutual information with the full complement. -/
theorem mixedCMI_le_add_of_subset (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hp : IsTripartition A B C) (hw : W ⊆ A) :
    mixedCMI ρ hρ.isHermitian A B C ≤ stateMutualInformation ρ hρ.isHermitian W Wᶜ +
      mixedCMI ρ hρ.isHermitian (A \ W) (B ∪ W) C := by
  let S := regionEntropyOf ρ hρ.isHermitian
  have h1 : S (B ∪ W) ≤ S B + S W := by
    have h := stateMutualInformation_nonneg hρ ht (hp.disjoint_AB.symm.mono_right hw)
    exact sub_nonneg.mp h
  have hd := disjoint_union_right.mpr
    ⟨hp.disjoint_AB.mono_left hw, hp.disjoint_AC.mono_left hw⟩
  have h2 : S ((B ∪ W ∪ C) ∪ Wᶜ) + S ((B ∪ W ∪ C) ∩ Wᶜ) ≤
      S (B ∪ W ∪ C) + S Wᶜ :=
    regionMatrix_vonNeumannEntropy_submodular X hρ _ _
  have hu : B ∪ W ∪ C ∪ Wᶜ = univ := by
    ext x
    simp only [mem_union, mem_compl, mem_univ, iff_true]
    tauto
  have hi : (B ∪ W ∪ C) ∩ Wᶜ = B ∪ C := by
    ext x
    have h : x ∈ W → x ∉ B ∪ C := fun h ↦ disjoint_left.mp hd h
    simp only [mem_union, mem_inter, mem_compl] at h ⊢
    tauto
  have he : A \ W ∪ (B ∪ W) = A ∪ B := by
    ext x
    have h := @hw x
    simp only [mem_union, mem_sdiff]
    tauto
  rw [hu, hi] at h2
  unfold S at h1 h2
  rw [mixedCMI, mixedCMI, stateMutualInformation, he, union_compl]
  linarith only [h1, h2]

private theorem move_one (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (A U : Finset V) {x : V} (hx : x ∈ A) (hx' : x ∉ U) :
    mixedCMI ρ hρ.isHermitian (A \ U) U (Aᶜ \ U) ≤
      stateMutualInformation ρ hρ.isHermitian {x} {x}ᶜ +
        mixedCMI ρ hρ.isHermitian (A \ insert x U) (insert x U) (Aᶜ \ insert x U) := by
  have h := mixedCMI_le_add_of_subset hρ ht (cut_tripartition A U)
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hx, hx'⟩))
  have he : Aᶜ \ insert x U = Aᶜ \ U := by
    ext y
    by_cases hy : y = x
    · simp [hy, hx]
    simp [hy]
  rwa [he, ← union_singleton, ← sdiff_sdiff_left]

/-- A separator may straddle both sides. Its price is additive over its sites.
This estimate is valid for every state. -/
theorem stateMutualInformation_le_sum_add_mixedCMI (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (A U : Finset V) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤
      (∑ x ∈ U, stateMutualInformation ρ hρ.isHermitian {x} {x}ᶜ) +
        mixedCMI ρ hρ.isHermitian (A \ U) U (Aᶜ \ U) := by
  induction U using Finset.induction_on with
  | empty =>
    simp [stateMutualInformation, mixedCMI, regionEntropyOf_empty hρ ht, regionEntropyOf_univ]
  | @insert x U hx ih =>
    rw [sum_insert hx, add_comm (stateMutualInformation _ _ _ _), add_assoc]
    apply ih.trans
    apply add_le_add le_rfl
    by_cases hxA : x ∈ A
    · exact move_one hρ ht A U hxA hx
    have h := move_one hρ ht Aᶜ U (mem_compl.mpr hxA) hx
    rw [compl_compl, mixedCMI_comm, mixedCMI_comm _ _ _ (insert x U)] at h
    exact h

end ManyBody
