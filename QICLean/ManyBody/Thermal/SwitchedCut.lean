/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.Separator
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity
import Mathlib.Data.Finset.SymmDiff

/-!
# Moving a separator through a cut

Changing the side of each site in `U` leaves both interior regions
unchanged. Their conditional mutual information is a lower bound
on the mutual information across the new cut, even after retaining
the correlations internal to the separator.
-/

@[expose] public section

open Finset Matrix ManyBody.GlobalMarkov
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator symmDiff

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {ρ : Matrix (Config X) (Config X) ℂ}

/-- **Two pieces of a cut's information.** The unconditional information
inside the separator and the conditional information between the two
interiors fit simultaneously into the mutual information of the cut. -/
theorem mixedCMI_add_inter_le_cut (hρ : ρ.PosSemidef) (A U : Finset V) :
    mixedCMI ρ hρ.isHermitian (A \ U) U (Aᶜ \ U) +
      stateMutualInformation ρ hρ.isHermitian (A ∩ U) (Aᶜ ∩ U) ≤
        stateMutualInformation ρ hρ.isHermitian A Aᶜ := by
  let S := regionEntropyOf ρ hρ.isHermitian
  have h₁ : S (A ∪ U) + S (A ∩ U) ≤ S A + S U :=
    regionMatrix_vonNeumannEntropy_submodular X hρ A U
  have h₂ : S (Aᶜ ∪ U) + S (Aᶜ ∩ U) ≤ S Aᶜ + S U :=
    regionMatrix_vonNeumannEntropy_submodular X hρ Aᶜ U
  have hu : A ∩ U ∪ Aᶜ ∩ U = U := by rw [← union_inter_distrib_right, union_compl, univ_inter]
  rw [mixedCMI, stateMutualInformation, stateMutualInformation, hu, union_compl,
    regionEntropyOf_univ, sdiff_union_self_eq_union, union_comm U, sdiff_union_self_eq_union]
  unfold S at h₁ h₂
  linarith only [h₁, h₂]

/-- Changing the sides of all sites of `U` costs at most their
single-site information, less the correlations internal to `U`
between its two sides. The statement holds for arbitrary states. -/
theorem stateMutualInformation_add_inter_le_symmDiff (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (A U : Finset V) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ +
      stateMutualInformation ρ hρ.isHermitian (A ∩ U) (Aᶜ ∩ U) ≤
      (∑ x ∈ U, stateMutualInformation ρ hρ.isHermitian {x} {x}ᶜ) +
        stateMutualInformation ρ hρ.isHermitian (A ∆ U) (A ∆ U)ᶜ := by
  have h := mixedCMI_add_inter_le_cut hρ (A ∆ U) U
  have hl : (A ∆ U) \ U = A \ U := by
    ext x; simp only [mem_symmDiff, mem_sdiff]; tauto
  have hr : (A ∆ U)ᶜ \ U = Aᶜ \ U := by
    ext x; simp only [mem_symmDiff, mem_sdiff, mem_compl]; tauto
  have hi : (A ∆ U) ∩ U = Aᶜ ∩ U := by
    ext x; simp only [mem_symmDiff, mem_inter, mem_compl]; tauto
  have hj : (A ∆ U)ᶜ ∩ U = A ∩ U := by
    ext x; simp only [mem_symmDiff, mem_inter, mem_compl]; tauto
  rw [hl, hr, hi, hj, stateMutualInformation_comm] at h
  linarith only [h, stateMutualInformation_le_sum_add_mixedCMI hρ ht A U]

/-- A convenient one-sided comparison of the two cuts. -/
theorem stateMutualInformation_le_symmDiff (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (A U : Finset V) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤
      (∑ x ∈ U, stateMutualInformation ρ hρ.isHermitian {x} {x}ᶜ) +
        stateMutualInformation ρ hρ.isHermitian (A ∆ U) (A ∆ U)ᶜ :=
  (le_add_of_nonneg_right (stateMutualInformation_nonneg hρ ht
    (disjoint_compl_right.mono inter_subset_left inter_subset_left))).trans
      (stateMutualInformation_add_inter_le_symmDiff hρ ht A U)

/-- Every cut separating the two ends dominates the conditional
information, regardless of where it divides the conditioning sites. -/
theorem mixedCMI_le_separating_cut (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    {A B C D : Finset V} (hp : IsTripartition A B C) (ha : A ⊆ D) (hc : C ⊆ Dᶜ) :
    mixedCMI ρ hρ.isHermitian A B C ≤ stateMutualInformation ρ hρ.isHermitian D Dᶜ := by
  have h := mixedCMI_add_inter_le_cut hρ D B
  have aux {L M R T : Finset V} (hr : IsTripartition L M R)
      (hl : L ⊆ T) (hh : R ⊆ Tᶜ) : T \ M = L := by
    ext x
    have hu : x ∈ L ∪ M ∪ R := hr.union_eq_univ ▸ mem_univ _
    have hx := @hl x
    have hy := @hh x
    have hz : x ∈ L → x ∉ M := fun h ↦ disjoint_left.mp hr.disjoint_AB h
    simp only [mem_compl, mem_sdiff, mem_union] at hu hy ⊢
    tauto
  rw [aux hp ha hc, aux hp.swap hc (by simpa)] at h
  exact (le_add_of_nonneg_right (stateMutualInformation_nonneg hρ ht
    (disjoint_compl_right.mono inter_subset_left inter_subset_left))).trans h

/-- Only moves outside the buffer require a single-site comparison. -/
theorem mixedCMI_le_symmDiff (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    {A B C D : Finset V} (hp : IsTripartition A B C) (ha : A ⊆ D) (hc : C ⊆ Dᶜ)
    (T : Finset V) :
    mixedCMI ρ hρ.isHermitian A B C ≤
      (∑ x ∈ T, if x ∈ B then 0 else stateMutualInformation ρ hρ.isHermitian {x} {x}ᶜ) +
        stateMutualInformation ρ hρ.isHermitian (D ∆ T) (D ∆ T)ᶜ := by
  have hl : A ⊆ D ∆ (T ∩ B) := by
    intro x hx
    exact mem_symmDiff.mpr (.inl ⟨ha hx, fun h ↦ disjoint_left.mp hp.disjoint_AB hx
      (mem_inter.mp h).2⟩)
  have hr : C ⊆ (D ∆ (T ∩ B))ᶜ := by
    intro x hx
    have hd := mem_compl.mp (hc hx)
    have hb := disjoint_left.mp hp.disjoint_BC.symm hx
    simp [hd, hb]
  refine (mixedCMI_le_separating_cut hρ ht hp hl hr).trans ?_
  have he : D ∆ (T ∩ B) ∆ (T \ B) = D ∆ T := by
    ext x
    simp only [mem_symmDiff, mem_inter, mem_sdiff]
    tauto
  have h := stateMutualInformation_le_symmDiff hρ ht (D ∆ (T ∩ B)) (T \ B)
  rw [he, show T \ B = T.filter (fun x ↦ x ∉ B) by ext; simp, sum_filter] at h
  simpa only [ite_not] using h

end ManyBody
