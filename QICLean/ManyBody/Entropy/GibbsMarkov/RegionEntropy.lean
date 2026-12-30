/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# Entropy of the full region and strong subadditivity for mixed states
-/

@[expose] public section

open ManyBody.GlobalMarkov
open scoped ComplexOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ρ : Matrix (Config X) (Config X) ℂ}

/-- The entropy of the region of all sites is the entropy of the state. -/
theorem regionEntropyOf_univ (hρ : ρ.IsHermitian) :
    regionEntropyOf ρ hρ Finset.univ = vonNeumannEntropy ρ hρ := by
  have : IsEmpty {v : V // v ∉ (Finset.univ : Finset V)} :=
    ⟨fun v ↦ v.property (Finset.mem_univ v.val)⟩
  let e := (Equiv.prodUnique (RegionConfig X Finset.univ)
    (ComplConfig X Finset.univ)).symm.trans (cutEquiv X Finset.univ).symm
  have h : regionMatrix ρ Finset.univ = ρ.submatrix e e := by
    ext a b
    rw [regionMatrix_apply, Fintype.sum_unique]
    rfl
  exact (vonNeumannEntropy_congr h _ (hρ.submatrix e)).trans
    (vonNeumannEntropy_submatrix_equiv _ _ hρ)

namespace GlobalMarkov

/-- Mixed-state conditional mutual information is nonnegative.
No normalization of the positive matrix is needed. -/
theorem mixedCMI_nonneg {A B C : Finset V} (hpart : IsTripartition A B C)
    (hρ : ρ.PosSemidef) : 0 ≤ mixedCMI ρ hρ.isHermitian A B C := by
  have hu : A ∪ B ∪ (B ∪ C) = Finset.univ := by
    rw [← Finset.union_assoc, Finset.union_assoc A B B, Finset.union_self,
      hpart.union_eq_univ]
  have hi : (A ∪ B) ∩ (B ∪ C) = B := by
    ext x
    have hx : x ∈ A → x ∉ C := fun h ↦ Finset.disjoint_left.mp hpart.disjoint_AC h
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  let S := regionEntropyOf ρ hρ.isHermitian
  have hs : S (A ∪ B ∪ (B ∪ C)) + S ((A ∪ B) ∩ (B ∪ C)) ≤ S (A ∪ B) + S (B ∪ C) :=
    regionMatrix_vonNeumannEntropy_submodular X hρ _ _
  unfold S at hs
  rw [hu, hi, regionEntropyOf_univ] at hs
  rw [mixedCMI, sub_nonneg, le_sub_iff_add_le]
  exact hs

end GlobalMarkov
end ManyBody
