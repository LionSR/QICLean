/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.QuadraticAreaLaw
import QICLean.ManyBody.Thermal.Locality
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Additivity for independent pieces of a quantum Hamiltonian

For any two disjoint regions, the mutual information in the Gibbs
state of a sum of disjoint blocks is the sum of the mutual informations
in the separate Gibbs states. Blocks may have arbitrary internal
interactions. The proof uses local expectations and strong subadditivity,
so it does not require a choice of tensor coordinates for the blocks.
-/

@[expose] public section

open Matrix Finset ManyBody.GlobalMarkov
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {A B C P Q : Finset V} {ρ H K : Matrix (Config X) (Config X) ℂ}

/-- Enlarging the second region without touching the first can only
increase the mutual information, also for unnormalized positive matrices. -/
theorem stateMutualInformation_mono_right (hρ : ρ.PosSemidef)
    (hd : Disjoint A C) (hB : B ⊆ C) :
    stateMutualInformation ρ hρ.isHermitian A B ≤ stateMutualInformation ρ hρ.isHermitian A C := by
  let S := regionEntropyOf ρ hρ.isHermitian
  have h : S (A ∪ B ∪ C) + S ((A ∪ B) ∩ C) ≤ S (A ∪ B) + S C :=
    regionMatrix_vonNeumannEntropy_submodular X hρ _ _
  rw [union_assoc, union_eq_right.mpr hB, union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp hd, empty_union, inter_eq_left.mpr hB] at h
  change S A + S B - S (A ∪ B) ≤ S A + S C - S (A ∪ C)
  linarith

/-- Mutual information is monotone in both arguments up to disjointness. -/
theorem stateMutualInformation_mono (hρ : ρ.PosSemidef)
    (hd : Disjoint P Q) (hA : A ⊆ P) (hB : B ⊆ Q) :
    stateMutualInformation ρ hρ.isHermitian A B ≤ stateMutualInformation ρ hρ.isHermitian P Q := by
  refine (stateMutualInformation_mono_right hρ (hd.mono_left hA) hB).trans ?_
  rw [stateMutualInformation_comm _ A, stateMutualInformation_comm _ P]
  exact stateMutualInformation_mono_right hρ hd.symm hA

/-- Chain rule for quantum conditional mutual information. -/
theorem mixedCMI_eq_sub_stateMutualInformation (hpart : IsTripartition A B C)
    (hρ : ρ.IsHermitian) :
    mixedCMI ρ hρ A B C =
      stateMutualInformation ρ hρ A (B ∪ C) - stateMutualInformation ρ hρ A B := by
  rw [mixedCMI, stateMutualInformation, stateMutualInformation, ← union_assoc,
    hpart.union_eq_univ, regionEntropyOf_univ]
  ring

variable [∀ x, Nonempty (X x)]

/-- The marginal on any subset of one independent block is unchanged
by switching off the Hamiltonian of the other block. -/
theorem regionMatrix_gibbsState_add_of_disjoint (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hd : Disjoint P Q) (hs : H ∈ supportedOperators X P) (ht : K ∈ supportedOperators X Q)
    (hA : A ⊆ P) (β : ℝ) :
    regionMatrix (gibbsState β (H + K)) A = regionMatrix (gibbsState β H) A := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun U ↦ ?_
  rw [← trace_place_mul, ← trace_place_mul, trace_mul_comm, trace_mul_comm (place A U)]
  exact trace_gibbsState_add_mul hd hH hK hs ht
    (supportedOperators_mono hA (place_mem_supportedOperators _)) β

private theorem zero_across (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hs : H ∈ supportedOperators X P) (ht : K ∈ supportedOperators X Pᶜ)
    (hA : A ⊆ P) (hB : B ⊆ Pᶜ) (β : ℝ) :
    stateMutualInformation (gibbsState β (H + K))
      (gibbsState_isHermitian β (hH.add hK)) A B = 0 := by
  have hρ := gibbsState_posSemidef β (hH.add hK)
  have hd : Disjoint P Pᶜ := disjoint_compl_right
  refine le_antisymm ((stateMutualInformation_mono hρ hd hA hB).trans ?_)
    (stateMutualInformation_nonneg hρ (gibbsState_trace β (hH.add hK)) (hd.mono hA hB))
  simpa using stateMutualInformation_gibbsState_le_sq (Hc := 0) hs ht (hH.add hK)
    (by simp) β

/-- Any region can cut across both independent blocks. Its entropy is
the sum of the entropies of the two intersections. -/
theorem regionEntropyOf_gibbsState_add_of_disjoint (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hs : H ∈ supportedOperators X P) (ht : K ∈ supportedOperators X Pᶜ)
    (A : Finset V) (β : ℝ) :
    regionEntropyOf (gibbsState β (H + K)) (gibbsState_isHermitian β (hH.add hK)) A =
      regionEntropyOf (gibbsState β H) (gibbsState_isHermitian β hH) (A ∩ P) +
      regionEntropyOf (gibbsState β K) (gibbsState_isHermitian β hK) (A ∩ Pᶜ) := by
  have h := zero_across hH hK hs ht (A := A ∩ P) (B := A ∩ Pᶜ)
    inter_subset_right inter_subset_right β
  rw [stateMutualInformation, ← inter_union_distrib_left, union_compl, inter_univ,
    sub_eq_zero] at h
  refine h.symm.trans (congrArg₂ (· + ·) ?_ ?_)
  · exact vonNeumannEntropy_congr (regionMatrix_gibbsState_add_of_disjoint hH hK
      disjoint_compl_right hs ht inter_subset_right β) _ _
  · have he := regionMatrix_gibbsState_add_of_disjoint hK hH
      disjoint_compl_left ht hs (A := A ∩ Pᶜ) inter_subset_right β
    rw [add_comm K H] at he
    exact vonNeumannEntropy_congr he _ _

private theorem split_blocks (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hs : H ∈ supportedOperators X P) (ht : K ∈ supportedOperators X Pᶜ)
    (A B : Finset V) (β : ℝ) :
    stateMutualInformation (gibbsState β (H + K)) (gibbsState_isHermitian β (hH.add hK)) A B =
      stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH) (A ∩ P) (B ∩ P) +
      stateMutualInformation (gibbsState β K) (gibbsState_isHermitian β hK) (A ∩ Pᶜ) (B ∩ Pᶜ) := by
  simp only [stateMutualInformation, regionEntropyOf_gibbsState_add_of_disjoint hH hK hs ht,
    union_inter_distrib_right]
  ring

/-- The maximally mixed state has zero information across any
two disjoint regions. -/
theorem stateMutualInformation_gibbsState_zero (hAB : Disjoint A B) (β : ℝ) :
    stateMutualInformation (gibbsState β (0 : Matrix (Config X) (Config X) ℂ))
      (gibbsState_isHermitian β isHermitian_zero) A B = 0 := by
  have hB : B ⊆ Aᶜ := fun _ hx ↦ mem_compl.mpr (disjoint_right.mp hAB hx)
  simpa using zero_across (X := X) isHermitian_zero isHermitian_zero (zero_mem _)
    (zero_mem _) (Subset.refl A) hB β

/-- Discarding spectator sites has no effect on the mutual information
of disjoint regions. -/
theorem stateMutualInformation_gibbsState_inter (hH : H.IsHermitian)
    (hs : H ∈ supportedOperators X P) (hAB : Disjoint A B) (β : ℝ) :
    stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH) A B =
      stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH) (A ∩ P) (B ∩ P) := by
  have h := split_blocks hH isHermitian_zero hs (zero_mem _) A B β
  rw [stateMutualInformation_gibbsState_zero
    (hAB.mono inter_subset_left inter_subset_left)] at h
  simpa using h

/-- **Additivity of mutual information for independent quantum blocks.**
The two measured regions may intersect both blocks. -/
theorem stateMutualInformation_gibbsState_add_of_disjoint (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hs : H ∈ supportedOperators X P) (ht : K ∈ supportedOperators X Q) (hd : Disjoint P Q)
    (hAB : Disjoint A B) (β : ℝ) :
    stateMutualInformation (gibbsState β (H + K)) (gibbsState_isHermitian β (hH.add hK)) A B =
      stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH) A B +
      stateMutualInformation (gibbsState β K) (gibbsState_isHermitian β hK) A B := by
  have ht' : K ∈ supportedOperators X Pᶜ :=
    supportedOperators_mono (show Q ⊆ Pᶜ from fun _ hx ↦ mem_compl.mpr (disjoint_right.mp hd hx)) ht
  rw [split_blocks hH hK hs ht', ← stateMutualInformation_gibbsState_inter hH hs hAB,
    ← stateMutualInformation_gibbsState_inter hK ht' hAB]

/-- A Hamiltonian entirely on one side carries no information across
a bipartition in its Gibbs state. -/
theorem stateMutualInformation_gibbsState_eq_zero_of_one_side (hH : H.IsHermitian)
    (hs : H ∈ supportedOperators X A ∨ H ∈ supportedOperators X Aᶜ) (β : ℝ) :
    stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH) A Aᶜ = 0 := by
  rcases hs with hs | hs
  · simpa using zero_across hH isHermitian_zero hs (zero_mem _) (Subset.refl A) (Subset.refl Aᶜ) β
  · simpa using zero_across isHermitian_zero hH (zero_mem _) hs (Subset.refl A) (Subset.refl Aᶜ) β

/-- Missing one measured region suffices, even if the two regions
leave unmeasured sites. -/
theorem stateMutualInformation_gibbsState_eq_zero_of_disjoint (hH : H.IsHermitian)
    (hs : H ∈ supportedOperators X P) (hPB : Disjoint P B) (hAB : Disjoint A B) (β : ℝ) :
    stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH) A B = 0 := by
  rw [stateMutualInformation_comm]
  have hs' : H ∈ supportedOperators X Bᶜ :=
    supportedOperators_mono (show P ⊆ Bᶜ from fun _ hx ↦ mem_compl.mpr (disjoint_left.mp hPB hx)) hs
  have ha : A ⊆ Bᶜ := fun _ hx ↦ mem_compl.mpr (disjoint_left.mp hAB hx)
  simpa using zero_across isHermitian_zero hH (zero_mem _) hs' (Subset.refl B) ha β

namespace Interaction

variable {ι : Type*} {S : ι → Finset V} (Φ : Interaction X S) (hH : ∀ i, (Φ.term i).IsHermitian)
    (hs : Pairwise (fun i j ↦ Disjoint (S i) (S j)))

include hs

private theorem blocks_partial (T : Finset ι) (hAB : Disjoint A B) (β : ℝ) :
    stateMutualInformation (gibbsState β (Φ.partialHamiltonian T)) (gibbsState_isHermitian β
      (LocalInteraction.isHermitian_partialHamiltonian fun i _ ↦ hH i)) A B =
      ∑ i ∈ T, stateMutualInformation (gibbsState β (Φ.term i))
        (gibbsState_isHermitian β (hH i)) A B := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa [LocalInteraction.partialHamiltonian] using
      stateMutualInformation_gibbsState_zero (X := X) hAB β
  | insert i T hi ih =>
    have ht : Φ.partialHamiltonian T ∈ supportedOperators X (S i)ᶜ := by
      refine sum_mem fun j hj ↦ supportedOperators_mono ?_ (Φ.mem j)
      have hij : i ≠ j := by rintro rfl; contradiction
      exact fun _ hx ↦ mem_compl.mpr (disjoint_right.mp (hs hij) hx)
    have he := stateMutualInformation_gibbsState_add_of_disjoint (hH i)
      (LocalInteraction.isHermitian_partialHamiltonian fun j _ ↦ hH j)
      (Φ.mem i) ht disjoint_compl_right hAB β
    rw [ih] at he
    simpa only [LocalInteraction.partialHamiltonian, sum_insert hi] using he

variable [Fintype ι]

/-- A finite collection of independent blocks, with no restriction
on their internal Hamiltonians. -/
theorem stateMutualInformation_gibbsState_sum (hAB : Disjoint A B) (β : ℝ) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hH)) A B =
      ∑ i, stateMutualInformation (gibbsState β (Φ.term i))
        (gibbsState_isHermitian β (hH i)) A B :=
  blocks_partial Φ hH hs univ hAB β

/-- Conditional mutual information also adds over independent blocks,
even when the conditioning region intersects every block. -/
theorem mixedCMI_gibbsState_sum (hpart : IsTripartition A B C) (β : ℝ) :
    mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hH)) A B C =
      ∑ i, mixedCMI (gibbsState β (Φ.term i)) (gibbsState_isHermitian β (hH i)) A B C := by
  simp only [mixedCMI_eq_sub_stateMutualInformation hpart, sum_sub_distrib,
    Φ.stateMutualInformation_gibbsState_sum hH hs hpart.disjoint_AB,
    Φ.stateMutualInformation_gibbsState_sum hH hs
      (disjoint_union_right.mpr ⟨hpart.disjoint_AB, hpart.disjoint_AC⟩)]

end Interaction

end ManyBody
