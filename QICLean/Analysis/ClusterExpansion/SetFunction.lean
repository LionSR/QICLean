/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.ClusterExpansion.Truncation
import QICLean.Analysis.ClusterExpansion.Factorization
import QICLean.Analysis.ClusterExpansion.Percolation

/-!
# Inclusion and exclusion over large clusters for functions of a set of terms

The inclusion--exclusion over the large clusters of the words of an exponential series
(`ClusterExpansion.truncatedExp_eq_sum`) uses only how a quantity depends on the set of terms that
are switched on. This file states it for an arbitrary function `g` of a finite set of terms with
values in an additive commutative group. The part of `g` at a cluster `C` with boundary `B` is
`∑_{D ⊆ C} (-1)^{|D|} g((B ∪ D)ᶜ)`. If `g` vanishes on the sets without a large cluster, then
`g` of all terms is an alternating sum of parts over the nonempty admissible families of large
connected sets, and a bound of each part by the product of the weights of its clusters bounds `g`.

## Main results

* `ClusterExpansion.exists_sum_powerset_eq`: every function of a finite set is a sum over subsets.
* `ClusterExpansion.sum_admissible_setPart_eq_zero`: the inclusion--exclusion identity.
* `ClusterExpansion.norm_le_exp_sum_largeConnected_sub_one`: the resulting bound.
-/

@[expose] public section

open Finset

namespace ClusterExpansion

variable {κ M : Type*} [DecidableEq κ]

omit [DecidableEq κ] in
/-- Every function `g` of a finite set is a sum `g S = ∑_{E ⊆ S} f E` over the subsets, and `f E`
vanishes when `g` vanishes on every subset of `E`. -/
theorem exists_sum_powerset_eq [AddCommGroup M] (g : Finset κ → M) :
    ∃ f : Finset κ → M, (∀ S, g S = ∑ E ∈ S.powerset, f E) ∧
      ∀ E, (∀ D ⊆ E, g D = 0) → f E = 0 := by
  classical
  let f : Finset κ → M := fun S ↦ Finset.strongInductionOn S
    fun S ih ↦ g S - ∑ E ∈ S.ssubsets.attach, ih E.val (mem_ssubsets.mp E.property)
  have hf : ∀ S, f S = g S - ∑ E ∈ S.ssubsets, f E := fun S ↦ by
    rw [← sum_attach S.ssubsets f]
    exact Finset.strongInductionOn_eq _ _
  refine ⟨f, fun S ↦ ?_, fun E ↦ ?_⟩
  · rw [← insert_erase (mem_powerset_self S), sum_insert (notMem_erase _ _), hf S]
    exact (sub_add_cancel _ _).symm
  · induction E using Finset.strongInductionOn with
    | _ E ih =>
      intro h
      rw [hf, h E Subset.rfl, sum_eq_zero fun D hD ↦ ?_, sub_zero]
      have hDE := mem_ssubsets.mp hD
      exact ih D hDE fun D' hD' ↦ h D' (hD'.trans hDE.subset)

variable [Fintype κ]

/-- The part of a function `g` of sets of terms at the cluster `C` with boundary `B`:
`∑_{D ⊆ C} (-1)^{|D|} g((B ∪ D)ᶜ)`. For `g S = e^{-β H_S}` it is `clusterPart`. -/
def setPart [AddCommGroup M] (g : Finset κ → M) (B C : Finset κ) : M :=
  ∑ D ∈ C.powerset, (-1 : ℤ) ^ #D • g (B ∪ D)ᶜ

/-- The part at `C` with boundary `B` collects the sets that contain `C` and avoid `B`. -/
theorem setPart_eq_sum [AddCommGroup M] {g f : Finset κ → M}
    (hf : ∀ S, g S = ∑ E ∈ S.powerset, f E) (B C : Finset κ) :
    setPart g B C = ∑ E, if C ⊆ E ∧ Disjoint E B then f E else 0 := by
  have hg : ∀ D, g (B ∪ D)ᶜ = ∑ E, if Disjoint E B ∧ Disjoint E D then f E else 0 := fun D ↦ by
    rw [hf, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext E
    rw [mem_powerset, mem_filter_univ, ← disjoint_union_right, subset_compl_iff_disjoint_right]
  simp_rw [setPart, hg, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun E _ ↦ ?_
  by_cases hB : Disjoint E B
  · simp only [hB, true_and, and_true, smul_ite, smul_zero]
    have h := congrArg (· • f E) (sum_powerset_neg_one_pow_card_disjoint E C)
    simpa only [sum_smul, ite_smul, zero_smul, one_smul] using h
  · simp [hB]

variable (G : SimpleGraph κ) [DecidableRel G.Adj] {large : Finset κ → Prop}

/-- If largeness passes to larger sets, a subset of a set without large clusters has no large
cluster: each cluster of the subset lies in a cluster of the set. -/
theorem NoLargeCluster.mono (hlarge : ∀ C C', C ⊆ C' → large C → large C') {D E : Finset κ}
    (hE : NoLargeCluster G large E) (hDE : D ⊆ E) : NoLargeCluster G large D := fun C hC hCl ↦ by
  obtain ⟨x⟩ := hC.2.1.nonempty
  obtain ⟨C', hC', hxC'⟩ := exists_isCluster_mem G (hDE (hC.1 x.property))
  exact hE C' hC' (hlarge C C' (subset_of_connected_of_disjoint_boundary G hC.2.1
    ⟨x, mem_inter.mpr ⟨x.property, hxC'⟩⟩ (hC'.2.2.mono_left (hC.1.trans hDE))) hCl)

open Classical in
/-- **Inclusion and exclusion over large clusters.** If `g` vanishes on every set of terms without
a large cluster, and largeness passes to larger sets, then the alternating sum of the parts of `g`
over the admissible families of large connected sets vanishes. The empty family contributes
`g` of all terms. -/
theorem sum_admissible_setPart_eq_zero [AddCommGroup M]
    (hlarge : ∀ C C', C ⊆ C' → large C → large C') {g : Finset κ → M}
    (hg : ∀ D, NoLargeCluster G large D → g D = 0) :
    ∑ U ∈ (largeConnected G large).powerset with IsAdmissible G U,
      (-1 : ℤ) ^ #U • setPart g (U.biUnion (boundary G)) (U.biUnion id) = 0 := by
  obtain ⟨f, hf, hf0⟩ := exists_sum_powerset_eq g
  simp_rw [setPart_eq_sum hf, smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun E _ ↦ ?_
  have h := congrArg (· • f E) (ite_noLargeCluster_eq_sum G large E)
  simp only [sum_smul, ite_smul, zero_smul, one_smul] at h
  simp only [smul_ite, smul_zero]
  rw [← h]
  split_ifs with hE
  · exact hf0 E fun D hD ↦ hg D (hE.mono G hlarge hD)
  · rfl

open Classical in
/-- **The sum of the parts over nonempty families.** If the part of every nonempty admissible family
`U` of large connected sets is at most `K ∏_{C ∈ U} f C` in norm, with nonnegative weights `f`,
then their sum is at most `K (exp(∑_C f C) - 1)`, with `C` over the large connected sets. -/
theorem norm_sum_nonempty_admissible_le [SeminormedAddCommGroup M] {F : Finset (Finset κ) → M}
    {K : ℝ} (hK : 0 ≤ K) {f : Finset κ → ℝ} (hf : ∀ C, 0 ≤ f C)
    (hF : ∀ U ⊆ largeConnected G large, IsAdmissible G U → ‖F U‖ ≤ K * ∏ C ∈ U, f C) :
    ‖∑ U ∈ (largeConnected G large).powerset with IsAdmissible G U ∧ U.Nonempty, F U‖ ≤
      K * (Real.exp (∑ C ∈ largeConnected G large, f C) - 1) := by
  calc _ ≤ ∑ U ∈ (largeConnected G large).powerset with IsAdmissible G U ∧ U.Nonempty,
        K * ∏ C ∈ U, f C := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun U hU ↦ ?_)
        obtain ⟨hU, hadm, -⟩ := mem_filter.mp hU
        exact hF U (mem_powerset.mp hU) hadm
    _ ≤ ∑ U ∈ (largeConnected G large).powerset.erase ∅, K * ∏ C ∈ U, f C := by
        refine sum_le_sum_of_subset_of_nonneg (fun U hU ↦ ?_) fun U _ _ ↦
          mul_nonneg hK (prod_nonneg fun C _ ↦ hf C)
        obtain ⟨hU, -, hne⟩ := mem_filter.mp hU
        exact mem_erase.mpr ⟨hne.ne_empty, hU⟩
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_nonempty_powerset_prod_le_exp fun C _ ↦ hf C) hK

/-- **The bound by large clusters.** Let `g` vanish on every set of terms without a large cluster,
let largeness pass to larger sets, and let the part of `g` at the union of every admissible family
`U` of large connected sets be at most `K ∏_{C ∈ U} f C`, with nonnegative weights `f`. Then
`‖g univ‖ ≤ K (exp(∑_C f C) - 1)`, with `C` over the large connected sets of terms. -/
theorem norm_le_exp_sum_largeConnected_sub_one [SeminormedAddCommGroup M]
    (hlarge : ∀ C C', C ⊆ C' → large C → large C') {g : Finset κ → M}
    (hg : ∀ D, NoLargeCluster G large D → g D = 0) {K : ℝ} (hK : 0 ≤ K)
    {f : Finset κ → ℝ} (hf : ∀ C, 0 ≤ f C)
    (hpart : ∀ U ⊆ largeConnected G large, IsAdmissible G U →
      ‖setPart g (U.biUnion (boundary G)) (U.biUnion id)‖ ≤ K * ∏ C ∈ U, f C) :
    ‖g univ‖ ≤ K * (Real.exp (∑ C ∈ largeConnected G large, f C) - 1) := by
  classical
  have h := sum_admissible_setPart_eq_zero G hlarge hg
  rw [← sum_filter_add_sum_filter_not _ (fun U : Finset (Finset κ) ↦ U.Nonempty), filter_filter,
    filter_filter] at h
  have hempty : {U ∈ (largeConnected G large).powerset | IsAdmissible G U ∧ ¬U.Nonempty} =
      {∅} := by
    ext U
    simp only [mem_filter, mem_powerset, mem_singleton, not_nonempty_iff_eq_empty]
    exact ⟨fun h ↦ h.2.2, by rintro rfl; exact ⟨empty_subset _, by simp [IsAdmissible], rfl⟩⟩
  have h0 : setPart g ∅ ∅ = g univ := by simp [setPart]
  rw [hempty, sum_singleton, card_empty, pow_zero, one_smul, biUnion_empty, biUnion_empty, h0,
    add_comm, add_eq_zero_iff_eq_neg] at h
  rw [h, norm_neg]
  refine norm_sum_nonempty_admissible_le G hK hf fun U hU hadm ↦ ?_
  rcases neg_one_pow_eq_or ℤ #U with hs | hs <;>
    simpa only [hs, neg_smul, one_smul, norm_neg] using hpart U hU hadm

end ClusterExpansion
