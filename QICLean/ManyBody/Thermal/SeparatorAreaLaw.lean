/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.SeparatorCost
public import QICLean.ManyBody.Sites.Lattice.CutSeparator

/-!
# Half the squared bond budget per separator site

All temperatures are allowed for commuting terms. Without commutation
the same coefficient bounds the leading term as `β → 0`. The result
uses only the part of the site budget that connects different sites.
-/

@[expose] public section

open Finset Matrix Filter Topology ManyBody.GlobalMarkov SimpleGraph
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.Interaction

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι]
    {S : ι → Finset V} (Φ : Interaction X S) (hh : ∀ i, (Φ.term i).IsHermitian)
    {A B C : Finset V}
    {J : ℝ} (hJ : ∀ x, Φ.bondStrength x ≤ J)
    {G : SimpleGraph V} {r : ℕ} (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, G.edist x y ≤ r)
    {k : ℕ} (hsep : ∃ U : Finset V, IsGraphSeparated G (A \ U) (Aᶜ \ U) r ∧ U.card ≤ k)
    (hc : Pairwise fun i j ↦ Commute (Φ.term i) (Φ.term j))

include hh hJ hd

include hsep in
/-- For any graph and every separator size bound there is a single
decomposition valid at all temperatures. -/
theorem exists_separator_area_bound :
    ∃ L R : Matrix (Config X) (Config X) ℂ, Φ.hamiltonian = L + R ∧
      ∀ β : ℝ, stateMutualInformation (gibbsState β Φ.hamiltonian)
          (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤
        k * (β * J) ^ 2 / 2 + commutatorCost β L R := by
  obtain ⟨U, hU, hk⟩ := hsep
  have hs := fun i ↦ hU.support_split (hd i)
  let L := Φ.partialHamiltonian (univ.filter fun i ↦ S i ⊆ A \ U ∪ U)
  refine ⟨L, Φ.hamiltonian - L, (add_sub_cancel _ _).symm, fun β ↦ ?_⟩
  refine (Φ.stateMutualInformation_le_separatorCost_add_commutatorCost hh hs β).trans
    (add_le_add ?_ le_rfl)
  have ht := (Φ.separatorCost_le (U := U) fun x _ ↦ hJ x).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg J))
      (by norm_num))
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg β)).trans_eq (by ring)

include hsep in
/-- Thermal susceptibility across a cut is bounded by the size of any separator. -/
theorem jointFluctuation_le_of_separator :
    ((jointFluctuation A Aᶜ Φ.hamiltonian) ^ 2).trace.re / (2 * Fintype.card (Config X)) ≤
      k * J ^ 2 / 2 := by
  obtain ⟨U, hU, hk⟩ := hsep
  refine (Φ.jointFluctuation_le_separatorCost hh (fun i ↦ hU.support_split (hd i))).trans
    ((Φ.separatorCost_le fun x _ ↦ hJ x).trans ?_)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg J)) (by norm_num)

include hsep hc in
/-- The all-temperature result for commuting interactions. -/
theorem stateMutualInformation_le_of_separator (β : ℝ) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤ k * (β * J) ^ 2 / 2 := by
  obtain ⟨U, hU, hk⟩ := hsep
  refine (Φ.stateMutualInformation_le_separatorCost hh
    (fun i ↦ hU.support_split (hd i)) hc β).trans ?_
  have ht := (Φ.separatorCost_le (U := U) fun x _ ↦ hJ x).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg J))
      (by norm_num))
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg β)).trans_eq (by ring)

variable (P : Finset V → ℕ)
    (hp : ∀ D, ∃ U : Finset V, IsGraphSeparated G (D \ U) (Dᶜ \ U) r ∧ U.card ≤ P D)
    (hpart : IsTripartition A B C)
include hp hpart

include hc in
/-- The smaller separator at either end suffices. -/
theorem mixedCMI_le_of_separator (β : ℝ) :
    mixedCMI (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β
      (Φ.isHermitian_hamiltonian hh)) A B C ≤ (min (P A) (P C) : ℕ) * (β * J) ^ 2 / 2 := by
  have ht := gibbsState_trace β (Φ.isHermitian_hamiltonian hh)
  have hρ := gibbsState_posSemidef β (Φ.isHermitian_hamiltonian hh)
  rcases le_total (P A) (P C) with h | h
  · rw [min_eq_left h]
    exact (mixedCMI_le_stateMutualInformation hρ ht hpart).trans
      (Φ.stateMutualInformation_le_of_separator hh hJ hd (hp A) hc β)
  rw [min_eq_right h, mixedCMI_comm]
  exact (mixedCMI_le_stateMutualInformation hρ ht hpart.swap).trans
    (Φ.stateMutualInformation_le_of_separator hh hJ hd (hp C) hc β)

/-- The same coefficient works in the high-temperature limit without commutation. -/
theorem jointFluctuation_tripartition_le_of_separator :
    ((jointFluctuation (A ∪ B) (B ∪ C) Φ.hamiltonian) ^ 2).trace.re /
      (2 * Fintype.card (Config X)) ≤ (min (P A) (P C) : ℕ) * J ^ 2 / 2 := by
  have hH := Φ.isHermitian_hamiltonian hh
  have ht := tendsto_gibbsState_mixedCMI_div_sq hpart hH
  rcases le_total (P A) (P C) with h | h
  · rw [min_eq_left h]
    refine le_trans (le_of_tendsto_of_tendsto' ht
      (tendsto_stateMutualInformation_div_sq hH A) fun β ↦ ?_)
      (Φ.jointFluctuation_le_of_separator hh hJ hd (hp A))
    exact div_le_div_of_nonneg_right (mixedCMI_le_stateMutualInformation
      (gibbsState_posSemidef β hH) (gibbsState_trace β hH) hpart) (sq_nonneg β)
  rw [min_eq_right h]
  refine le_trans (le_of_tendsto_of_tendsto' ht
    (tendsto_stateMutualInformation_div_sq hH C) fun β ↦ ?_)
    (Φ.jointFluctuation_le_of_separator hh hJ hd (hp C))
  rw [mixedCMI_comm]
  exact div_le_div_of_nonneg_right (mixedCMI_le_stateMutualInformation
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH) hpart.swap) (sq_nonneg β)

end General

section Box

variable {D : ℕ} {a b : Fin D → ℤ} {X : integerBox a b → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι]
    {S : ι → Finset (integerBox a b)} (Φ : Interaction X S) (hh : ∀ i, (Φ.term i).IsHermitian)
    {J : ℝ} (hJ : ∀ x, Φ.bondStrength x ≤ J) {r : ℕ}
    (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r)
    (hc : Pairwise fun i j ↦ Commute (Φ.term i) (Φ.term j))
    {A B C : Finset (integerBox a b)}

include hh hJ hd

/-- Half the squared coupling budget per range layer of the open box.
The conclusion controls the quadratic coefficient without commutation. -/
theorem jointFluctuation_le_box (A : Finset (integerBox a b)) :
    ((jointFluctuation A Aᶜ Φ.hamiltonian) ^ 2).trace.re / (2 * Fintype.card (Config X)) ≤
      (r * (edgeBoundary (integerBoxGraph a b) A).card : ℕ) * J ^ 2 / 2 :=
  Φ.jointFluctuation_le_of_separator hh hJ (fun i x hx y hy ↦ by
    rw [integerBoxGraph.edist, Nat.cast_le]
    exact hd i x hx y hy)
    (integerBoxGraph.exists_cut_separator A r)

include hc

/-- **Sharp quadratic area law** for commuting interactions on an open box. -/
theorem stateMutualInformation_le_box_of_commute (A : Finset (integerBox a b)) (β : ℝ) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤
      (r * (edgeBoundary (integerBoxGraph a b) A).card : ℕ) * (β * J) ^ 2 / 2 :=
  Φ.stateMutualInformation_le_of_separator hh hJ (fun i x hx y hy ↦ by
    rw [integerBoxGraph.edist, Nat.cast_le]
    exact hd i x hx y hy)
    (integerBoxGraph.exists_cut_separator A r) hc β

/-- Conditional version using the cheaper end boundary. -/
theorem mixedCMI_le_box_of_commute (hp : IsTripartition A B C) (β : ℝ) :
    mixedCMI (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A B C ≤
      (r * min (edgeBoundary (integerBoxGraph a b) A).card
        (edgeBoundary (integerBoxGraph a b) C).card : ℕ) * (β * J) ^ 2 / 2 := by
  rw [← Nat.mul_min_mul_left]
  exact Φ.mixedCMI_le_of_separator hh hJ (fun i x hx y hy ↦ by
    rw [integerBoxGraph.edist, Nat.cast_le]
    exact hd i x hx y hy) hc
    (fun D ↦ r * (edgeBoundary (integerBoxGraph a b) D).card)
    (fun D ↦ integerBoxGraph.exists_cut_separator D r) hp β

end Box

section Circulant

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι]
    {S : ι → Finset V} (Φ : Interaction X S) (hh : ∀ i, (Φ.term i).IsHermitian)
    {J : ℝ} (hJ : ∀ x, Φ.bondStrength x ≤ J) {r : ℕ} (T : Set V)
    (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, (circulantGraph T).edist x y ≤ r)
    (hc : Pairwise fun i j ↦ Commute (Φ.term i) (Φ.term j))
    {A B C : Finset V}

include hh hJ hd

/-- Half the squared coupling budget per range layer of the Cayley graph.
The conclusion controls the quadratic coefficient without commutation. -/
theorem jointFluctuation_le_circulant (A : Finset V) :
    ((jointFluctuation A Aᶜ Φ.hamiltonian) ^ 2).trace.re / (2 * Fintype.card (Config X)) ≤
      (r * (edgeBoundary (circulantGraph T) A).card : ℕ) * J ^ 2 / 2 :=
  Φ.jointFluctuation_le_of_separator hh hJ hd
    (exists_cut_separator_circulant T A r)

include hc

/-- **Sharp quadratic area law** for commuting interactions on a finite abelian Cayley graph. -/
theorem stateMutualInformation_le_circulant_of_commute (A : Finset V) (β : ℝ) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤
      (r * (edgeBoundary (circulantGraph T) A).card : ℕ) * (β * J) ^ 2 / 2 :=
  Φ.stateMutualInformation_le_of_separator hh hJ hd
    (exists_cut_separator_circulant T A r) hc β

/-- Conditional version using the cheaper end boundary. -/
theorem mixedCMI_le_circulant_of_commute (hp : IsTripartition A B C) (β : ℝ) :
    mixedCMI (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A B C ≤
      (r * min (edgeBoundary (circulantGraph T) A).card
        (edgeBoundary (circulantGraph T) C).card : ℕ) * (β * J) ^ 2 / 2 := by
  rw [← Nat.mul_min_mul_left]
  exact Φ.mixedCMI_le_of_separator hh hJ hd hc
    (fun D ↦ r * (edgeBoundary (circulantGraph T) D).card)
    (fun D ↦ exists_cut_separator_circulant T D r) hp β

end Circulant

end ManyBody.Interaction
