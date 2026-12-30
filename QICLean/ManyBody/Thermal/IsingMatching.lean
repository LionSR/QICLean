/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.IsingPairs

/-!
# Exact thermal area law for a matching of Ising bonds

The information and its first two high-temperature coefficients are
additive over the crossing bonds. The conditioning region removes every
bond except those joining the end regions directly.
-/

@[expose] public section

open Finset ManyBody.GlobalMarkov Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace ManyBody.Ising

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {A B C : Finset V} (p q : ι → V) (J : ι → ℝ)
local notation "Spins" => (fun _ : V ↦ Bool)
local notation "S" => (fun i ↦ ({p i, q i} : Finset V))

/-- An indexed family of two-site Ising bonds, with inhomogeneous signed couplings. -/
noncomputable def interaction : Interaction Spins S where
  term i := bond (p i) (q i) (J i)
  mem i := bond_mem (p i) (q i) (J i)

/-- The Hamiltonian of the Ising interaction is Hermitian. -/
theorem hamiltonian_isHermitian : (interaction p q J).hamiltonian.IsHermitian :=
  LocalInteraction.isHermitian_hamiltonian fun _ ↦ bond_isHermitian _ _ _

omit [Fintype V] in
private theorem crossing {i : ι} (h : i ∈ crossingTerms S A) :
    (p i ∈ A ∧ q i ∉ A) ∨ (q i ∈ A ∧ p i ∉ A) := by
  simp only [mem_crossingTerms, exists_mem_insert, mem_singleton, exists_eq_left] at h
  tauto

private theorem bond_across {i : ι} (h : i ∈ crossingTerms S A) (β : ℝ) :
    stateMutualInformation (gibbsState β ((interaction p q J).term i))
      (gibbsState_isHermitian β (bond_isHermitian _ _ _)) A Aᶜ =
      Real.isingInformation (β * J i) := by
  rcases crossing p q h with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · exact stateMutualInformation_bond hp hq _ _
  rw [stateMutualInformation_comm]
  simpa only [compl_compl, interaction] using
    stateMutualInformation_bond (mem_compl.mpr hp) (by simpa using hq : q i ∉ Aᶜ) (J i) β

variable (hs : Pairwise (fun i j ↦ Disjoint ({p i, q i} : Finset V) {p j, q j}))
include hs

/-- **Exact mutual information of a matching.** Only the bonds crossing the cut
contribute, at every temperature. -/
theorem stateMutualInformation_matching (A : Finset V) (β : ℝ) :
    stateMutualInformation (gibbsState β (interaction p q J).hamiltonian)
      (gibbsState_isHermitian β (hamiltonian_isHermitian p q J)) A Aᶜ =
      ∑ i ∈ crossingTerms S A, Real.isingInformation (β * J i) := by
  rw [(interaction p q J).stateMutualInformation_gibbsState_eq_sum_crossing
    (fun _ ↦ bond_isHermitian _ _ _) hs]
  exact sum_congr rfl fun _ hi ↦ bond_across p q J hi β

/-- The information conditioned on `B` is exactly the contribution from bonds
running directly from `A` to `C`. -/
theorem mixedCMI_matching [DecidableEq ι] (hpart : IsTripartition A B C) (β : ℝ) :
    mixedCMI (gibbsState β (interaction p q J).hamiltonian)
      (gibbsState_isHermitian β (hamiltonian_isHermitian p q J)) A B C =
      ∑ i ∈ crossingTerms S A ∩ crossingTerms S C, Real.isingInformation (β * J i) := by
  rw [(interaction p q J).mixedCMI_gibbsState_eq_sum_crossing
    (fun _ ↦ bond_isHermitian _ _ _) hs hpart]
  refine sum_congr rfl fun i hi ↦ ?_
  obtain ⟨ha, hc⟩ := mem_inter.mp hi
  have hd : Disjoint (S i) B := by
    have ha' := crossing p q ha
    have hc' := crossing p q hc
    have hab := disjoint_left.mp hpart.disjoint_AB
    have hcb := disjoint_left.mp hpart.disjoint_BC.symm
    have hac := disjoint_left.mp hpart.disjoint_AC
    rw [disjoint_left]
    simp only [mem_insert, mem_singleton]
    grind
  rw [mixedCMI_eq_sub_stateMutualInformation hpart, hpart.union_eq_compl_left,
    stateMutualInformation_gibbsState_eq_zero_of_disjoint
      (H := (interaction p q J).term i) (bond_isHermitian _ _ _)
      ((interaction p q J).mem i) hd hpart.disjoint_AB, sub_zero]
  exact bond_across p q J ha β

/-- **Sharpness of the sum-of-squares bound.** The leading coefficient depends
on each strength separately, also for couplings of opposite signs. -/
theorem tendsto_stateMutualInformation_matching (A : Finset V) :
    Tendsto (fun β ↦ stateMutualInformation (gibbsState β (interaction p q J).hamiltonian)
      (gibbsState_isHermitian β (hamiltonian_isHermitian p q J)) A Aᶜ / β ^ 2)
      (𝓝[≠] 0) (𝓝 ((∑ i ∈ crossingTerms S A, J i ^ 2) / 2)) := by
  simp only [stateMutualInformation_matching p q J hs, sum_div]
  exact tendsto_finsetSum _ fun i _ ↦ Real.tendsto_isingInformation_div_sq (J i)

/-- The first correction to the area estimate is a sum of fourth powers. -/
theorem tendsto_stateMutualInformation_matching_deficit (A : Finset V) :
    Tendsto (fun β ↦ (β ^ 2 / 2 * (∑ i ∈ crossingTerms S A, J i ^ 2) -
      stateMutualInformation (gibbsState β (interaction p q J).hamiltonian)
        (gibbsState_isHermitian β (hamiltonian_isHermitian p q J)) A Aᶜ) / β ^ 4)
      (𝓝[≠] 0) (𝓝 ((∑ i ∈ crossingTerms S A, J i ^ 4) / 4)) := by
  simp only [stateMutualInformation_matching p q J hs, mul_sum, ← sum_sub_distrib, sum_div]
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  simpa only [mul_pow, div_mul_eq_mul_div] using Real.tendsto_isingInformation_deficit_div_fourth
    (J i)

end ManyBody.Ising
