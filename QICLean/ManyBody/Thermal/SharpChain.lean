/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.IsingMatching
public import QICLean.ManyBody.Sites.Lattice.BoxCrossing

/-!
# Sharpness of the range and temperature powers in the thermal area law

At range `r`, a single boundary edge of a binary chain can carry `r`
independent bonds. Consequently no uniform quadratic area coefficient
can be smaller than `r/2` at site budget one, even asymptotically at
high temperature.
-/

@[expose] public section

open Finset ManyBody.GlobalMarkov Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace ManyBody.Ising

/-- A commuting two-body Hamiltonian on a chain with one boundary edge
and `r` times the single-bond mutual information, exactly at every
temperature. Each incident strength is at most `|J|`. -/
theorem exists_sharp_chain (r : ℕ) (hr : 0 < r) (J : ℝ) :
    ∃ (l u : Fin 1 → ℤ) (A : Finset (integerBox l u))
      (S : Fin r → Finset (integerBox l u)) (Φ : Interaction (fun _ ↦ Bool) S)
      (hh : ∀ i, (Φ.term i).IsHermitian),
      (edgeBoundary (integerBoxGraph l u) A).card = 1 ∧
      (∀ i, (S i).card = 2) ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r) ∧
      (∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ |J|) ∧
      (∀ β, stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ =
        r * Real.isingInformation (β * J)) ∧
      Tendsto (fun β ↦ stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ / β ^ 2)
        (𝓝[≠] 0) (𝓝 (r * J ^ 2 / 2)) := by
  obtain ⟨l, u, A, p, q, he, hp, hq, hd, hs⟩ := integerBoxGraph.exists_cut_matching r hr
  let S (i : Fin r) : Finset (integerBox l u) := {p i, q i}
  have hc : crossingTerms S A = univ := eq_univ_of_forall fun i ↦
    mem_crossingTerms.mpr ⟨⟨p i, by simp [S], hp i⟩, ⟨q i, by simp [S], hq i⟩⟩
  refine ⟨l, u, A, S, interaction p q (fun _ ↦ J), fun _ ↦ bond_isHermitian _ _ _,
    he, ?_, hs, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [S, ne_of_mem_of_not_mem (hp i) (hq i)]
  · intro i x hx y hy
    simp only [S, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · exact (hd i).le
    · rw [l1Dist_comm]
      exact (hd i).le
    simp
  · intro x
    simp only [interaction, norm_bond, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) (Nat.cast_le_one.mpr (card_le_one.mpr ?_))
    intro i hi j hj
    by_contra h
    exact disjoint_left.mp (hs h) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · intro β
    rw [stateMutualInformation_matching p q _ hs, hc]
    simp
  unfold S at hc
  simpa only [hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    tendsto_stateMutualInformation_matching p q (fun _ ↦ J) hs A

/-- **Necessary coefficient in a uniform high-temperature area law.**
It suffices to assume the bound for disjoint two-site terms at a single
edge of a binary chain and only for sufficiently small nonzero `β`. -/
theorem half_range_le_of_quadratic_area_law (r : ℕ) (hr : 0 < r) (c : ℝ)
    (h : ∀ (l u : Fin 1 → ℤ) (A : Finset (integerBox l u))
      (S : Fin r → Finset (integerBox l u)) (Φ : Interaction (fun _ ↦ Bool) S)
      (hh : ∀ i, (Φ.term i).IsHermitian),
      (edgeBoundary (integerBoxGraph l u) A).card = 1 →
      (∀ i, (S i).card = 2) → Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r) →
      (∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ 1) →
      ∀ᶠ β : ℝ in 𝓝[≠] 0, stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤ c * β ^ 2) :
    (r : ℝ) / 2 ≤ c := by
  obtain ⟨l, u, A, S, Φ, hh, he, hk, hs, hd, hJ, -, ht⟩ := exists_sharp_chain r hr 1
  rw [abs_one] at hJ
  rw [one_pow, mul_one] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, h l u A S Φ hh he hk hs hd hJ] with β hβ hb
  change β ≠ 0 at hβ
  exact (div_le_iff₀ (by positivity)).mpr hb

end ManyBody.Ising
