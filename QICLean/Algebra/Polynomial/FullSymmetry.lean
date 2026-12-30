/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Full symmetry from a long cycle, a derangement and a transposition

Adapted from the indicated modules of OpenAI, `openai/math`,
`OAI.Analysis.Quantum.DimensionTen` at commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a` (Apache 2.0).
The two-point argument from `ModularPermutations` works in any degree.
A fixed-point-free element supplies transitivity directly, so there
is no need to prove irreducibility using a third prime.
-/

@[expose] public section

open Equiv MulAction

namespace Equiv.Perm

/-- A cycle moving every point but one, a derangement and a swap
generate the full symmetric group. -/
theorem eq_top_of_cycle_derangement_swap {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (Perm α)) {σ δ τ : Perm α} (hσ : σ ∈ H) (hc : σ.IsCycle)
    (hs : σ.supportFinset.card + 1 = Fintype.card α)
    (hδ : δ ∈ H) (hd : ∀ x, δ x ≠ x) (hτ : τ ∈ H) (ht : τ.IsSwap) : H = ⊤ := by
  classical
  have hu : (σ.supportFinsetᶜ).card = 1 := by rw [Finset.card_compl]; omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hu
  have hm (a : α) : σ a ≠ a ↔ a ≠ a₀ := by
    have h := congrArg (fun s : Finset α => a ∈ s) ha₀
    simpa only [Finset.mem_compl, mem_supportFinset_iff, not_not, Finset.mem_singleton]
      using not_congr (iff_of_eq h)
  have hfix : σ a₀ = a₀ := not_ne_iff.mp ((hm a₀).not.mpr (by simp))
  have move (a : α) : ∃ g : H, g • a = a₀ := by
    by_cases h : a = a₀
    · exact ⟨1, (one_smul _ a).trans h⟩
    obtain ⟨n, hn⟩ := hc.exists_pow_eq ((hm a).mpr h) ((hm (δ a₀)).mpr (hd a₀))
    refine ⟨(⟨δ, hδ⟩ : H)⁻¹ * (⟨σ, hσ⟩ : H) ^ n, ?_⟩
    rw [mul_smul, inv_smul_eq_iff]
    exact hn
  have htwo : IsMultiplyPretransitive H α 2 := by
    rw [is_two_pretransitive_iff]
    intro a b c d hab hcd
    obtain ⟨g, hg⟩ := move a
    obtain ⟨j, hj⟩ := move c
    have hgb : σ (g • b) ≠ g • b := (hm _).mpr fun he =>
      hab ((MulAction.injective g) (hg.trans he.symm))
    have hjd : σ (j • d) ≠ j • d := (hm _).mpr fun he =>
      hcd ((MulAction.injective j) (hj.trans he.symm))
    obtain ⟨n, hn⟩ := hc.exists_pow_eq hgb hjd
    refine ⟨j⁻¹ * (⟨σ, hσ⟩ : H) ^ n * g, ?_, ?_⟩
    · rw [mul_smul, hg, mul_smul, inv_smul_eq_iff, hj]
      exact pow_apply_eq_self_of_apply_eq_self hfix n
    · rw [mul_smul, mul_smul, inv_smul_eq_iff]
      exact hn
  exact subgroup_eq_top_of_isPreprimitive_of_isSwap_mem
    (isPreprimitive_of_is_two_pretransitive htwo) τ ht hτ

/-- Surjectivity criterion in the form used for two Frobenius elements. -/
theorem surjective_of_cycle_and_power_swap {α G : Type*} [Fintype α] [DecidableEq α]
    [Group G] (φ : G →* Perm α) {σ δ : G} (hc : (φ σ).IsCycle)
    (hs : (φ σ).supportFinset.card + 1 = Fintype.card α)
    (hd : ∀ x, φ δ x ≠ x) {n : ℕ} (ht : (φ δ ^ n).IsSwap) :
    Function.Surjective φ := by
  apply MonoidHom.range_eq_top.mp
  exact eq_top_of_cycle_derangement_swap φ.range ⟨σ, rfl⟩ hc hs ⟨δ, rfl⟩ hd
    ⟨δ ^ n, map_pow φ δ n⟩ ht

end Equiv.Perm
