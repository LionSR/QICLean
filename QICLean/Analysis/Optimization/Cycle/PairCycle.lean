/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.Cycle.WeightedPairs
public import QICLean.Analysis.Optimization.Cycle.OddRounding
public import QICLean.Analysis.Optimization.Cycle.ParityCertificate

/-!
# Keeping the graph in the cycle bound

Only simple odd cycles in the pair graph enter the comparison.
The single ring has exactly its own length as a possible obstruction.
-/

@[expose] public section

open Finset Equiv Real Function

namespace Incidence

variable {V ι : Type*} [DecidableEq V] {T : ι → Finset V} {p k n : ℕ} {c : ℝ}

/-- A simple cycle of length `2p+1` in the pair family. A permutation
on the ambient type can fix every site outside the orbit. -/
def HasPairCycle (T : ι → Finset V) (p : ℕ) : Prop :=
  ∃ (σ : Perm V) (s : Finset V), Perm.IsOrbitBlock σ s ∧ s.card = 2 * p + 1 ∧
    ∀ x ∈ s, σ x ≠ x → PairRelation T x (σ x)

theorem HasPairCycle.card_le [Fintype V] (h : HasPairCycle T p) : 2 * p + 1 ≤ Fintype.card V := by
  obtain ⟨_, s, _, hs, _⟩ := h
  exact hs ▸ card_le_univ s

/-- A sufficient coefficient needs to account only for odd cycles
of length at least five that actually occur in the pair graph. -/
theorem orbitBound_of_pairCycles (hk : 0 < k) (hc : 0 ≤ c)
    (hb : ∀ p, 2 ≤ p → HasPairCycle T p → cycleLoss p k ≤ c) :
    Perm.OrbitBound (PairRelation T) k c :=
  ⟨hc, fun {σ s} h he f ↦ h.exists_sharp_rounding f hk hc
    fun p hp hs ↦ hb p hp ⟨σ, s, h, hs, he⟩⟩

namespace CyclicPairs

local notation "Site" => Fin (n + 1)
local notation "rot" => finRotate (n + 1)

private theorem pair_or {x y : Site} (h : PairRelation (edge n) x y) (hne : y ≠ x) :
    y = rot x ∨ x = rot y := by
  obtain ⟨i, hi⟩ := h
  have hx : x ∈ edge n i := by rw [hi]; simp
  have hy : y ∈ edge n i := by rw [hi]; simp
  simp only [edge, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | hx <;> rcases hy with hy | hy
  · contradiction
  · exact Or.inl hy
  · exact Or.inr (hy.symm ▸ hx)
  exact (hne (hy.trans hx.symm)).elim

/-- A simple cycle of length at least three on a ring must traverse
the entire ring. -/
theorem cycle_length (hp : 0 < p) (h : HasPairCycle (edge n) p) : 2 * p + 1 = n + 1 := by
  obtain ⟨σ, s, hb, hs, he⟩ := h
  have hne (x) (hx : x ∈ s) (j : ℕ) (hj : 0 < j) (hj' : j ≤ 2) : σ^[j] x ≠ x := by
    intro ha
    have hm := hb.period x hx
    have := (iterate_eq_iterate_iff_of_lt_minimalPeriod (f := σ) (x := x)
      (m := j) (n := 0) (by omega) (by omega)).mp ha
    omega
  have ho (x) (hx : x ∈ s) : σ x = rot x ∨ x = rot (σ x) := by
    have hn : σ x ≠ x := hne x hx 1 one_pos (by decide)
    exact pair_or (he x hx hn) hn
  have hi : s.image σ = s := eq_of_subset_of_card_le
    (image_subset_iff.mpr hb.closed) (card_image_of_injective _ σ.injective).ge
  have hr (x) (hx : x ∈ s) : rot x ∈ s := by
    rw [← hi] at hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have hy' := hb.closed _ hy
    rcases ho y hy with h₁ | h₁
    · rcases ho _ hy' with h₂ | h₂
      · rw [← h₂]
        exact hb.closed _ hy'
      exact (hne y hy 2 (by decide) le_rfl ((rot).injective (h₂.symm.trans h₁))).elim
    rwa [← h₁]
  obtain ⟨x, hx⟩ := hb.nonempty
  have hu : s = univ := eq_univ_of_forall fun y ↦ by
    have hh := Perm.iterate_mem_of_closed hr hx (y - x).val
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel] at hh
    exact hh
  rw [← hs, hu, card_univ, Fintype.card_fin]

end CyclicPairs

end Incidence
