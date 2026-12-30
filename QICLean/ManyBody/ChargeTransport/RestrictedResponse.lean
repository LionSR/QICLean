/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.FiniteExcess
public import QICLean.Analysis.Real.FiniteCycles

/-!
# Restricting the odd cycle lengths

Any collection of allowed lengths gives a sharp family of coefficient
tests. A ring at any allowed length witnesses that its individual
test is necessary.
-/

@[expose] public section

open Finset Incidence Real

namespace ManyBody.Wire

variable {k p N : ℕ} {R : ℕ → Prop} {c : ℝ}

/-- Attainable ratios with arbitrary graph size and a restriction
on which simple odd cycles of length at least five may occur. -/
def restrictedExcesses (R : ℕ → Prop) (k : ℕ) : Set ℝ :=
  {g | ∃ (V ι : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype ι)
    (T : ι → Finset V) (f : V → ℝ), (∀ i, (T i).card ≤ 2) ∧
      (∀ p, 2 ≤ p → HasPairCycle T p → R p) ∧ HasResponseExcess T f k g}

theorem ringExcesses_subset_restricted (hp : 2 ≤ p) (hr : R p) :
    ringExcesses (2 * p) k ⊆ restrictedExcesses R k := by
  rintro _ ⟨f, h⟩
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, CyclicPairs.edge (2 * p), f,
    fun i ↦ (CyclicPairs.edge_card (by omega : 0 < 2 * p) i).le, ?_, h⟩
  intro j hj hc
  have := CyclicPairs.cycle_length (by omega) hc
  rwa [show j = p by omega]

/-- Necessary and sufficient tests for any collection of allowed
cycle lengths. -/
theorem restrictedExcesses_le_iff (hk : 0 < k) (hc : 0 ≤ c) :
    (∀ g ∈ restrictedExcesses R k, g ≤ c) ↔
      ∀ p, 2 ≤ p → R p → cycleLoss p k ≤ c := by
  constructor
  · intro h p hp hr
    exact h _ (ringExcesses_subset_restricted hp hr (cycleLoss_mem_ring hp hk))
  rintro hb g ⟨V, ι, _, _, _, T, f, ht, hr, he⟩
  exact (he.bounds_of_cycles ht hk hc (fun j hj h ↦ hb j hj (hr _ hj h))).2

/-- Sharp large-girth comparison. It suffices to constrain odd
cycles of length at least five, so triangles remain unrestricted. -/
theorem isGreatest_of_odd_girth (hp : 2 ≤ p) (hk : 0 < k) (hs : 3 * k ≤ 2 * p) :
    IsGreatest (restrictedExcesses (fun j ↦ p ≤ j) k) (cycleLoss p k) := by
  refine ⟨ringExcesses_subset_restricted hp le_rfl (cycleLoss_mem_ring hp hk), ?_⟩
  suffices ∀ j, 2 ≤ j → p ≤ j → cycleLoss j k ≤ cycleLoss p k from
    fun g ↦ (restrictedExcesses_le_iff hk (cycleLoss_nonneg _ _)).mpr this g
  intro j _ hj
  rcases hj.eq_or_lt with rfl | h
  · exact le_rfl
  exact (cycleLoss_le _ _).trans (longer_cycle_lt hp h hk hs).le

/-- The largest allowed cycle wins when the order exceeds twice
its half-length plus two. -/
theorem isGreatest_of_max_length (hp : 2 ≤ p) (hk : 2 * p + 2 < k) :
    IsGreatest (restrictedExcesses (fun j ↦ j ≤ p) k) (cycleLoss p k) := by
  have hk' : 0 < k := by omega
  refine ⟨ringExcesses_subset_restricted (R := fun j ↦ j ≤ p) hp le_rfl
    (cycleLoss_mem_ring hp hk'), ?_⟩
  suffices ∀ j, 2 ≤ j → j ≤ p → cycleLoss j k ≤ cycleLoss p k from
    fun g ↦ (restrictedExcesses_le_iff hk' (cycleLoss_nonneg _ _)).mpr this g
  intro j hj h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact (cycleLoss_le _ _).trans (shorter_cycle_lt hj h hk).le

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {f : V → ℝ} {g : ℝ}

namespace HasResponseExcess

/-- **Single-cycle witness.** A positive excess is no larger than
the sharp coefficient on a simple cycle present in this very graph. -/
theorem exists_dominating_cycle (h : HasResponseExcess T f k g)
    (ht : ∀ i, (T i).card ≤ 2) (hk : 0 < k) (hg : 0 < g) :
    ∃ p, 2 ≤ p ∧ HasPairCycle T p ∧ g ≤ cycleLoss p k := by
  classical
  let S := (range (Fintype.card V)).filter fun j ↦ 2 ≤ j ∧ HasPairCycle T j
  have hm {j : ℕ} (hj : 2 ≤ j) (hc : HasPairCycle T j) : j ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (by have := hc.card_le; omega), hj, hc⟩
  obtain ⟨p, hp, hc, _⟩ := h.exists_pairCycle ht hk le_rfl hg
  obtain ⟨j, hj, hs⟩ := exists_max_image S (fun j ↦ cycleLoss j k) ⟨p, hm hp hc⟩
  obtain ⟨_, hj, he⟩ := mem_filter.mp hj
  exact ⟨j, hj, he, (h.bounds_of_cycles ht hk (cycleLoss_nonneg _ _)
    (fun i hi hc ↦ hs _ (hm hi hc))).2⟩

/-- The longest available ring is necessary for equality at high orders. -/
theorem forces_max_length (h : HasResponseExcess T f k (cycleLoss p k))
    (ht : ∀ i, (T i).card ≤ 2) (hp : 2 ≤ p) (hk : 2 * p + 2 < k)
    (hs : ∀ j, 2 ≤ j → HasPairCycle T j → j ≤ p) : HasPairCycle T p := by
  obtain ⟨j, hj, hc, he⟩ := h.exists_dominating_cycle ht (by omega) (cycleLoss_pos hp (by omega))
  rcases (hs j hj hc).eq_or_lt with rfl | hlt
  · exact hc
  exact ((shorter_cycle_lt hj hlt hk).not_ge (he.trans (cycleLoss_le _ _))).elim

/-- The shortest allowed ring is necessary for equality at large girth. -/
theorem forces_min_length (h : HasResponseExcess T f k (cycleLoss p k))
    (ht : ∀ i, (T i).card ≤ 2) (hp : 2 ≤ p) (hk : 0 < k) (hs : 3 * k ≤ 2 * p)
    (hg : ∀ j, 2 ≤ j → HasPairCycle T j → p ≤ j) : HasPairCycle T p := by
  obtain ⟨j, hj, hc, he⟩ := h.exists_dominating_cycle ht hk (cycleLoss_pos hp hk)
  rcases (hg j hj hc).eq_or_lt with rfl | hlt
  · exact hc
  exact ((longer_cycle_lt hp hlt hk hs).not_ge (he.trans (cycleLoss_le _ _))).elim

end HasResponseExcess

end ManyBody.Wire
