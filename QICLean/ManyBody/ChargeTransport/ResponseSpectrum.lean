/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseInterval
public import QICLean.ManyBody.ChargeTransport.CriticalSites

/-!
# Every feasible excess occurs on a single ring

A simple odd cycle dominating a positive gap has enough range to
realize exactly that gap on its own. For the full class at any
fixed order one ring suffices simultaneously for every gap.
-/

@[expose] public section

open Finset Incidence Real

namespace ManyBody.Wire

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {f : V → ℝ} {k p n N : ℕ} {s : ℝ}

/-- The full range on a fixed odd ring. -/
theorem ringExcesses_eq_Icc (hp : 2 ≤ p) (hk : 0 < k) :
    ringExcesses (2 * p) k = Set.Icc 0 (cycleLoss p k) := by
  have hg := isGreatest_ringExcesses hp hk
  obtain ⟨f, hf⟩ := hg.1
  refine Set.Subset.antisymm ?_ (fun _ hs ↦ hf.downward hk hs)
  rintro _ ⟨g, h⟩
  exact ⟨h.nonneg hk, hg.2 ⟨g, h⟩⟩

/-- Even rings and triangles have a singleton range. -/
theorem ringExcesses_eq_zero (hn : 0 < n) (ht : ∀ p, 2 ≤ p → n ≠ 2 * p) (hk : 0 < k) :
    ringExcesses n k = {0} := by
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨zero_mem_familyExcesses (T := CyclicPairs.edge n) ⟨0, by
      rw [CyclicPairs.edge_card hn]; decide⟩ hk, ?_⟩
  rintro s ⟨f, h⟩
  exact h.eq_zero_of_no_long_odd_cycles (fun i ↦ (CyclicPairs.edge_card hn i).le) hk
    (fun p hp hc ↦ ht p hp (by have := CyclicPairs.cycle_length (by omega) hc; omega))

/-- A long odd cycle in the original graph already suffices to
realize the exact same excess on a ring of that length. -/
theorem HasResponseExcess.exists_ring (h : HasResponseExcess T f k s)
    (ht : ∀ i, (T i).card ≤ 2) (hk : 0 < k) (hs : 0 < s) :
    ∃ p, 2 ≤ p ∧ HasPairCycle T p ∧ s ∈ ringExcesses (2 * p) k := by
  obtain ⟨p, hp, hc, he⟩ := h.exists_dominating_cycle ht hk hs
  exact ⟨p, hp, hc, (ringExcesses_eq_Icc hp hk).symm ▸ (Set.mem_Icc.mpr ⟨hs.le, he⟩)⟩

theorem responseExcesses_eq_Icc (hk : 0 < k) :
    responseExcesses k = Set.Icc 0 (worstExcess k) := by
  have hm := isGreatest_worstExcess hk
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨V, ι, hV, hd, hι, T, f, ht, he⟩
    exact ⟨he.nonneg hk, hm.2 ⟨V, ι, hV, hd, hι, T, f, ht, he⟩⟩
  obtain ⟨V, ι, hV, hd, hι, T, f, ht, he⟩ := hm.1
  intro s hs
  obtain ⟨g, hg⟩ := he.downward hk hs
  exact ⟨V, ι, hV, hd, hι, T, g, ht, hg⟩

theorem finiteExcesses_eq_Icc (hN : 2 ≤ N) (hk : 0 < k) :
    finiteExcesses N k = Set.Icc 0 (finiteWorst N k) := by
  have hm := isGreatest_finiteWorst hN hk
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨V, ι, hV, hd, hι, T, f, hv, ht, he⟩
    exact ⟨he.nonneg hk, hm.2 ⟨V, ι, hV, hd, hι, T, f, hv, ht, he⟩⟩
  obtain ⟨V, ι, hV, hd, hι, T, f, hv, ht, he⟩ := hm.1
  intro s hs
  obtain ⟨g, hg⟩ := he.downward hk hs
  exact ⟨V, ι, hV, hd, hι, T, g, hv, ht, hg⟩

/-- The least size attaining the worst value also suffices to
realize the entire unrestricted set, on one and the same ring. -/
theorem criticalSites_universal (hk : 0 < k) :
    ∃ p, 2 ≤ p ∧ 2 * p + 1 = criticalSites k ∧
      ringExcesses (2 * p) k = responseExcesses k := by
  obtain ⟨p, hp, hs, he⟩ := criticalSites_ring hk
  exact ⟨p, hp, hs.symm, by rw [ringExcesses_eq_Icc hp hk, responseExcesses_eq_Icc hk, he]⟩

/-- The same universal property with a hard site cap. -/
theorem finiteExcesses_eq_ring (hN : 5 ≤ N) (hk : 0 < k) :
    ∃ p, 2 ≤ p ∧ 2 * p + 1 ≤ N ∧ ringExcesses (2 * p) k = finiteExcesses N k := by
  have hN' : 2 ≤ N := by omega
  have hn := (cycleLoss_pos (p := 2) le_rfl hk).trans_le
    (cycleLoss_le_finiteWorst le_rfl hN hk)
  have hm := isGreatest_finiteWorst hN' hk
  obtain ⟨V, ι, _, _, _, T, f, hv, ht, he⟩ := hm.1
  obtain ⟨p, hp, hc, hf⟩ := he.exists_ring ht hk hn
  have hs := hc.card_le.trans hv
  refine ⟨p, hp, hs, Set.Subset.antisymm (ringExcesses_subset (by omega) hs) ?_⟩
  rw [finiteExcesses_eq_Icc hN' hk]
  obtain ⟨g, hg⟩ := hf
  exact fun _ h ↦ hg.downward hk h

end ManyBody.Wire
