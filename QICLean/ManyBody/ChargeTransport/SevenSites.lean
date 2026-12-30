/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.SmallOrders
public import QICLean.ManyBody.ChargeTransport.FiniteExcess

/-!
# Seven sites are necessary at order five

A near-optimal ratio forces a seven-cycle in the actual input graph.
The threshold below which this conclusion fails is attained by
a nine-site ring.
-/

@[expose] public section

open Finset Incidence Real

namespace ManyBody.Wire

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {f : V → ℝ} {m n p N : ℕ} {g : ℝ}

/-- Beating the two neighboring even half-lengths forces the middle
cycle to occur in the graph. -/
theorem HasResponseExcess.forces_middle (h : HasResponseExcess T f (n + 1) g)
    (ht : ∀ i, (T i).card ≤ 2) (hb : CycleBracket n m)
    (hg : max (cycleExcess (2 * m) (n + 1)) (cycleExcess (2 * (m + 1)) (n + 1)) < g) :
    HasPairCycle T (2 * m + 1) := by
  obtain ⟨p, hp, he, hs⟩ := h.exists_pairCycle ht (Nat.succ_pos _)
    (le_max_of_le_left (cycleExcess_nonneg _ _)) hg
  by_cases h₀ : p = 2 * m + 1
  · rwa [← h₀]
  exact (hs.not_ge ((cycleLoss_le _ _).trans (hb.outside hp h₀))).elim

/-- Sharp seven-cycle detection threshold for qubit response. -/
theorem HasResponseExcess.forces_seven (h : HasResponseExcess T f 5 g)
    (ht : ∀ i, (T i).card ≤ 2) (hg : 256 / 4149 < g) : HasPairCycle T 3 := by
  apply h.forces_middle ht (show CycleBracket 4 1 by constructor <;> norm_num [cycleSlope])
  norm_num [cycleExcess, max_def]
  exact hg

/-- Without a seven-cycle, a nine-cycle realizes the best possible
coefficient at order five. -/
theorem largest_without_seven :
    IsGreatest {g | ∃ (V ι : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype ι)
      (T : ι → Finset V) (f : V → ℝ), (∀ i, (T i).card ≤ 2) ∧ ¬HasPairCycle T 3 ∧
        HasResponseExcess T f 5 g} (256 / 4149) := by
  refine ⟨?_, ?_⟩
  · have he := cycleLoss_mem_ring (p := 4) (k := 5) (by decide) (by decide)
    rw [cycleLoss_even (m := 2) (by decide) (by decide)] at he
    norm_num [cycleExcess] at he
    obtain ⟨f, hf⟩ := he
    refine ⟨_, _, inferInstance, inferInstance, inferInstance, CyclicPairs.edge 8, f,
      fun i ↦ (CyclicPairs.edge_card (by decide : 0 < 8) i).le, ?_, hf⟩
    intro hn
    exact absurd (CyclicPairs.cycle_length (by decide) hn) (by decide)
  rintro g ⟨V, ι, _, _, _, T, f, ht, hn, he⟩
  exact le_of_not_gt fun hg ↦ hn (he.forces_seven ht hg)

/-- Exact system size where the fifth-order gap saturates. -/
theorem worstExcess_five_mem_iff :
    worstExcess 5 ∈ finiteExcesses N 5 ↔ 7 ≤ N := by
  constructor
  · rintro ⟨V, ι, _, _, _, T, f, hv, ht, he⟩
    have hh : 256 / 4149 < worstExcess 5 :=
      lt_of_lt_of_le (by norm_num) worstExcess_five.2.1
    exact (he.forces_seven ht hh).card_le.trans hv
  intro hN
  rw [worstExcess_five.1]
  exact ringExcesses_subset (p := 6) (by decide) hN
    (cycleLoss_mem_ring (p := 3) (k := 5) (by decide) (by decide))

end ManyBody.Wire
