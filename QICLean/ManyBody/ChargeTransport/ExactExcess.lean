/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.OddCircuits
public import QICLean.Analysis.Optimization.Cycle.SharpMatching

/-!
# Exact response loss on each ring

The two scalar staircase constructions are realized by finite
qubit Hamiltonians. On each odd ring the resulting relative
gap is the largest possible for any real field.
-/

@[expose] public section

open Matrix Finset Incidence Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {m k p : ℕ}

open AlternatingStaircase in
/-- The alternating two-height staircase has exactly the prescribed
relative difference between the two physical optima. -/
theorem alternating_excess (hk : 0 < k) (q : OddSlopes m k) :
    HasResponseExcess (edge m) (profile q) k q.excess := by
  have hh := (isGreatest_pair_response (fun i ↦ (edge_card i).le)
    zero_le_one (profile q) hk).1
  obtain ⟨hm, h₁, h₂⟩ := optima q
  rw [one_mul, hm] at hh
  have hf := (isGreatest_fieldResponses_of_eq (half_packing m) (cover q) hk h₂).1
  rw [h₁] at hf
  exact ⟨q.matched, q.matched_pos, hh, hf⟩

/-- Relative excesses for fields on a ring with `n+1` sites. -/
def ringExcesses (n k : ℕ) : Set ℝ :=
  {g | ∃ f, HasResponseExcess (CyclicPairs.edge n) f k g}

theorem cycleLoss_mem_ring (hp : 2 ≤ p) (hk : 0 < k) :
    cycleLoss p k ∈ ringExcesses (2 * p) k := by
  let m := p / 2
  have hm : 0 < m := by unfold m; omega
  by_cases he : p = 2 * m
  · rw [he, cycleLoss_even hm hk, show 2 * (2 * m) = 4 * m by omega]
    exact ⟨_, staircase_excess hm hk⟩
  have ho : p = 2 * m + 1 := by unfold m at *; omega
  obtain ⟨q⟩ := exists_oddSlopes hm hk
  rw [ho, cycleLoss_odd hm hk q, show 2 * (2 * m + 1) = 4 * m + 2 by omega]
  exact ⟨_, alternating_excess hk q⟩

/-- **Exact optimum on a fixed odd ring** of length at least five.
Both the field and the Hamiltonians may vary. -/
theorem isGreatest_ringExcesses (hp : 2 ≤ p) (hk : 0 < k) :
    IsGreatest (ringExcesses (2 * p) k) (cycleLoss p k) := by
  refine ⟨cycleLoss_mem_ring hp hk, ?_⟩
  rintro g ⟨f, h⟩
  refine (h.bounds_of_cycles
    (fun i ↦ (CyclicPairs.edge_card (by omega : 0 < 2 * p) i).le)
    hk (cycleLoss_nonneg _ _) (fun j hj ht ↦ ?_)).2
  have := CyclicPairs.cycle_length (by omega) ht
  rw [show j = p by omega]

theorem cycleLoss_mem (hp : 2 ≤ p) (hk : 0 < k) : cycleLoss p k ∈ responseExcesses k := by
  obtain ⟨f, h⟩ := cycleLoss_mem_ring hp hk
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, CyclicPairs.edge (2 * p), f,
    fun i ↦ (CyclicPairs.edge_card (by omega : 0 < 2 * p) i).le, h⟩

/-- A sharp bound for each ring length suffices over every finite pair graph. -/
theorem responseExcesses_le_of_lengths {c : ℝ} (hk : 0 < k) (hc : 0 ≤ c)
    (hb : ∀ p, 2 ≤ p → cycleLoss p k ≤ c) :
    ∀ g ∈ responseExcesses k, g ≤ c := by
  rintro g ⟨V, ι, _, _, _, T, f, ht, he⟩
  exact (he.bounds_of_cycles ht hk hc (fun p hp _ ↦ hb p hp)).2

end ManyBody.Wire
