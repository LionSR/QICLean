/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.FiniteSizeDecay
public import QICLean.Analysis.Real.PowerSlope
public import QICLean.Analysis.Real.CycleScaling

/-!
# Minimum system size for the worst excess

The smallest maximizing system can be taken to be a single ring.
All maximizing rings, even if there are ties, lie within a bounded
number of sites of twice the order divided by the critical ratio.
-/

@[expose] public section

open Finset Incidence Real Filter
open scoped Topology

namespace ManyBody.Wire

variable {k N p : ℕ}

/-- Least site budget at which the universal maximum can be reached. -/
noncomputable def criticalSites (k : ℕ) : ℕ :=
  sInf {N | worstExcess k ∈ finiteExcesses N k}

/-- A finite system attains the universal optimum only if it actually
contains a simple cycle whose own coefficient attains that optimum. -/
theorem HasResponseExcess.exists_maximizing_cycle {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] {T : ι → Finset V} {f : V → ℝ}
    (h : HasResponseExcess T f k (worstExcess k)) (ht : ∀ i, (T i).card ≤ 2) (hk : 0 < k) :
    ∃ p, 2 ≤ p ∧ HasPairCycle T p ∧ cycleLoss p k = worstExcess k := by
  obtain ⟨p, hp, hc, he⟩ := h.exists_dominating_cycle ht hk (worstExcess_pos hk)
  exact ⟨p, hp, hc, le_antisymm (cycleLoss_le_worst hk hp) he⟩

theorem worstExcess_mem_finite_iff (hk : 0 < k) :
    worstExcess k ∈ finiteExcesses N k ↔ criticalSites k ≤ N := by
  refine ⟨fun h ↦ Nat.sInf_le h, fun hn ↦ ?_⟩
  have h : worstExcess k ∈ finiteExcesses (criticalSites k) k :=
    Nat.sInf_mem (s := {N | worstExcess k ∈ finiteExcesses N k})
      ⟨_, (finiteExcesses_saturated le_rfl hk).1⟩
  obtain ⟨V, ι, _, _, _, T, f, hv, ht, he⟩ := h
  exact ⟨V, ι, inferInstance, inferInstance, inferInstance, T, f, hv.trans hn, ht, he⟩

theorem finiteWorst_eq_worst_iff (hN : 2 ≤ N) (hk : 0 < k) :
    finiteWorst N k = worstExcess k ↔ criticalSites k ≤ N := by
  rw [← worstExcess_mem_finite_iff hk]
  exact ⟨fun he ↦ he ▸ (isGreatest_finiteWorst hN hk).1, fun h ↦
    le_antisymm (finiteWorst_le_worst hN hk) ((isGreatest_finiteWorst hN hk).2 h)⟩

/-- The minimum is an odd number and is realized on a single ring. -/
theorem criticalSites_ring (hk : 0 < k) :
    ∃ p, 2 ≤ p ∧ criticalSites k = 2 * p + 1 ∧ cycleLoss p k = worstExcess k := by
  obtain ⟨V, ι, _, _, _, T, f, hv, ht, he⟩ :=
    (worstExcess_mem_finite_iff hk).mpr le_rfl
  obtain ⟨p, hp, hc, hh⟩ := he.exists_maximizing_cycle ht hk
  refine ⟨p, hp, le_antisymm ?_ (hc.card_le.trans hv), hh⟩
  apply (worstExcess_mem_finite_iff hk).mp
  rw [← hh]
  exact ringExcesses_subset (by omega) le_rfl (cycleLoss_mem_ring hp hk)

/-- All maximizing cycle lengths lie in the same absolute window. -/
theorem maximizing_length (hk : 0 < k) (hp : 2 ≤ p) (he : cycleLoss p k = worstExcess k) :
    2 * k / cycleRate - 7 < (2 * p + 1 : ℝ) ∧ (2 * p + 1 : ℝ) < 2 * k / cycleRate + 5 := by
  have hb (j : ℕ) (hj : 0 < j) : cycleExcess (2 * j) k ≤ cycleLoss p k := by
    rw [he]
    exact (isLUB_worstExcess hk).1 (cycleExcess_mem hj hk)
  obtain ⟨hl, hu⟩ := cycle_critical hp hk hb
  simp only [mul_div_assoc]
  constructor <;> linarith only [hl, hu]

theorem criticalSites_bounds (hk : 0 < k) :
    2 * k / cycleRate - 7 < (criticalSites k : ℝ) ∧
      (criticalSites k : ℝ) < 2 * k / cycleRate + 5 := by
  obtain ⟨p, hp, hs, he⟩ := criticalSites_ring hk
  rw [hs]
  push_cast
  exact maximizing_length hk hp he

/-- **Sharp site threshold.** The least site count grows with the
order at slope `2/(1+W(1/e))`. -/
theorem tendsto_criticalSites :
    Tendsto (fun k : ℕ ↦ (criticalSites k : ℝ) / k) atTop (𝓝 (2 / cycleRate)) := by
  refine tendsto_div_of_bounded_offset (v := fun k ↦ 2 * k / cycleRate) (C := 7) ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have := cycleRate_pos
    field_simp
  filter_upwards [eventually_gt_atTop 0] with k hk
  obtain ⟨hl, hu⟩ := criticalSites_bounds hk
  rw [abs_le]
  constructor <;> linarith

end ManyBody.Wire
