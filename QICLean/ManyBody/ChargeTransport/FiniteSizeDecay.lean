/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.RestrictedResponse
public import QICLean.Analysis.Real.CycleDecay

/-!
# Exponential decay at fixed system size

The exact maximizing cycle is the largest odd ring that fits
as soon as the derivative order exceeds its length by more than
one. This yields a fixed-size law with both exact rate and prefactor.
-/

@[expose] public section

open Finset Incidence Real Filter
open scoped Topology

namespace ManyBody.Wire

variable {k N p m n : ℕ}

/-- Sharp excess at order `k` on at most `N` sites. -/
noncomputable def finiteWorst (N k : ℕ) : ℝ := sSup (finiteExcesses N k)

theorem finiteWorst_eq (hN : 5 ≤ N) (h : CycleBracket n m) :
    finiteWorst N (n + 1) = cappedCycleValue ((N - 1) / 2) m (n + 1) :=
  (isGreatest_finiteExcesses hN h).csSup_eq

theorem isGreatest_finiteWorst (hN : 2 ≤ N) (hk : 0 < k) :
    IsGreatest (finiteExcesses N k) (finiteWorst N k) := by
  by_cases hs : N ≤ 4
  · have h : IsGreatest (finiteExcesses N k) 0 := by
      rw [finiteExcesses_small hN hs hk]
      exact isGreatest_singleton
    rw [finiteWorst, h.csSup_eq]
    exact h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨m, h⟩ := exists_cycleBracket n
  rw [finiteWorst_eq (by omega) h]
  exact isGreatest_finiteExcesses (by omega) h

theorem finiteWorst_nonneg (hN : 2 ≤ N) (hk : 0 < k) : 0 ≤ finiteWorst N k :=
  (isGreatest_finiteWorst hN hk).2 (zero_mem_finiteExcesses hN hk)

theorem cycleLoss_le_finiteWorst (hp : 2 ≤ p) (hN : 2 * p + 1 ≤ N) (hk : 0 < k) :
    cycleLoss p k ≤ finiteWorst N k :=
  (isGreatest_finiteWorst (by omega) hk).2
    (ringExcesses_subset (by omega) hN (cycleLoss_mem_ring hp hk))

theorem finiteWorst_le_worst (hN : 2 ≤ N) (hk : 0 < k) :
    finiteWorst N k ≤ worstExcess k :=
  (isGreatest_worstExcess hk).2 (finiteExcesses_subset _ _ (isGreatest_finiteWorst hN hk).1)

theorem finiteWorst_eq_worst (hN : max 9 (2 * k + 1) ≤ N) (hk : 0 < k) :
    finiteWorst N k = worstExcess k := (finiteExcesses_saturated hN hk).csSup_eq

/-- Sharp high-order value, valid already at finite order. -/
theorem finiteWorst_high (hp : 2 ≤ p) (hl : 2 * p + 1 ≤ N) (hu : N < 2 * p + 3)
    (hk : 2 * p + 2 < k) : finiteWorst N k = cycleLoss p k := by
  have hk' : 0 < k := by omega
  refine le_antisymm ?_ (cycleLoss_le_finiteWorst hp hl hk')
  obtain ⟨V, ι, _, _, _, T, f, hv, ht, he⟩ :=
    (isGreatest_finiteWorst (by omega : 2 ≤ N) hk').1
  refine (isGreatest_of_max_length hp hk).2 ?_
  exact ⟨V, ι, inferInstance, inferInstance, inferInstance, T, f, ht,
    fun j _ hc ↦ by have := hc.card_le; omega, he⟩

/-- At fixed size the worst gap decays exponentially, with an
explicit parity correction in its leading prefactor. -/
theorem tendsto_finiteWorst_fixed (hN : 5 ≤ N) :
    let p := (N - 1) / 2
    Tendsto (fun k : ℕ ↦ cycleRatio p ^ k * finiteWorst N k) atTop (𝓝 (cyclePrefactor p)) := by
  intro p
  have hp : 2 ≤ p := by unfold p; omega
  refine (tendsto_scaled_cycleLoss hp).congr' ?_
  filter_upwards [eventually_gt_atTop (2 * p + 2)] with k hk
  rw [finiteWorst_high hp (by unfold p; omega) (by unfold p; omega) hk]

end ManyBody.Wire
