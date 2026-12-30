/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.CriticalSites
public import QICLean.Analysis.Real.GapReciprocal

/-!
# An explicit two-term response law

Rounding to the shifted even half-length gives a finite qubit
construction matching the universal expansion through order `k⁻²`.
The same error applies to every intermediate site cap.
-/

@[expose] public section

open Real

namespace ManyBody.Wire

variable {k N : ℕ} {g : ℝ}

/-- A simple even half-length construction brackets the maximum
to cubic accuracy. -/
theorem responseExpansion_sandwich (hk : 16 ≤ k) :
    let E := 3 * cycleConstant / (k : ℝ) ^ 3
    let L := cycleExcess (2 * shiftedCycle k) k
    responseExpansion k - E ≤ L ∧ L ≤ worstExcess k ∧ worstExcess k ≤ responseExpansion k + E := by
  have hk' : 0 < k := by omega
  have hn := shiftedCycle_near hk
  have hm : 0 < shiftedCycle k := by have := hn.pos; omega
  obtain ⟨p, hp, _, he⟩ := criticalSites_ring hk'
  refine ⟨hn.excess_lower, (isLUB_worstExcess hk').1 (cycleExcess_mem hm hk'), ?_⟩
  rw [← he]
  apply cycleLoss_upper_of_dominates hk hp
  intro j hj
  rw [he]
  exact (isLUB_worstExcess hk').1 (cycleExcess_mem hj hk')

/-- Cubic remainder for any value between the trial ring and the
unrestricted optimum. -/
theorem responseExpansion_error (hk : 16 ≤ k)
    (hl : cycleExcess (2 * shiftedCycle k) k ≤ g) (hu : g ≤ worstExcess k) :
    |g - responseExpansion k| ≤ 3 * cycleConstant / (k : ℝ) ^ 3 := by
  obtain ⟨hl', _, hu'⟩ := responseExpansion_sandwich hk
  rw [abs_le]
  constructor <;> linarith only [hl', hl, hu', hu]

/-- **Uniform third-order error bound** for the sharp excess. -/
theorem worstExcess_error (hk : 16 ≤ k) :
    |worstExcess k - responseExpansion k| ≤ 3 * cycleConstant / (k : ℝ) ^ 3 :=
  responseExpansion_error hk (responseExpansion_sandwich hk).2.1 le_rfl

/-- A simple explicit family of site counts suffices for both terms,
even when the exact maximizing size has not yet been reached. -/
theorem finiteWorst_error (hk : 16 ≤ k) (hN : 4 * shiftedCycle k + 1 ≤ N) :
    |finiteWorst N k - responseExpansion k| ≤ 3 * cycleConstant / (k : ℝ) ^ 3 := by
  have hp : 0 < shiftedCycle k := by have := (shiftedCycle_near hk).pos; omega
  have hk' : 0 < k := by omega
  apply responseExpansion_error hk _ (finiteWorst_le_worst (by omega) hk')
  rw [← cycleLoss_even hp hk']
  exact cycleLoss_le_finiteWorst (by omega) (by omega) hk'

/-- The first-order estimate alone strictly underestimates this
explicit staircase for all sufficiently large orders. -/
theorem shiftedCycle_beats_leading (hk : 16 ≤ k) :
    cycleConstant / k < cycleExcess (2 * shiftedCycle k) k := by
  refine lt_of_lt_of_le ?_ (responseExpansion_sandwich hk).1
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 < k := by omega
  have hc := cycleConstant_pos
  rw [responseExpansion, lt_sub_iff_add_lt, add_lt_add_iff_left]
  field_simp
  nlinarith only [one_lt_cycleRate, hk']

end ManyBody.Wire
