/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.PairExcess
public import QICLean.Analysis.Real.PowerCostLimit

/-!
# Asymptotically sharp response gap at high derivative order

The supremum is over all finite pair systems and all real fields.
The exact leading coefficient is `W(1/e)`. Staircases on linearly
many sites suffice to realize that coefficient.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace ManyBody.Wire

/-- Quantitative finite-order bounds, including the explicit family
of examples in between. -/
theorem worstExcess_sandwich (n : ℕ) :
    let k := n + 1
    cycleConstant / (k + 2 * (1 + cycleConstant)) ≤ cycleExcess (2 * cycleSize k) k ∧
    cycleExcess (2 * cycleSize k) k ≤ worstExcess k ∧
    worstExcess k ≤ min (1 / ((k : ℝ) + 4)) (cycleTangent n / (k : ℝ)) := by
  intro k
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨hl, hu⟩ := worstExcess_bounds hk (cycleSize_pos k) (isCycleBound_reciprocal k)
  refine ⟨cycleExcess_lower k, hl, le_min hu ?_⟩
  rw [show (k : ℝ) = n + 1 by unfold k; push_cast; rfl]
  exact (worstExcess_bounds hk (cycleSize_pos k) (isCycleBound_tangent n)).2

/-- Any sequence between the attaining staircase and the supremum
has the same scaled limit. -/
theorem tendsto_excess_of_between {g : ℕ → ℝ}
    (hl : ∀ k, 0 < k → cycleExcess (2 * cycleSize k) k ≤ g k)
    (hu : ∀ k, 0 < k → g k ≤ worstExcess k) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * g k) atTop (𝓝 cycleConstant) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((tendsto_add_atTop_iff_nat 1).mpr tendsto_cycle_lower) tendsto_cycleTangent
    (fun n ↦ mul_le_mul_of_nonneg_left
      ((cycleExcess_lower _).trans (hl _ (Nat.succ_pos n))) (Nat.cast_nonneg _)) ?_
  intro n
  have he := (hu _ (Nat.succ_pos n)).trans ((worstExcess_sandwich n).2.2.trans (min_le_right _ _))
  exact (le_div_iff₀' (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mp he

/-- **Sharp leading coefficient of the worst cancellation gap.** -/
theorem tendsto_worstExcess :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * worstExcess k) atTop (𝓝 cycleConstant) :=
  tendsto_excess_of_between (fun k hk ↦ (isLUB_worstExcess hk).1
    (cycleExcess_mem (cycleSize_pos k) hk)) (fun _ _ ↦ le_rfl)

/-- The same coefficient is realized by the finite staircase examples. -/
theorem tendsto_staircase_excess :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * cycleExcess (2 * cycleSize k) k) atTop (𝓝 cycleConstant) :=
  tendsto_excess_of_between (fun _ _ ↦ le_rfl) (fun k hk ↦
    (isLUB_worstExcess hk).1 (cycleExcess_mem (cycleSize_pos k) hk))

end ManyBody.Wire
