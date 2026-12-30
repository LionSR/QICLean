/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseExpansion

/-!
# The sharp second-order coefficient

The universal optimum, the rounded staircase and all larger
finite budgets have the same coefficient of `1/k²`.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace ManyBody.Wire

/-- Any approximation with the quantitative cubic error has the
same rescaled second term. -/
theorem tendsto_response_second {g : ℕ → ℝ}
    (h : ∀ᶠ k in atTop, |g k - responseExpansion k| ≤ 3 * cycleConstant / (k : ℝ) ^ 3) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (k * g k - cycleConstant)) atTop
      (𝓝 (cycleRate * cycleConstant / 2)) := by
  have hz : Tendsto (fun k : ℕ ↦ 3 * cycleConstant / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hz
  filter_upwards [h, eventually_gt_atTop 0] with k he hk
  have hd : (k : ℝ) * (k * g k - cycleConstant) - cycleRate * cycleConstant / 2 =
      (k : ℝ) ^ 2 * (g k - responseExpansion k) := by
    unfold responseExpansion
    field_simp
    ring
  rw [Real.dist_eq, hd, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  field_simp

/-- **Second term of the optimal response gap** over all sizes. -/
theorem tendsto_worstExcess_second :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (k * worstExcess k - cycleConstant)) atTop
      (𝓝 (cycleRate * cycleConstant / 2)) :=
  tendsto_response_second ((eventually_ge_atTop 16).mono fun _ h ↦ worstExcess_error h)

/-- Explicitly realized second-order constant. -/
theorem tendsto_shiftedCycle_second :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (k * cycleExcess (2 * shiftedCycle k) k - cycleConstant))
      atTop (𝓝 (cycleRate * cycleConstant / 2)) :=
  tendsto_response_second (g := fun k ↦ cycleExcess (2 * shiftedCycle k) k)
    ((eventually_ge_atTop 16).mono fun _ h ↦
      responseExpansion_error h le_rfl (responseExpansion_sandwich h).2.1)

/-- Any sequence of caps large enough for the rounded construction
recovers both leading terms. -/
theorem tendsto_finiteWorst_second {S : ℕ → ℕ} (hs : ∀ᶠ k in atTop, 4 * shiftedCycle k + 1 ≤ S k) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (k * finiteWorst (S k) k - cycleConstant)) atTop
      (𝓝 (cycleRate * cycleConstant / 2)) := by
  refine tendsto_response_second (g := fun k ↦ finiteWorst (S k) k) ?_
  filter_upwards [eventually_ge_atTop 16, hs] with k hk h
  exact finiteWorst_error hk h

end ManyBody.Wire
