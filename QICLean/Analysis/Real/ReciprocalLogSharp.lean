/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.ReciprocalLog
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

/-!
# Best constants at every order for the reciprocal logarithm

The open image theorem makes both constants optimal even though neither
extreme is attained for a strictly interior transmission probability.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Real

variable {p : ℝ}

/-- Continuity at both probability endpoints. -/
theorem continuousOn_reciprocalLogError (n : ℕ) :
    ContinuousOn (reciprocalLogError n) (Set.Icc (0 : ℝ) 1) := by
  refine ContinuousOn.div_const ((oddMoment_logConvex.continuousOn_kaluzaTail n).comp
    (f := fun x => logCoordinate x ^ 2) ?_ ?_) _
  · have hc : ContinuousOn logCoordinate (Set.Icc (0 : ℝ) 1) := by
      unfold logCoordinate
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      exact fun _ hx => (add_pos_of_pos_of_nonneg one_pos hx.1).ne'
    exact hc.pow _
  · intro x hx
    have hz := logCoordinate_mem_Icc hx
    exact ⟨sq_nonneg _, pow_le_one₀ hz.1 hz.2⟩

/-- The normalized error is strictly decreasing in the transmission probability. -/
theorem strictAntiOn_reciprocalLogError (n : ℕ) :
    StrictAntiOn (reciprocalLogError n) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hz := logCoordinate_mem_Icc hx
  have hw := logCoordinate_mem_Icc hy
  have hl : logCoordinate y < logCoordinate x :=
    (div_lt_div_iff₀ (add_pos_of_pos_of_nonneg one_pos hy.1)
      (add_pos_of_pos_of_nonneg one_pos hx.1)).mpr (by nlinarith)
  have h₂ := pow_lt_pow_left₀ hl hw.1 (show 2 ≠ 0 by decide)
  apply div_lt_div_of_pos_right _ (two_pos)
  apply (oddMoment_logConvex.summable_kaluzaTail n
    ⟨sq_nonneg (logCoordinate y), pow_le_one₀ hw.1 hw.2⟩).tsum_lt_tsum (i := 1) _ _
    (oddMoment_logConvex.summable_kaluzaTail n
      ⟨sq_nonneg (logCoordinate x), pow_le_one₀ hz.1 hz.2⟩)
  · intro i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h₂.le i)
      (oddMoment_kaluza_pos _).le
  · simp only [pow_one]
    exact mul_lt_mul_of_pos_left h₂ (oddMoment_kaluza_pos _)

/-- Exact range of the normalized truncation error on the open interval. -/
theorem image_reciprocalLogError (n : ℕ) :
    reciprocalLogError n '' Set.Ioo (0 : ℝ) 1 =
      Set.Ioo (kaluzaCoeff oddMoment n / 2)
        ((1 - ∑ i ∈ range n, kaluzaCoeff oddMoment i) / 2) := by
  rw [(continuousOn_reciprocalLogError n).image_Ioo_of_strictAntiOn zero_le_one
    (strictAntiOn_reciprocalLogError n)]
  simp [reciprocalLogError, logCoordinate, oddMoment_logConvex.kaluzaTail_zero,
    oddMoment_logConvex.kaluzaTail_one, oddMoment_kaluza_tsum]

/-- Best possible two-sided bounds at every order. -/
theorem reciprocalLogApprox_bounds (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    reciprocalLogApprox n p - (-log p)⁻¹ ∈
      Set.Ioo (logCoordinate p ^ (2 * n + 1) * (kaluzaCoeff oddMoment n / 2))
        (logCoordinate p ^ (2 * n + 1) * ((1 - ∑ i ∈ range n, kaluzaCoeff oddMoment i) / 2)) := by
  have he : reciprocalLogError n p ∈ reciprocalLogError n '' Set.Ioo (0 : ℝ) 1 := ⟨p, hp, rfl⟩
  rw [image_reciprocalLogError] at he
  rw [reciprocalLogApprox_sub_inv hp]
  exact ⟨mul_lt_mul_of_pos_left he.1 (pow_pos (logCoordinate_mem_Ioo hp).1 _),
    mul_lt_mul_of_pos_left he.2 (pow_pos (logCoordinate_mem_Ioo hp).1 _)⟩

/-- The direct approximation error, normalized by the first omitted power,
runs over the full open interval. -/
theorem image_reciprocalLogApprox_sub_inv (n : ℕ) :
    (fun p : ℝ => (reciprocalLogApprox n p - (-log p)⁻¹) / logCoordinate p ^ (2 * n + 1)) ''
      Set.Ioo (0 : ℝ) 1 = Set.Ioo (kaluzaCoeff oddMoment n / 2)
        ((1 - ∑ i ∈ range n, kaluzaCoeff oddMoment i) / 2) := by
  rw [← image_reciprocalLogError]
  apply Set.EqOn.image_eq
  intro p hp
  dsimp only
  rw [reciprocalLogApprox_sub_inv hp, mul_div_cancel_left₀ _
    (pow_pos (logCoordinate_mem_Ioo hp).1 _).ne']

end Real
