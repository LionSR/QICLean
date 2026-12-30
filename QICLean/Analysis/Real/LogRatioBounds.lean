/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.ReciprocalLogSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit reciprocal log bounds and monotone convergence

All estimates hold on `0 < p < 1`, with rational endpoint
coefficients and no implicit remainder constants.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Real

variable {p : ℝ}

/-- The leading approximation has a strict linear error in the log coordinate. -/
theorem inv_neg_log_leading (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    1 / (1 - p) - 1 / 2 - (-log p)⁻¹ ∈
      Set.Ioo (logCoordinate p / 6) (logCoordinate p / 2) := by
  have h := reciprocalLogApprox_bounds hp 0
  rw [reciprocalLogApprox_zero hp, oddMoment_kaluza_first.1] at h
  norm_num only [range_zero, sum_empty, sub_zero, Nat.mul_zero, Nat.zero_add, pow_one] at h
  convert h using 2 <;> ring

/-- Fifth-order error with sharp constants, including near the singular endpoint. -/
theorem inv_neg_log_fifth (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    1 / (1 - p) - 1 / 2 - logCoordinate p / 6 - 2 * logCoordinate p ^ 3 / 45 -
      (-log p)⁻¹ ∈ Set.Ioo (22 * logCoordinate p ^ 5 / 945) (13 * logCoordinate p ^ 5 / 45) := by
  have h := reciprocalLogApprox_bounds hp 2
  obtain ⟨hc, hd, he⟩ := oddMoment_kaluza_first
  rw [reciprocalLogApprox_two hp, he] at h
  norm_num only [sum_range_succ, range_zero, sum_empty, hc, hd] at h
  convert h using 2 <;> ring

/-- The `n`-th approximant strictly improves on all preceding orders. -/
theorem strictAnti_reciprocalLogApprox (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAnti (fun n => reciprocalLogApprox n p) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [← sub_pos, reciprocalLogApprox_sub_succ hp]
  exact mul_pos (pow_pos (logCoordinate_mem_Ioo hp).1 _) (half_pos (oddMoment_kaluza_pos _))

/-- Every order is an upper bound, with geometric convergence in `n`. -/
theorem reciprocalLogApprox_geometric (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    reciprocalLogApprox n p - (-log p)⁻¹ ∈ Set.Ioo 0 (logCoordinate p ^ (2 * n + 1) / 2) := by
  have h := reciprocalLogApprox_bounds hp n
  have hz := pow_pos (logCoordinate_mem_Ioo hp).1 (2 * n + 1)
  refine ⟨lt_trans (mul_pos hz (half_pos (oddMoment_kaluza_pos n))) h.1, h.2.trans_le ?_⟩
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hz.le
    (sub_le_self _ (sum_nonneg fun i _ => (oddMoment_kaluza_pos i).le))) (by norm_num)

/-- Pointwise convergence of the finite approximants. -/
theorem tendsto_reciprocalLogApprox (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => reciprocalLogApprox n p) atTop (𝓝 ((-log p)⁻¹)) := by
  have hz := logCoordinate_mem_Ioo hp
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (logCoordinate p))
    (pow_lt_one₀ hz.1.le hz.2 (by decide))).mul_const (logCoordinate p)).div_const 2
  rw [zero_mul, zero_div] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ => (-log p)⁻¹ + (logCoordinate p ^ 2) ^ n *
      logCoordinate p / 2) atTop (𝓝 ((-log p)⁻¹)) from by
        simpa only [add_zero] using ht.const_add ((-log p)⁻¹))
  · exact fun n => (sub_pos.mp (reciprocalLogApprox_geometric hp n).1).le
  · intro n
    have h := (reciprocalLogApprox_geometric hp n).2
    rw [pow_succ, pow_mul] at h
    exact (sub_lt_iff_lt_add'.mp h).le

end Real
