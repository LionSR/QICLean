/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Basic

/-!
# Explicit exponential tails in Banach algebras

Retain the factorial of the first missing term. Near zero a comparison
of consecutive terms also gives a geometric bound.
-/

@[expose] public section

open Finset

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Factorial Taylor bound valid at all orders and all radii. -/
theorem norm_exp_sub_sum_le_factorial (A : 𝔸) (k : ℕ) :
    ‖exp A - ∑ i ∈ range k, (i.factorial : ℝ)⁻¹ • A ^ i‖ ≤
      ‖A‖ ^ k / k.factorial * Real.exp ‖A‖ := by
  have h := (hasSum_nat_add_iff' k).mpr (exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hr := expSeries_div_hasSum_exp ‖A‖
  rw [← Real.exp_eq_exp_ℝ] at hr
  refine h.norm_le_of_bounded (hr.mul_left _) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_pow_le A _) (by positivity)).trans ?_
  have hf : (n.factorial : ℝ) * k.factorial ≤ (n + k).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add n k)
  rw [← div_eq_inv_mul, div_mul_div_comm, pow_add, mul_comm (‖A‖ ^ n), mul_comm
    (k.factorial : ℝ)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf

/-- Geometric bound with denominator `1 - ‖A‖/(k+1)`. -/
theorem norm_exp_sub_sum_le_geometric (A : 𝔸) (k : ℕ) (hk : ‖A‖ < k + 1) :
    ‖exp A - ∑ i ∈ range k, (i.factorial : ℝ)⁻¹ • A ^ i‖ ≤
      ‖A‖ ^ k / k.factorial / (1 - ‖A‖ / (k + 1)) := by
  have h := (hasSum_nat_add_iff' k).mpr (exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hr := hasSum_geometric_of_lt_one (by positivity : 0 ≤ ‖A‖ / (k + 1))
    ((div_lt_one (by positivity)).mpr hk)
  rw [div_eq_mul_inv _ (1 - _)]
  refine h.norm_le_of_bounded (hr.mul_left _) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_pow_le A _) (by positivity)).trans ?_
  have hf : (k.factorial : ℝ) * (k + 1 : ℝ) ^ n ≤ (n + k).factorial := by
    rw [Nat.add_comm n]
    exact_mod_cast Nat.factorial_mul_pow_le_factorial (m := k) (n := n)
  rw [← div_eq_inv_mul, div_pow, div_mul_div_comm, pow_add, mul_comm (‖A‖ ^ n)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf

end NormedSpace
