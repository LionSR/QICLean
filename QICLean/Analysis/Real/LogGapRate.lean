/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.GapRate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination

/-!
# Small- and large-gap behavior of the optimized rate

The simple bound `log(1+x)/e` has the optimal slope at zero. At high separation
the exact optimum is within one of `log x - (log log x)/2`. These are estimates
for the analytic propagation method, with no assumption that all physical systems
attain this correlation length.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace SineStrip

variable {x : ℝ}

/-- The weak-gap slope cannot exceed `1/e` in this family. -/
theorem optimalRate_le (hx : 0 < x) : optimalRate x ≤ x / exp 1 := by
  let s := 1 + gapParameter x
  have hs : 0 ≤ s := add_nonneg zero_le_one (gapParameter_nonneg x)
  rw [← spatialRate_max hx]
  have he : s ≤ exp s / exp 1 := by
    rw [← exp_sub]
    linarith [add_one_le_exp (s - 1)]
  have hd : exp s ≤ √(x ^ 2 + exp s ^ 2) :=
    le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx.le (exp_pos _) hd) hs).trans ?_
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ x / exp s)).trans_eq
    (by field_simp)

private theorem log_trial (hx : 0 < x) :
    √(x ^ 2 + exp (1 + log (1 + x) / 2) ^ 2) ≤ exp 1 * (1 + x / 2) := by
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [exp_add, mul_pow, sq (exp (log (1 + x) / 2)), ← exp_add, add_halves,
    exp_log (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two
    exp_one_gt_two.le 2) (sq_nonneg x)]

/-- Uniform logarithmic lower bound, with no implicit equation to solve. -/
theorem log_le_optimalRate (hx : 0 < x) :
    log (1 + x) / exp 1 ≤ optimalRate x := by
  have hl := log_nonneg (show 1 ≤ 1 + x by linarith)
  have hs : 0 ≤ 1 + log (1 + x) / 2 := by positivity
  refine le_trans ?_ (spatialRate_optimal hx hs).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hx.le (by positivity) (log_trial hx)) hs)
  field_simp
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + x)]

/-- Sharp leading coefficient as the separation goes to zero. -/
theorem tendsto_optimalRate_div :
    Tendsto (fun x ↦ optimalRate x / x) (𝓝[>] (0 : ℝ)) (𝓝 (1 / exp 1)) := by
  have hl : Tendsto (fun x : ℝ ↦ log (1 + x) / x) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun x : ℝ ↦ log (1 + x)) 1 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num))
    simpa [inv_mul_eq_div] using hd.tendsto_slope_zero_right
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.div_const (exp 1))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (log_le_optimalRate hx) hx.le
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (div_le_div_of_nonneg_right (optimalRate_le hx) hx.le).trans_eq (by field_simp)

theorem log_gapParameter (hx : 0 < x) :
    log x = 1 + gapParameter x + log (gapParameter x) / 2 := by
  have he := congrArg log (gapParameter_eq x)
  rw [log_mul (gapParameter_pos hx).ne' (by positivity), log_pow, log_pow, log_exp] at he
  push_cast at he
  linarith

/-- The first logarithmic correction at high separation, with absolute error one. -/
theorem optimalRate_large (hx : exp 2 ≤ x) :
    log x - log (log x) / 2 - 1 ≤ optimalRate x ∧
      optimalRate x ≤ log x - log (log x) / 2 := by
  have hx' := (exp_pos _).trans_le hx
  have h₀ : 2 ≤ log x := (le_log_iff_exp_le hx').mpr hx
  let t := gapParameter x
  have ht : 0 < t := gapParameter_pos hx'
  have he : log x = 1 + t + log t / 2 := log_gapParameter hx'
  have h₁ : 1 ≤ t := by linarith [log_le_sub_one_of_pos ht]
  have hl : t ≤ log x := by linarith [log_nonneg h₁]
  have hu : log x ≤ 2 * t := by linarith [log_le_sub_one_of_pos ht]
  have hh : log (log x) ≤ 1 + log t := by
    have h := log_le_log (by linarith : 0 < log x) hu
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) ht.ne'] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsq : optimalRate x ^ 2 = t * (1 + t) := sq_sqrt (by positivity : 0 ≤ t * (1 + t))
  have hl' : t ≤ optimalRate x := by nlinarith [optimalRate_pos hx']
  have hu' : optimalRate x ≤ t + 1 / 2 := by nlinarith
  exact ⟨by linarith [log_le_log ht hl], by linarith⟩

/-- The power paid by the spatial prefactor at the optimal distance exponent. -/
noncomputable def optimalPower (x : ℝ) : ℝ :=
  stripPower x (exp (1 + gapParameter x))

/-- Choose the unique maximizer of the asymptotic distance coefficient.
The constant `C` may be zero, as happens at an empty boundary. -/
theorem le_optimalRate {b R r C D B z η : ℝ}
    (hη : 0 < η) (hb : 0 < b) (hR : 0 < R) (hC : 0 ≤ C)
    (h : ∀ a : ℝ, 0 ≤ a → 1 ≤ a * R →
      z ≤ B * (C * exp (-(a * r))) ^ stripPower η (b * exp (a * R)) * D) :
    z ≤ B * C ^ optimalPower (η / b) * exp (-(optimalRate (η / b) * (r / R))) * D := by
  let x := η / b
  let s := 1 + gapParameter x
  have hx : 0 < x := div_pos hη hb
  have hs : 0 ≤ s := add_nonneg zero_le_one (gapParameter_nonneg _)
  have he : optimalRate (η / b) = s * optimalPower (η / b) := (spatialRate_max hx).symm
  have hs' : 1 ≤ s / R * R := by
    rw [div_mul_cancel₀ _ hR.ne']
    exact le_add_of_nonneg_right (gapParameter_nonneg x)
  refine (h (s / R) (div_nonneg hs hR.le) hs').trans_eq ?_
  rw [div_mul_cancel₀ _ hR.ne', stripPower_scale hb, mul_rpow hC (exp_pos _).le,
    ← exp_mul, he, show -(s / R * r) * stripPower (η / b) (exp s) =
      -(s * optimalPower (η / b) * (r / R)) by change -(s / R * r) * optimalPower _ = _; ring,
    ← mul_assoc B]
  rfl

end SineStrip
