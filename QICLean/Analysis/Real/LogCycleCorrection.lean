/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SublinearCycles
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Correction when replacing the discrete base by an exponential

The difference between `1/p` and `log (1+1/p)` becomes visible at
orders of size `p²`. A uniform logarithm remainder quantifies the
resulting change of scale.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

variable {x : ℝ} {p : ℕ} {P : ℕ → ℕ}

/-- Quadratic logarithm approximation with an explicit cubic remainder. -/
theorem log_one_add_quadratic (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    |log (1 + x) - x + x ^ 2 / 2| ≤ 2 * x ^ 3 := by
  have h := abs_log_sub_add_sum_range_le (x := -x)
    (by rw [abs_neg, abs_of_nonneg hx]; linarith) 2
  norm_num [Finset.sum_range_succ, abs_of_nonneg hx] at h
  refine le_trans (b := |(-x + x ^ 2 / 2) + log (1 + x)|) (by exact le_of_eq (by
    congr 1; ring)) (h.trans ?_)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hx' (pow_nonneg hx 3)]

theorem log_cycleRatio_error (hp : 2 ≤ p) :
    |(p : ℝ) ^ 2 * (1 / (p : ℝ) - log (cycleRatio p)) - 1 / 2| ≤ 2 / (p : ℝ) := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h := log_one_add_quadratic (by positivity : 0 ≤ 1 / (p : ℝ))
    (one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast hp))
  have he : (p : ℝ) ^ 2 * (1 / (p : ℝ) - log (cycleRatio p)) - 1 / 2 =
      -((p : ℝ) ^ 2 * (log (1 + 1 / (p : ℝ)) - 1 / p + (1 / (p : ℝ)) ^ 2 / 2)) := by
    unfold cycleRatio
    field_simp
    ring
  rw [he, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  field_simp

theorem tendsto_cycleRatio_error (hp : Tendsto (fun k ↦ (P k : ℝ)) atTop atTop) :
    Tendsto (fun k ↦ (P k : ℝ) ^ 2 * (1 / (P k : ℝ) - log (cycleRatio (P k))))
      atTop (𝓝 (1 / 2)) := by
  have hz : Tendsto (fun k ↦ 2 / (P k : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hp
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hz
  filter_upwards [hp.eventually (eventually_ge_atTop 2)] with k hk
  rw [Real.dist_eq]
  exact log_cycleRatio_error (by exact_mod_cast hk)

theorem exp_div_cycleRatio_pow {k : ℕ} (hp : 0 < p) :
    exp (k / (p : ℝ)) / cycleRatio p ^ k =
      exp ((k : ℝ) / p ^ 2 * ((p : ℝ) ^ 2 * (1 / p - log (cycleRatio p)))) := by
  have hh : cycleRatio p ^ k = exp (k * log (cycleRatio p)) := by
    rw [exp_natCast_mul, exp_log (cycleRatio_pos _)]
  rw [hh, ← exp_sub]
  congr 1
  field_simp

/-- The continuous-base approximation needs a nontrivial correction
at the square-root system scale. -/
theorem tendsto_cycleRatio_correction (hp : Tendsto (fun k ↦ (P k : ℝ)) atTop atTop)
    (h : Tendsto (fun k : ℕ ↦ (k : ℝ) / (P k : ℝ) ^ 2) atTop (𝓝 x)) :
    Tendsto (fun k : ℕ ↦ exp (k / (P k : ℝ)) / cycleRatio (P k) ^ k)
      atTop (𝓝 (exp (x / 2))) := by
  rw [div_eq_mul_one_div x]
  refine (h.mul (tendsto_cycleRatio_error hp)).rexp.congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0)] with k hk
  exact (exp_div_cycleRatio_pow (Nat.cast_pos.mp hk)).symm

/-- Below the square-root scale the exponential replacement
underestimates the gap by an unbounded factor. -/
theorem tendsto_cycleRatio_correction_atTop (hp : Tendsto (fun k ↦ (P k : ℝ)) atTop atTop)
    (h : Tendsto (fun k : ℕ ↦ (k : ℝ) / (P k : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun k : ℕ ↦ exp (k / (P k : ℝ)) / cycleRatio (P k) ^ k) atTop atTop := by
  refine (tendsto_exp_atTop.comp
    (h.atTop_mul_pos (by norm_num) (tendsto_cycleRatio_error hp))).congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0)] with k hk
  exact (exp_div_cycleRatio_pow (Nat.cast_pos.mp hk)).symm

end Real
