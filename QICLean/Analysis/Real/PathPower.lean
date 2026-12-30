/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.PathEstimate
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Conversion to normalized temperature and distance

For an incident cost `x = κ u`, Bernoulli's inequality converts the
path estimates to powers of `u / (1 + u)`. In particular the exponent
`m / (2κ)` works with the same numerical constant as the estimate
before conversion.
-/

@[expose] public section

open scoped Real

namespace Real

variable {κ u a d y b : ℝ} {m : ℕ}

/-- Every exponent up to `min(1,d/(e κ))` is available. -/
theorem pathDecay_le_rpow (hd : 0 < d) (hu : 0 ≤ u) (hk : 0 < κ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (had : a * κ ≤ d / exp 1) :
    pathDecay d (κ * u) ≤ (u / (1 + u)) ^ a := by
  refine (pathDecay_le_div hd (mul_nonneg hk.le hu)).trans ?_
  rcases eq_or_lt_of_le hu with he | h
  · rw [← he, mul_zero, zero_div]
    positivity
  have hs : -1 ≤ u⁻¹ := by linarith [inv_pos.mpr h]
  have ht := rpow_one_add_le_one_add_mul_self hs ha ha1
  have hpos : 0 < 1 + u⁻¹ := by positivity
  rw [show u / (1 + u) = (1 + u⁻¹)⁻¹ by field_simp; ring, Real.inv_rpow hpos.le]
  rw [le_inv_comm₀ (by positivity) (by positivity), inv_div, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right ht (mul_nonneg hk.le hu)).trans ?_
  rw [show (1 + a * u⁻¹) * (κ * u) = κ * u + a * κ by field_simp]
  exact add_le_add le_rfl had

private theorem normalized_power {C : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hd : 0 < d) (hu : 0 ≤ u) (hk : 0 < κ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (had : a * κ ≤ d / exp 1) :
    C * (b * (κ * u)) * pathDecay d (κ * u) ^ (m - 1) ≤
      C * κ * (1 + u) * b * (u / (1 + u)) ^ (a * (m : ℝ)) := by
  have hz := pathDecay_nonneg hd (mul_nonneg hk.le hu)
  have hq := pathDecay_le_rpow hd hu hk ha ha1 had
  have hu' : 0 ≤ u / (1 + u) := by positivity
  rw [Real.rpow_mul_natCast hu']
  rcases m with _ | n
  · simp only [Nat.zero_sub, pow_zero, mul_one]
    nlinarith [show 0 ≤ C * κ * b by positivity]
  have h0 : u / (1 + u) ≤ (u / (1 + u)) ^ a := by
    rcases eq_or_lt_of_le hu' with h | h
    · exact h.symm.trans_le (by positivity)
    exact (rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_ge h
      (div_le_one_of_le₀ (by linarith) (by positivity)) ha1)
  rw [Nat.succ_sub_one, pow_succ', ← mul_assoc _ ((u / (1 + u)) ^ a)]
  refine mul_le_mul ?_ (pow_le_pow_left₀ hz hq n) (pow_nonneg hz _) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by positivity))
  field_simp
  exact le_of_eq (by ring)

namespace PathEstimate

/-- Tunable normalized decay, retaining the full high-temperature power
in the unnormalized version. -/
theorem rpow (h : PathEstimate y (κ * u) b m) (hd : 0 < d) (hlt : d < π)
    (hu : 0 ≤ u) (hk : 0 < κ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (had : a * κ ≤ d / exp 1) :
    y ≤ max (exp 2) (exp 1 ^ 2 * d / 6 * (π / (π - d)) ^ 3) * κ *
      (1 + u) * b * (u / (1 + u)) ^ (a * (m : ℝ)) :=
  (h.decay hd hlt).trans (normalized_power ((exp_pos 2).le.trans (le_max_left _ _))
    h.boundary_nonneg hd hu hk ha ha1 had)

/-- Normalized distance decay with an explicit numerical constant. -/
theorem rpow_distance {r D : ℕ} (h : PathEstimate y (κ * u) b (D ⌈/⌉ r))
    (hr : 0 < r) (hu : 0 ≤ u) (hk : 1 ≤ κ) :
    y ≤ 16 * κ * (1 + u) * b * (u / (1 + u)) ^ (1 / (2 * r * κ) * (D : ℝ)) := by
  have hk0 := zero_lt_one.trans_le hk
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ha : 0 ≤ 1 / (2 * κ) := by positivity
  have ha1 : 1 / (2 * κ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have had : 1 / (2 * κ) * κ ≤ π / 2 / exp 1 := by
    rw [show 1 / (2 * κ) * κ = 1 / 2 by field_simp, le_div_iff₀ (exp_pos _)]
    linarith [pi_gt_three, exp_one_lt_d9]
  rcases eq_or_lt_of_le hu with he | hpos
  · have hzero := h.area
    rw [← he, mul_zero, mul_zero] at hzero
    exact hzero.trans (by have := h.boundary_nonneg; positivity)
  refine (h.half_pi.trans (normalized_power (by norm_num) h.boundary_nonneg
    (half_pos pi_pos) hu hk0 ha ha1 had)).trans ?_
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity)) ?_)
      (by have := h.boundary_nonneg; positivity)
  have hD : D ≤ r * (D ⌈/⌉ r) := (ceilDiv_le_iff_le_mul hr).mp le_rfl
  have hD' : (D : ℝ) ≤ r * (↑(D ⌈/⌉ r) : ℝ) := by exact_mod_cast hD
  field_simp
  linarith

end PathEstimate
end Real
