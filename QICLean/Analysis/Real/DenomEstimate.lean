/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.NearCycle

/-!
# Reciprocal gap bounds accurate through the constant term

The tangent parameter `1/(2p)` cancels the dependence on the
first-order offset of the ring length from its prediction. For
the matching construction an explicit quadratic upper bound
controls the remaining exponential error.
-/

@[expose] public section

namespace Real

variable {p k : ℕ}

private theorem minorant (hp : 0 < (p : ℝ)) (y : ℝ) :
    p * y / 2 - 1 / 4 ≤ (p : ℝ) ^ 2 * (exp y - 1 - y) := by
  have ht := exp_shifted_minorant (by positivity : 0 ≤ 1 / (2 * (p : ℝ))) y
  have he : p * y / 2 - 1 / 4 =
      (p : ℝ) ^ 2 * (1 / (2 * (p : ℝ)) * y - (1 / (2 * (p : ℝ))) ^ 2) := by
    field_simp
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (by linarith only [ht]) (sq_nonneg _)

/-- Uniform lower bound on the normalized denominator, for all
half-lengths at least half the order. -/
theorem cycleDenom_lower (hk : 0 < k) (hp : k ≤ 2 * p) :
    (k : ℝ) - cycleRate / 2 - 3 / 2 / k ≤ cycleConstant * cycleDenom p k := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hh : (k : ℝ) ≤ 2 * p := by exact_mod_cast hp
  have hb := (cycleShift_bounds (by omega : 0 < p) k).2
  have hb' : (p : ℝ) * cycleShift p k ≤ k / 2 := by
    have h := mul_le_mul_of_nonneg_left hb hp₀.le
    rwa [← mul_div_assoc, mul_div_cancel₀ _ hp₀.ne'] at h
  have hb₀ : cycleShift p k ≤ 1 := by
    apply le_of_mul_le_mul_left _ hp₀
    linarith
  have he : 3 / 4 ≤ (p : ℝ) * (3 / 2 / k) := by
    field_simp
    linarith
  apply le_of_mul_le_mul_left _ hp₀
  rw [cycleDenom_eq]
  have h := minorant hp₀ (cyclePhase p k)
  rw [cyclePhase_eq] at h
  linarith only [hb', hb₀, he, h]

/-- An upper bound at the nearest even candidate. -/
theorem NearCycle.denom_upper (h : NearCycle p k) :
    cycleConstant * cycleDenom p k ≤ (k : ℝ) - cycleRate / 2 + 3 / k := by
  have hk : 0 < k := by have := h.order; omega
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast h.pos
  have hh := mul_le_mul_of_nonneg_left (exp_quadratic_small h.phase.2) (sq_nonneg (p : ℝ))
  have hs := pow_le_pow_left₀ (abs_nonneg _) h.phase.1 2
  rw [sq_abs] at hs
  have hb := mul_le_mul_of_nonneg_left h.shift.1 hp₀.le
  rw [mul_sub, mul_div_cancel₀ _ hp₀.ne'] at hb
  have he : 3 * (21 / 32) ≤ (p : ℝ) * (3 / k) := by
    field_simp
    linarith only [h.length.1]
  apply le_of_mul_le_mul_left _ hp₀
  rw [cycleDenom_eq]
  linarith only [hh, hs, hb, he]

end Real
