/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.IntervalSineThreshold
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cosine weights on concentric intervals

The square of the two-step difference of a cosine is proportional to one minus
the square of the cosine at the intermediate point. This exchanges the two parities
when estimating the trial energy. A discrete primitive gives the required norm
estimate on both parities with the same leading term.
-/

@[expose] public section

open Real

namespace ProjectionGeometry.IntervalCosine

noncomputable section

variable {m n : ℕ}

/-- Weight vanishing at the two ends of the interval of length `m`. -/
def weight (m n : ℕ) : ℝ := cos (n * (π / m) / 2)

/-- Primitive of `(n + 1) (f n ^ 2 - f (n + 2) ^ 2)` for a step of length two. -/
def primitive (m n : ℕ) : ℝ :=
  let t := π / m
  sin ((n - 1 : ℝ) * t) / (2 * sin t) - (n - 1 : ℝ) * cos (n * t) / 2

private theorem angle_pos (hm : 2 ≤ m) : 0 < sin (π / m) := by
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  have hm' : (1 : ℝ) < m := by exact_mod_cast show 1 < m by omega
  exact div_lt_self pi_pos hm'

theorem weight_last (hm : 2 ≤ m) : weight m m = 0 := by
  rw [weight, mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0), cos_pi_div_two]

theorem weight_sq_le_one (m n : ℕ) : weight m n ^ 2 ≤ 1 := by
  rw [weight, cos_sq']
  exact sub_le_self _ (sq_nonneg _)

private theorem weight_sq (m n : ℕ) :
    weight m n ^ 2 = (1 + cos (n * (π / m))) / 2 := by
  rw [weight, cos_sq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem sub_nonneg (hn : n + 2 ≤ m) : 0 ≤ weight m n - weight m (n + 2) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast show 0 < m by omega
  have hn' : (n + 2 : ℝ) ≤ m := by exact_mod_cast hn
  rw [_root_.sub_nonneg, weight, weight]
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · push_cast
    rw [div_le_iff₀ (by norm_num), ← mul_div_assoc, div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_right hn' pi_pos.le, mul_nonneg hm.le pi_pos.le]
  · push_cast
    gcongr
    linarith

theorem sq_sub_bounds (hn : n + 2 ≤ m) :
    0 ≤ weight m n ^ 2 - weight m (n + 2) ^ 2 ∧
    (m : ℝ) * (weight m n ^ 2 - weight m (n + 2) ^ 2) ≤ 4 := by
  have hm : 2 ≤ m := by omega
  have ht := angle_pos hm
  have hn' : (n + 2 : ℝ) ≤ m := by exact_mod_cast hn
  let t := π / (m : ℝ)
  have he : weight m n ^ 2 - weight m (n + 2) ^ 2 = sin ((n + 1) * t) * sin t := by
    rw [weight_sq, weight_sq]
    push_cast
    have hd := cos_sub_cos (n * t) ((n + 2) * t)
    rw [show (n * t + (n + 2) * t) / 2 = (n + 1) * t by ring,
      show (n * t - (n + 2) * t) / 2 = -t by ring, sin_neg] at hd
    unfold t at *
    linarith only [hd]
  rw [he]
  constructor
  · refine mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by unfold t; positivity) ?_) ht.le
    unfold t
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hn' pi_pos.le, pi_pos]
  · have hs : sin ((n + 1) * t) * sin t ≤ t :=
      (mul_le_of_le_one_left ht.le (sin_le_one _)).trans (sin_le (by positivity))
    exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)).trans
      ((mul_div_cancel₀ π (by positivity : (m : ℝ) ≠ 0)).le.trans pi_lt_four.le)

theorem sub_sq (m n : ℕ) :
    (weight m n - weight m (n + 2)) ^ 2 =
      2 * (1 - cos (π / m)) * (1 - weight m (n + 1) ^ 2) := by
  let t := π / (m : ℝ)
  simp only [weight, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  change (cos (n * t / 2) - cos ((n + 2) * t / 2)) ^ 2 =
    2 * (1 - cos t) * (1 - cos ((n + 1) * t / 2) ^ 2)
  rw [cos_sub_cos, show (n * t / 2 + (n + 2) * t / 2) / 2 = (n + 1) * t / 2 by ring,
    show (n * t / 2 - (n + 2) * t / 2) / 2 = -(t / 2) by ring,
    sin_neg, cos_sq', mul_pow, neg_sq, sin_sq_eq_half_sub (t / 2),
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem primitive_zero (hm : 2 ≤ m) : primitive m 0 = 0 := by
  have ht := angle_pos hm
  simp only [primitive, Nat.cast_zero, zero_sub, neg_mul, one_mul, sin_neg, zero_mul, cos_zero]
  field_simp
  ring

theorem primitive_one (m : ℕ) : primitive m 1 = 0 := by simp [primitive]

theorem primitive_step (hm : 2 ≤ m) (n : ℕ) :
    primitive m (n + 2) - primitive m n =
      (weight m n ^ 2 - weight m (n + 2) ^ 2) * (n + 1 : ℝ) := by
  let t := π / (m : ℝ)
  have ht : 0 < sin t := angle_pos hm
  have hd : sin ((n + 2 - 1 : ℝ) * t) / (2 * sin t) -
      sin ((n - 1 : ℝ) * t) / (2 * sin t) = cos (n * t) := by
    rw [← sub_div, div_eq_iff (by positivity), sin_sub_sin,
      show ((n + 2 - 1 : ℝ) * t - (n - 1 : ℝ) * t) / 2 = t by ring,
      show ((n + 2 - 1 : ℝ) * t + (n - 1 : ℝ) * t) / 2 = n * t by ring]
    ring
  simp only [primitive, weight_sq, Nat.cast_add, Nat.cast_ofNat]
  unfold t at hd
  linarith only [hd]

theorem primitive_last (hm : 2 ≤ m) : primitive m m = m / 2 := by
  have ht := angle_pos hm
  have he := mul_div_cancel₀ π (by positivity : (m : ℝ) ≠ 0)
  simp only [primitive, sub_mul, he, one_mul, sin_pi_sub, cos_pi]
  field_simp
  ring

theorem primitive_penultimate (hm : 2 ≤ m) :
    primitive m (m - 1) = m * (1 - weight m (m - 1) ^ 2) - m / 2 := by
  let t := π / (m : ℝ)
  have ht : 0 < sin t := angle_pos hm
  have he : (m : ℝ) * t = π := mul_div_cancel₀ _ (by positivity)
  simp only [primitive, weight_sq, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
  rw [show ((m : ℝ) - 1 - 1) * (π / m) = π - 2 * t by
        change ((m : ℝ) - 1 - 1) * t = _
        linarith only [he],
    show ((m : ℝ) - 1) * (π / m) = π - t by
        change ((m : ℝ) - 1) * t = _
        linarith only [he],
    sin_pi_sub, cos_pi_sub, sin_two_mul]
  change 2 * sin t * cos t / (2 * sin t) - _ = _
  field_simp
  ring

end
end ProjectionGeometry.IntervalCosine
