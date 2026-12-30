/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.TiltPenalty
public import QICLean.Analysis.Real.EffectiveField
import QICLean.Analysis.Real.PolarizationBounds

/-!
# Stability moduli of the tilted moment cost

At nonnegative field the log-cosh comparison has a second-order
cost suppressed by `sech²(t/2)`. A separate comparison with the
Specht curve captures the divergence near trace norm two.
-/

@[expose] public section

open Set

namespace Real

variable {q t a : ℝ}

theorem one_sub_tanh_sq_eq_inv_cosh_sq (x : ℝ) :
    1 - tanh x ^ 2 = 1 / cosh x ^ 2 := by
  rw [tanh_eq_sinh_div_cosh]
  have h := cosh_pos x
  field_simp
  linarith only [cosh_sq_sub_sinh_sq x]

/-- If the reference field is nonnegative, the Hessian decreases
along every positive increment. -/
theorem binaryGibbsCost_le_of_ge {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    binaryGibbsCost x y ≤ (x - y) ^ 2 / (2 * cosh y ^ 2) := by
  obtain ⟨c, hc, he⟩ := binaryGibbsCost_mean_value x y
  have h : y ≤ x + c * (y - x) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hc.2.le) (sub_nonneg.mpr hxy)]
  rw [he, div_mul_eq_div_div, div_eq_mul_one_div _ (cosh y ^ 2),
    ← one_sub_tanh_sq_eq_inv_cosh_sq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (pow_le_pow_left₀ (tanh_nonneg hy) (strictMono_tanh.monotone h) 2) _) (by positivity)

/-- Centered moment cost at fixed field with exact quadratic coefficient. -/
theorem tiltPenalty_le_quadratic (hq : q ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    tiltPenalty q t a ≤ 2 * tanh (t / 2) * a + a ^ 2 / (2 * cosh (t / 2) ^ 2) := by
  have h := binaryGibbsCost_le_of_ge (show 0 ≤ t / 2 by positivity)
    (show t / 2 ≤ (t + a) / 2 by linarith)
  rw [show (t + a) / 2 - t / 2 = a / 2 by ring] at h
  unfold binaryGibbsCost at h
  rw [show a ^ 2 / (2 * cosh (t / 2) ^ 2) = 4 * ((a / 2) ^ 2 / (2 * cosh (t / 2) ^ 2)) by ring]
  linarith only [tiltPenalty_le_log_cosh hq ht ha, h]

/-- Same estimate with a nonlinear correction controlling large deviations. -/
theorem tiltPenalty_le_logSpecht (hq : q ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    tiltPenalty q t a ≤ 2 * tanh (t / 2) * a + logSpecht (2 * a) := by
  let z := binaryTilt q (2 * t)
  have hz : z ∈ Icc (0 : ℝ) 1 := binaryTilt_mem hq _
  have h : binaryPartition z (2 * a) = 1 + expSecant (2 * a) * (2 * a * z) := by
    rcases ha.eq_or_lt with rfl | ha
    · simp [binaryPartition]
    rw [binaryPartition, expSecant, ite_eq_right (by positivity)]
    field_simp
    ring
  have hb := log_sub_le_logSpecht (by positivity) (binaryPartition_pos hz _) h.le
  unfold z at hb
  rw [binaryPartition_tilt hq, log_div (binaryPartition_pos hq _).ne'
    (binaryPartition_pos hq _).ne', ← mul_add] at hb
  unfold tiltPenalty
  linarith only [hb, mul_le_mul_of_nonneg_right (binaryTilt_sub_le_tanh hq ht) ha]

/-- Optimize an affine family with quadratic cost. The square-root
coefficient is the reciprocal hyperbolic cosine of the half field. -/
theorem le_tanh_add_sqrt_of_tiltPenalty {d E : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) (h : ∀ a : ℝ, 0 ≤ a → d * a - tiltPenalty q t a ≤ E) :
    d ≤ 2 * tanh (t / 2) + √(2 * E) / cosh (t / 2) := by
  have hc := cosh_pos (t / 2)
  rw [← sub_le_iff_le_add', le_div_iff₀ hc]
  rcases le_total d (2 * tanh (t / 2)) with hd | hd
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) hc.le).trans (sqrt_nonneg _)
  let a := (d - 2 * tanh (t / 2)) * cosh (t / 2) ^ 2
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg _)
  have hu := tiltPenalty_le_quadratic hq ht ha
  have he : a ^ 2 / (2 * cosh (t / 2) ^ 2) = ((d - 2 * tanh (t / 2)) * cosh (t / 2)) ^ 2 / 2 := by
    unfold a
    field_simp
  rw [he] at hu
  apply le_sqrt_of_sq_le
  have hh := h a ha
  unfold a at hu hh
  linarith only [hu, hh]

end Real
