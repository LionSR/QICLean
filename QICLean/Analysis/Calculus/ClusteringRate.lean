/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.CauchyTilt
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Optimizing the Gaussian clustering exponent

For a separation `η` and growth `v` the best exponential tilt is `min v η`. Taking
`q = 2 θ L` and `T = q/η` balances the spectral error, the short-time integral with a
spatial weight `exp(-L)`, and the discarded times. The range `q < 1` is covered by norm
bounds in applications. No system size or gap enters the prefactor.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace GaussianFilter

variable {η v : ℝ}

/-- Fraction of the spatial exponent retained by the optimized Gaussian estimate. -/
noncomputable def clusteringPower (η v : ℝ) : ℝ :=
  η ^ 2 / (η ^ 2 + 2 * (v - min v η) * η + (min v η) ^ 2)

private theorem denom_pos (hη : 0 < η) (v : ℝ) :
    0 < η ^ 2 + 2 * (v - min v η) * η + (min v η) ^ 2 := by
  have := sub_nonneg.mpr (min_le_left v η)
  positivity

theorem clusteringPower_pos (hη : 0 < η) (v : ℝ) : 0 < clusteringPower η v :=
  div_pos (sq_pos_of_pos hη) (denom_pos hη v)

theorem clusteringPower_le_one (hη : 0 < η) (v : ℝ) : clusteringPower η v ≤ 1 := by
  apply (div_le_one (denom_pos hη v)).mpr
  have := sub_nonneg.mpr (min_le_left v η)
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)

/-- The small-gap branch is linear in the separation. -/
theorem clusteringPower_of_le (hη : 0 < η) (h : η ≤ v) :
    clusteringPower η v = η / (2 * v) := by
  rw [clusteringPower, min_eq_right h,
    show η ^ 2 + 2 * (v - η) * η + η ^ 2 = 2 * v * η by ring, sq]
  exact mul_div_mul_right _ _ hη.ne'

/-- The large-gap branch tends to the whole spatial exponent. -/
theorem clusteringPower_of_ge (h : v ≤ η) :
    clusteringPower η v = η ^ 2 / (η ^ 2 + v ^ 2) := by
  simp [clusteringPower, min_eq_left h]

/-- No other allowed tilt gives a larger balanced power in this estimate. -/
theorem tilt_le_clusteringPower (hη : 0 < η) {u : ℝ} (hu : u ≤ v) :
    η ^ 2 / (η ^ 2 + 2 * (v - u) * η + u ^ 2) ≤ clusteringPower η v := by
  apply div_le_div_of_nonneg_left (sq_nonneg _) (denom_pos hη v)
  rcases le_total v η with h | h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]
  rw [min_eq_right h]
  nlinarith [sq_nonneg (u - η)]

/-- At the optimal tilt the spatial, spectral and time-tail exponents agree. -/
theorem balanced_exponents (hη : 0 < η) (v L : ℝ) :
    let q := 2 * clusteringPower η v * L
    (-L) + ((v - min v η) * (q / η) + (q / η ^ 2) * (min v η) ^ 2 / 2) = -q / 2 := by
  dsimp only [clusteringPower]
  set d := η ^ 2 + 2 * (v - min v η) * η + (min v η) ^ 2 with hd
  have hd0 : 0 < d := denom_pos hη v
  field_simp
  rw [hd]
  ring

/-- At the balanced variance the normalized Cauchy denominator on the discarded
times costs at most `1/2`. -/
theorem kernel_inv_zero_le_window {q : ℝ} (hq : 1 ≤ q) (hη : 0 < η) :
    kernel (q / η ^ 2).toNNReal⁻¹ 0 ≤ q / η / 2 := by
  have hq' : 0 < q := by linarith
  rw [kernel_inv_zero_eq_sqrt, Real.coe_toNNReal _ (by positivity), sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [pi_gt_three]

/-- All three exponential scales match exactly. This form retains an arbitrary
norm factor `D` and passes directly to operator inequalities. -/
theorem balanced_cauchy_error_le (hη : 0 < η) (hv : 0 ≤ v) {L D q ε : ℝ}
    (hD : 0 ≤ D) (hε : 0 < ε) (hq : 1 ≤ q) (heq : q = 2 * clusteringPower η v * L) :
    let T := q / η
    let h := (q / η ^ 2).toNNReal
    kernel h⁻¹ 0 * (2 * D * exp (-L) *
        (∫ t in Icc (-T) T, cauchyProfile ε v t ∂gaussianReal 0 h) +
      (2 * D / T) * exp (-T ^ 2 / (2 * (h : ℝ)))) ≤
      13 / 3 * exp (-q / 2) * D := by
  intro T h
  have hq' : 0 < q := by linarith
  have hT : 0 < T := by unfold T; positivity
  have hh : 0 < h := Real.toNNReal_pos.mpr (by positivity)
  have hh' : (h : ℝ) = q / η ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hb : -L + ((v - min v η) * T + (h : ℝ) * (min v η) ^ 2 / 2) = -q / 2 := by
    unfold T
    rw [hh', heq]
    exact balanced_exponents hη v L
  have he := integral_cauchyProfile_le_tilt hh hε hT.le (le_min hv hη.le) (min_le_left v η)
  have hs : kernel h⁻¹ 0 * (2 * D * exp (-L) *
      (∫ t in Icc (-T) T, cauchyProfile ε v t ∂gaussianReal 0 h)) ≤
      10 / 3 * exp (-q / 2) * D := by
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * D * exp (-L))).trans_eq ?_
    rw [← hb, exp_add (-L)]
    ring
  have htail : kernel h⁻¹ 0 * (2 * D / T) ≤ D := by
    refine (mul_le_mul_of_nonneg_right (kernel_inv_zero_le_window hq hη)
      (by positivity : 0 ≤ 2 * D / T)).trans_eq ?_
    change T / 2 * (2 * D / T) = D
    field_simp
  have ht : -T ^ 2 / (2 * (h : ℝ)) = -q / 2 := by
    unfold T
    rw [hh']
    field_simp
  rw [mul_add, ← mul_assoc (kernel h⁻¹ 0) (2 * D / T), ht]
  linarith [mul_le_mul_of_nonneg_right htail (exp_pos (-q / 2)).le]

end GaussianFilter
