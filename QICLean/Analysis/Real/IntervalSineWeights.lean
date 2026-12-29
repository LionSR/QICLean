/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import QICLean.Init.EmptyIndex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Sine weights on concentric intervals

For a window of length `m`, give the increments of its nested intervals of lengths
`m, m - 2, …` the weights `f n = (m + 1) sin (n θ) / n`, where `θ = π / (2 (m + 1))`.
At zero use the continuous value. These weights decrease from `π/2` towards `1`.
Their two-step differences are at most `2 / (m + 1)`.

After multiplication by the interval length the profile is a Dirichlet sine.
Its second difference will cancel the interior energies of the trial vector.
-/

@[expose] public section

open Real

namespace ProjectionGeometry

noncomputable section

private theorem sin_cos_aux_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    0 ≤ (x ^ 2 - 2) * sin x + 2 * x * cos x := by
  let g : ℝ → ℝ := fun y ↦ (y ^ 2 - 2) * sin y + 2 * y * cos y
  have hd (y : ℝ) : HasDerivAt g (y ^ 2 * cos y) y := by
    have hd₁ := (((hasDerivAt_id' y).pow 2).sub_const 2).mul (hasDerivAt_sin y)
    have hd₂ := ((hasDerivAt_id' y).const_mul 2).mul (hasDerivAt_cos y)
    convert hd₁.add hd₂ using 1
    simp only [Pi.pow_apply]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    exact mul_nonneg (sq_nonneg _) (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hy.1], hy.2.le⟩)
  simpa [g] using hmono ⟨le_rfl, hx.trans hx'⟩ ⟨hx, hx'⟩ hx

private theorem neg_deriv_sinc_bounds {x : ℝ} (hx : 0 < x) (hx' : x < π / 2) :
    0 ≤ (sin x - x * cos x) / x ^ 2 ∧ (sin x - x * cos x) / x ^ 2 ≤ 4 / π ^ 2 := by
  let g : ℝ → ℝ := fun y ↦ (sin y - y * cos y) / y ^ 2
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt g (((y ^ 2 - 2) * sin y + 2 * y * cos y) / y ^ 3) y := by
    have hd₁ := (hasDerivAt_sin y).sub ((hasDerivAt_id' y).mul (hasDerivAt_cos y))
    convert hd₁.div ((hasDerivAt_id' y).pow 2) (by dsimp; positivity) using 1
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    field_simp
    ring
  have hmono : MonotoneOn g (Set.Icc x (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy ↦ (hd y (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy ↦
        (hd y (hx.trans_le (interior_subset hy).1)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    have hy₀ := hx.trans hy.1
    rw [(hd y hy₀).deriv]
    exact div_nonneg (sin_cos_aux_nonneg hy₀.le hy.2.le) (by positivity)
  constructor
  · have hc := cos_le_sinc (show |x| < π / 2 by rwa [abs_of_pos hx])
    rw [sinc_of_ne_zero hx.ne', le_div_iff₀ hx, mul_comm] at hc
    exact div_nonneg (sub_nonneg.mpr hc) (sq_nonneg _)
  · refine (hmono ⟨le_rfl, hx'.le⟩ ⟨hx'.le, le_rfl⟩ hx'.le).trans (le_of_eq ?_)
    simp only [g, sin_pi_div_two, cos_pi_div_two, mul_zero, sub_zero]
    field_simp
    ring

/-- On the first quarter-period `sinc` decreases with slope of magnitude at most `4/π²`. -/
theorem sinc_sub_sinc_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ π / 2) :
    0 ≤ sinc x - sinc y ∧ sinc x - sinc y ≤ 4 / π ^ 2 * (y - x) := by
  have hd : ∀ u ∈ Set.Ioo x y, HasDerivAt sinc ((cos u * u - sin u) / u ^ 2) u := by
    intro u hu
    have hu₀ := hx.trans_lt hu.1
    have hd := (hasDerivAt_sin u).div (hasDerivAt_id' u) hu₀.ne'
    rw [mul_one] at hd
    exact hd.congr_of_eventuallyEq ((eventually_ne_nhds hu₀.ne').mono fun _ h ↦ sinc_of_ne_zero h)
  obtain ⟨u, hu, h⟩ := exists_hasDerivAt_eq_slope _ _ hxy continuous_sinc.continuousOn hd
  have hp := sub_pos.mpr hxy
  have hs : sinc x - sinc y = (sin u - u * cos u) / u ^ 2 * (y - x) := by
    rw [show sin u - u * cos u = -(cos u * u - sin u) by ring, neg_div, h]
    field_simp
    ring
  obtain ⟨h₀, h₁⟩ := neg_deriv_sinc_bounds (hx.trans_lt hu.1) (hu.2.trans_le hy)
  rw [hs]
  exact ⟨mul_nonneg h₀ hp.le, mul_le_mul_of_nonneg_right h₁ hp.le⟩

/-- A normalized sine divided by the interval length, with its continuous value at zero. -/
def intervalSineWeight (m n : ℕ) : ℝ := π / 2 * sinc (n * (π / (2 * (m + 1))))

variable {m n : ℕ}

/-- The normalization keeps all the weights between `1` and `π / 2`. -/
theorem intervalSineWeight_bounds (hn : n ≤ m) :
    1 ≤ intervalSineWeight m n ∧ intervalSineWeight m n ≤ π / 2 := by
  have h : n * (π / (2 * ((m : ℝ) + 1))) < π / 2 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith [pi_pos, mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ m by exact_mod_cast hn) pi_pos.le]
  have hle := (sinc_sub_sinc_bounds (by positivity) h le_rfl).1
  refine ⟨?_, mul_le_of_le_one_right (by positivity) (sinc_le_one _)⟩
  unfold intervalSineWeight
  rw [sinc_of_ne_zero (by positivity : π / 2 ≠ 0), sin_pi_div_two] at hle
  rw [← div_le_iff₀' (by positivity : 0 < π / 2)]
  exact sub_nonneg.mp hle

/-- The cost of passing to the interval obtained by adding one point at each end. -/
theorem intervalSineWeight_sub_bounds (hn : n + 2 ≤ m) :
    0 ≤ intervalSineWeight m n - intervalSineWeight m (n + 2) ∧
      intervalSineWeight m n - intervalSineWeight m (n + 2) ≤ 2 / (m + 1) := by
  let θ : ℝ := π / (2 * (m + 1))
  have hp : 0 < θ := by unfold θ; positivity
  have h : (n + 2 : ℝ) * θ ≤ π / 2 := by
    have hn' : (n : ℝ) + 2 ≤ m := by exact_mod_cast hn
    unfold θ
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith [pi_pos, mul_le_mul_of_nonneg_right hn' pi_pos.le]
  obtain ⟨h₀,h₁⟩ := sinc_sub_sinc_bounds (show 0 ≤ (n : ℝ) * θ by positivity)
    (by linarith : (n : ℝ) * θ < (n + 2 : ℝ) * θ) h
  unfold intervalSineWeight
  push_cast
  rw [← mul_sub]
  refine ⟨mul_nonneg (by positivity) h₀, (mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ π / 2)).trans (le_of_eq ?_)⟩
  unfold θ
  field_simp
  ring

theorem length_mul_intervalSineWeight (m n : ℕ) :
    n * intervalSineWeight m n =
      (m + 1) * sin (n * (π / (2 * (m + 1)))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [intervalSineWeight, sinc_of_ne_zero (by positivity)]
  field_simp

end
end ProjectionGeometry
