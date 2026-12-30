/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Centering a finite phase profile

An arc of angular length `b ≤ π` lies in the disk of radius `sin (b/2)`
about its chord midpoint. For longer arcs use the unit disk.
-/

@[expose] public section

open Real

namespace Real

/-- Radius of the smallest disk enclosing an arc of length `b ≥ 0`. -/
noncomputable def arcRadius (b : ℝ) : ℝ := sin (min (b / 2) (π / 2))

theorem arcRadius_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ arcRadius b :=
  sin_nonneg_of_nonneg_of_le_pi (le_min (by positivity) (by positivity))
    ((min_le_right _ _).trans (by linarith [pi_pos]))

theorem arcRadius_le_one (b : ℝ) : arcRadius b ≤ 1 := sin_le_one _

theorem arcRadius_le_half {b : ℝ} (hb : 0 ≤ b) : arcRadius b ≤ b / 2 :=
  (sin_le (le_min (by positivity) (by positivity))).trans (min_le_left _ _)

theorem arcRadius_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    arcRadius a ≤ arcRadius b :=
  sin_le_sin_of_le_of_le_pi_div_two (by have := pi_pos; exact le_min (by linarith) (by linarith))
    (min_le_right _ _) (by gcongr)

end Real

namespace Complex

private theorem arc_norm_sq (x b : ℝ) :
    ‖exp (x * I) - (Real.cos b : ℂ)‖ ^ 2 =
      1 - 2 * Real.cos b * Real.cos x + Real.cos b ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [sub_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
    sub_im, add_im, mul_I_im, zero_add, sub_zero]
  linarith [Real.sin_sq_add_cos_sq x]

/-- Sharp chord length, including phase differences beyond one turn. -/
theorem norm_phase_sub_phase_sq (x y : ℝ) :
    ‖exp (x * I) - exp (y * I)‖ ^ 2 = 4 * Real.sin ((x - y) / 2) ^ 2 := by
  have ht := arc_norm_sq (x - y) 0
  rw [Real.cos_zero, ofReal_one] at ht
  rw [show exp (x * I) - exp (y * I) =
      (exp (↑(x - y) * I) - 1) * exp (y * I) by
        rw [sub_mul, one_mul, ← exp_add, ofReal_sub, sub_mul, sub_add_cancel],
    norm_mul, norm_exp_ofReal_mul_I, mul_one, ht, Real.sin_sq_eq_half_sub,
    mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  ring

/-- Enclose any finite family of phases known to lie on a common
real interval. The empty family and zero diameter are included. -/
theorem exists_phase_center {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hd : ∀ i ∈ S, ∀ j ∈ S, |x i - x j| ≤ b) :
    ∃ c : ℂ, ∀ i ∈ S, ‖exp (x i * I) - c‖ ≤ arcRadius b := by
  by_cases hw : π ≤ b
  · refine ⟨0, fun i _ ↦ ?_⟩
    rw [sub_zero, norm_exp_ofReal_mul_I, arcRadius, min_eq_right (by linarith),
      Real.sin_pi_div_two]
  rcases S.eq_empty_or_nonempty with hS | hS
  · exact ⟨0, by simp [hS]⟩
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image x hS
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image x hS
  let u := (x i + x j) / 2
  refine ⟨(Real.cos (b / 2) : ℂ) * exp (u * I), fun k hk ↦ ?_⟩
  have hk' : |x k - u| ≤ b / 2 := by
    have h := (le_abs_self _).trans (hd j hj i hi)
    unfold u
    exact abs_le.mpr ⟨by linarith [hmin k hk], by linarith [hmax k hk]⟩
  have hc : Real.cos (b / 2) ≤ Real.cos (x k - u) := by
    rw [← Real.cos_abs (x k - u)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hk'
  have hc' : 0 ≤ Real.cos (b / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  refine le_of_sq_le_sq ?_ (arcRadius_nonneg hb)
  rw [show exp (x k * I) - (Real.cos (b / 2) : ℂ) * exp (u * I) =
      (exp (↑(x k - u) * I) - (Real.cos (b / 2) : ℂ)) * exp (u * I) by
        rw [sub_mul, ← exp_add, ofReal_sub, sub_mul, sub_add_cancel],
    norm_mul, norm_exp_ofReal_mul_I, mul_one, arc_norm_sq, arcRadius,
    min_eq_left (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hc hc', Real.sin_sq_add_cos_sq (b / 2)]

end Complex
