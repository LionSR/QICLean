/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.TiltPenalty
import QICLean.Analysis.Real.PolarizationBounds

/-!
# Thermal response under addition of local field budgets

The half-field hyperbolic tangent is subadditive. The sensitivity
to entropy error decreases with total field. Capping their sum at
the trace-norm diameter preserves subadditivity.
-/

@[expose] public section

open Finset

namespace Real

/-- Response radius for coupling budget `t` and entropy error `E`. -/
noncomputable def thermalResponse (t E : ℝ) :=
  min 2 (2 * tanh (t / 2) + √(2 * E) / cosh (t / 2))

variable {s t : ℝ}

/-- The exact slack in subadditivity at nonnegative fields. -/
theorem tanh_half_add_gap (s t : ℝ) :
    tanh (s / 2) + tanh (t / 2) - tanh ((s + t) / 2) =
      tanh (s / 2) * tanh (t / 2) * tanh ((s + t) / 2) := by
  rw [tanh_half_eq_exp_sub_div, tanh_half_eq_exp_sub_div, tanh_half_eq_exp_sub_div, exp_add]
  field_simp
  ring

theorem thermalResponse_nonneg (ht : 0 ≤ t) (E : ℝ) : 0 ≤ thermalResponse t E :=
  le_min (by norm_num) (add_nonneg (mul_nonneg zero_le_two (tanh_nonneg (by positivity)))
    (div_nonneg (sqrt_nonneg _) (cosh_pos _).le))

theorem thermalResponse_le_two (t E : ℝ) : thermalResponse t E ≤ 2 := min_le_left _ _

@[simp]
theorem thermalResponse_zero (t : ℝ) : thermalResponse t 0 = 2 * tanh (t / 2) := by
  have ht : tanh (t / 2) ≤ 1 := by nlinarith only [tanh_sq_lt_one (t / 2)]
  simp [thermalResponse, min_eq_right (mul_le_of_le_one_right zero_le_two ht)]

/-- Adding budgets before taking a response can only improve the
estimate, including the same entropy error in each summand. -/
theorem thermalResponse_add_le (hs : 0 ≤ s) (ht : 0 ≤ t) (E : ℝ) :
    thermalResponse (s + t) E ≤ thermalResponse s E + thermalResponse t E := by
  have h : tanh ((s + t) / 2) ≤ tanh (s / 2) + tanh (t / 2) := by
    rw [← sub_nonneg, tanh_half_add_gap]
    exact mul_nonneg (mul_nonneg (tanh_nonneg (by positivity)) (tanh_nonneg (by positivity)))
      (tanh_nonneg (by positivity))
  have hu : √(2 * E) / cosh ((s + t) / 2) ≤ √(2 * E) / cosh (s / 2) := by
    refine div_le_div_of_nonneg_left (sqrt_nonneg _) (cosh_pos _) (cosh_le_cosh.mpr ?_)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    linarith
  by_cases hx : thermalResponse s E = 2
  · exact (thermalResponse_le_two _ _).trans (hx ▸
      le_add_of_nonneg_right (thermalResponse_nonneg ht E))
  by_cases hy : thermalResponse t E = 2
  · rw [hy]
    exact (thermalResponse_le_two _ _).trans (le_add_of_nonneg_left (thermalResponse_nonneg hs E))
  unfold thermalResponse at *
  rw [min_eq_right (le_of_not_ge (mt min_eq_left hx)) (a := (2 : ℝ)),
    min_eq_right (le_of_not_ge (mt min_eq_left hy)) (a := (2 : ℝ))]
  refine (min_le_right _ _).trans ?_
  linarith only [h, hu, div_nonneg (sqrt_nonneg (2 * E)) (cosh_pos (t / 2)).le]

/-- The gap to the diameter is an explicit positive part. -/
theorem two_sub_thermalResponse (t E : ℝ) :
    2 - thermalResponse t E = max 0 (2 * exp (-(t / 2)) - √(2 * E)) / cosh (t / 2) := by
  have hc := cosh_pos (t / 2)
  rw [thermalResponse, ← max_sub_sub_left, sub_self, ← max_div_div_right hc.le, zero_div]
  congr 1
  rw [tanh_eq_sinh_div_cosh]
  have he : cosh (t / 2) - sinh (t / 2) = exp (-(t / 2)) := by rw [cosh_eq, sinh_eq]; ring
  field_simp
  linarith only [he]

/-- The capped response increases with any nonnegative budget. -/
theorem thermalResponse_mono (hs : 0 ≤ s) (hst : s ≤ t) (E : ℝ) :
    thermalResponse s E ≤ thermalResponse t E := by
  rw [← sub_le_sub_iff_left (2 : ℝ), two_sub_thermalResponse, two_sub_thermalResponse]
  refine div_le_div₀ (le_max_left _ _) ?_ (cosh_pos _) ?_
  · gcongr
  rw [cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
  linarith

/-- Finite nonempty sums of field budgets. -/
theorem thermalResponse_sum_le {ι : Type*} {f : ι → ℝ} {D : Finset ι}
    (hf : ∀ x, 0 ≤ f x) (hd : D.Nonempty) (E : ℝ) :
    thermalResponse (∑ x ∈ D, f x) E ≤ ∑ x ∈ D, thermalResponse (f x) E := by
  classical
  induction D using Finset.induction_on with
  | empty => simp at hd
  | @insert x D hx ih =>
    rw [sum_insert hx, sum_insert hx]
    rcases D.eq_empty_or_nonempty with rfl | hD
    · simp
    exact (thermalResponse_add_le (hf x) (sum_nonneg fun i _ ↦ hf i) E).trans
      (add_le_add le_rfl (ih hD))

end Real
