/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CriticalWidth
public import QICLean.Analysis.Real.LogOneCorrection

/-!
# A shifted exponential for the reciprocal gap

Write the log of the powered step height as a perturbation of
the critical ratio. The reciprocal value then separates into
a logarithmic shift and a nonnegative exponential remainder.
-/

@[expose] public section

namespace Real

variable {p k : ℕ}

/-- A convenient rational bound on the leading coefficient. -/
theorem cycleConstant_le_third : cycleConstant ≤ 1 / 3 := by
  by_contra! h
  have hl := pow_one_add_div_le_exp (by norm_num : (0 : ℝ) ≤ 4 / 3) 3
  have hu := hl.trans (exp_le_exp.mpr (show 4 / 3 ≤ 1 + cycleConstant by linarith))
  norm_num at hu
  nlinarith only [h, hu, cycleConstant_eq]

theorem cycleRate_le_four_thirds : cycleRate ≤ 4 / 3 := by
  unfold cycleRate
  linarith only [cycleConstant_le_third]

/-- Shift of the logarithm relative to its linear approximation,
multiplied by the order and the half-length. -/
noncomputable def cycleShift (p k : ℕ) : ℝ :=
  k * (1 - p * log (cycleRatio p))

/-- Exponent measured from the critical value. -/
noncomputable def cyclePhase (p k : ℕ) : ℝ :=
  k * log (cycleRatio p) - cycleRate

theorem cyclePhase_eq (p k : ℕ) :
    p * cyclePhase p k = k - p * cycleRate - cycleShift p k := by
  unfold cyclePhase cycleShift
  ring

theorem cycleShift_bounds (hp : 0 < p) (k : ℕ) :
    (k : ℝ) / p / 2 - (k : ℝ) / p / (3 * p) ≤ cycleShift p k ∧
      cycleShift p k ≤ (k : ℝ) / p / 2 := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp
  obtain ⟨hl, hu⟩ := log_one_add_two_sided (by positivity : 0 ≤ 1 / (p : ℝ))
  unfold cycleShift cycleRatio
  have h₀ : 0 ≤ (k : ℝ) * p := by positivity
  have hl' := mul_le_mul_of_nonneg_left hl h₀
  have hu' := mul_le_mul_of_nonneg_left hu h₀
  field_simp at hl' hu' ⊢
  constructor <;> linarith only [hl', hu']

/-- Exact remainder identity. -/
theorem cycleDenom_eq (p k : ℕ) :
    cycleConstant * cycleDenom p k = (k : ℝ) - cycleShift p k +
      p * (exp (cyclePhase p k) - 1 - cyclePhase p k) := by
  have he : cycleConstant * cycleRatio p ^ k = exp (cyclePhase p k) := by
    have hx : cycleRatio p ^ k = exp (cycleRate + cyclePhase p k) := by
      rw [cyclePhase, add_sub_cancel, exp_natCast_mul, exp_log (cycleRatio_pos _)]
    rw [hx, exp_add, ← mul_assoc, show cycleConstant * exp cycleRate = 1 from cycleConstant_eq,
      one_mul]
  rw [cycleDenom, mul_left_comm, mul_add cycleConstant, he]
  have h := cyclePhase_eq p k
  unfold cycleRate at h
  linarith only [h]

end Real
