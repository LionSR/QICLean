/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.IsingInformation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Specht's ratio in logarithmic coordinates

For a random variable in an interval of length `w` the exact maximum
of the log moment generating function minus the mean is the logarithm
of Specht's ratio at `exp w`. A two-point distribution suffices.
-/

@[expose] public section

open Filter Topology

namespace Real

/-- Slope of the exponential on the segment joining zero to `w`. -/
noncomputable def expSecant (w : ℝ) := if w = 0 then 1 else (exp w - 1) / w

/-- Logarithm of Specht's ratio at `exp w`, with its continuous value at zero. -/
noncomputable def logSpecht (w : ℝ) := log (expSecant w) + (expSecant w)⁻¹ - 1

@[simp]
theorem expSecant_zero : expSecant 0 = 1 := by simp [expSecant]

@[simp]
theorem logSpecht_zero : logSpecht 0 = 0 := by simp [logSpecht]

variable {w x : ℝ}

/-- The exponential chord is between the endpoint tangents. -/
theorem expSecant_bounds (hw : 0 ≤ w) : 1 ≤ expSecant w ∧ expSecant w ≤ exp w := by
  rcases hw.eq_or_lt with rfl | hw
  · simp
  rw [expSecant, ite_eq_right hw.ne', le_div_iff₀ hw, div_le_iff₀ hw]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-w)) (exp_pos w).le
  rw [exp_neg, inv_mul_cancel₀ (exp_pos w).ne'] at h
  constructor <;> linarith [add_one_le_exp w]

/-- The exponential is below the chord, also on a degenerate interval. -/
theorem exp_le_one_add_expSecant_mul (hx : 0 ≤ x) (hxw : x ≤ w) :
    exp x ≤ 1 + expSecant w * x := by
  rcases (hx.trans hxw).eq_or_lt with rfl | hw
  · simp [le_antisymm hxw hx]
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ w)
    (sub_nonneg.mpr (div_le_one_of_le₀ hxw hw.le)) (div_nonneg hx hw.le)
    (sub_add_cancel 1 (x / w))
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
    div_mul_cancel₀ _ hw.ne', exp_zero, mul_one] at h
  rw [expSecant, ite_eq_right hw.ne']
  exact h.trans_eq (by ring)

/-- Sharp multiplicative-to-additive comparison for an exponential moment.
Only an upper bound by the chord at the mean is needed. -/
theorem log_sub_le_logSpecht (hw : 0 ≤ w) {z : ℝ} (hz : 0 < z)
    (h : z ≤ 1 + expSecant w * x) : log z - x ≤ logSpecht w := by
  have hm := zero_lt_one.trans_le (expSecant_bounds hw).1
  have hu := log_le_sub_one_of_pos (div_pos hz hm)
  rw [log_div hz.ne' hm.ne'] at hu
  have hd : z / expSecant w ≤ (expSecant w)⁻¹ + x := by
    rw [div_le_iff₀ hm, add_mul, inv_mul_cancel₀ hm.ne', mul_comm x]
    exact h
  unfold logSpecht
  linarith

/-- Nonnegativity of the tight log-moment bound. -/
theorem logSpecht_nonneg (hw : 0 ≤ w) : 0 ≤ logSpecht w := by
  simpa using log_sub_le_logSpecht (x := 0) hw zero_lt_one (by simp)

/-- A bound linear in the interval length. -/
theorem logSpecht_le (hw : 0 ≤ w) : logSpecht w ≤ w := by
  obtain ⟨h₁, h₂⟩ := expSecant_bounds hw
  have h := log_le_log (zero_lt_one.trans_le h₁) h₂
  rw [log_exp] at h
  unfold logSpecht
  linarith [inv_le_one_of_one_le₀ h₁]

/-- Large-width correction. The leading linear estimate loses an unbounded
logarithmic term. -/
theorem logSpecht_wide (hw : 1 ≤ w) :
    w - log w - 1 ≤ logSpecht w ∧ logSpecht w ≤ w - log w := by
  have hp := zero_lt_one.trans_le hw
  have he : 0 < exp w - 1 := by linarith [add_one_le_exp w]
  have h := log_le_sub_one_of_pos (div_pos (exp_pos w) he)
  rw [log_div (exp_pos w).ne' he.ne', log_exp, div_sub_one he.ne',
    sub_sub_cancel] at h
  have ht := log_le_log he (show exp w - 1 ≤ exp w by linarith)
  rw [log_exp] at ht
  rw [logSpecht, expSecant, ite_eq_right hp.ne', log_div he.ne' hp.ne', inv_div]
  have hq := div_le_div_of_nonneg_right hw he.le
  have hb := (div_le_one he).mpr (show w ≤ exp w - 1 by linarith [add_one_le_exp w])
  constructor <;> linarith

end Real
