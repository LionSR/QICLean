/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Region
public import QICLean.Analysis.Real.LinearCone.Geometry
public import QICLean.Analysis.Spin.MomentSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capping the exponential estimate at the exact wave speed

The same parameter `2 sinh(s)/s` occurs in the tilted moment lower
bound and in the open-boundary estimate. Capping at one inside the cone
still allows a factor linear at time zero.
-/

@[expose] public section

open SpinRotation Real Real.LinearCone

namespace ManyBody.SpinTransfer

variable {s L l : ℝ}

/-- A uniform constant for the capped bound, including short times. -/
noncomputable def coneConstant (s : ℝ) : ℝ :=
  (1 + (1 + exp s) / sinh s) * max 1 (2 * sinh s)

theorem one_le_coneConstant (hs : 0 < s) : 1 ≤ coneConstant s :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (le_max_left _ _)

private theorem min_amp (hs : 0 < s) (hL : 0 ≤ L) (hl : 0 ≤ l) :
    min 1 (amplification s L l) ≤
      (1 + (1 + exp s) / sinh s) * (1 - exp (-(2 * sinh s * L))) *
        profile s 1 (speed s * L) l := by
  let x := 2 * sinh s * L
  let A := (1 + exp s) / sinh s
  have hx : 0 ≤ x := by unfold x; positivity
  have hA : 0 < A := by unfold A; positivity
  have he : 0 ≤ 1 - exp (-x) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have ha : amplification s L l = A * exp (-(s * l)) * (exp x - 1) := by
    unfold A x amplification
    ring
  rw [ha]
  rcases le_total l (speed s * L) with hi | ho
  · rw [profile_of_le _ zero_lt_one hi, mul_one]
    let u := min 1 (A * exp (-(s * l)) * (exp x - 1))
    have h₁ : u * exp (-x) ≤ A * (1 - exp (-x)) := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le).trans ?_
      have hle := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hl))
      calc
        _ = exp (-(s * l)) * (A * (1 - exp (-x))) := by
          rw [exp_neg x]
          field_simp
        _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hA.le he) hle
    have h₂ := mul_le_of_le_one_left he (show u ≤ 1 from min_le_left _ _)
    change u ≤ (1 + A) * (1 - exp (-x))
    linarith
  have hp : profile s 1 (speed s * L) l = exp (-(s * l)) * exp x := by
    rw [profile, max_eq_left (sub_nonneg.mpr ho), Real.rpow_one, ← exp_add, speed_of_pos hs]
    unfold x
    congr 1
    field_simp
    ring
  rw [hp]
  refine (min_le_right _ _).trans ?_
  calc
    _ = A * (1 - exp (-x)) * (exp (-(s * l)) * exp x) := by
      rw [exp_neg x]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) he) (by positivity)

/-- No extra time power is needed at the limiting exponential velocity. -/
theorem min_amplification_le (hs : 0 < s) (hL : 0 ≤ L) (hl : 0 ≤ l) :
    min 1 (amplification s L l) ≤
      coneConstant s * min 1 L * profile s 1 (speed s * L) l := by
  refine (min_amp hs hL hl).trans (mul_le_mul_of_nonneg_right ?_ (profile_pos _ _ _ _).le)
  rw [coneConstant, mul_assoc _ (max 1 _) (min 1 _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 1 L with h | h
  · rw [min_eq_left h, mul_one]
    exact (sub_le_self _ (exp_pos _).le).trans (le_max_left _ _)
  rw [min_eq_right h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)
  linarith only [add_one_le_exp (-(2 * sinh s * L))]

end ManyBody.SpinTransfer
