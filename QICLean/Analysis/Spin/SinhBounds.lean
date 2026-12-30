/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.MomentSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import QICLean.Analysis.Real.IsingInformation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic bounds for the growth exponent on the spin ladder

For a tilt `s ≤ 1` the speed differs from its zero-tilt value by
a quantity between `s²/3` and `2s²/3`. These bounds give a position
window on both sides of the critical profile estimate.
-/

@[expose] public section

open Real

namespace SpinRotation

variable {s : ℝ}

theorem exp_le_three (h : s ≤ 1) : exp s ≤ 3 :=
  (exp_le_exp.mpr h).trans (by linarith [exp_one_lt_d9])

private theorem cosh_le_two (hs : 0 ≤ s) (h : s ≤ 1) : cosh s ≤ 2 := by
  rw [cosh_eq]
  linarith [exp_le_three h, exp_le_one_iff.mpr (neg_nonpos.mpr hs)]

theorem sinh_le_two_mul (hs : 0 ≤ s) (h : s ≤ 1) : sinh s ≤ 2 * s := by
  apply sub_nonneg.mp
  refine nonneg_of_hasDerivAt_Icc (f := fun u ↦ 2 * u - sinh u) hs (by simp)
    (fun y ↦ ((hasDerivAt_id' y).const_mul _).sub (hasDerivAt_sinh y)) ?_
  intro y hy hy'
  simpa using sub_nonneg.mpr (cosh_le_two hy (hy'.trans h))

private theorem cosh_through_two (hs : 0 ≤ s) (h : s ≤ 1) : cosh s ≤ 1 + s ^ 2 := by
  apply sub_nonneg.mp
  refine nonneg_of_hasDerivAt_Icc (f := fun u ↦ 1 + u ^ 2 - cosh u) hs (by simp)
    (fun y ↦ ((hasDerivAt_pow 2 y).const_add _).sub (hasDerivAt_cosh y)) ?_
  intro y hy hy'
  simpa using sub_nonneg.mpr (sinh_le_two_mul hy (hy'.trans h))

private theorem two_cosh_lower (hs : 0 ≤ s) : 2 + s ^ 2 ≤ 2 * cosh s := by
  apply sub_nonneg.mp
  refine nonneg_of_hasDerivAt_Icc (f := fun u ↦ 2 * cosh u - (2 + u ^ 2)) hs (by simp)
    (fun y ↦ ((hasDerivAt_cosh y).const_mul 2).sub ((hasDerivAt_pow 2 y).const_add _)) ?_
  intro y hy _
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linarith [self_le_sinh_iff.mpr hy]

/-- Uniform cubic upper bound on the unit interval. -/
theorem sinh_upper (hs : 0 ≤ s) (h : s ≤ 1) : sinh s ≤ s + s ^ 3 / 3 := by
  apply sub_nonneg.mp
  refine nonneg_of_hasDerivAt_Icc (f := fun u ↦ u + u ^ 3 / 3 - sinh u) hs (by simp)
    (fun y ↦ ((hasDerivAt_id' y).add ((hasDerivAt_pow 3 y).div_const 3)).sub
      (hasDerivAt_sinh y)) ?_
  intro y hy hy'
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  linarith [cosh_through_two hy (hy'.trans h)]

/-- Global cubic lower bound at positive tilt. -/
theorem sinh_lower (hs : 0 ≤ s) : s + s ^ 3 / 6 ≤ sinh s := by
  apply sub_nonneg.mp
  refine nonneg_of_hasDerivAt_Icc (f := fun u ↦ sinh u - (u + u ^ 3 / 6)) hs (by simp)
    (fun y ↦ (hasDerivAt_sinh y).sub
      ((hasDerivAt_id' y).add ((hasDerivAt_pow 3 y).div_const 6))) ?_
  intro y hy _
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  linarith [two_cosh_lower hy]

theorem speed_bounds (hs : 0 < s) (h : s ≤ 1) :
    2 + s ^ 2 / 3 ≤ speed s ∧ speed s ≤ 2 + 2 * s ^ 2 / 3 := by
  rw [speed_of_pos hs, le_div_iff₀ hs, div_le_iff₀ hs]
  constructor
  · linarith [sinh_lower hs.le]
  linarith [sinh_upper hs.le h]

theorem two_le_speed (hs : 0 < s) : 2 ≤ speed s := by
  rw [speed_of_pos hs, le_div_iff₀ hs]
  linarith [self_le_sinh_iff.mpr hs.le]

theorem exists_speed_lt {v : ℝ} (hv : 2 < v) : ∃ s : ℝ, 0 < s ∧ speed s < v := by
  let s := min 1 (v - 2)
  have hs : 0 < s := lt_min one_pos (sub_pos.mpr hv)
  have hl : s ≤ 1 := min_le_left _ _
  refine ⟨s, hs, (speed_bounds hs hl).2.trans_lt ?_⟩
  nlinarith [show s ≤ v - 2 from min_le_right _ _]

end SpinRotation
