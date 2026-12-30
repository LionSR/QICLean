/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.UniformChain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reflected test function at a free endpoint

The two geometric solutions of the adjoint difference equation have
ratios `exp s` and `-exp (-s)`. The indicated combination vanishes at
site `-1`. Only a single far-end error remains in a finite chain.
-/

@[expose] public section

open Real Finset

namespace SpinRotation

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Vec" => Fin (n + 1) → ℝ

variable {s t T : ℝ}

/-- Exponential weight reflected across the fictitious site `-1`. -/
noncomputable def reflected (s : ℝ) (j : ℕ) : ℝ :=
  exp (s * j) + (-1) ^ j * exp (-(s * (j + 2)))

@[simp] theorem reflected_zero (s : ℝ) : reflected s 0 = 1 + exp (-(s * 2)) := by
  simp [reflected]

theorem one_le_reflected_zero (s : ℝ) : 1 ≤ reflected s 0 := by
  rw [reflected_zero]
  exact le_add_of_nonneg_right (exp_pos _).le

theorem abs_reflected_le (hs : 0 ≤ s) (j : ℕ) : |reflected s j| ≤ 2 * exp (s * j) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (exp_pos _),
    abs_of_pos (exp_pos _), two_mul]
  exact add_le_add le_rfl (exp_le_exp.mpr (by nlinarith [show 0 ≤ s * j by positivity]))

theorem reflected_one (s : ℝ) : reflected s 1 = 2 * sinh s * reflected s 0 := by
  rw [reflected_zero, reflected, sinh_eq]
  norm_num
  rw [show -(s * 3) = -s + -(s * 2) by ring, exp_add,
    show -(s * 2) = -s + -s by ring, exp_add, exp_neg]
  field_simp
  ring

theorem reflected_recurrence (s : ℝ) (j : ℕ) :
    reflected s (j + 2) - reflected s j = 2 * sinh s * reflected s (j + 1) := by
  simp only [reflected, sinh_eq, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
  rw [show s * (j + 2) = s * j + s + s by ring,
    show s * (j + 1) = s * j + s by ring,
    show -(s * (j + 2 + 2)) = -(s * (j + 2)) + -s + -s by ring,
    show -(s * (j + 1 + 2)) = -(s * (j + 2)) + -s by ring]
  simp only [show s * (j + 2) = s * j + s + s by ring, exp_add, exp_neg]
  field_simp
  ring

private theorem sum_reflected (s : ℝ) (x : Vec) :
    ∑ i : Fin n, (x i.castSucc * reflected s i.succ.val -
        x i.succ * reflected s i.castSucc.val) =
      2 * sinh s * ∑ j, x j * reflected s j.val -
        x (Fin.last n) * reflected s (n + 1) := by
  let F (j : Site) := x j * reflected s (j.val + 1)
  have h : ∑ j, F j - 2 * sinh s * ∑ j, x j * reflected s j.val =
      ∑ i : Fin n, x i.succ * reflected s i.val := by
    rw [mul_sum, ← sum_sub_distrib, Fin.sum_univ_succ]
    simp only [F, Fin.val_zero, Fin.val_succ, zero_add, reflected_one]
    rw [show x 0 * (2 * sinh s * reflected s 0) - 2 * sinh s * (x 0 * reflected s 0) = 0
      by ring, zero_add]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sub_eq_iff_eq_add.mp (reflected_recurrence s i.val)]
    ring
  rw [Fin.sum_univ_castSucc] at h
  simp only [F, Fin.val_castSucc, Fin.val_last] at h
  simp only [Fin.val_succ, Fin.val_castSucc, sum_sub_distrib]
  linarith

/-- Signed amplitude moment, with the left boundary built into its weight. -/
noncomputable def reflectedMoment (n : ℕ) (s t : ℝ) : ℝ :=
  ∑ j : Fin (n + 1), edgeAmplitude t j * reflected s j.val

@[simp] theorem reflectedMoment_zero (n : ℕ) (s : ℝ) :
    reflectedMoment n s 0 = reflected s 0 := by
  simp [reflectedMoment, edgeAmplitude, source]

/-- Exact finite-volume growth equation for one-site initial data. -/
theorem hasDerivAt_reflectedMoment (n : ℕ) (s t : ℝ) :
    HasDerivAt (reflectedMoment n s)
      (2 * sinh s * reflectedMoment n s t -
        edgeAmplitude t (Fin.last n) * reflected s (n + 1)) t := by
  have h := hasDerivAt_motion_sum (uniformWeights n) (source 0)
    (fun j ↦ reflected s j.val) t
  simp only [smul_eq_mul, uniformWeights, one_mul] at h
  rw [sum_reflected] at h
  exact h

end SpinRotation
