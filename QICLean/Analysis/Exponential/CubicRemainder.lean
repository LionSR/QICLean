/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.NormTail
public import Mathlib.Analysis.Matrix.Order
import QICLean.Analysis.Real.CubicExponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Asymmetric exponential remainders

On a ball of radius `r ≤ 2/3` the error in the second-order Taylor
formula is between `-r³/6` and `r³/5` in the Loewner order. This
distinction matters when comparing a positive map applied to one
remainder with a second remainder on its target space.
-/

@[expose] public section

open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Hermitian matrix of operator norm at most `R` satisfies `Y ≤ R 1`. -/
lemma IsHermitian.le_smul_one_of_norm_le {Y : Matrix n n ℂ} (hY : Y.IsHermitian) {R : ℝ}
    (hYR : ‖Y‖ ≤ R) : Y ≤ R • 1 := by
  have h := hY.isSelfAdjoint.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at h
  refine h.trans ?_
  have : (0 : Matrix n n ℂ) ≤ (R - ‖Y‖) • 1 :=
    smul_nonneg (sub_nonneg.mpr hYR) zero_le_one
  rw [sub_smul, sub_nonneg] at this
  exact this

/-- A Hermitian matrix of operator norm at most `R` satisfies `-R 1 ≤ Y`. -/
lemma IsHermitian.neg_smul_one_le_of_norm_le {Y : Matrix n n ℂ} (hY : Y.IsHermitian) {R : ℝ}
    (hYR : ‖Y‖ ≤ R) : (-R) • (1 : Matrix n n ℂ) ≤ Y := by
  have h := hY.neg.le_smul_one_of_norm_le (R := R) (by rwa [norm_neg])
  rw [neg_smul]
  exact neg_le.mp h

variable {A : Matrix n n ℂ}

/-- Global operator tangent lower bound at zero. -/
theorem IsHermitian.one_add_le_exp (h : A.IsHermitian) : 1 + A ≤ exp A := by
  have he : cfc (fun x : ℝ ↦ 1 + x) A = 1 + A := by
    rw [cfc_add .., cfc_const_one ℝ A, cfc_id' ℝ A]
  rw [← CFC.real_exp_eq_normedSpace_exp h.isSelfAdjoint, ← he]
  exact cfc_mono fun x _ ↦ by linarith [Real.add_one_le_exp x]

/-- The third Taylor polynomial is a global Loewner minorant. -/
theorem IsHermitian.cubic_le_exp (h : A.IsHermitian) :
    1 + A + (2 : ℝ)⁻¹ • A ^ 2 + (6 : ℝ)⁻¹ • A ^ 3 ≤ exp A := by
  have he : cfc (fun x : ℝ ↦ 1 + x + (2 : ℝ)⁻¹ * x ^ 2 + (6 : ℝ)⁻¹ * x ^ 3) A =
      1 + A + (2 : ℝ)⁻¹ • A ^ 2 + (6 : ℝ)⁻¹ • A ^ 3 := by
    rw [cfc_add .., cfc_add .., cfc_add .., cfc_const_one ℝ A, cfc_id' ℝ A,
      cfc_const_mul .., cfc_const_mul .., cfc_pow_id (R := ℝ) A 2,
      cfc_pow_id (R := ℝ) A 3]
  rw [← CFC.real_exp_eq_normedSpace_exp h.isSelfAdjoint, ← he]
  exact cfc_mono fun x _ ↦ by simpa [div_eq_inv_mul] using Real.cubic_le_exp x

variable [Nonempty n]

/-- Asymmetric remainder in the operator order on a small ball. -/
theorem IsHermitian.exp_sub_quadratic_bounds (h : A.IsHermitian) {r : ℝ}
    (ha : ‖A‖ ≤ r) (hr : r ≤ 2 / 3) :
    exp A - (1 + A + (2 : ℝ)⁻¹ • A ^ 2) ∈
      Set.Icc ((-(r ^ 3 / 6)) • (1 : Matrix n n ℂ)) ((r ^ 3 / 5) • 1) := by
  have hr0 := (norm_nonneg _).trans ha
  constructor
  · have hu := (h.pow 3).neg_smul_one_le_of_norm_le ((norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) ha _))
    have ht := smul_le_smul_of_nonneg_left hu (by norm_num : 0 ≤ (6 : ℝ)⁻¹)
    rw [smul_smul, show (6 : ℝ)⁻¹ * -(r ^ 3) = -(r ^ 3 / 6) by ring] at ht
    exact ht.trans (le_sub_iff_add_le'.mpr h.cubic_le_exp)
  · refine (h.exp.sub ((isHermitian_one.add h).add
      ((h.pow 2).smul (IsSelfAdjoint.all _)))).le_smul_one_of_norm_le ?_
    have ht := norm_exp_sub_sum_le_geometric A 3 (by norm_num; linarith)
    norm_num [Finset.sum_range_succ, Nat.factorial] at ht
    rw [one_div (2 : ℝ)] at ht
    refine ht.trans ((div_le_iff₀ (by linarith)).mpr ?_)
    calc
      ‖A‖ ^ 3 / 6 ≤ r ^ 3 / 6 := by gcongr
      _ = r ^ 3 / 5 * (1 - (2 / 3) / 4) := by ring
      _ ≤ _ := by gcongr; linarith

/-- Taylor error after degree one on the same ball. -/
theorem IsHermitian.exp_sub_linear_le_small (h : A.IsHermitian) {r : ℝ}
    (ha : ‖A‖ ≤ r) (hr : r ≤ 2 / 3) :
    exp A - (1 + A) ≤ (19 / 30 * r ^ 2) • 1 := by
  have hu := (h.pow 2).le_smul_one_of_norm_le ((norm_pow_le _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) ha _))
  have ht := smul_le_smul_of_nonneg_left hu (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
  rw [smul_smul] at ht
  have he := (h.exp_sub_quadratic_bounds ha hr).2
  rw [← sub_sub, sub_le_iff_le_add] at he
  refine (he.trans (add_le_add le_rfl ht)).trans ?_
  rw [← add_smul]
  exact smul_le_smul_of_nonneg_right
    (by nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg r)]) zero_le_one

/-- On the intermediate ball the linear remainder fits a cubic budget. -/
theorem IsHermitian.exp_sub_linear_le_middle (h : A.IsHermitian)
    (hlo : 2 / 3 ≤ ‖A‖) (hhi : ‖A‖ ≤ 2) :
    exp A - (1 + A) ≤ (‖A‖ ^ 3) • 1 := by
  refine (h.exp.sub (isHermitian_one.add h)).le_smul_one_of_norm_le ?_
  have ht := norm_exp_sub_sum_le_geometric A 2 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  refine ht.trans ((div_le_iff₀ (by linarith)).mpr ?_)
  have hn : 1 / 2 ≤ ‖A‖ * (1 - ‖A‖ / 3) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  nlinarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg ‖A‖)]

end Matrix
