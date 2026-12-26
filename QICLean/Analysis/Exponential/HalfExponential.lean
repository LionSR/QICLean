/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
import QICLean.Analysis.Exponential.ExponentialSeries
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.Positivity

/-!
# The operator `e^{-H/2}`

The square root of the exponential weight `e^{-H}` of a matrix `H`: its adjoint, its inverse, its
square and its norm.

## Main definitions

* `Matrix.halfExp`: the matrix `e^{-H/2}`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

/-- The matrix `e^{-H/2}`. -/
noncomputable def halfExp {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) :
    Matrix n n ℂ :=
  NormedSpace.exp (-((1 / 2 : ℂ) • H))

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- `e^{-H/2}` is Hermitian when `H` is. -/
theorem conjTranspose_halfExp (hH : H.IsHermitian) : (halfExp H)ᴴ = halfExp H := by
  rw [halfExp, ← Matrix.exp_conjTranspose, conjTranspose_neg, conjTranspose_smul, hH.eq]
  norm_num

/-- `e^{-H/2} e^{H/2} = 1`. -/
theorem halfExp_mul_exp (H : Matrix n n ℂ) :
    halfExp H * NormedSpace.exp ((1 / 2 : ℂ) • H) = 1 := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  rw [halfExp, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

/-- `e^{H/2} e^{-H/2} = 1`. -/
theorem exp_mul_halfExp (H : Matrix n n ℂ) :
    NormedSpace.exp ((1 / 2 : ℂ) • H) * halfExp H = 1 :=
  mul_eq_one_comm.1 (halfExp_mul_exp H)

/-- `e^{-H/2} e^{-H/2} = e^{-H}`. -/
theorem halfExp_mul_halfExp (H : Matrix n n ℂ) :
    halfExp H * halfExp H = NormedSpace.exp (-H) := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  rw [halfExp, ← NormedSpace.exp_add_of_commute (Commute.refl _), ← neg_add, ← add_smul]
  norm_num

/-- If `‖H‖ ≤ c`, then `e^{-H/2}` and `e^{H/2}` have norm at most `e^{c/2}`. -/
theorem norm_exp_half_smul_le [Nonempty n] {c : ℝ} (hc : ‖H‖ ≤ c) :
    ‖halfExp H‖ ≤ Real.exp (c / 2) ∧
      ‖NormedSpace.exp ((1 / 2 : ℂ) • H)‖ ≤ Real.exp (c / 2) := by
  have h (M : Matrix n n ℂ) (hM : ‖M‖ ≤ c / 2) : ‖NormedSpace.exp M‖ ≤ Real.exp (c / 2) := by
    exact (norm_exp_le_real_exp_norm M).trans (Real.exp_le_exp.2 hM)
  have h1 : ‖(1 / 2 : ℂ) • H‖ ≤ c / 2 := by
    rw [norm_smul]
    norm_num
    linarith
  exact ⟨h _ (by rwa [norm_neg]), h _ h1⟩

end Matrix
