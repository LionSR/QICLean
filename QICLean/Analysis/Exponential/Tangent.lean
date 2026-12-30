/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Analysis.Real.ExponentialTangent

/-!
# The exponential tangent error in matrix order

The supporting line at each eigenvalue of a Hermitian matrix is evaluated
at a common real argument. Both bounds have a factored form so that they
can be applied to arbitrary families of vectors by congruence.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- Lower and upper bounds on the error between the exponential at `t`
and the supporting line based at `A`. The left endpoint measures the change
of the half exponential. Both endpoints vanish on the `t`-eigenspace. -/
theorem IsHermitian.exp_tangent_error_bounds (hA : A.IsHermitian) (t : ℝ) :
    NormedSpace.exp A * A - (1 + t) • NormedSpace.exp A + Real.exp t • (1 : Matrix n n ℂ) ∈
      Set.Icc ((NormedSpace.exp ((1 / 2 : ℝ) • A) - Real.exp (t / 2) • 1) ^ 2)
        ((A - t • 1) * ((1 / 3 : ℝ) • NormedSpace.exp A + (Real.exp t / 6) • 1) *
          (A - t • 1)) := by
  have he : cfc (fun x : ℝ ↦ Real.exp x * x - (1 + t) * Real.exp x + Real.exp t) A =
      NormedSpace.exp A * A - (1 + t) • NormedSpace.exp A + Real.exp t • 1 := by
    rw [cfc_add .., cfc_sub .., _root_.cfc_mul .., cfc_id' ℝ A, cfc_const_mul .., cfc_const ..,
      Algebra.algebraMap_eq_smul_one, CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]
  have hl : cfc (fun x : ℝ ↦ (Real.exp (x / 2) - Real.exp (t / 2)) ^ 2) A =
      (NormedSpace.exp ((1 / 2 : ℝ) • A) - Real.exp (t / 2) • 1) ^ 2 := by
    have hh : cfc (fun x : ℝ ↦ x / 2) A = (1 / 2 : ℝ) • A := by
      simp only [div_eq_inv_mul, mul_one]
      rw [cfc_const_mul .., cfc_id' ℝ A]
    rw [cfc_pow .., cfc_sub .., cfc_comp' Real.exp (fun x ↦ x / 2) A, hh, cfc_const ..,
      Algebra.algebraMap_eq_smul_one, CFC.real_exp_eq_normedSpace_exp
        (hA.smul (IsSelfAdjoint.all (1 / 2 : ℝ))).isSelfAdjoint]
  have hu : cfc (fun x : ℝ ↦ (x - t) * ((1 / 3) * Real.exp x + Real.exp t / 6) * (x - t)) A =
      (A - t • 1) * ((1 / 3 : ℝ) • NormedSpace.exp A + (Real.exp t / 6) • 1) *
        (A - t • 1) := by
    rw [_root_.cfc_mul .., _root_.cfc_mul .., cfc_sub .., cfc_id' ℝ A, cfc_const .., cfc_add ..,
      cfc_const_mul .., cfc_const .., CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]
    simp only [Algebra.algebraMap_eq_smul_one]
  rw [← he, ← hl, ← hu]
  exact ⟨cfc_mono (fun x _ ↦ Real.exp_half_sub_sq_le_tangent_error x t),
    cfc_mono (fun x _ ↦ Real.exp_tangent_error_le x t)⟩

/-- The two bounds tested on the columns of a rectangular matrix. The
upper bound uses the same weighted Gram matrices on the residual columns
as the original expression uses on `V`. -/
theorem IsHermitian.exp_tangent_error_gram_bounds (hA : A.IsHermitian) (t : ℝ)
    {ι : Type*} (V : Matrix n ι ℂ) :
    let U := (NormedSpace.exp ((1 / 2 : ℝ) • A) - Real.exp (t / 2) • 1) * V
    let W := (A - t • 1) * V
    Vᴴ * (NormedSpace.exp A * A) * V - (1 + t) • (Vᴴ * NormedSpace.exp A * V) +
        Real.exp t • (Vᴴ * V) ∈
      Set.Icc (Uᴴ * U) ((1 / 3 : ℝ) • (Wᴴ * NormedSpace.exp A * W) +
        (Real.exp t / 6) • (Wᴴ * W)) := by
  let B := NormedSpace.exp ((1 / 2 : ℝ) • A) - Real.exp (t / 2) • 1
  let C := A - t • 1
  have hb : B.IsHermitian :=
    (hA.smul (IsSelfAdjoint.all (1 / 2 : ℝ))).exp.sub
      (isHermitian_one.smul (IsSelfAdjoint.all (Real.exp (t / 2))))
  have hc : C.IsHermitian := hA.sub (isHermitian_one.smul (IsSelfAdjoint.all t))
  have hg {X Y : Matrix n n ℂ} (h : X ≤ Y) : Vᴴ * X * V ≤ Vᴴ * Y * V := by
    have hh := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).conjTranspose_mul_mul_same V
    rw [← nonneg_iff_posSemidef, Matrix.mul_sub, Matrix.sub_mul, sub_nonneg] at hh
    exact hh
  have he : Vᴴ * (NormedSpace.exp A * A - (1 + t) • NormedSpace.exp A +
      Real.exp t • 1) * V = Vᴴ * (NormedSpace.exp A * A) * V -
        (1 + t) • (Vᴴ * NormedSpace.exp A * V) + Real.exp t • (Vᴴ * V) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  obtain ⟨hl, hu⟩ := hA.exp_tangent_error_bounds t
  rw [← he]
  constructor
  · have h := hg hl
    rw [conjTranspose_mul, hb.eq]
    simpa only [B, sq, Matrix.mul_assoc] using h
  · have h := hg hu
    rw [conjTranspose_mul, hc.eq]
    simpa only [C, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      using h


end Matrix
