/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.HermitianUnitaryPath
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Analysis.Real.ExponentialPhase

/-!
# Spectral and time estimates from an exponential tangent

Let `A` be Hermitian. A function vanishing at `t` with a linear bound near
`t` and a global bound elsewhere is small in two weighted quadratic forms
when the tangent error is small. This applies both to a spectral projection
away from `t` and to the error in using a single frequency in time evolution.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open NormedSpace

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

private theorem cfc_norm_sq_weight (hA : A.IsHermitian) (f : ℂ → ℂ) (w : ℝ → ℝ) :
    cfc (fun x : ℝ ↦ ‖f x‖ ^ 2 * w x) A = (cfc f A)ᴴ * cfc w A * cfc f A := by
  have hc (g : ℂ → ℂ) := A.finite_spectrum.continuousOn g
  rw [cfc_real_eq_complex _ hA.isSelfAdjoint, cfc_real_eq_complex w hA.isSelfAdjoint,
    ← Matrix.star_eq_conjTranspose, ← cfc_star, ← _root_.cfc_mul _ _ A (hc _) (hc _),
    ← _root_.cfc_mul _ _ A (hc _) (hc _)]
  apply cfc_congr
  intro z hz
  have he := hA.isSelfAdjoint.mem_spectrum_eq_re hz
  dsimp only
  rw [he, Complex.ofReal_re, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

/-- Two bounds on a function of a Hermitian matrix, one for each
exponential weight. Only the values of the function on the spectrum matter. -/
theorem IsHermitian.cfc_le_exp_tangent_error (hA : A.IsHermitian)
    (t : ℝ) (f : ℂ → ℂ) {L M : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ spectrum ℝ A, ‖f x‖ ≤ L * |x - t| ∧ ‖f x‖ ≤ M) :
    let D := NormedSpace.exp A * A - (1 + t) • NormedSpace.exp A + Real.exp t • (1 : Matrix n n ℂ)
    let Y := _root_.cfc f A
    Yᴴ * NormedSpace.exp A * Y ≤ (2 * L ^ 2 + L * M) • D ∧
    Real.exp t • (Yᴴ * Y) ≤ (2 * L ^ 2 + 2 * L * M + M ^ 2) • D := by
  have he : _root_.cfc (fun x : ℝ ↦ Real.exp x * x - (1 + t) * Real.exp x + Real.exp t) A =
      NormedSpace.exp A * A - (1 + t) • NormedSpace.exp A + Real.exp t • 1 := by
    rw [cfc_add .., cfc_sub .., _root_.cfc_mul .., cfc_id' ℝ A, cfc_const_mul .., cfc_const ..,
      Algebra.algebraMap_eq_smul_one, CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]
  have hw := cfc_norm_sq_weight hA f Real.exp
  rw [CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint] at hw
  have ht := cfc_norm_sq_weight hA f (fun _ ↦ Real.exp t)
  rw [cfc_const .., Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul] at ht
  have hc (g : ℝ → ℝ) := A.finite_real_spectrum.continuousOn g
  have hh (x : ℝ) (hx : x ∈ spectrum ℝ A) :=
    Real.sq_le_exp_tangent_error_of_le hL (norm_nonneg _) (hf x hx).1 (hf x hx).2
  dsimp only
  rw [← hw, ← ht, ← he, ← cfc_const_mul .., ← cfc_const_mul ..]
  exact ⟨cfc_mono (fun x hx ↦ (hh x hx).1) (hc _) (hc _),
    cfc_mono (fun x hx ↦ (hh x hx).2) (hc _) (hc _)⟩

/-- Bounds for the part of the spectrum at distance at least `r` from `t`.
The projection includes equality at either endpoint. -/
theorem IsHermitian.outside_le_exp_tangent_error (hA : A.IsHermitian) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    let D := NormedSpace.exp A * A - (1 + t) • NormedSpace.exp A +
      Real.exp t • (1 : Matrix n n ℂ)
    let Q := _root_.cfc (fun x : ℝ ↦ if r ≤ |x - t| then (1 : ℝ) else 0) A
    Qᴴ * NormedSpace.exp A * Q ≤ (2 * r⁻¹ ^ 2 + r⁻¹) • D ∧
    Real.exp t • (Qᴴ * Q) ≤ (2 * r⁻¹ ^ 2 + 2 * r⁻¹ + 1) • D := by
  let f := fun z : ℂ ↦ if r ≤ |z.re - t| then (1 : ℂ) else 0
  have hf (x : ℝ) : ‖f x‖ ≤ r⁻¹ * |x - t| ∧ ‖f x‖ ≤ 1 := by
    simp only [f, Complex.ofReal_re]
    split_ifs with h
    · rw [norm_one, le_inv_mul_iff₀ hr, mul_one]
      exact ⟨h, le_rfl⟩
    · rw [norm_zero]
      exact ⟨by positivity, zero_le_one⟩
  have he : _root_.cfc (fun x : ℝ ↦ if r ≤ |x - t| then (1 : ℝ) else 0) A =
      _root_.cfc f A := by
    rw [cfc_real_eq_complex _ hA.isSelfAdjoint]
    apply cfc_congr
    intro z _
    simp only [f, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  simpa only [he, mul_one, one_pow] using
    hA.cfc_le_exp_tangent_error t f (L := r⁻¹) (M := 1) (by positivity) (fun x _ ↦ hf x)

/-- The difference between a unitary evolution and a reference phase as
a function of its Hermitian generator. -/
theorem IsHermitian.cfc_exp_mul_I_sub (hA : A.IsHermitian) (t u : ℝ) :
    _root_.cfc (fun z : ℂ ↦ Complex.exp (u * Complex.I * z) - Complex.exp (u * Complex.I * t)) A =
      hermitianUnitaryPath A u - Complex.exp (u * Complex.I * t) • 1 := by
  have hn := hA.isSelfAdjoint.isStarNormal
  rw [cfc_sub .., cfc_const .., Algebra.algebraMap_eq_smul_one,
    cfc_comp' Complex.exp (fun z : ℂ ↦ u * Complex.I * z) A,
    cfc_const_mul .., cfc_id' ℂ A, CFC.complex_exp_eq_normedSpace_exp (IsStarNormal.smul _ _),
    mul_smul, Complex.coe_smul, hermitianUnitaryPath]

/-- The distance between the unitary evolution and a fixed phase, in
both exponential weights, is controlled by one tangent error. -/
theorem IsHermitian.hermitianUnitaryPath_le_exp_tangent_error (hA : A.IsHermitian) (t u : ℝ) :
    let D := NormedSpace.exp A * A - (1 + t) • NormedSpace.exp A +
      Real.exp t • (1 : Matrix n n ℂ)
    let Y := hermitianUnitaryPath A u - Complex.exp (u * Complex.I * t) • 1
    Yᴴ * NormedSpace.exp A * Y ≤ (2 * u ^ 2 + 2 * |u|) • D ∧
    Real.exp t • (Yᴴ * Y) ≤ (2 * u ^ 2 + 4 * |u| + 4) • D := by
  let f := fun z : ℂ ↦ Complex.exp (u * Complex.I * z) - Complex.exp (u * Complex.I * t)
  have he := hA.cfc_exp_mul_I_sub t u
  have h := hA.cfc_le_exp_tangent_error t f (abs_nonneg u)
    (fun x _ ↦ Real.norm_exp_mul_I_sub_le u x t)
  dsimp only at h
  rw [he, sq_abs, show 2 * |u| * 2 = 4 * |u| by ring, mul_comm |u| 2,
    show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  exact h


end Matrix
