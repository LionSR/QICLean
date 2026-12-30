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

/-- A scalar estimate involving both weights gives a matrix estimate.
The two coefficients can have either sign. -/
theorem IsHermitian.weighted_cfc_le_exp_tangent_error (hA : A.IsHermitian)
    (t : ℝ) (f : ℂ → ℂ) (p q d : ℝ)
    (hf : ∀ x ∈ spectrum ℝ A, ‖f x‖ ^ 2 * (p * Real.exp x + q * Real.exp t) ≤
      d * (Real.exp x * x - (1 + t) * Real.exp x + Real.exp t)) :
    let D := NormedSpace.exp A * A - (1 + t) • NormedSpace.exp A + Real.exp t • (1 : Matrix n n ℂ)
    let Y := _root_.cfc f A
    p • (Yᴴ * NormedSpace.exp A * Y) + q • (Real.exp t • (Yᴴ * Y)) ≤ d • D := by
  have he : _root_.cfc (fun x : ℝ ↦ Real.exp x * x - (1 + t) * Real.exp x + Real.exp t) A =
      NormedSpace.exp A * A - (1 + t) • NormedSpace.exp A + Real.exp t • 1 := by
    rw [cfc_add .., cfc_sub .., _root_.cfc_mul .., cfc_id' ℝ A, cfc_const_mul .., cfc_const ..,
      Algebra.algebraMap_eq_smul_one, CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]
  have hw := cfc_norm_sq_weight hA f (fun x ↦ p * Real.exp x + q * Real.exp t)
  rw [cfc_add .., cfc_const_mul .., cfc_const .., Algebra.algebraMap_eq_smul_one,
    CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
    mul_smul] at hw
  have hc (g : ℝ → ℝ) := A.finite_real_spectrum.continuousOn g
  have hp := cfc_mono (a := A) (f := fun x : ℝ ↦ ‖f x‖ ^ 2 * (p * Real.exp x + q * Real.exp t))
    (g := fun x ↦ d * (Real.exp x * x - (1 + t) * Real.exp x + Real.exp t)) hf (hc _) (hc _)
  rw [hw, cfc_const_mul .., he] at hp
  exact hp

/-- Two bounds on a function of a Hermitian matrix, one for each
exponential weight. Only the values of the function on the spectrum matter. -/
theorem IsHermitian.cfc_le_exp_tangent_error (hA : A.IsHermitian)
    (t : ℝ) (f : ℂ → ℂ) {L M : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ spectrum ℝ A, ‖f x‖ ≤ L * |x - t| ∧ ‖f x‖ ≤ M) :
    let D := NormedSpace.exp A * A - (1 + t) • NormedSpace.exp A + Real.exp t • (1 : Matrix n n ℂ)
    let Y := _root_.cfc f A
    Yᴴ * NormedSpace.exp A * Y ≤ (2 * L ^ 2 + L * M) • D ∧
    Real.exp t • (Yᴴ * Y) ≤ (2 * L ^ 2 + 2 * L * M + M ^ 2) • D := by
  have hh (x : ℝ) (hx : x ∈ spectrum ℝ A) :=
    Real.sq_le_exp_tangent_error_of_le hL (norm_nonneg _) (hf x hx).1 (hf x hx).2
  constructor
  · have h := hA.weighted_cfc_le_exp_tangent_error t f 1 0 (2 * L ^ 2 + L * M)
      (fun x hx ↦ by simpa only [one_mul, zero_mul, add_zero] using (hh x hx).1)
    simpa only [one_smul, zero_smul, add_zero] using h
  · have h := hA.weighted_cfc_le_exp_tangent_error t f 0 1 (2 * L ^ 2 + 2 * L * M + M ^ 2)
      (fun x hx ↦ by simpa only [one_mul, zero_mul, zero_add] using (hh x hx).2)
    simpa only [one_smul, zero_smul, zero_add] using h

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


/-- A signed sum of exponentially weighted squares can be estimated
simultaneously. The right side after division by the exponential is a
linear combination of one, the spectral variable and its negative exponential. -/
theorem IsHermitian.cfc_sum_le_affine_exp (hA : A.IsHermitian)
    {κ : Type*} [Fintype κ] (f : κ → ℂ → ℂ) (w : κ → ℝ) (u v b : ℝ)
    (hf : ∀ x ∈ spectrum ℝ A, ∑ i, w i * ‖f i x‖ ^ 2 ≤ u + v * x + b * Real.exp (-x)) :
    let Y := fun i ↦ _root_.cfc (f i) A
    ∑ i, w i • ((Y i)ᴴ * NormedSpace.exp A * Y i) ≤
      u • NormedSpace.exp A + v • (NormedSpace.exp A * A) + b • (1 : Matrix n n ℂ) := by
  let g := fun i (x : ℝ) ↦ w i * (‖f i x‖ ^ 2 * Real.exp x)
  let h := fun x : ℝ ↦ u * Real.exp x + v * (Real.exp x * x) + b
  have hc (p : ℝ → ℝ) := A.finite_real_spectrum.continuousOn p
  have h1 (x : ℝ) (hx : x ∈ spectrum ℝ A) : (∑ i, g i) x ≤ h x := by
    have hh := mul_le_mul_of_nonneg_right (hf x hx) (Real.exp_pos x).le
    rw [add_mul, add_mul, mul_assoc b, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one, Finset.sum_mul] at hh
    simpa only [Finset.sum_apply, g, h, mul_assoc, mul_comm x (Real.exp x)] using hh
  have h2 := cfc_mono h1 (hc _) (hc _)
  rw [cfc_sum _ _ _ (fun i _ ↦ hc _)] at h2
  have h3 (i : κ) : _root_.cfc (g i) A =
      w i • ((_root_.cfc (f i) A)ᴴ * NormedSpace.exp A * _root_.cfc (f i) A) := by
    dsimp only [g]
    rw [cfc_const_mul _ _ _ (hc _), cfc_norm_sq_weight hA,
      CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]
  simp only [h3] at h2
  unfold h at h2
  rw [cfc_add .., cfc_add .., cfc_const_mul .., cfc_const_mul .., _root_.cfc_mul .., cfc_id' ℝ A,
    cfc_const .., Algebra.algebraMap_eq_smul_one,
    CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint] at h2
  exact h2


end Matrix
