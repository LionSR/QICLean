/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.Quadratic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# The two-state telegraph generator

The half trace of the two-state exponential is a single function of a
complex frequency. It grows like a hyperbolic cosine on the real axis but
stays bounded by one above the gap on the imaginary axis. The double root
at the threshold is included in the formula.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Telegraph

/-- Two opposite velocities with switching amplitude `γ`. -/
noncomputable def generator (γ : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z, γ; γ, -z]

/-- Entire transform, before dividing by its mass. -/
noncomputable def transform (γ T : ℝ) (z : ℂ) : ℂ :=
  (NormedSpace.exp (T • generator γ z)).trace / 2

variable {γ T v ω : ℝ} {z r : ℂ}

theorem generator_sq (γ : ℝ) (z : ℂ) :
    generator γ z ^ 2 = (z ^ 2 + (γ : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, generator, Matrix.mul_apply, Fin.sum_univ_two]
    <;> ring

theorem trace_generator (γ : ℝ) (z : ℂ) : (generator γ z).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, generator]

/-- Evaluate using either square root, including a double root. -/
theorem transform_eq (hr : r ^ 2 = z ^ 2 + (γ : ℂ) ^ 2) (T : ℝ) :
    transform γ T z = Complex.cosh (T * r) := by
  have hs := generator_sq γ z
  rw [← hr] at hs
  rw [transform, ← Complex.coe_smul]
  by_cases h : r = 0
  · subst r
    have hq : (generator γ z - (0 : ℂ) • 1) ^ 2 = 0 := by simpa using hs
    rw [NormedSpace.exp_smul_of_quadratic_double hq]
    simp [trace_add, trace_smul, trace_generator]
  have hq : (generator γ z - r • 1) * (generator γ z - (-r) • 1) = 0 := by
    rw [sub_mul, mul_sub, ← sq, hs, smul_mul_assoc, one_mul, mul_smul_comm,
      mul_one, smul_sub, smul_smul, mul_neg, ← sq, neg_smul, neg_smul]
    abel
  have hh : r ≠ -r := by
    intro he
    have h0 : (2 : ℂ) * r = 0 := by rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]; exact he
    exact h ((mul_eq_zero.mp h0).resolve_left two_ne_zero)
  rw [NormedSpace.exp_smul_of_quadratic hq hh, trace_add, trace_smul, trace_smul,
    trace_sub, trace_smul, trace_generator, trace_one, Fintype.card_fin, Complex.cosh,
    ← Complex.exp_eq_exp_ℂ, mul_neg]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  field_simp [sub_ne_zero.mpr hh]
  ring

theorem transform_real (γ T v : ℝ) :
    transform γ T v = ↑(Real.cosh (T * √(γ ^ 2 + v ^ 2))) := by
  rw [Complex.ofReal_cosh, Complex.ofReal_mul]
  apply transform_eq
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring

theorem transform_zero (γ T : ℝ) (hγ : 0 ≤ γ) :
    transform γ T 0 = ↑(Real.cosh (T * γ)) := by
  simpa [Real.sqrt_sq hγ] using transform_real γ T 0

/-- At and above the gap, the multiplier is an ordinary cosine. -/
theorem transform_imag (hω : γ ^ 2 ≤ ω ^ 2) (T : ℝ) :
    transform γ T (ω * Complex.I) = ↑(Real.cos (T * √(ω ^ 2 - γ ^ 2))) := by
  rw [Complex.ofReal_cos, Complex.ofReal_mul, ← Complex.cosh_mul_I, mul_assoc]
  apply transform_eq
  rw [mul_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (sub_nonneg.mpr hω)]
  push_cast
  ring

theorem norm_transform_imag_le (hγ : 0 ≤ γ) (hω : γ ≤ |ω|) (T : ℝ) :
    ‖transform γ T (ω * Complex.I)‖ ≤ 1 := by
  rw [transform_imag (by simpa using pow_le_pow_left₀ hγ hω 2), Complex.norm_real,
    Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

end Telegraph
