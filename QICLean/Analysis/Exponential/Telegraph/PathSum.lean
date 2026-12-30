/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.Telegraph.Generator
public import QICLean.Analysis.Exponential.Telegraph.Quadrature
import QICLean.Analysis.Exponential.ReflectionPositiveTrace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# A positive quadrature from two-state paths

At each short step a path moves by the step length in its current direction,
or switches direction with zero displacement. Each step is positive in the
Laplace representation. The powers converge to the two-state exponential by
a first derivative at zero. Compactness then gives an exact finite rule.
-/

@[expose] public section

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Telegraph

variable {T γ h : ℝ}
local notation "Two" => Matrix (Fin 2) (Fin 2) ℂ

private noncomputable def drift (z : ℂ) : Two := diagonal ![z, -z]

private theorem split_generator (γ : ℝ) (z : ℂ) : generator γ z = drift z + generator γ 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [drift, generator, Matrix.diagonal]

private noncomputable def step (γ h : ℝ) (z : ℂ) : Two :=
  NormedSpace.exp (h • drift z) + h • generator γ 0

private theorem step_laplace (hγ : 0 ≤ γ) (hh : 0 ≤ h) (i j : Fin 2) :
    IsLaplaceSum h (fun z ↦ step γ h z i j) := by
  have hp := IsLaplaceSum.atom zero_le_one (abs_of_nonneg hh).le
  have hn := IsLaplaceSum.atom zero_le_one (show |-h| ≤ h by rw [abs_neg, abs_of_nonneg hh])
  have hc := IsLaplaceSum.const (mul_nonneg hh hγ) hh
  fin_cases i <;> fin_cases j <;>
    simp [step, drift, generator, ← diagonal_smul, exp_diagonal, Complex.real_smul,
      ← Complex.exp_eq_exp_ℂ]
  · simpa [mul_comm] using hp
  · simpa using hc
  · simpa using hc
  · simpa [mul_comm] using hn

private theorem pow_laplace (hγ : 0 ≤ γ) (hh : 0 ≤ h) (n : ℕ) (i j : Fin 2) :
    IsLaplaceSum (n * h) (fun z ↦ (step γ h z ^ n) i j) := by
  induction n generalizing i j with
  | zero =>
    by_cases he : i = j
    · simpa [he] using IsLaplaceSum.const zero_le_one (le_refl (0 : ℝ))
    simpa [he] using IsLaplaceSum.const (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_succ, add_mul, one_mul]
    exact ((ih i 0).mul (step_laplace hγ hh 0 j)).add ((ih i 1).mul (step_laplace hγ hh 1 j))

private noncomputable def pathSum (γ T : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (step γ (1 / n * T) z ^ n).trace / 2

private theorem pathSum_laplace (hγ : 0 ≤ γ) (hT : 0 ≤ T) (n : ℕ) :
    IsLaplaceSum T (pathSum γ T n) := by
  have h : 0 ≤ 1 / (n : ℝ) * T := by positivity
  have h' : (n : ℝ) * (1 / (n : ℝ) * T) ≤ T := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  have hs := (pow_laplace hγ h n 0 0).add (pow_laplace hγ h n 1 1)
  change IsLaplaceSum T (fun z ↦ pathSum γ T n z)
  simpa [pathSum, Matrix.trace, Fin.sum_univ_two, div_eq_mul_inv] using
    (hs.mono h').mul (IsLaplaceSum.const (w := 1 / 2) (by norm_num) (le_refl 0))

private theorem tendsto_pathSum (γ T : ℝ) (z : ℂ) :
    Tendsto (fun n ↦ pathSum γ T n z) atTop (𝓝 (transform γ T z)) := by
  have hd : HasDerivAt (fun s : ℝ ↦ step γ (s * T) z) (T • generator γ z) 0 := by
    rw [split_generator γ z, smul_add]
    simpa [step, mul_smul] using (hasDerivAt_exp_smul_const (T • drift z) (0 : ℝ)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).smul_const (T • generator γ 0))
  have ht := NormedSpace.tendsto_pow_exp_of_hasDerivAt (by simp [step]) hd
  exact ((continuous_id.matrix_trace.tendsto _).comp ht).div_const 2

/-- **Exact positive sampling of the two-state transform.** Only the requested
arguments enter the node count. The bound is independent of `γ` and `T`. -/
theorem exists_transform_window (hγ : 0 ≤ γ) (hT : 0 ≤ T) {ι : Type*} [Fintype ι]
    (z : ι → ℂ) :
    ∃ μ : Window T, μ.size ≤ 2 * Fintype.card ι + 1 ∧
      ∀ i, μ.laplace (z i) = transform γ T (z i) / ↑(Real.cosh (T * γ)) := by
  have hn : transform γ T 0 ≠ 0 := by
    rw [transform_zero γ T hγ, Ne, Complex.ofReal_eq_zero]
    exact (Real.cosh_pos _).ne'
  simpa only [transform_zero γ T hγ] using
    exists_window (pathSum_laplace hγ hT) (tendsto_pathSum γ T) hn z

end Telegraph
