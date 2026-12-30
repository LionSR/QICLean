/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Integrating a phase error with a quadratic majorant

The interaction picture removes the oscillation exactly. Keeping
the time dependence of both residuals saves factors two and three
in the first and second order terms.
-/

public section

namespace Complex

/-- A perturbed scalar phase over a finite interval. Use the integral
of the error polynomial without requiring a continuous derivative. -/
theorem norm_sub_exp_le_of_quadratic {χ χ' : ℝ → ℂ} {a p q r s : ℝ}
    (h0 : χ 0 = 1) (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hs : 0 ≤ s)
    (h : ∀ t ∈ Set.Icc 0 s, ‖χ' t - Complex.I * a * χ t‖ ≤ p + q * t + r * t ^ 2) :
    ‖χ s - Complex.exp (s * a * Complex.I)‖ ≤ p * s + q / 2 * s ^ 2 + r / 3 * s ^ 3 := by
  have hexp (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t * a * Complex.I)))
      (Complex.exp (-(t * a * Complex.I)) * -(a * Complex.I)) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) * a * Complex.I)) (-(a * Complex.I)) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp.mul_const (a : ℂ)).mul_const Complex.I).fun_neg
    exact h1.cexp
  have hnorm (t : ℝ) : ‖Complex.exp (-(t * a * Complex.I))‖ = 1 := by
    rw [show -((t : ℂ) * a * Complex.I) = ((-(t * a) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let F (t : ℝ) := Complex.exp (-(t * a * Complex.I)) * χ t - 1
  let B (t : ℝ) := p * t + q / 2 * t ^ 2 + r / 3 * t ^ 3
  have hB (t : ℝ) : HasDerivAt B (p + q * t + r * t ^ 2) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.const_mul p).add ((ht.pow 2).const_mul (q / 2))).add
      ((ht.pow 3).const_mul (r / 3))).congr_deriv ?_
    norm_num
    ring
  have hd (t : ℝ) : HasDerivAt F
      (Complex.exp (-(t * a * Complex.I)) * (χ' t - Complex.I * a * χ t)) t := by
    refine (((hexp t).mul (hχ t)).sub_const 1).congr_deriv ?_
    ring
  have hh : ‖F s‖ ≤ B s := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd t).hasDerivWithinAt)
      (by simp [F, B, h0]) hB (fun t ht ↦ ?_) (Set.right_mem_Icc.mpr hs)
    rw [norm_mul, hnorm, one_mul]
    exact h t (Set.Ico_subset_Icc_self ht)
  have h1 : χ s - Complex.exp (s * a * Complex.I) =
      Complex.exp (s * a * Complex.I) * F s := by
    unfold F
    rw [mul_sub, ← mul_assoc, ← Complex.exp_add]
    simp
  rw [h1, norm_mul, show ‖Complex.exp (s * a * Complex.I)‖ = 1 by
    rw [show (s : ℂ) * a = ((s * a : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I], one_mul]
  exact hh

end Complex
