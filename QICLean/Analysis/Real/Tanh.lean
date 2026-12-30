/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Real hyperbolic tangent estimates

The same contraction bounds apply to the trace distance and to
correlations of a binary spin pair.
-/

@[expose] public section

namespace Real

/-- Derivative in a form that displays the quadratic deficit from slope one. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have hc := (cosh_pos x).ne'
  have ht : tanh = sinh / cosh := funext tanh_eq_sinh_div_cosh
  rw [ht, Pi.div_apply]
  convert (hasDerivAt_sinh x).div (hasDerivAt_cosh x) hc using 1
  field_simp

/-- The real hyperbolic tangent is increasing. -/
theorem strictMono_tanh : StrictMono tanh :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_tanh x).deriv]
    exact sub_pos.mpr (tanh_sq_lt_one x)

/-- The real hyperbolic tangent lies below its tangent at zero on the positive ray. -/
theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ x := by
  have h (t : ℝ) := (hasDerivAt_id' t).fun_sub (hasDerivAt_tanh t)
  have hm : Monotone fun t : ℝ ↦ t - tanh t :=
    monotone_of_deriv_nonneg (fun t ↦ (h t).differentiableAt)
      fun t ↦ by rw [(h t).deriv]; linarith [sq_nonneg (tanh t)]
  simpa using hm hx

/-- Rational lower bound on the squared magnetization, uniform at large fields. -/
theorem div_one_add_sq_le_tanh_sq (x : ℝ) : x ^ 2 / (1 + x ^ 2) ≤ tanh x ^ 2 := by
  have hl : x ^ 2 ≤ sinh x ^ 2 := by
    rcases le_total 0 x with hx | hx
    · exact pow_le_pow_left₀ hx (self_le_sinh_iff.mpr hx) _
    simpa using pow_le_pow_left₀ (neg_nonneg.mpr hx) (self_le_sinh_iff.mpr (neg_nonneg.mpr hx)) 2
  rw [tanh_eq_sinh_div_cosh, div_pow, cosh_sq, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end Real
