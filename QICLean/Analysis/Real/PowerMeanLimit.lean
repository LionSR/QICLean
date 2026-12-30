/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Powers of a differentiable perturbation

A first derivative at zero determines the limit of `f(1/n)^n`
when `f(0)=1`. A weighted arithmetic mean of two small exponential
perturbations thus has an explicit limiting power.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

/-- The exponential limit for a general differentiable perturbation of one. -/
theorem tendsto_pow_of_deriv_one {f : ℝ → ℝ} {a : ℝ}
    (h : HasDerivAt f a 0) (h₀ : f 0 = 1) :
    Tendsto (fun n : ℕ ↦ f (1 / n) ^ n) atTop (𝓝 (exp a)) := by
  have hd := h.log (by rw [h₀]; exact one_ne_zero)
  rw [h₀, div_one] at hd
  have ht := tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := (hd.tendsto_slope_zero_right.comp ht).rexp
  have hp := (h.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually
    (lt_mem_nhds (show 0 < f 0 by rw [h₀]; exact zero_lt_one))
  refine hg.congr' ?_
  filter_upwards [hp] with n hn
  simp only [Function.comp_apply, one_div, smul_eq_mul, inv_inv, zero_add, h₀,
    log_one, sub_zero, exp_natCast_mul]
  exact congrArg (fun x : ℝ ↦ x ^ n) (exp_log hn)

/-- Limiting power of an arithmetic mixture of a unit and an
exponential close to one. The result is the weighted geometric mean. -/
theorem tendsto_exp_mixture_pow (a t : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 + t * (exp (a / n) - 1)) ^ n) atTop (𝓝 (exp (t * a))) := by
  let f (x : ℝ) := 1 + t * (exp (a * x) - 1)
  have hd : HasDerivAt f (t * a) 0 := by
    simpa [f] using (((((hasDerivAt_id' (0 : ℝ)).const_mul a).exp.sub_const 1).const_mul t
      ).const_add 1)
  simpa only [f, ← div_eq_mul_one_div] using tendsto_pow_of_deriv_one hd (by simp [f])

end Real
