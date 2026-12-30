/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Inverting a factorial error bound

A sufficient cutoff for `C a^q / q! ≤ ε`, uniform in `a,C ≥ 0` and `ε > 0`.
For fixed positive `a,C` this costs order `log(1/ε) / log log(1/ε)`.
For fixed precision it is linear in `a`. The proof uses one term of the
exponential series at a freely chosen multiple of `a`.
-/

@[expose] public section

namespace Real

/-- Exponential bound for a factorial term with an adjustable scale `r`. -/
theorem pow_div_factorial_le_exp_sub_log {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (q : ℕ) :
    a ^ q / q.factorial ≤ exp (r * a - q * log r) := by
  rw [exp_sub, exp_natCast_mul, exp_log hr]
  refine (le_div_iff₀ (pow_pos hr _)).mpr ?_
  rw [div_mul_eq_mul_div, mul_comm (a ^ q), ← mul_pow]
  exact pow_div_factorial_le_exp _ (mul_nonneg hr.le ha) q

/-- An explicit integer cutoff for `C a^q / q! ≤ ε`. -/
noncomputable def factorialCutoff (a C ε : ℝ) : ℕ :=
  let L := log (1 + C / ε)
  ⌈2 * (a + L) / log (2 + L / (1 + a))⌉₊

/-- The cutoff works at every larger integer, including the case of a zero
coefficient or a zero argument. -/
theorem mul_pow_div_factorial_le_of_cutoff {a C ε : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hε : 0 < ε)
    {q : ℕ} (hq : factorialCutoff a C ε ≤ q) :
    C * (a ^ q / q.factorial) ≤ ε := by
  let L := log (1 + C / ε)
  have hL : 0 ≤ L := log_nonneg (le_add_of_nonneg_right (by positivity))
  let r := 2 + L / (1 + a)
  have hr : 1 < r := by
    have : 0 ≤ L / (1 + a) := by positivity
    unfold r
    linarith
  have hq' : 2 * (a + L) ≤ q * log r :=
    (div_le_iff₀ (log_pos hr)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hq))
  have hra : r * a ≤ 2 * a + L := by
    rw [show r = 2 + L / (1 + a) from rfl, add_mul, div_mul_eq_mul_div]
    exact add_le_add le_rfl ((div_le_iff₀ (by positivity : 0 < 1 + a)).mpr (by nlinarith))
  have hu := (pow_div_factorial_le_exp_sub_log ha (zero_lt_one.trans hr) q).trans
    (exp_le_exp.mpr (show r * a - q * log r ≤ -L by linarith))
  refine (mul_le_mul_of_nonneg_left hu hC).trans ?_
  rw [exp_neg, exp_log (by positivity : 0 < 1 + C / ε), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  rw [mul_add, mul_one, mul_div_cancel₀ _ hε.ne']
  exact le_add_of_nonneg_left hε.le

end Real
