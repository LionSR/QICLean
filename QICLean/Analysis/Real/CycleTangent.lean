/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CycleCost
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An asymptotically optimal tangent bound on cycle losses

The constant `c` is the positive solution of `c exp(1+c)=1`. A
supporting line for the power at `1+(1+c)/n` controls all cycle
lengths at order `n+1`.
-/

@[expose] public section

namespace Real

variable {x b t : ℝ} {n : ℕ}

/-- Existence on the unit interval. -/
theorem exists_cycle_constant : ∃ c ∈ Set.Icc (0 : ℝ) 1, c * exp (1 + c) = 1 := by
  refine intermediate_value_Icc (f := fun c ↦ c * exp (1 + c)) zero_le_one
    (by fun_prop) ?_
  exact ⟨by simp, by simp⟩

/-- The dimension-free leading coefficient of the relative
integrality gap, equivalently `W(1/e)` on the principal branch. -/
noncomputable def cycleConstant : ℝ := exists_cycle_constant.choose

theorem cycleConstant_eq : cycleConstant * exp (1 + cycleConstant) = 1 :=
  exists_cycle_constant.choose_spec.2

theorem cycleConstant_pos : 0 < cycleConstant :=
  pos_of_mul_pos_left (cycleConstant_eq.symm ▸ (zero_lt_one : (0 : ℝ) < 1))
    (exp_pos _).le

theorem cycleConstant_unique (h : t * exp (1 + t) = 1) : t = cycleConstant := by
  have ht : 0 < t := pos_of_mul_pos_left (h.symm ▸ (zero_lt_one : (0 : ℝ) < 1)) (exp_pos _).le
  have hm : StrictMonoOn (fun x ↦ x * exp (1 + x)) (Set.Ioi 0) := by
    intro x hx y hy hxy
    exact mul_lt_mul_of_pos_of_nonneg' hxy (exp_le_exp.mpr (by linarith)) (exp_pos _) (le_of_lt hy)
  exact hm.injOn ht cycleConstant_pos (h.trans cycleConstant_eq.symm)

/-- The positive critical score also maximizes `x/(1+exp x)`. -/
theorem cycleConstant_max (x : ℝ) : x / (1 + exp x) ≤ cycleConstant := by
  rw [div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (x - (1 + cycleConstant)))
    (exp_pos (1 + cycleConstant)).le
  rw [← exp_add, sub_add_cancel] at he
  have h := mul_le_mul_of_nonneg_left he cycleConstant_pos.le
  rw [← mul_assoc, mul_comm cycleConstant, mul_assoc, cycleConstant_eq, mul_one] at h
  linarith

/-- The tangent to a positive integer power, written without division. -/
theorem cycle_power_tangent (hx : 0 ≤ x) (hb : 0 < b) (n : ℕ) :
    (n + 1 : ℝ) * x * b ^ n ≤ x ^ (n + 1) + n * b ^ (n + 1) := by
  have h := one_add_mul_le_pow (a := x / b - 1) (by linarith [div_nonneg hx hb.le]) (n + 1)
  rw [add_sub_cancel, div_pow, le_div_iff₀ (by positivity), Nat.cast_add, Nat.cast_one] at h
  rw [pow_succ] at h
  have he : (1 + ((n : ℝ) + 1) * (x / b - 1)) * (b ^ n * b) =
      (n + 1 : ℝ) * x * b ^ n - n * b ^ (n + 1) := by field_simp; ring
  rw [he] at h
  exact sub_le_iff_le_add.mp h

theorem pow_one_add_div_le_exp (ht : 0 ≤ t) (n : ℕ) : (1 + t / n) ^ n ≤ exp t := by
  by_cases hn : n = 0
  · simpa [hn] using one_le_exp ht
  have h₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  calc
    _ ≤ exp (t / n) ^ n := pow_le_pow_left₀ (by positivity) (by
      rw [add_comm]; exact add_one_le_exp _) _
    _ = _ := by rw [← exp_natCast_mul, mul_div_cancel₀ _ h₀]

/-- A certificate at any tangent point `b`. The scalar hypothesis
ensures that the intercept can be discarded. -/
theorem isCycleBound_of_tangent (hb : 0 < b) (h : (n * (b - 1) - 1) * b ^ n ≤ 1) :
    IsCycleBound (n + 1) (1 / (((n : ℝ) + 1) * b ^ n)) := by
  refine ⟨by positivity, fun p hp ↦ ?_⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  unfold cycleExcess
  refine one_div_le_one_div_of_le (by positivity) ?_
  have he := cycle_power_tangent (by positivity : 0 ≤ 1 + 1 / (p : ℝ)) hb n
  have h₀ : ((n : ℝ) + 1) * b ^ n / p ≤ 1 + (1 + 1 / (p : ℝ)) ^ (n + 1) := by
    rw [pow_succ b] at he
    rw [div_eq_mul_one_div]
    linarith only [he, h]
  rwa [← div_le_iff₀' hp']

/-- A coefficient with sharp large-order limit. -/
noncomputable def cycleTangent (n : ℕ) : ℝ :=
  1 / (1 + (1 + cycleConstant) / (n : ℝ)) ^ n

theorem isCycleBound_tangent (n : ℕ) :
    IsCycleBound (n + 1) (cycleTangent n / (n + 1 : ℝ)) := by
  have hc := cycleConstant_pos
  unfold cycleTangent
  rw [← div_mul_eq_div_div, mul_comm]
  refine isCycleBound_of_tangent (by positivity) ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num
  rw [add_sub_cancel_left, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_left
    (pow_one_add_div_le_exp (by positivity : 0 ≤ 1 + cycleConstant) n) hc.le).trans_eq
      cycleConstant_eq

end Real
