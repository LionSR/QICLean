/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.FixedCycle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Locating the critical cycle length

Elementary logarithmic bounds place the change of slope within
one site of the continuous prediction. Rounding to even half-lengths
costs at most two additional steps.
-/

@[expose] public section

namespace Real

variable {p n m j : ℕ}

/-- Critical ratio `k/p` of derivative order to cycle half-length. -/
noncomputable def cycleRate : ℝ := 1 + cycleConstant

theorem one_lt_cycleRate : 1 < cycleRate := lt_add_of_pos_right _ cycleConstant_pos

theorem cycleRate_pos : 0 < cycleRate := zero_lt_one.trans one_lt_cycleRate

theorem cycleRate_le_two : cycleRate ≤ 2 := by
  have h := exists_cycle_constant.choose_spec.1.2
  change cycleConstant ≤ 1 at h
  unfold cycleRate
  linarith

/-- Exponential bounds in terms of the two adjacent reciprocal lengths. -/
theorem cycleRatio_pow_bounds (hp : 0 < p) (n : ℕ) :
    exp (n / (p + 1 : ℝ)) ≤ cycleRatio p ^ n ∧ cycleRatio p ^ n ≤ exp (n / (p : ℝ)) := by
  have h := cycleRatio_pos p
  have hl := one_sub_inv_le_log_of_pos h
  have he : 1 - (cycleRatio p)⁻¹ = 1 / (p + 1 : ℝ) := by
    unfold cycleRatio
    field_simp
    ring
  rw [he] at hl
  have hu : log (cycleRatio p) ≤ 1 / (p : ℝ) :=
    log_one_add_le_self (by linarith [show 0 ≤ 1 / (p : ℝ) by positivity])
  have ht : cycleRatio p ^ n = exp (n * log (cycleRatio p)) := by
    rw [exp_natCast_mul, exp_log h]
  rw [ht, exp_le_exp, exp_le_exp, div_eq_mul_one_div, div_eq_mul_one_div (n : ℝ) p]
  exact ⟨mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)⟩

theorem cycleSlope_neg_of_le (hp : 0 < p) (hn : (p + 1 : ℝ) * cycleRate ≤ n) :
    cycleSlope n p < 0 := by
  have ha := cycleRate_pos
  have hl := (exp_le_exp.mpr ((le_div_iff₀' (by positivity : 0 < (p + 1 : ℝ))).mpr hn)).trans
    (cycleRatio_pow_bounds hp n).1
  have he : cycleConstant < n / (p : ℝ) - 1 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity), add_comm]
    change cycleRate * p < _
    linarith
  have h := mul_lt_mul_of_pos_of_nonneg' he hl (exp_pos _) (cycleConstant_pos.le.trans he.le)
  rw [show cycleConstant * exp cycleRate = 1 from cycleConstant_eq] at h
  change 1 + (1 - n / (p : ℝ)) * cycleRatio p ^ n < 0
  linarith

theorem cycleSlope_pos_of_lt (hp : 0 < p) (hn : (n : ℝ) < p * cycleRate) :
    0 < cycleSlope n p := by
  have he : n / (p : ℝ) < cycleRate := (div_lt_iff₀' (by positivity)).mpr hn
  have hu := (cycleRatio_pow_bounds hp n).2.trans (exp_le_exp.mpr he.le)
  have hs : n / (p : ℝ) - 1 < cycleConstant := by unfold cycleRate at he; linarith
  have h := mul_lt_mul_of_pos_of_nonneg' hs hu (pow_pos (cycleRatio_pos _) n) cycleConstant_pos.le
  rw [show cycleConstant * exp cycleRate = 1 from cycleConstant_eq] at h
  change 0 < 1 + (1 - n / (p : ℝ)) * cycleRatio p ^ n
  linarith

namespace CycleBracket

/-- Location of the bracket in absolute units, independent of the order. -/
theorem location (h : CycleBracket n m) :
    (n : ℝ) < (2 * m + 3 : ℝ) * cycleRate ∧
    (m = 1 ∨ 2 * (m : ℝ) * cycleRate ≤ n) := by
  constructor
  · by_contra! he
    exact h.right.not_gt (cycleSlope_neg_of_le (by omega) (by
      push_cast
      linarith only [he]))
  rcases h.left with hm | hs
  · exact Or.inl hm
  have := h.pos
  exact Or.inr (le_of_not_gt fun hn ↦ hs.not_gt (cycleSlope_pos_of_lt (by omega) (by
    push_cast; exact hn)))

theorem distance (h : CycleBracket n m) (hl : 2 * m ≤ j) (hu : j ≤ 2 * m + 2) :
    |(j : ℝ) - ((n : ℝ) + 1) / cycleRate| ≤ 4 := by
  have ha := one_lt_cycleRate
  have hx : 2 * (m : ℝ) ≤ j := by exact_mod_cast hl
  have hy : (j : ℝ) ≤ 2 * m + 2 := by exact_mod_cast hu
  obtain ⟨h₁, h₂⟩ := h.location
  rw [abs_le, le_sub_comm, div_le_iff₀ cycleRate_pos, sub_le_comm, le_div_iff₀ cycleRate_pos]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hx cycleRate_pos.le]
  rcases h₂ with h₂ | h₂
  · subst m
    push_cast at hy
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) cycleRate_pos.le).trans (by positivity)
  linarith [mul_le_mul_of_nonneg_right hy cycleRate_pos.le]

end CycleBracket

end Real
