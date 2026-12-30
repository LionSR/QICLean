/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CycleDenom
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Nearest even half-length to the shifted center

A half-step correction in the center controls the next-order
rounding loss. Choosing the nearest even half-length keeps the
exponential argument uniformly small.
-/

@[expose] public section

namespace Real

variable {p k : ℕ}

/-- Proximity to `k/a - 1/2` within one half-length step. -/
structure NearCycle (p k : ℕ) : Prop where
  order : 16 ≤ k
  lower : -(cycleRate / 2) ≤ (k : ℝ) - p * cycleRate
  upper : (k : ℝ) - p * cycleRate ≤ 3 * cycleRate / 2

/-- Index of a staircase attaining both leading asymptotic terms. -/
noncomputable def shiftedCycle (k : ℕ) : ℕ :=
  ⌊(k : ℝ) / (2 * cycleRate) + 1 / 4⌋₊

theorem shiftedCycle_near (hk : 16 ≤ k) : NearCycle (2 * shiftedCycle k) k := by
  have ha := cycleRate_pos
  have hl := Nat.floor_le (by positivity : 0 ≤ (k : ℝ) / (2 * cycleRate) + 1 / 4)
  have hu := Nat.lt_floor_add_one ((k : ℝ) / (2 * cycleRate) + 1 / 4)
  change (shiftedCycle k : ℝ) ≤ _ at hl
  change _ < (shiftedCycle k : ℝ) + 1 at hu
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)] at hl
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)] at hu
  refine ⟨hk, ?_, ?_⟩ <;> push_cast <;> linarith

namespace NearCycle

theorem length (h : NearCycle p k) : 21 * (k : ℝ) ≤ 32 * p ∧ 10 ≤ (p : ℝ) := by
  have h₀ : 16 ≤ (k : ℝ) := by exact_mod_cast h.order
  have hx := mul_le_mul_of_nonneg_left cycleRate_le_four_thirds (Nat.cast_nonneg p)
  constructor <;> linarith only [h.upper, cycleRate_le_four_thirds, h₀, hx]

theorem pos (h : NearCycle p k) : 0 < p :=
  Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num) h.length.2)

theorem rate (h : NearCycle p k) : (k : ℝ) / p ≤ 8 / 5 := by
  have := h.pos
  rw [div_le_iff₀ (by positivity)]
  linarith only [h.length.1, Nat.cast_nonneg (α := ℝ) k]

/-- The shift stays within one tenth of its limiting value. -/
theorem shift (h : NearCycle p k) :
    cycleRate / 2 - 13 / 15 / p ≤ cycleShift p k ∧
      cycleShift p k ≤ cycleRate / 2 + 1 / p := by
  have := h.pos
  have hp : 0 < (p : ℝ) := by positivity
  obtain ⟨hl, hu⟩ := cycleShift_bounds h.pos k
  constructor
  · refine le_trans ?_ hl
    apply le_of_mul_le_mul_left _ hp
    rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_sub,
      ← mul_div_assoc (p : ℝ) ((k : ℝ) / p), mul_div_cancel₀ _ hp.ne',
      show (p : ℝ) * ((k : ℝ) / p / (3 * p)) = (k : ℝ) / p / 3 by field_simp]
    linarith only [h.lower, h.rate, cycleRate_le_four_thirds]
  refine hu.trans ?_
  field_simp
  linarith only [h.upper, cycleRate_le_four_thirds]

theorem phase (h : NearCycle p k) :
    |(p : ℝ) * cyclePhase p k| ≤ 43 / 30 ∧ |cyclePhase p k| ≤ 3 / 20 := by
  have := h.pos
  have hp : 0 < (p : ℝ) := by positivity
  have h₀ : 1 / (p : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) h.length.2
  have h₁ : 13 / 15 / (p : ℝ) ≤ 1 / 10 := by
    rw [div_le_iff₀ hp]
    linarith only [h.length.2]
  have ht : |(p : ℝ) * cyclePhase p k| ≤ 43 / 30 := by
    rw [cyclePhase_eq, abs_le]
    constructor <;> linarith only [h₀, h₁, h.lower, h.upper, h.shift.1, h.shift.2,
      cycleRate_le_four_thirds]
  refine ⟨ht, le_of_mul_le_mul_left ?_ hp⟩
  rw [abs_mul, abs_of_pos hp] at ht
  linarith only [ht, h.length.2]

end NearCycle

end Real
