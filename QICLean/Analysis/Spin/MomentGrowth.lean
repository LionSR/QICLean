/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.TiltScale
public import QICLean.Analysis.Spin.MomentSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering the speed from growth of tilted moments

A size-dependent tilt turns stretched decay into finite-path exponential
decay. Logarithmic differentiation in time after taking the length limit
then detects a necessary speed. Every fixed polynomial loss is allowed.
-/

@[expose] public section

open Real Filter Topology Finset

namespace SpinRotation

variable {s t u C v a α : ℝ} {n k : ℕ}

private theorem position_sub_le (hu : 0 < u) (hC : 0 < C)
    (h : moment (s + t) u ^ n ≤
      C * exp (u * v * ((n : ℝ) + 1) * t) * moment s u ^ n) :
    (n / ((n : ℝ) + 1)) * (position u (s + t) - position u s) ≤
      log C / (2 * u * ((n : ℝ) + 1)) + v * t / 2 := by
  have hl := log_le_log (pow_pos (moment_pos _ _) _) h
  rw [log_pow, log_mul (mul_pos hC (exp_pos _)).ne' (pow_pos (moment_pos _ _) _).ne',
    log_mul hC.ne' (exp_pos _).ne', log_exp, log_pow] at hl
  rw [position_of_pos hu, position_of_pos hu]
  field_simp
  linarith

/-- Necessary velocity inferred from the growth of all spin moments. -/
theorem speed_le_of_moment (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1) (hC : 0 < C)
    (h : ∀ s t : ℝ, 0 < t → ∀ n : ℕ,
      moment (s + t) (tilt a α n) ^ n ≤
        C * ((n : ℝ) + 1) ^ k * exp (tilt a α n * v * (n + 1) * t) *
          moment s (tilt a α n) ^ n) :
    speed (limitTilt a α) ≤ v := by
  apply speed_le_of_position
  intro s t ht
  have hp := tendsto_position (tilt_pos ha α) (tendsto_tilt a hα')
  have hl := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul ((hp (s + t)).sub (hp s))
  have hr := (tendsto_tilt_cost ha hα hC k).add_const (v * t / 2)
  rw [one_mul] at hl
  rw [zero_add] at hr
  exact le_of_tendsto_of_tendsto' hl hr fun n ↦
    position_sub_le (tilt_pos ha α n) (by positivity) (h s t ht n)

/-- A pointwise comparison of the tilted amplitudes is already enough.
The summation loss of one power of the length is harmless. -/
theorem speed_le_of_amplitude (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1) (hC : 0 < C)
    (h : ∀ s t : ℝ, 0 < t → ∀ (n : ℕ) (j : Fin (n + 1)),
      exp (tilt a α n * j.val) * |amplitude n j (s + t)| ≤
        C * ((n : ℝ) + 1) ^ k * exp (tilt a α n * v * (((n : ℝ) + 1) / 2 * t)) *
          √(moment s (tilt a α n) ^ n)) :
    speed (limitTilt a α) ≤ v := by
  refine speed_le_of_moment (k := k * 2 + 1) ha hα hα' (pow_pos hC 2) ?_
  intro s t ht n
  let u := tilt a α n
  let L := C * ((n : ℝ) + 1) ^ k * exp (u * v * (((n : ℝ) + 1) / 2 * t)) *
    √(moment s u ^ n)
  rw [← sum_weighted_sq]
  refine (sum_le_card_nsmul _ _ (L ^ 2) fun j _ ↦ ?_).trans ?_
  · rw [← sq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact pow_le_pow_left₀ (by positivity) (h s t ht n j) _
  rw [nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  unfold L
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt (pow_nonneg (moment_pos _ _).le _),
    ← exp_natCast_mul, pow_succ ((n : ℝ) + 1) (k * 2), pow_mul]
  push_cast
  rw [show (2 : ℝ) * (u * v * (((n : ℝ) + 1) / 2 * t)) = u * v * (n + 1) * t by ring]
  unfold u
  exact le_of_eq (by ring)

/-- Pointwise control by the entire initial weighted norm. -/
theorem amplitude_le_sqrt_moment (s t : ℝ) (j : Fin (n + 1)) :
    exp (s * j.val) * |amplitude n j t| ≤ √(moment t s ^ n) := by
  rw [← abs_of_pos (exp_pos _), ← abs_mul, ← sqrt_sq_eq_abs, ← sum_weighted_sq]
  exact sqrt_le_sqrt (single_le_sum (f := fun i : Fin (n + 1) ↦
    (exp (s * i.val) * amplitude n i t) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ j))

end SpinRotation
