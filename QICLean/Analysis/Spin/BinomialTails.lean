/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.BinomialRotation
import QICLean.Analysis.Real.BinaryTilt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential moments and front width for the binomial rotation

Tilting the squared coefficients factors the exponential moment into
`n` identical factors. A scalar secant bound gives two-sided Gaussian
tails around `n sin²(t)`, uniformly up to the degenerate endpoints.
-/

@[expose] public section

open Real Finset

namespace SpinRotation

variable {n : ℕ} {r t s : ℝ}

/-- One factor of the exponential moment of the squared coefficients. -/
noncomputable def moment (t s : ℝ) : ℝ := cos t ^ 2 + sin t ^ 2 * exp (2 * s)

private theorem prob (t : ℝ) : sin t ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]⟩

private theorem moment_eq (t s : ℝ) :
    moment t s = binaryPartition (sin t ^ 2) (2 * s) := by
  rw [moment, binaryPartition, ← sin_sq_add_cos_sq t]
  ring

theorem moment_pos (t s : ℝ) : 0 < moment t s :=
  (moment_eq t s).symm ▸ binaryPartition_pos (prob t) _

@[simp] theorem moment_zero (t : ℝ) : moment t 0 = 1 := by
  simp [moment]

/-- Exact exponential moment at any real tilt. -/
theorem sum_weighted_sq (n : ℕ) (t s : ℝ) :
    ∑ j : Fin (n + 1), (exp (s * j.val) * amplitude n j t) ^ 2 = moment t s ^ n := by
  rw [moment, add_comm (cos t ^ 2), add_pow, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [amplitude, mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), mul_pow (sin t ^ 2),
    ← exp_natCast_mul, ← exp_natCast_mul, pow_right_comm (sin t), pow_right_comm (cos t)]
  push_cast
  rw [show (2 : ℝ) * (s * j.val) = j.val * (2 * s) by ring]
  ring

/-- The packet has unit mass, including for a chain with no edges. -/
theorem sum_sq (n : ℕ) (t : ℝ) :
    ∑ j : Fin (n + 1), amplitude n j t ^ 2 = 1 := by
  simpa using sum_weighted_sq n t 0

private theorem log_partition_le {p w : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ w) :
    log (binaryPartition p w) - w * p ≤ w ^ 2 / 8 := by
  refine (log_sub_le_logSpecht hw (binaryPartition_pos hp w) ?_).trans (logSpecht_le_sq hw)
  rcases hw.eq_or_lt with h | h
  · simp [← h, binaryPartition]
  rw [expSecant, ite_eq_right h.ne', binaryPartition]
  apply le_of_eq
  field_simp
  ring

/-- Hoeffding's estimate for a single factor. -/
theorem log_moment_le (t s : ℝ) : log (moment t s) ≤ 2 * s * sin t ^ 2 + s ^ 2 / 2 := by
  rw [moment_eq]
  rcases le_total 0 s with hs | hs
  · linarith [log_partition_le (prob t) (mul_nonneg zero_le_two hs)]
  have hp : 1 - sin t ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (prob t).2, sub_le_self _ (sq_nonneg _)⟩
  have he : binaryPartition (sin t ^ 2) (2 * s) =
      exp (2 * s) * binaryPartition (1 - sin t ^ 2) (-(2 * s)) := by
    unfold binaryPartition
    rw [exp_neg]
    field_simp
    ring
  rw [he, log_mul (exp_pos _).ne' (binaryPartition_pos hp _).ne', log_exp]
  linarith [log_partition_le hp (show 0 ≤ -(2 * s) by linarith)]

/-- A set lying beyond a linear threshold has exponentially small mass. -/
theorem mass_le_of_tilt (S : Finset (Fin (n + 1))) (t s r : ℝ)
    (h : ∀ j ∈ S, r ≤ s * j.val) :
    ∑ j ∈ S, amplitude n j t ^ 2 ≤ exp (n * log (moment t s) - 2 * r) := by
  rw [exp_sub, exp_natCast_mul, exp_log (moment_pos _ _), le_div_iff₀ (exp_pos _),
    ← sum_weighted_sq, sum_mul]
  refine (sum_le_sum (g := fun j : Fin (n + 1) ↦ (exp (s * j.val) * amplitude n j t) ^ 2)
    fun j hj ↦ ?_).trans (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
  rw [mul_pow, ← exp_natCast_mul, mul_comm (amplitude _ _ _ ^ 2)]
  push_cast
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (h j hj) zero_le_two)) (sq_nonneg _)

/-- Tail above the binomial front. Here `r` is an absolute distance in sites. -/
theorem mass_upper (hn : 0 < n) (hr : 0 ≤ r) (S : Finset (Fin (n + 1)))
    (h : ∀ j ∈ S, n * sin t ^ 2 + r ≤ j.val) :
    ∑ j ∈ S, amplitude n j t ^ 2 ≤ exp (-(2 * r ^ 2 / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let s := 2 * r / n
  have hs : 0 ≤ s := by unfold s; positivity
  refine (mass_le_of_tilt S t s (s * (n * sin t ^ 2 + r))
    fun j hj ↦ mul_le_mul_of_nonneg_left (h j hj) hs).trans ?_
  apply exp_le_exp.mpr
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (log_moment_le t s) hn'.le) (le_refl _)).trans ?_
  apply le_of_eq
  unfold s
  field_simp
  ring

/-- Lower tail, including negative rotation times. -/
theorem mass_lower (hn : 0 < n) (hr : 0 ≤ r) (S : Finset (Fin (n + 1)))
    (h : ∀ j ∈ S, (j.val : ℝ) ≤ n * sin t ^ 2 - r) :
    ∑ j ∈ S, amplitude n j t ^ 2 ≤ exp (-(2 * r ^ 2 / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let s := -(2 * r / n)
  have hs : s ≤ 0 := neg_nonpos.mpr (by positivity)
  refine (mass_le_of_tilt S t s (s * (n * sin t ^ 2 - r))
    fun j hj ↦ mul_le_mul_of_nonpos_left (h j hj) hs).trans ?_
  apply exp_le_exp.mpr
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (log_moment_le t s) hn'.le) (le_refl _)).trans ?_
  apply le_of_eq
  unfold s
  field_simp
  ring

end SpinRotation
