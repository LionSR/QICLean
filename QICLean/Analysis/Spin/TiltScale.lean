/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear tilts on finite paths

On a path of length `n`, a stretched exponential bounds an exponential
with rate `a (n+1)^(α-1)`. The corresponding exponent on the whole
path still absorbs every polynomial prefactor.
-/

@[expose] public section

open Real Filter Topology

namespace SpinRotation

variable {a α x : ℝ}

/-- Tilt available at finite length. -/
noncomputable def tilt (a α : ℝ) (n : ℕ) : ℝ := a * ((n : ℝ) + 1) ^ (α - 1)

/-- Tilt remaining in the limit. -/
noncomputable def limitTilt (a α : ℝ) : ℝ := if α = 1 then a else 0

theorem tilt_pos (ha : 0 < a) (α : ℝ) (n : ℕ) : 0 < tilt a α n := by
  unfold tilt
  positivity

theorem tilt_le (ha : 0 < a) (hα : α ≤ 1) {n : ℕ} (hx : x ≤ n + 1) :
    tilt a α n * x ≤ a * (max x 0) ^ α := by
  rcases le_or_gt x 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (tilt_pos ha _ _).le h).trans (by positivity)
  have he : x ^ α = x ^ (α - 1) * x := by
    rw [rpow_sub h, rpow_one, div_mul_cancel₀ _ h.ne']
  rw [tilt, mul_assoc, max_eq_left h.le, he]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos h hx (sub_nonpos.mpr hα)) h.le) ha.le

private theorem tendsto_length : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem tendsto_tilt (a : ℝ) (hα : α ≤ 1) :
    Tendsto (tilt a α) atTop (𝓝 (limitTilt a α)) := by
  unfold tilt
  rcases hα.eq_or_lt with h | h
  · subst α
    simp [limitTilt]
  have hl := ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp tendsto_length).const_mul a
  simpa only [limitTilt, ite_eq_right h.ne, neg_sub, mul_zero, Function.comp_def] using hl

/-- A polynomial loss disappears after dividing the logarithm by the
total available tilt. -/
theorem tendsto_tilt_cost (ha : 0 < a) (hα : 0 < α) {C : ℝ} (hC : 0 < C) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ log (C * ((n : ℝ) + 1) ^ k) /
      (2 * tilt a α n * (n + 1))) atTop (𝓝 0) := by
  have h₀ := (tendsto_const_nhds (x := log C)).div_atTop
    ((tendsto_rpow_atTop hα).comp tendsto_length)
  have h₁ := ((isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.comp
    tendsto_length).const_mul (k : ℝ)
  have h := (h₀.add h₁).div_const (2 * a)
  rw [mul_zero, add_zero, zero_div] at h
  refine h.congr (fun n ↦ ?_)
  simp only [Function.comp_def, log_mul hC.ne' (by positivity : ((n : ℝ) + 1) ^ k ≠ 0), log_pow,
    tilt, rpow_sub (by positivity : 0 < (n : ℝ) + 1), rpow_one]
  field_simp

end SpinRotation
