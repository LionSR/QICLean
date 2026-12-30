/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.BinomialTails
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Speed detected by the tilted spin packet

The logarithmic moment divided by twice the tilt measures displacement
per edge. Its derivative in the rotation angle reaches `sinh s / s`.
Physical time at unit incident budget contributes another factor two.
-/

@[expose] public section

open Real Topology Filter

namespace SpinRotation

/-- Speed at a prescribed exponential rate. -/
noncomputable def speed (s : ℝ) : ℝ := if s = 0 then 2 else 2 * sinh s / s

@[simp] theorem speed_zero : speed 0 = 2 := by simp [speed]

theorem speed_of_pos {s : ℝ} (hs : 0 < s) : speed s = 2 * sinh s / s :=
  ite_eq_right hs.ne'

/-- Logarithmic moment per unit tilt. -/
noncomputable def position (s t : ℝ) : ℝ :=
  if s = 0 then sin t ^ 2 else log (moment t s) / (2 * s)

@[simp] theorem position_zero (t : ℝ) : position 0 t = sin t ^ 2 := by simp [position]

theorem position_of_pos {s : ℝ} (hs : 0 < s) (t : ℝ) :
    position s t = log (moment t s) / (2 * s) := ite_eq_right hs.ne'

private theorem hasDerivAt_log_moment_zero (t : ℝ) :
    HasDerivAt (fun s ↦ log (moment t s)) (2 * sin t ^ 2) 0 := by
  have h : HasDerivAt (moment t) (2 * sin t ^ 2) 0 := by
    refine ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).exp.const_mul
      (sin t ^ 2)).const_add (cos t ^ 2)).congr_deriv ?_
    simp [mul_comm]
  simpa only [moment_zero, div_one] using h.log (moment_pos t 0).ne'

theorem tendsto_position_zero (t : ℝ) :
    Tendsto (fun s ↦ position s t) (𝓝[>] 0) (𝓝 (sin t ^ 2)) := by
  have h := ((hasDerivAt_log_moment_zero t).tendsto_slope_zero_right).div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [position_of_pos (show 0 < s from hs), zero_add, moment_zero, log_one, sub_zero, smul_eq_mul]
  ring

theorem tendsto_position {s : ℝ} {f : ℕ → ℝ} (hf : ∀ n, 0 < f n)
    (hl : Tendsto f atTop (𝓝 s)) (t : ℝ) :
    Tendsto (fun n ↦ position (f n) t) atTop (𝓝 (position s t)) := by
  by_cases hs : s = 0
  · subst s
    rw [position_zero]
    exact (tendsto_position_zero t).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hl (Eventually.of_forall hf))
  simp only [position, ite_eq_right hs, ite_eq_right (hf _).ne']
  have hm : Continuous (moment t) := by unfold moment; fun_prop
  exact ((hm.continuousAt.tendsto.comp hl).log (moment_pos t s).ne').div (hl.const_mul 2)
    (mul_ne_zero two_ne_zero hs)

private theorem hasDerivAt_moment (s t : ℝ) :
    HasDerivAt (fun u ↦ moment u s)
      (2 * sin t * cos t * (exp (2 * s) - 1)) t := by
  refine (((hasDerivAt_cos t).pow 2).add
    (((hasDerivAt_sin t).pow 2).mul_const (exp (2 * s)))).congr_deriv ?_
  push_cast
  ring

/-- The extremal angle for the tilted packet is `arctan (exp (-s))`. -/
theorem hasDerivAt_position (s : ℝ) :
    HasDerivAt (position s) (speed s / 2) (arctan (exp (-s))) := by
  by_cases hs : s = 0
  · subst s
    simp only [neg_zero, exp_zero, arctan_one, speed_zero, show position 0 =
      (fun x ↦ sin x ^ 2) from funext position_zero]
    refine ((hasDerivAt_sin (π / 4)).pow 2).congr_deriv ?_
    rw [sin_pi_div_four, cos_pi_div_four]
    norm_num
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let t := arctan (exp (-s))
  have hcos : 0 < cos t := cos_arctan_pos _
  have he : sin t = exp (-s) * cos t := by
    rw [show t = arctan (exp (-s)) from rfl, sin_arctan, cos_arctan, mul_one_div]
  change HasDerivAt (fun x ↦ position s x) (speed s / 2) t
  simp only [position, speed, ite_eq_right hs]
  refine (((hasDerivAt_moment s t).log (moment_pos t s).ne').div_const (2 * s)).congr_deriv ?_
  have hm : moment t s = 2 * cos t ^ 2 := by
    rw [moment, he, exp_neg, two_mul s, exp_add]
    field_simp
    ring
  rw [hm, he, sinh_eq, exp_neg, two_mul s, exp_add]
  field_simp
  ring

/-- Any common bound on forward displacement controls the extremal slope. -/
theorem speed_le_of_position {s v : ℝ}
    (h : ∀ t h : ℝ, 0 < h → position s (t + h) - position s t ≤ v * h / 2) :
    speed s ≤ v := by
  have hd := (hasDerivAt_position s).tendsto_slope_zero_right
  have hle : speed s / 2 ≤ v / 2 := by
    refine le_of_tendsto hd ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < u := hu
    rw [smul_eq_mul, inv_mul_le_iff₀ hu']
    exact (h _ u hu').trans_eq (by ring)
  linarith

end SpinRotation
