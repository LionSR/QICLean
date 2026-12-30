/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.PhaseArc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Logarithmic slope of the squared lattice sine

On the increasing part of `sin² x`, its logarithmic slope decreases
strictly from two to zero. Thus every intermediate power has a unique
tangency point, including both limiting cases.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Real

/-- The logarithmic slope `2 x cot x` continued at zero. -/
noncomputable def chordSlope (x : ℝ) : ℝ := 2 * cos x / sinc x

@[simp] theorem chordSlope_zero : chordSlope 0 = 2 := by simp [chordSlope]

@[simp] theorem chordSlope_pi_div_two : chordSlope (π / 2) = 0 := by simp [chordSlope]

theorem chordSlope_eq {x : ℝ} (hx : x ≠ 0) :
    chordSlope x = 2 * x * cos x / sin x := by
  rw [chordSlope, sinc_of_ne_zero hx, div_div_eq_mul_div]
  ring

theorem chordSlope_continuousOn : ContinuousOn chordSlope (Icc 0 (π / 2)) := by
  refine (continuousOn_const.mul continuous_cos.continuousOn).div
    continuous_sinc.continuousOn fun x hx ↦ (sinc_pos ?_).ne'
  rw [abs_of_nonneg hx.1]
  exact hx.2.trans_lt (by linarith [pi_pos])

private theorem deriv_chordSlope {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    deriv chordSlope x = (sin (2 * x) - 2 * x) / sin x ^ 2 := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [pi_pos]))
  have h := (((hasDerivAt_id' x).const_mul (2 : ℝ)).mul
    (hasDerivAt_cos x)).div (hasDerivAt_sin x) hs.ne'
  have he : chordSlope =ᶠ[𝓝 x] ((fun y : ℝ ↦ 2 * y) * cos) / sin := by
    filter_upwards [lt_mem_nhds hx.1] with y hy using chordSlope_eq hy.ne'
  rw [he.deriv_eq, h.deriv, Pi.mul_apply, sin_two_mul]
  congr 1
  linear_combination -2 * x * (sin_sq_add_cos_sq x)

theorem chordSlope_strictAntiOn : StrictAntiOn chordSlope (Icc 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) chordSlope_continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [deriv_chordSlope hx]
  have hx' := hx.1
  have hs := sin_pos_of_pos_of_lt_pi hx' (hx.2.trans (by linarith [pi_pos]))
  exact div_neg_of_neg_of_pos (sub_neg.mpr (sin_lt (by positivity))) (by positivity)

theorem chordSlope_mem {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    chordSlope t ∈ Icc 0 2 := by
  have h₀ := chordSlope_strictAntiOn.antitoneOn (left_mem_Icc.mpr
    (by positivity : (0 : ℝ) ≤ π / 2)) ht ht.1
  have h₁ := chordSlope_strictAntiOn.antitoneOn ht (right_mem_Icc.mpr
    (by positivity : (0 : ℝ) ≤ π / 2)) ht.2
  exact ⟨by simpa using h₁, by simpa using h₀⟩

theorem existsUnique_chordSlope {ν : ℝ} (hν : ν ∈ Icc 0 2) :
    ∃! t ∈ Icc 0 (π / 2), chordSlope t = ν := by
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (by positivity) chordSlope_continuousOn
    (show ν ∈ Icc (chordSlope (π / 2)) (chordSlope 0) by simpa using hν)
  exact ⟨t, ⟨ht, he⟩, fun x hx ↦ chordSlope_strictAntiOn.injOn hx.1 ht (hx.2.trans he.symm)⟩

/-- Where the best majorant with exponent `ν` touches the squared sine. -/
noncomputable def chordAngle (ν : ℝ) : ℝ :=
  if h : ν ∈ Icc (0 : ℝ) 2 then (existsUnique_chordSlope h).choose else 0

theorem chordAngle_spec {ν : ℝ} (hν : ν ∈ Icc 0 2) :
    chordAngle ν ∈ Icc 0 (π / 2) ∧ chordSlope (chordAngle ν) = ν := by
  rw [chordAngle, dite_eq_left hν]
  exact (existsUnique_chordSlope hν).choose_spec.1

theorem chordAngle_eq {ν t : ℝ} (ht : t ∈ Icc 0 (π / 2)) (he : chordSlope t = ν) :
    chordAngle ν = t := by
  have hν := he ▸ chordSlope_mem ht
  exact chordSlope_strictAntiOn.injOn (chordAngle_spec hν).1 ht
    ((chordAngle_spec hν).2.trans he.symm)

@[simp] theorem chordAngle_zero : chordAngle 0 = π / 2 :=
  chordAngle_eq (right_mem_Icc.mpr (by positivity)) chordSlope_pi_div_two

@[simp] theorem chordAngle_two : chordAngle 2 = 0 :=
  chordAngle_eq (left_mem_Icc.mpr (by positivity)) chordSlope_zero

theorem chordAngle_pos {ν : ℝ} (hν : ν ∈ Ico 0 2) : 0 < chordAngle ν := by
  obtain ⟨ht, he⟩ := chordAngle_spec (Ico_subset_Icc_self hν)
  exact ht.1.lt_of_ne fun hz ↦ hν.2.ne (by rw [← he, ← hz, chordSlope_zero])

end Real
