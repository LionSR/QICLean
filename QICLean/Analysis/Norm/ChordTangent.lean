/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.ChordSlope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Optimal power majorants for the squared chord

For `0 ≤ ν < 2`, the smallest coefficient `C` in
`sin²(min x (π/2)) ≤ C x^ν` on the positive ray is attained at a
positive angle. At exponent two it is attained in the limit at zero.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Real

variable {ν x t : ℝ}

/-- The optimal coefficient multiplying `(b/2)^ν` at angular diameter `b`. -/
noncomputable def chordConstant (ν : ℝ) : ℝ :=
  if ν = 2 then 1 else sin (chordAngle ν) ^ 2 / chordAngle ν ^ ν

@[simp] theorem chordConstant_two : chordConstant 2 = 1 := by simp [chordConstant]

@[simp] theorem chordConstant_zero : chordConstant 0 = 1 := by norm_num [chordConstant]

theorem chordConstant_eq (hν : ν < 2) :
    chordConstant ν = sin (chordAngle ν) ^ 2 / chordAngle ν ^ ν :=
  ite_eq_right hν.ne

private theorem ratio_deriv (hx : x ∈ Ioc 0 (π / 2)) (ν : ℝ) :
    HasDerivAt (fun y : ℝ ↦ sin y ^ 2 / y ^ ν)
      (sin x ^ 2 / (x * x ^ ν) * (chordSlope x - ν)) x := by
  have hx₀ := hx.1
  have hs := sin_pos_of_pos_of_lt_pi hx₀ (hx.2.trans_lt (by linarith [pi_pos]))
  have hd := ((hasDerivAt_sin x).pow 2).div
    ((hasDerivAt_id' x).rpow_const (p := ν) (Or.inl hx₀.ne')) (by positivity)
  convert hd using 1
  rw [chordSlope_eq hx₀.ne', Real.rpow_sub hx₀, Real.rpow_one]
  norm_num
  field_simp

private theorem ratio_max (hx : x ∈ Ioc 0 (π / 2)) (ht : t ∈ Ioc 0 (π / 2))
    (he : chordSlope t = ν) :
    sin x ^ 2 / x ^ ν ≤ sin t ^ 2 / t ^ ν := by
  let f (y : ℝ) := sin y ^ 2 / y ^ ν
  have hf : DifferentiableOn ℝ f (Ioc 0 (π / 2)) :=
    fun _ hy ↦ (ratio_deriv hy ν).differentiableAt.differentiableWithinAt
  rcases le_total x t with h | h
  · have hu : Icc x t ⊆ Ioc 0 (π / 2) :=
      fun y hy ↦ ⟨hx.1.trans_le hy.1, hy.2.trans ht.2⟩
    have hm : MonotoneOn f (Icc x t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hf.mono hu).continuousOn
        (hf.mono (interior_subset.trans hu)) fun y hy ↦ ?_
      have hy' := interior_subset hy
      change 0 ≤ deriv (fun z : ℝ ↦ sin z ^ 2 / z ^ ν) y
      rw [(ratio_deriv (hu hy') ν).deriv]
      have hy₀ := (hu hy').1
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (he ▸
        chordSlope_strictAntiOn.antitoneOn (Ioc_subset_Icc_self (hu hy'))
          (Ioc_subset_Icc_self ht) hy'.2))
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  have hu : Icc t x ⊆ Ioc 0 (π / 2) :=
    fun y hy ↦ ⟨ht.1.trans_le hy.1, hy.2.trans hx.2⟩
  have hm : AntitoneOn f (Icc t x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hf.mono hu).continuousOn
      (hf.mono (interior_subset.trans hu)) fun y hy ↦ ?_
    have hy' := interior_subset hy
    change deriv (fun z : ℝ ↦ sin z ^ 2 / z ^ ν) y ≤ 0
    rw [(ratio_deriv (hu hy') ν).deriv]
    have hy₀ := (hu hy').1
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (he ▸
      chordSlope_strictAntiOn.antitoneOn (Ioc_subset_Icc_self ht)
        (Ioc_subset_Icc_self (hu hy')) hy'.1))
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem chordConstant_pos (hν : ν ∈ Icc 0 2) : 0 < chordConstant ν := by
  rcases hν.2.eq_or_lt with h | h
  · rw [h, chordConstant_two]; exact one_pos
  have hp := chordAngle_pos ⟨hν.1, h⟩
  have hs := sin_pos_of_pos_of_lt_pi hp ((chordAngle_spec hν).1.2.trans_lt
    (by linarith [pi_pos]))
  rw [chordConstant_eq h]
  positivity

theorem chordConstant_lt_one (hν : ν ∈ Ioo 0 2) : chordConstant ν < 1 := by
  have ht := chordAngle_pos (Ioo_subset_Ico_self hν)
  have hs := sin_pos_of_pos_of_lt_pi ht ((chordAngle_spec (Ioo_subset_Icc_self hν)).1.2.trans_lt
    (by linarith [pi_pos]))
  rw [chordConstant_eq hν.2, div_lt_one (by positivity), ← Real.rpow_two]
  exact (rpow_le_rpow_of_exponent_ge hs (sin_le_one _) hν.2.le).trans_lt
    (rpow_lt_rpow hs.le (sin_lt ht) hν.1)

theorem chordConstant_le_one (hν : ν ∈ Icc 0 2) : chordConstant ν ≤ 1 := by
  rcases hν.1.eq_or_lt with e | h
  · simp [← e]
  rcases hν.2.eq_or_lt with e | h'
  · simp [e]
  exact (chordConstant_lt_one ⟨h, h'⟩).le

/-- **Sharp fractional chord estimate, including both endpoints.** -/
theorem arcRadius_sq_le_chordConstant (hx : 0 ≤ x) (hν : ν ∈ Icc 0 2) :
    arcRadius x ^ 2 ≤ chordConstant ν * (x / 2) ^ ν := by
  rcases hν.2.eq_or_lt with h | h
  · rw [h, chordConstant_two, one_mul, Real.rpow_two]
    exact pow_le_pow_left₀ (arcRadius_nonneg hx) (arcRadius_le_half hx) _
  have hC := chordConstant_pos hν
  rcases hx.eq_or_lt with e | hx'
  · rw [← e, arcRadius, zero_div, min_eq_left (by positivity), sin_zero]
    exact le_trans (by norm_num : (0 : ℝ) ^ 2 ≤ 0) (by positivity)
  obtain ⟨ht, he⟩ := chordAngle_spec hν
  have hu : min (x / 2) (π / 2) ∈ Ioc 0 (π / 2) :=
    ⟨lt_min (by positivity) (by positivity), min_le_right _ _⟩
  have hpos := hu.1
  have h₁ := ratio_max hu ⟨chordAngle_pos ⟨hν.1, h⟩, ht.2⟩ he
  rw [← chordConstant_eq h] at h₁
  exact ((div_le_iff₀ (by positivity)).mp h₁).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hpos.le (min_le_left _ _) hν.1) hC.le)

theorem chordConstant_mul_eq (hν : ν ∈ Icc 0 2) :
    chordConstant ν * chordAngle ν ^ ν = sin (chordAngle ν) ^ 2 := by
  rcases hν.2.eq_or_lt with h | h
  · simp [h]
  rw [chordConstant_eq h, div_mul_cancel₀ _ (rpow_pos_of_pos (chordAngle_pos ⟨hν.1, h⟩) _).ne']

/-- Every coefficient decrease fails, including at the limiting
exponent two. -/
theorem isLeast_chordConstant (hν : ν ∈ Icc 0 2) :
    IsLeast {C : ℝ | ∀ x : ℝ, 0 < x → arcRadius (2 * x) ^ 2 ≤ C * x ^ ν}
      (chordConstant ν) := by
  refine ⟨fun x hx ↦ by simpa using
    arcRadius_sq_le_chordConstant (mul_nonneg zero_le_two hx.le) hν, ?_⟩
  intro C hC
  rcases hν.2.eq_or_lt with h | h
  · subst ν
    rw [chordConstant_two]
    have ht : Tendsto (fun x : ℝ ↦ sinc x ^ 2) (𝓝[>] 0) (𝓝 1) := by
      simpa using (continuous_sinc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto.pow 2
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < π / 2 by positivity))] with x hx hπ
    change 0 < x at hx
    have hh := hC x hx
    rw [arcRadius, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), min_eq_left (le_of_lt hπ),
      Real.rpow_two] at hh
    rw [sinc_of_ne_zero hx.ne', div_pow, div_le_iff₀ (by positivity)]
    exact hh
  have ht := chordAngle_pos ⟨hν.1, h⟩
  have hh := hC _ ht
  rw [arcRadius, mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
    min_eq_left (chordAngle_spec hν).1.2, ← chordConstant_mul_eq hν] at hh
  exact le_of_mul_le_mul_right hh (by positivity)

end Real
