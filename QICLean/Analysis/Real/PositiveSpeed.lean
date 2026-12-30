/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Splitting an integrated nonnegative speed

Both orientations of any subinterval are reparametrized by the
unit interval. The joining point need not split the elapsed time equally.
-/

@[expose] public section

open Set MeasureTheory

namespace Real

variable {u v : ℝ} {b : ℝ → ℝ}

/-- A segment in the unit interval, in either orientation. -/
theorem mapsTo_affine_unit (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    MapsTo (fun t ↦ (v - u) * t + u) (Icc (0 : ℝ) 1) (Icc 0 1) := by
  intro t ht
  constructor
  · nlinarith [mul_nonneg hv.1 ht.1, mul_nonneg hu.1 (sub_nonneg.mpr ht.2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) ht.1,
      mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr ht.2)]

/-- Change of variables in the integrated speed, including a degenerate segment. -/
theorem integral_speed_affine (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t)
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, |v - u| * b ((v - u) * t + u)) = |∫ t in u..v, b t| := by
  have h : 0 ≤ ∫ t in (0 : ℝ)..1, b ((v - u) * t + u) :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ hb _ (mapsTo_affine_unit hu hv ht)
  rw [intervalIntegral.integral_const_mul, ← abs_of_nonneg h, ← abs_mul]
  rcases eq_or_ne (v - u) 0 with hvu | hvu
  · simp [sub_eq_zero.mp hvu]
  rw [intervalIntegral.integral_comp_mul_add b hvu, mul_zero, zero_add, mul_one,
    sub_add_cancel, smul_eq_mul, mul_inv_cancel_left₀ hvu]

/-- A continuous speed admits a split with half the length on each oriented piece. -/
theorem exists_speed_midpoint (hc : ContinuousOn b (Icc 0 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) :
    ∃ u ∈ Icc (0 : ℝ) 1,
      |∫ t in u..1, b t| = (∫ t in (0 : ℝ)..1, b t) / 2 ∧
      |∫ t in u..0, b t| = (∫ t in (0 : ℝ)..1, b t) / 2 := by
  have hi : IntervalIntegrable b volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have h := intervalIntegral.continuousOn_primitive_interval' hi
    (show (0 : ℝ) ∈ uIcc 0 1 from left_mem_uIcc)
  rw [uIcc_of_le zero_le_one] at h
  have h₀ := intervalIntegral.integral_nonneg (μ := volume) zero_le_one hb
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc zero_le_one h
    (show (∫ t in (0 : ℝ)..1, b t) / 2 ∈ Icc (∫ t in (0 : ℝ)..0, b t)
      (∫ t in (0 : ℝ)..1, b t) by rw [intervalIntegral.integral_same]; constructor <;> linarith)
  have hf := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := u) (c := 1)
    (hi.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le hu.1]
                     exact Icc_subset_Icc le_rfl hu.2))
    (hi.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le hu.2]
                     exact Icc_subset_Icc hu.1 le_rfl))
  change (∫ t in (0 : ℝ)..u, b t) = _ at he
  refine ⟨u, hu, ?_, ?_⟩
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hu.2 fun t ht ↦
      hb t ⟨hu.1.trans ht.1, ht.2⟩)]
    linarith
  rw [intervalIntegral.integral_symm, abs_neg, he, abs_of_nonneg (by positivity)]

end Real
