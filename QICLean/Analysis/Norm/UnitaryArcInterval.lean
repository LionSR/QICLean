/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.UnitaryArc
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Arc comparison for one-sided derivatives

A continuous envelope for the speed suffices. No extension of
the evolution past the endpoints or regularity of its derivative
is required.
-/

public section

open Real Set

namespace CStarRing

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]
  [NormedAlgebra ℝ E] [StarModule ℝ E] {a b : ℝ} {U U' : ℝ → E}

/-- It suffices to control the path on the segment joining its endpoints. -/
theorem norm_sub_le_chord_of_control_Icc {w : ℝ → ℝ} (hab : a ≤ b)
    (hU : ∀ x ∈ Icc a b, U x ∈ unitary E) (hw : ContinuousOn w (Icc a b))
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ‖U y - U x‖ ≤ w y - w x)
    {r : ℝ} (hr : w b - w a ≤ r) (hr' : r ≤ π) :
    ‖U b - U a‖ ≤ 2 * sin (r / 2) := by
  let p (x : ℝ) : ℝ := projIcc a b hab x
  have hp (x : ℝ) : p x ∈ Icc a b := (projIcc a b hab x).property
  have ha : p a = a := by simp only [p, projIcc_of_mem hab (left_mem_Icc.mpr hab)]
  have hb : p b = b := by simp only [p, projIcc_of_mem hab (right_mem_Icc.mpr hab)]
  have h' (x y : ℝ) : ‖U (p x) - U (p y)‖ ≤ |w (p x) - w (p y)| := by
    rcases le_total (p y) (p x) with he | he
    · exact (h _ (hp _) _ (hp _) he).trans (le_abs_self _)
    rw [norm_sub_rev, abs_sub_comm]
    exact (h _ (hp _) _ (hp _) he).trans (le_abs_self _)
  have h₀ : 0 ≤ w b - w a :=
    (norm_nonneg _).trans (h a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab)
  have hw' : Continuous (fun x ↦ w (p x)) :=
    hw.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) hp
  simpa only [ha, hb] using norm_sub_le_chord_of_control
    (U := fun x ↦ U (p x)) (fun x ↦ hU _ (hp x)) hw' h' b a
    (by rw [ha, hb, abs_of_nonneg h₀]; exact hr) hr'

/-- Sharp chord from a speed bound, for a path given on a closed interval. -/
theorem norm_sub_le_chord_of_deriv_Icc (hab : a ≤ b)
    (hU : ∀ x ∈ Icc a b, U x ∈ unitary E)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt U (U' x) (Icc a b) x)
    {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc a b))
    (hφ : ∀ x ∈ Icc a b, ‖U' x‖ ≤ φ x)
    {r : ℝ} (hr : (∫ x in a..b, φ x) ≤ r) (hr' : r ≤ π) :
    ‖U b - U a‖ ≤ 2 * sin (r / 2) := by
  let f (s : ℝ) := φ (projIcc a b hab s)
  have hf : Continuous f := hc.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    (fun s ↦ (projIcc a b hab s).property)
  have he (s) (hs : s ∈ Icc a b) : f s = φ s := by simp only [f, projIcc_of_mem hab hs]
  let w (s : ℝ) := ∫ u in a..s, f u
  have hw (s : ℝ) : HasDerivAt w (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a s)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun s ↦ (hw s).continuousAt
  refine norm_sub_le_chord_of_control_Icc hab hU hwc.continuousOn ?_ ?_ hr'
  · intro x hx y hy hxy
    have hu : ContinuousOn U (Icc x b) :=
      fun s hs ↦ ((hd s ⟨hx.1.trans hs.1, hs.2⟩).mono
        (Icc_subset_Icc_left hx.1)).continuousWithinAt
    have hu' (s : ℝ) (hs : s ∈ Ico x b) :
        HasDerivWithinAt (fun t ↦ U t - U x) (U' s) (Ici s) s :=
      ((hd s ⟨hx.1.trans hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left (hx.1.trans hs.1)))).sub_const _
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (hu.sub continuousOn_const) hu' (by simp) (fun s ↦ (hw s).sub_const (w x)) ?_
        (show y ∈ Icc x b from ⟨hxy, hy.2⟩)
    intro s hs
    have hs' : s ∈ Icc a b := ⟨hx.1.trans hs.1, hs.2.le⟩
    rw [he s hs']
    exact hφ s hs'
  have hw₀ : w a = 0 := by simp [w]
  rw [hw₀, sub_zero]
  refine le_of_eq_of_le (intervalIntegral.integral_congr ?_) hr
  simpa only [uIcc_of_le hab] using (show EqOn f φ (Icc a b) from fun _ hs ↦ he _ hs)

end CStarRing
