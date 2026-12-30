/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.LocalizationModulus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Ring

/-!
# Small errors and the time window for a given accuracy
-/

@[expose] public section

open Filter Topology

namespace Real

/-- The largest time up to which the angular error stays below `ε`.
Used for `b > 0` and `0 ≤ ε < 1`. -/
noncomputable def localizationTime (ε b : ℝ) : ℝ := arcsin ε / (2 * b)

theorem localizationModulus_le_iff {b ε t : ℝ} (hb : 0 < b)
    (hε : 0 ≤ ε) (hε' : ε < 1) :
    localizationModulus t b ≤ ε ↔ |t| ≤ localizationTime ε b := by
  rw [localizationModulus, localizationTime, le_div_iff₀ (by positivity),
    mul_comm |t|, mul_assoc]
  constructor
  · intro h
    have h' := arcsin_le_arcsin h
    rw [arcsin_sin (le_trans (neg_nonpos.mpr (by positivity))
      (le_min (by positivity) (by positivity))) (min_le_right _ _)] at h'
    exact (min_le_iff.mp h').resolve_right (not_le.mpr (arcsin_lt_pi_div_two.mpr hε'))
  · intro h
    refine le_trans (sin_le_sin_of_le_of_le_pi_div_two ?_ (arcsin_le_pi_div_two ε)
      ((min_le_left _ _).trans h)) ?_
    · exact le_trans (neg_nonpos.mpr (by positivity))
        (le_min (by positivity) (by positivity))
    · exact (sin_arcsin ((neg_nonpos.mpr zero_le_one).trans hε) hε'.le).le

variable {ι : Type*} {l : Filter ι} {s a : ι → ℝ} {c : ℝ}

/-- Scaling limit for angular errors at vanishing strength. -/
theorem tendsto_mul_localizationModulus (h : Tendsto (fun i ↦ s i * a i) l (𝓝 c))
    (ha : Tendsto a l (𝓝 0)) (t : ℝ) :
    Tendsto (fun i ↦ s i * localizationModulus t (a i)) l (𝓝 (2 * (c * |t|))) := by
  have h₀ := (ha.mul_const |t|).const_mul 2
  rw [zero_mul, mul_zero] at h₀
  have h₁ := ((h.mul_const |t|).const_mul 2).mul ((continuous_sinc.tendsto _).comp h₀)
  rw [sinc_zero, mul_one] at h₁
  refine h₁.congr' ?_
  filter_upwards [h₀.eventually_le_const (half_pos pi_pos)] with i hi
  simp only [Function.comp_apply, localizationModulus, min_eq_left hi]
  rw [show 2 * (s i * a i * |t|) = s i * (2 * (a i * |t|)) by ring, mul_assoc]
  rcases eq_or_ne (2 * (a i * |t|)) 0 with he | he
  · simp [he]
  rw [sinc_of_ne_zero he, mul_div_cancel₀ _ he]

/-- Scaling limit for the inverse time window. -/
theorem tendsto_localizationTime_div (h : Tendsto (fun i ↦ s i * a i) l (𝓝 c))
    (hc : c ≠ 0) (ε : ℝ) :
    Tendsto (fun i ↦ localizationTime ε (a i) / s i) l (𝓝 (localizationTime ε c)) := by
  apply (tendsto_const_nhds.div (h.const_mul 2) (mul_ne_zero two_ne_zero hc)).congr
  intro i
  rw [localizationTime, Pi.div_apply]
  ring

/-- Critical window, including variable time sequences with a limiting ratio. -/
theorem tendsto_localizationModulus_of_div {t : ι → ℝ} {τ : ℝ}
    (h : Tendsto (fun i ↦ s i * a i) l (𝓝 c)) (hs : ∀ i, 0 < s i)
    (ht : Tendsto (fun i ↦ t i / s i) l (𝓝 τ)) :
    Tendsto (fun i ↦ localizationModulus (t i) (a i)) l (𝓝 (localizationModulus τ c)) := by
  have h₁ := (continuous_sin.tendsto _).comp
    (((h.mul ht.abs).const_mul 2).min (tendsto_const_nhds (x := π / 2)))
  refine h₁.congr fun i ↦ ?_
  simp only [Function.comp_apply, localizationModulus, abs_div, abs_of_pos (hs i)]
  rw [mul_comm (s i), mul_assoc, mul_div_cancel₀ _ (hs i).ne']

end Real
