/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Angular response of the local approximation error

The chord radius increases until it reaches one. The largest allowed
coupling can always be reduced to arrive at the maximizing angle.
-/

@[expose] public section

namespace Real

/-- Worst-case error with omitted strength `b ≥ 0` at time `t`. -/
noncomputable def localizationModulus (t b : ℝ) : ℝ :=
  sin (min (2 * (b * |t|)) (π / 2))

theorem localizationModulus_nonneg {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    0 ≤ localizationModulus t b :=
  sin_nonneg_of_nonneg_of_le_pi (le_min (by positivity) (by positivity))
    ((min_le_right _ _).trans (by linarith [pi_pos]))

theorem localizationModulus_le_one (t b : ℝ) : localizationModulus t b ≤ 1 :=
  sin_le_one _

theorem localizationModulus_le {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    localizationModulus t b ≤ 2 * (b * |t|) :=
  (sin_le (le_min (by positivity) (by positivity))).trans (min_le_left _ _)

theorem localizationModulus_mono {b c : ℝ} (hb : 0 ≤ b) (h : b ≤ c) (t : ℝ) :
    localizationModulus t b ≤ localizationModulus t c := by
  refine sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr (by positivity)).trans (le_min (by positivity) (by positivity)))
    (min_le_right _ _) ?_
  gcongr

theorem localizationModulus_eq_one {t b : ℝ} (h : π / 2 ≤ 2 * (b * |t|)) :
    localizationModulus t b = 1 := by
  rw [localizationModulus, min_eq_right h, sin_pi_div_two]

theorem mul_le_localizationModulus {b t : ℝ} (hb : 0 ≤ b) (ht : 2 * (b * |t|) ≤ π / 2) :
    2 / π * (2 * (b * |t|)) ≤ localizationModulus t b := by
  rw [localizationModulus, min_eq_left ht]
  exact mul_le_sin (by positivity) ht

/-- A coupling at or below the budget gives exactly the maximal sine. -/
theorem exists_sin_eq_localizationModulus {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    ∃ c ∈ Set.Icc (0 : ℝ) b, |sin (2 * t * c)| = localizationModulus t b := by
  have he (c : ℝ) (hc : 0 ≤ c) (hc' : 2 * (c * |t|) ≤ π / 2) :
      |sin (2 * t * c)| = sin (2 * (c * |t|)) := by
    have hs : 0 ≤ sin (2 * (c * |t|)) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hs ⊢
      rw [show 2 * t * c = 2 * (c * t) by ring, abs_of_nonneg hs]
    rw [abs_of_nonpos h] at hs ⊢
    rw [show 2 * t * c = -(2 * (c * -t)) by ring, sin_neg, abs_neg, abs_of_nonneg hs]
  rcases le_or_gt (2 * (b * |t|)) (π / 2) with h | h
  · exact ⟨b, ⟨hb, le_rfl⟩, (he b hb h).trans (by rw [localizationModulus, min_eq_left h])⟩
  have ht : 0 < |t| := lt_of_le_of_ne (abs_nonneg _) (by
    intro hh; rw [← hh] at h; linarith [pi_pos])
  let c := π / (4 * |t|)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : 2 * (c * |t|) = π / 2 := by unfold c; field_simp; norm_num
  refine ⟨c, ⟨hc, (div_le_iff₀ (by positivity : 0 < 4 * |t|)).mpr (by linarith)⟩, ?_⟩
  rw [he c hc hc'.le, hc', localizationModulus_eq_one h.le, sin_pi_div_two]

end Real
