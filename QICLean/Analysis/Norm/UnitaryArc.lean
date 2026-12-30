/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.UnitaryChord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From a length bound to the sharp unitary chord

Bisect the accumulated length, not the time. The doubling inequality
for chords then works even for variable speed, with no differentiability
assumption on the parametrization.
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace CStarRing

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]
  [NormedAlgebra ℝ E] [StarModule ℝ E]

private theorem chord_subdivision {D a : ℝ} (h : D < a) (ha : 0 < a) :
    ∃ n : ℕ, D * (1 / 2) ^ n ≤ 2 * sin (a * (1 / 2) ^ n / 2) := by
  have ht : Tendsto (fun n : ℕ ↦ a * (1 / 2) ^ n / 2) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul a).div_const 2
  have hl : Tendsto (fun n : ℕ ↦ a * sinc (a * (1 / 2) ^ n / 2)) atTop (𝓝 a) := by
    simpa only [sinc_zero, mul_one, Function.comp_def] using
      (continuous_sinc.continuousAt.tendsto.comp ht).const_mul a
  obtain ⟨n, hn⟩ := (hl.eventually (lt_mem_nhds h)).exists
  refine ⟨n, (mul_le_mul_of_nonneg_right hn.le (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n)).trans_eq ?_⟩
  rw [sinc_of_ne_zero (by positivity)]
  field_simp

/-- **Arc to chord.** If the variation of a continuous real parameter
bounds every increment of a unitary path, the endpoint distance is at
most the chord of the parameter difference for lengths up to `π`. -/
theorem norm_sub_le_chord_of_control {U : ℝ → E} {w : ℝ → ℝ}
    (hU : ∀ x, U x ∈ unitary E) (hw : Continuous w)
    (h : ∀ x y, ‖U x - U y‖ ≤ |w x - w y|) (x y : ℝ)
    {a : ℝ} (ha : |w x - w y| ≤ a) (ha' : a ≤ π) :
    ‖U x - U y‖ ≤ 2 * sin (a / 2) := by
  have hb (n : ℕ) (x y b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ π)
      (hl : |w x - w y| * (1 / 2) ^ n ≤ 2 * sin (b * (1 / 2) ^ n / 2)) :
      ‖U x - U y‖ ≤ 2 * sin (b / 2) := by
    induction n generalizing x y b with
    | zero => exact (h x y).trans (by simpa using hl)
    | succ n ih =>
      have hm : (w x + w y) / 2 ∈ uIcc (w x) (w y) := by
        rw [mem_uIcc]
        rcases le_total (w x) (w y) with hxy | hxy
        · left; constructor <;> linarith
        right; constructor <;> linarith
      obtain ⟨z, -, hz⟩ := intermediate_value_uIcc hw.continuousOn hm
      have hl' : |(w x - w y) / 2| * (1 / 2) ^ n ≤ 2 * sin (b / 2 * (1 / 2) ^ n / 2) := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [pow_succ] at hl
        rw [show |w x - w y| / 2 * (1 / 2 : ℝ) ^ n =
          |w x - w y| * ((1 / 2) ^ n * (1 / 2)) by ring,
          show b / 2 * (1 / 2 : ℝ) ^ n = b * ((1 / 2) ^ n * (1 / 2)) by ring]
        exact hl
      exact norm_sub_le_double_chord (hU x) (hU z) (hU y)
        (ih x z (b / 2) (by positivity) (by linarith)
          (by rw [show w x - w z = (w x - w y) / 2 by rw [hz]; ring]; exact hl'))
        (ih z y (b / 2) (by positivity) (by linarith)
          (by rw [show w z - w y = (w x - w y) / 2 by rw [hz]; ring]; exact hl'))
        (by positivity) (by linarith)
  rcases ha'.eq_or_lt with rfl | hπ
  · rw [sin_pi_div_two, mul_one]
    have hx := norm_le_one_of_mem_unitary (hU x)
    have hy := norm_le_one_of_mem_unitary (hU y)
    exact (norm_sub_le (U x) (U y)).trans (by linarith)
  have ht : Tendsto (fun b : ℝ ↦ 2 * sin (b / 2)) (𝓝[>] a) (𝓝 (2 * sin (a / 2))) :=
    (show Continuous (fun b : ℝ ↦ 2 * sin (b / 2)) by fun_prop).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hπ] with b hb'
  have hb0 := (abs_nonneg _).trans_lt (ha.trans_lt hb'.1)
  obtain ⟨n, hn⟩ := chord_subdivision (ha.trans_lt hb'.1) hb0
  exact hb n x y b hb0.le hb'.2.le hn

end CStarRing
