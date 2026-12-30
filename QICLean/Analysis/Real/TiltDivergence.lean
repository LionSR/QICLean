/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.TiltDisplacement
public import QICLean.Analysis.Real.Vajda

/-!
# Sharp entropy cost at fixed distance and coupling budget

The Legendre transform of the tilted penalty has a flat equilibrium
interval. Above its endpoint a positive supporting slope is attained
and two probabilities solve the primal problem. Zero field recovers
Vajda's function with the full trace norm convention.
-/

@[expose] public section

open Set

namespace Real

/-- Optimal entropy cost at field budget `t ≥ 0` and distance `0 ≤ d < 2`. -/
noncomputable def tiltDivergence (t d : ℝ) : ℝ :=
  sSup ((fun a : ℝ ↦ d * a - tiltCost t a) '' Ici 0)

variable {t a d : ℝ}

/-- The entire equilibrium interval has zero cost. -/
theorem tiltDivergence_eq_zero (ht : 0 ≤ t) (hd : d ≤ 2 * tanh (t / 2)) :
    tiltDivergence t d = 0 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨0, le_rfl, by simp⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_right hd ha).trans
    ((le_add_of_nonneg_right (by positivity)).trans (quadratic_le_tiltCost ht ha)))

/-- The optimal supporting slope above equilibrium is obtained by
solving a scalar displacement equation. -/
theorem tiltDivergence_eq (ht : 0 ≤ t) (ha : 0 < a) (he : tiltDisplacement t a = d) :
    tiltDivergence t d = d * a - tiltCost t a := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨a, ha.le, rfl⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  subst d
  linarith only [tiltCost_tangent ht ha hb]

/-- Attainment, including the transition at `d = 2 tanh(t/2)`. -/
theorem exists_tiltDivergence_slope (ht : 0 ≤ t) (hd : d < 2) :
    ∃ a : ℝ, 0 ≤ a ∧ tiltDivergence t d = d * a - tiltCost t a := by
  rcases le_or_gt d (2 * tanh (t / 2)) with h | h
  · exact ⟨0, le_rfl, by simp [tiltDivergence_eq_zero ht h]⟩
  obtain ⟨a, ha, he⟩ := exists_tiltDisplacement ht ⟨h, hd⟩
  exact ⟨a, ha.le, tiltDivergence_eq ht ha he⟩

/-- All supporting lines are valid for every distance below two. -/
theorem le_tiltDivergence (ht : 0 ≤ t) (hd : d < 2) (ha : 0 ≤ a) :
    d * a - tiltCost t a ≤ tiltDivergence t d := by
  rcases le_or_gt d (2 * tanh (t / 2)) with h | h
  · rw [tiltDivergence_eq_zero ht h]
    exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_right h ha).trans
      ((le_add_of_nonneg_right (by positivity)).trans (quadratic_le_tiltCost ht ha)))
  obtain ⟨b, hb, he⟩ := exists_tiltDisplacement ht ⟨h, hd⟩
  rw [tiltDivergence_eq ht hb he]
  subst d
  linarith only [tiltCost_tangent ht hb ha]

/-- At zero field the cost is exactly Vajda's function. -/
@[simp]
theorem tiltDivergence_zero_field (d : ℝ) : tiltDivergence 0 d = vajda d := by
  unfold tiltDivergence vajda
  exact congrArg sSup (image_congr fun a ha ↦ by rw [tiltCost_zero_field ha])

/-- A uniform strengthening of the excess-distance Pinsker estimate. -/
theorem quadratic_le_tiltDivergence (ht : 0 ≤ t) (hd : d < 2) :
    (max 0 (d - 2 * tanh (t / 2)) * cosh (t / 2)) ^ 2 / 2 ≤ tiltDivergence t d := by
  rcases le_total d (2 * tanh (t / 2)) with h | h
  · simp [max_eq_left (sub_nonpos.mpr h), tiltDivergence_eq_zero ht h]
  rw [max_eq_right (sub_nonneg.mpr h)]
  let a := (d - 2 * tanh (t / 2)) * cosh (t / 2) ^ 2
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)
  have hu := tiltCost_le_quadratic ht ha
  have he : a ^ 2 / (2 * cosh (t / 2) ^ 2) =
      ((d - 2 * tanh (t / 2)) * cosh (t / 2)) ^ 2 / 2 := by
    have := cosh_pos (t / 2)
    unfold a
    field_simp
  rw [he] at hu
  refine le_trans ?_ (le_tiltDivergence ht hd ha)
  unfold a at hu ⊢
  linarith only [hu]

/-- Both outcomes of an interior prior retain positive probability. -/
theorem binaryTilt_mem_Ioo {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (w : ℝ) :
    binaryTilt p w ∈ Ioo (0 : ℝ) 1 := by
  have hz := binaryPartition_pos (Ioo_subset_Icc_self hp) w
  refine ⟨div_pos (mul_pos hp.1 (exp_pos _)) hz, ?_⟩
  rw [binaryTilt, div_lt_one hz]
  exact lt_add_of_pos_left _ (sub_pos.mpr hp.2)

/-- **Primal model.** A prior `p` and two fields `w` and `2s` with
`s ≤ t` realize the optimal displacement and the exact entropy cost.
All probabilities are interior, even at zero displacement. -/
theorem exists_tiltDivergence_model (ht : 0 ≤ t) (hd : d ∈ Ico (0 : ℝ) 2) :
    ∃ p ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) t, ∃ w : ℝ,
      2 * (binaryTilt p w - p) = d ∧ (w - 2 * s) * binaryTilt p w -
        log (binaryPartition p w) + log (binaryPartition p (2 * s)) = tiltDivergence t d := by
  rcases le_or_gt d (2 * tanh (t / 2)) with h | h
  · have hc : Continuous (fun s : ℝ ↦ 2 * tanh (s / 2)) :=
      continuous_const.mul ((continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_tanh s).continuousAt).comp (by fun_prop))
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht hc.continuousOn
      (show d ∈ Icc (2 * tanh (0 / 2)) (2 * tanh (t / 2)) from
        ⟨by simpa using hd.1, h⟩)
    let p := (exp s + 1)⁻¹
    have hp : p ∈ Ioo (0 : ℝ) 1 := by
      exact ⟨by unfold p; positivity, inv_lt_one_of_one_lt₀ (lt_add_of_pos_left _ (exp_pos _))⟩
    refine ⟨p, hp, s, hs, 2 * s, ?_, by simp [tiltDivergence_eq_zero ht h]⟩
    have hu := tanh_sub_binaryTilt (Ioo_subset_Icc_self hp) s
    rw [show (exp s + 1) * p = 1 from mul_inv_cancel₀ (by positivity)] at hu
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] at hu
    exact (congrArg (2 * ·) (sub_eq_zero.mp hu).symm).trans he
  obtain ⟨a, ha, he⟩ := exists_tiltDisplacement ht ⟨h, hd.2⟩
  refine ⟨_, (tiltWeight_spec ht ha).1, t, ⟨ht, le_rfl⟩, 2 * (t + a), he, ?_⟩
  rw [tiltDivergence_eq ht ha he, ← he]
  unfold tiltDisplacement tiltCost tiltPenalty
  ring

end Real
