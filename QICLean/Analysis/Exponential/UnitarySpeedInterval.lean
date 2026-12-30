/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import QICLean.Analysis.Norm.UnitaryArcInterval
import Mathlib.Tactic.Linarith

/-!
# Sharp perturbation estimates on a time interval

Compare two arbitrary segments, using only a continuous bound on
the difference of the generators on that segment. The generators
themselves need no additional regularity.
-/

public section

open Set Real Matrix
open scoped Matrix.Norms.L2Operator

namespace MatrixEvolution

variable {n : Type*} [Fintype n] [DecidableEq n] {T a b r ε t : ℝ}
  {G H U V : ℝ → Matrix n n ℂ}

/-- Sharp Duhamel bound for a segment of a drive on a closed interval. -/
theorem norm_segment_sub_le_chord
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian)
    (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian) (hU₀ : U 0 = 1) (hV₀ : V 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (Complex.I • (H t * V t)) (Icc 0 T) t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc a b)) (hφ : ∀ s ∈ Icc a b, ‖G s - H s‖ ≤ φ s)
    (hr : (∫ s in a..b, φ s) ≤ r) (hr' : r ≤ π) :
    ‖U b * (U a)ᴴ - V b * (V a)ᴴ‖ ≤ 2 * sin (r / 2) := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hu {s} (hs : s ∈ Icc a b) :=
    mem_unitaryGroup_of_hasDerivWithinAt_Icc hG hU₀ hU (hsub hs)
  have hv {s} (hs : s ∈ Icc a b) :=
    mem_unitaryGroup_of_hasDerivWithinAt_Icc hH hV₀ hV (hsub hs)
  have he : ‖U b * (U a)ᴴ - V b * (V a)ᴴ‖ =
      ‖(U b)ᴴ * 1 * V b - (U a)ᴴ * 1 * V a‖ := by
    have hu' := hu (right_mem_Icc.mpr hab)
    have hv' := hv (left_mem_Icc.mpr hab)
    rw [norm_sub_rev, ← norm_conjTranspose_mul_mul_eq hu' hv', mul_sub, sub_mul,
      ← mul_assoc (U b)ᴴ (U b), ← star_eq_conjTranspose (U b), Unitary.star_mul_self_of_mem hu',
      mul_assoc (star (U b)) _ (V a), mul_assoc (V b) _ (V a), ← star_eq_conjTranspose (V a),
      Unitary.star_mul_self_of_mem hv']
    simp
  rw [he]
  refine CStarRing.norm_sub_le_chord_of_deriv_Icc (U := fun s ↦ (U s)ᴴ * 1 * V s) hab
    (fun s hs ↦ by rw [mul_one]; exact mul_mem (Unitary.star_mem (hu hs)) (hv hs))
    (fun s hs ↦ hasDerivWithinAt_conjTranspose_mul_mul (hG _ (hsub hs))
      ((hU _ (hsub hs)).mono hsub) (hasDerivWithinAt_const s _ 1)
      ((hV _ (hsub hs)).mono hsub)) hc ?_ hr hr'
  intro s hs
  rw [norm_conjTranspose_mul_mul_eq (hu hs) (hv hs), add_zero, norm_smul,
    Complex.norm_I, one_mul, one_mul, mul_one, norm_sub_rev]
  exact hφ s hs

theorem norm_sub_le_chord_Icc
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian)
    (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian) (hU₀ : U 0 = 1) (hV₀ : V 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (Complex.I • (H t * V t)) (Icc 0 T) t)
    (hε : ∀ s ∈ Icc 0 t, ‖G s - H s‖ ≤ ε) (ht : t ∈ Icc 0 T) (hr : ε * t ≤ π) :
    ‖U t - V t‖ ≤ 2 * sin (ε * t / 2) := by
  simpa only [hU₀, hV₀, conjTranspose_one, mul_one] using
    norm_segment_sub_le_chord hG hH hU₀ hV₀ hU hV le_rfl ht.1 ht.2
      continuousOn_const hε (by simp [mul_comm]) hr

/-- Ordinary conjugation error including saturation at the unitary bound. -/
theorem norm_conj_sub_le_sin_Icc
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian)
    (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian) (hU₀ : U 0 = 1) (hV₀ : V 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (Complex.I • (H t * V t)) (Icc 0 T) t)
    (hε : ∀ s ∈ Icc 0 t, ‖G s - H s‖ ≤ ε) (ht : t ∈ Icc 0 T) (A : Matrix n n ℂ) :
    ‖(U t)ᴴ * A * U t - (V t)ᴴ * A * V t‖ ≤ 2 * sin (min (ε * t) (π / 2)) * ‖A‖ := by
  have hu := mem_unitaryGroup_of_hasDerivWithinAt_Icc hG hU₀ hU ht
  have hv := mem_unitaryGroup_of_hasDerivWithinAt_Icc hH hV₀ hV ht
  rcases le_total (ε * t) (π / 2) with h | h
  · rw [min_eq_left h]
    exact CStarRing.norm_conjugate_sub_le_sin hu hv
      (norm_sub_le_chord_Icc hG hH hU₀ hV₀ hU hV hε ht (by linarith [pi_pos]))
      (mul_nonneg ((norm_nonneg _).trans (hε t (right_mem_Icc.mpr ht.1))) ht.1) h A
  rw [min_eq_right h, sin_pi_div_two, mul_one, two_mul]
  exact (norm_sub_le _ _).trans_eq (by
    rw [norm_conjTranspose_mul_mul_eq hu hu, norm_conjTranspose_mul_mul_eq hv hv])

/-- A scaled approximant with a smaller error at finite angles.
Its coefficient vanishes once the angle reaches `π/4`. -/
theorem norm_conj_sub_cos_smul_le_Icc
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian)
    (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian) (hU₀ : U 0 = 1) (hV₀ : V 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (Complex.I • (H t * V t)) (Icc 0 T) t)
    (hε : ∀ s ∈ Icc 0 t, ‖G s - H s‖ ≤ ε) (ht : t ∈ Icc 0 T) (A : Matrix n n ℂ) :
    ‖(U t)ᴴ * A * U t - cos (min (2 * (ε * t)) (π / 2)) • ((V t)ᴴ * A * V t)‖ ≤
      sin (min (2 * (ε * t)) (π / 2)) * ‖A‖ := by
  have hu := mem_unitaryGroup_of_hasDerivWithinAt_Icc hG hU₀ hU ht
  have hv := mem_unitaryGroup_of_hasDerivWithinAt_Icc hH hV₀ hV ht
  rcases le_total (2 * (ε * t)) (π / 2) with h | h
  · rw [min_eq_left h]
    exact CStarRing.norm_conjugate_sub_cos_smul_le hu hv
      (norm_sub_le_chord_Icc hG hH hU₀ hV₀ hU hV hε ht (by linarith [pi_pos]))
      (mul_nonneg ((norm_nonneg _).trans (hε t (right_mem_Icc.mpr ht.1))) ht.1) h A
  rw [min_eq_right h, cos_pi_div_two, zero_smul, sub_zero, sin_pi_div_two,
    one_mul, norm_conjTranspose_mul_mul_eq hu hu]

end MatrixEvolution
