/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chord bounds for unitaries and conjugations

An angular bound on a unitary perturbation can be used twice,
once for each side of a conjugation. Splitting at a scalar multiple
of the second unitary gives the sharp estimate for any nonnegative
rescaling of the reference observable. No dimension assumption or
reduction to extreme points is needed.
-/

@[expose] public section

open Real

namespace CStarRing

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]
  [NormedAlgebra ℝ E] [StarModule ℝ E] {U V W : E} {a c s : ℝ}

/-- A chord estimate controls all positive combinations of the two endpoints. -/
theorem norm_smul_sub_smul_sq_le (hU : U ∈ unitary E) (hV : V ∈ unitary E)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖u • U - v • V‖ ^ 2 ≤ (u - v) ^ 2 + u * v * ‖U - V‖ ^ 2 := by
  have h : star (u • U - v • V) * (u • U - v • V) =
      (u - v) ^ 2 • (1 : E) + (u * v) • (star (U - V) * (U - V)) := by
    simp only [star_sub, star_smul, star_trivial, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, Unitary.star_mul_self_of_mem hU, Unitary.star_mul_self_of_mem hV,
      smul_smul, smul_sub, sub_smul, sq, mul_comm v u]
    abel
  have h1 : ‖(1 : E)‖ ≤ 1 := norm_le_one_of_mem_unitary (one_mem _)
  rw [sq, ← norm_star_mul_self, h, sq ‖U - V‖, ← norm_star_mul_self]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) h1
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hu hv)]

private theorem half_chord_sq (a : ℝ) : (2 * sin (a / 2)) ^ 2 = 2 - 2 * cos a := by
  have h := Real.cos_two_mul (a / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_sq'] at h
  linarith

private theorem norm_linear_le (hU : U ∈ unitary E) (hV : V ∈ unitary E)
    (hd : ‖U - V‖ ≤ 2 * sin (a / 2)) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (h : u ^ 2 + v ^ 2 - 2 * u * v * cos a ≤ s ^ 2) :
    ‖u • U - v • V‖ ≤ s := by
  refine le_of_sq_le_sq ?_ hs
  refine (norm_smul_sub_smul_sq_le hU hV hu hv).trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) hd 2) (mul_nonneg hu hv)) _).trans ?_
  rw [half_chord_sq]
  linarith

/-- The distance to the midpoint of the bounding chord. -/
theorem norm_sub_cos_smul_le (hU : U ∈ unitary E) (hV : V ∈ unitary E)
    (hd : ‖U - V‖ ≤ 2 * sin (a / 2)) (ha : 0 ≤ a) (ha' : a ≤ π / 2) :
    ‖U - cos a • V‖ ≤ sin a := by
  have hc := cos_nonneg_of_mem_Icc (x := a) ⟨by linarith, ha'⟩
  have hs := sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
  simpa only [one_smul] using norm_linear_le hU hV hd zero_le_one hc hs
    (by linarith [sin_sq_add_cos_sq a])

/-- Double the angular budget by joining two equal-length arcs. -/
theorem norm_sub_le_double_chord (hU : U ∈ unitary E) (hV : V ∈ unitary E)
    (hW : W ∈ unitary E) (hu : ‖U - V‖ ≤ 2 * sin (a / 2))
    (hw : ‖V - W‖ ≤ 2 * sin (a / 2)) (ha : 0 ≤ a) (ha' : a ≤ π / 2) :
    ‖U - W‖ ≤ 2 * sin a := by
  have h₁ := norm_sub_cos_smul_le hU hV hu ha ha'
  rw [norm_sub_rev] at hw
  have h₂ := norm_sub_cos_smul_le hW hV hw ha ha'
  rw [norm_sub_rev] at h₂
  have h := dist_triangle U (cos a • V) W
  simp only [dist_eq_norm] at h
  exact h.trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

/-- **Rescaled conjugation.** The optimal scalar estimate for any reference
scale `c ≥ 0`, with `s² ≥ (1-c)² + 4 c sin² a`. The two pieces meet at
the intermediate scale `2 c cos(a)/(1+c)`. -/
theorem norm_conjugate_sub_smul_le (hU : U ∈ unitary E) (hV : V ∈ unitary E)
    (hd : ‖U - V‖ ≤ 2 * sin (a / 2)) (ha : 0 ≤ a) (ha' : a ≤ π / 2)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (h : (1 - c) ^ 2 + 4 * c * sin a ^ 2 ≤ s ^ 2) (A : E) :
    ‖star U * A * U - c • (star V * A * V)‖ ≤ s * ‖A‖ := by
  have hg := cos_nonneg_of_mem_Icc (x := a) ⟨by linarith, ha'⟩
  rw [sin_sq] at h
  have h₁ : ‖(1 + c) • U - (2 * c * cos a) • V‖ ≤ s :=
    norm_linear_le hU hV hd (by positivity) (by positivity) hs (by linarith)
  have h₂ : ‖(2 * cos a) • U - (1 + c) • V‖ ≤ s :=
    norm_linear_le hU hV hd (by positivity) (by positivity) hs (by linarith)
  have hU' := Unitary.star_mem hU
  have he : (1 + c) • (star U * A * U - c • (star V * A * V)) =
      star U * A * ((1 + c) • U - (2 * c * cos a) • V) +
      c • (star ((2 * cos a) • U - (1 + c) • V) * A * V) := by
    simp only [star_sub, star_smul, star_trivial, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_smul]
    rw [mul_comm (1 + c) c, mul_comm 2 c, mul_assoc c 2]
    abel
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + c)
  rw [← Real.norm_of_nonneg (show 0 ≤ 1 + c by positivity), ← norm_smul, he,
    Real.norm_of_nonneg (by positivity)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hc, norm_mul_mem_unitary _ hV, add_mul, one_mul]
  refine add_le_add ((norm_mul_le _ _).trans ?_) (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans ?_) hc)
  · rw [norm_mem_unitary_mul A hU', mul_comm s]
    exact mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
  rw [norm_star]
  exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)

/-- Ordinary conjugation error, with no scalar correction. -/
theorem norm_conjugate_sub_le_sin (hU : U ∈ unitary E) (hV : V ∈ unitary E)
    (hd : ‖U - V‖ ≤ 2 * sin (a / 2)) (ha : 0 ≤ a) (ha' : a ≤ π / 2) (A : E) :
    ‖star U * A * U - star V * A * V‖ ≤ 2 * sin a * ‖A‖ := by
  have hs := sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
  simpa only [one_smul] using norm_conjugate_sub_smul_le hU hV hd ha ha' zero_le_one
    (show 0 ≤ 2 * sin a by positivity) (le_of_eq (by ring)) A

/-- The best uniform scalar correction before the angular radius reaches `π/2`. -/
theorem norm_conjugate_sub_cos_smul_le (hU : U ∈ unitary E) (hV : V ∈ unitary E)
    (hd : ‖U - V‖ ≤ 2 * sin (a / 2)) (ha : 0 ≤ a) (ha' : 2 * a ≤ π / 2) (A : E) :
    ‖star U * A * U - cos (2 * a) • (star V * A * V)‖ ≤ sin (2 * a) * ‖A‖ := by
  refine norm_conjugate_sub_smul_le hU hV hd ha (by linarith)
    (cos_nonneg_of_mem_Icc ⟨by linarith, ha'⟩)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (le_of_eq ?_) A
  rw [Real.sin_sq (2 * a), Real.cos_two_mul, Real.sin_sq]
  ring

end CStarRing
