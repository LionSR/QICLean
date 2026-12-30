/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.ProjectionCompression
public import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.Analysis.Projection.ProjectionAngle
import QICLean.Algebra.Hermitian.OrthogonalProjection
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Norm.MatrixL2Contraction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The exact angle of a factor of an almost invariant product

For `0 ≤ α ≤ β ≤ π/2`, joint leakage `sin α` and compression
defect `sin β sin (β - α)` force leakage of the first factor at
most `sin β`. Already real rotations in a plane attain the bound.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Real

namespace Matrix

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  {V : Matrix n p ℂ} {A B P : Matrix n n ℂ} {α β η ζ : ℝ}

private theorem angle_of_planar_bound (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ π / 2)
    {m : ℝ} (hm : m ≤ 1)
    (h : m ^ 2 * √(1 - sin α ^ 2) ≤
      sin β * sin (β - α) + sin α * (m * √(1 - m ^ 2))) : m ≤ sin β := by
  by_contra! hl
  have hb' : β < π / 2 := hb.lt_of_ne (by
    rintro rfl
    rw [sin_pi_div_two] at hl
    exact hl.not_ge hm)
  have hc := cos_pos_of_mem_Ioo (x := α)
    ⟨by linarith [pi_pos], hab.trans_lt hb'⟩
  have ha' := sin_nonneg_of_nonneg_of_le_pi ha (by linarith [pi_pos])
  have hs := sin_nonneg_of_nonneg_of_le_pi (ha.trans hab) (by linarith [pi_pos])
  have hd := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hab) (by linarith [pi_pos])
  have hv : √(1 - m ^ 2) ≤ cos β := by
    rw [cos_eq_sqrt_one_sub_sin_sq (by linarith [pi_pos]) hb]
    exact sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hs hl.le 2) _)
  have hm' := hs.trans_lt hl
  rw [← cos_eq_sqrt_one_sub_sin_sq (by linarith [pi_pos]) (hab.trans hb)] at h
  have ht : m ^ 2 * cos α ≤ m * sin (β - α) + sin α * (m * cos β) := by
    refine h.trans ?_
    gcongr
  rw [sin_sub] at ht
  nlinarith [mul_pos (mul_pos hm' (sub_pos.mpr hl)) hc]

/-- **Optimal leakage criterion** in the frame of an isometry. -/
theorem norm_leakage_le_sin_of_mul (hV : Vᴴ * V = 1)
    (hA : A ∈ unitaryGroup n ℂ) (hB : B ∈ unitaryGroup n ℂ)
    (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ π / 2)
    (hη : ‖leakage V (B * A)‖ ≤ sin α)
    (hζ : ‖Vᴴ * (B * A) * V - Vᴴ * B * V * (Vᴴ * A * V)‖ ≤ sin β * sin (β - α)) :
    ‖leakage V A‖ ≤ sin β :=
  angle_of_planar_bound ha hab hb
    ((norm_leakage_le hV A).trans (CStarRing.norm_le_one_of_mem_unitary hA))
    (norm_leakage_of_mul_bounds hV hA hB hη hζ).2

/-- For a unitary, leakage and the commutator have equal norms. -/
theorem norm_leakage_eq_commutator (hV : Vᴴ * V = 1)
    (hA : A ∈ unitaryGroup n ℂ) (hP : IsStarProjection P) (he : V * Vᴴ = P) :
    ‖leakage V A‖ = ‖A * P - P * A‖ := by
  refine le_antisymm (by rw [← he]; exact norm_leakage_le_commutator hV A) ?_
  have hx : (1 - P) * A * P = leakage V A * Vᴴ := by
    rw [← he]
    simp only [leakage, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [norm_commutator_projection_eq_of_unitary hP hA, hx]
  refine (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  rw [l2_opNorm_conjTranspose]
  exact l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hV

/-- Joint invariance and the single excursion `P B (1 - P) A P`
control an individual commutator. No commutation of the factors is needed. -/
theorem norm_commutator_projection_of_mul_bounds (hP : IsStarProjection P)
    (hA : A ∈ unitaryGroup n ℂ) (hB : B ∈ unitaryGroup n ℂ)
    (hη : ‖B * A * P - P * (B * A)‖ ≤ η)
    (hζ : ‖P * B * (1 - P) * A * P‖ ≤ ζ) :
    let m := ‖A * P - P * A‖
    m ^ 2 ≤ ζ + η * m ∧ m ^ 2 * √(1 - η ^ 2) ≤ ζ + η * (m * √(1 - m ^ 2)) := by
  obtain ⟨k, W, hW, he⟩ := hP.exists_matrix_range_isometry
  dsimp only
  rw [← norm_leakage_eq_commutator hW hA hP he]
  refine norm_leakage_of_mul_bounds hW hA hB ?_ ?_
  · rwa [norm_leakage_eq_commutator hW (mul_mem hB hA) hP he]
  have h₁ : Wᴴ * P = Wᴴ := by rw [← he, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have h₂ : P * W = W := by rw [← he, Matrix.mul_assoc, hW, Matrix.mul_one]
  refine le_trans ?_ ((l2_opNorm_isometricCompression_le _ hW _).trans hζ)
  have hw : Wᴴ * (B * A) * W - Wᴴ * B * W * (Wᴴ * A * W) =
      Wᴴ * (P * B * (1 - P) * A * P) * W := by
    calc _ = Wᴴ * B * (1 - W * Wᴴ) * A * W := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Wᴴ * P * B * (1 - P) * A * (P * W) := by rw [h₁, h₂, he]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hw]

/-- **Optimal leakage criterion** stated directly for commutators. -/
theorem norm_commutator_projection_le_sin_of_mul (hP : IsStarProjection P)
    (hA : A ∈ unitaryGroup n ℂ) (hB : B ∈ unitaryGroup n ℂ)
    (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ π / 2)
    (hη : ‖B * A * P - P * (B * A)‖ ≤ sin α)
    (hζ : ‖P * B * (1 - P) * A * P‖ ≤ sin β * sin (β - α)) :
    ‖A * P - P * A‖ ≤ sin β := by
  refine angle_of_planar_bound ha hab hb ?_
    (norm_commutator_projection_of_mul_bounds hP hA hB hη hζ).2
  rw [norm_commutator_projection_eq_of_unitary hP hA]
  refine (norm_mul_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ hA]
  exact (mul_le_of_le_one_left (norm_nonneg _) hP.one_sub.norm_le).trans hP.norm_le

end Matrix
