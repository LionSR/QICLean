/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QICLean.Init.EmptyIndex
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.Norm.KroneckerOperatorNorm

/-!
# Detecting an orthogonal component of an isometry

Write an isometry as `Y = X + (Y - X)` with orthogonal ranges. Suppose
`Y` lands almost entirely in `range V` while `X` lands almost entirely
outside. Resolve both images of a maximizing vector into their two
orthogonal components. The resulting planar inequality is sharp.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

private theorem planar_bound {a c d e m η ζ : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hm : 0 ≤ m)
    (hu : c ^ 2 + a ^ 2 = 1) (hx : d ^ 2 + e ^ 2 = m ^ 2)
    (h : (c - d) ^ 2 + (a - e) ^ 2 ≤ 1 - m ^ 2) (hη : a ≤ η) (hζ : d ≤ ζ) :
    m ≤ 1 ∧ m ^ 2 ≤ ζ + η * m ∧
      m ^ 2 * √(1 - η ^ 2) ≤ ζ + η * (m * √(1 - m ^ 2)) := by
  have hm' : 0 ≤ 1 - m ^ 2 := le_trans (by positivity) h
  have hm1 : m ≤ 1 := by nlinarith
  have hu' : m ^ 2 ≤ c * d + a * e := by nlinarith
  have hp : c * e - a * d ≤ m * √(1 - m ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hm']
    have hi : (c * d + a * e) ^ 2 + (c * e - a * d) ^ 2 = m ^ 2 := by
      calc _ = (c ^ 2 + a ^ 2) * (d ^ 2 + e ^ 2) := by ring
           _ = _ := by rw [hu, hx, one_mul]
    linarith [pow_le_pow_left₀ (sq_nonneg _) hu' 2]
  refine ⟨hm1, hu'.trans (add_le_add ?_ ?_), ?_⟩
  · exact (mul_le_of_le_one_left hd (by nlinarith)).trans hζ
  · exact mul_le_mul hη (by nlinarith) he (ha.trans hη)
  have hc' : √(1 - η ^ 2) ≤ c :=
    Real.sqrt_le_iff.mpr ⟨hc, by linarith [pow_le_pow_left₀ ha hη 2]⟩
  calc m ^ 2 * √(1 - η ^ 2) ≤ (c * d + a * e) * c :=
        mul_le_mul hu' hc' (by positivity) (by positivity)
    _ = d + a * (c * e - a * d) := by linear_combination d * hu
    _ ≤ d + a * (m * √(1 - m ^ 2)) := by gcongr
    _ ≤ _ := by gcongr

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
  {X Y V : Matrix n p ℂ}

private theorem orthogonal_part_sq (h : Xᴴ * Y = Xᴴ * X) (v : EuclideanSpace ℂ p) :
    ‖toEuclideanLin (Y - X) v‖ ^ 2 = ‖toEuclideanLin Y v‖ ^ 2 - ‖toEuclideanLin X v‖ ^ 2 := by
  classical
  have hi : ⟪toEuclideanLin X v, toEuclideanLin Y v⟫_ℂ =
      ⟪toEuclideanLin X v, toEuclideanLin X v⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, h, toEuclideanLin_mul_apply,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [map_sub, LinearMap.sub_apply, norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hi,
    inner_self_eq_norm_sq]
  ring

private theorem split_sq (hV : Vᴴ * V = 1) (T : Matrix n p ℂ) (v : EuclideanSpace ℂ p) :
    ‖toEuclideanLin (Vᴴ * T) v‖ ^ 2 + ‖toEuclideanLin (T - V * (Vᴴ * T)) v‖ ^ 2 =
      ‖toEuclideanLin T v‖ ^ 2 := by
  have h : (V * (Vᴴ * T))ᴴ * T = (V * (Vᴴ * T))ᴴ * (V * (Vᴴ * T)) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Vᴴ, ← Matrix.mul_assoc Vᴴ,
      hV, Matrix.one_mul]
  rw [orthogonal_part_sq h, toEuclideanLin_mul_apply V,
    norm_toEuclideanLin_of_conjTranspose_mul_self hV, add_sub_cancel]

/-- Bound the norm of an orthogonal component by two projections,
both linearly in its norm and with the full angular correction. -/
theorem norm_orthogonal_part_le (hV : Vᴴ * V = 1) (hY : Yᴴ * Y = 1)
    (h : Xᴴ * Y = Xᴴ * X) {η ζ : ℝ}
    (hη : ‖Y - V * (Vᴴ * Y)‖ ≤ η) (hζ : ‖Vᴴ * X‖ ≤ ζ) :
    ‖X‖ ≤ 1 ∧ ‖X‖ ^ 2 ≤ ζ + η * ‖X‖ ∧
      ‖X‖ ^ 2 * √(1 - η ^ 2) ≤ ζ + η * (‖X‖ * √(1 - ‖X‖ ^ 2)) := by
  cases isEmpty_or_nonempty p with
  | inl he =>
    have hz : 0 ≤ ζ := (norm_nonneg _).trans hζ
    simp [Subsingleton.elim X 0, hz]
  | inr hp =>
    obtain ⟨v, hv, hX⟩ := exists_unit_toEuclideanLin_norm_eq_l2_opNorm X
    have h1 := split_sq hV Y v
    have h2 := split_sq hV X v
    rw [norm_toEuclideanLin_of_conjTranspose_mul_self hY, hv, one_pow] at h1
    rw [hX] at h2
    refine planar_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) h1 h2 ?_ ?_ ?_
    · have h3 := split_sq hV (Y - X) v
      rw [orthogonal_part_sq h, hX, norm_toEuclideanLin_of_conjTranspose_mul_self hY,
        hv, one_pow, Matrix.mul_sub, Matrix.mul_sub, sub_sub_sub_comm Y, map_sub,
        map_sub, LinearMap.sub_apply, LinearMap.sub_apply] at h3
      refine le_trans (add_le_add ?_ ?_) h3.le <;>
        exact sq_le_sq.mpr ((abs_norm_sub_norm_le _ _).trans (le_abs_self _))
    · exact (norm_toEuclideanLin_apply_le _ _).trans (by rw [hv, mul_one]; exact hη)
    · exact (norm_toEuclideanLin_apply_le _ _).trans (by rw [hv, mul_one]; exact hζ)

end Matrix
