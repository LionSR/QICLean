/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import QICLean.Init.EmptyIndex
import Mathlib.Tactic.Linarith

/-!
# An approximate eigenvector forces a nearby eigenvalue

Expanding in a spectral basis gives the finite-dimensional residual bound
for any symmetric complex operator, without normalizing the test vector.
-/

public section

open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {H : E →ₗ[ℂ] E} {ν δ : ℝ}

/-- If `(H - ν)y` has norm strictly less than `δ ‖y‖`, a real eigenvalue of
`H` lies within `δ` of `ν`. -/
theorem exists_eigenvalue_of_residual_lt (hH : H.IsSymmetric) {y : E}
    (h : ‖H y - (ν : ℂ) • y‖ < δ * ‖y‖) :
    ∃ ξ : ℝ, Module.End.HasEigenvalue H (ξ : ℂ) ∧ |ξ - ν| < δ := by
  classical
  by_contra! hn
  let b := hH.eigenvectorBasis rfl
  let μ := hH.eigenvalues rfl
  have hδ : 0 < δ := pos_of_mul_pos_left ((norm_nonneg _).trans_lt h) (norm_nonneg y)
  have hs (v : E) : ‖v‖ ^ 2 = ∑ i, ‖b.repr v i‖ ^ 2 := by
    rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  apply (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).not_ge
  rw [mul_pow, hs y, hs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : δ ≤ |μ i - ν| := hn _ (hH.hasEigenvalue_eigenvalues rfl i)
  have he : b.repr (H y - (ν : ℂ) • y) i = (↑(μ i - ν) : ℂ) * b.repr y i := by
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_sub_right, ← hH,
      hH.apply_eigenvectorBasis rfl, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      Complex.ofReal_sub, sub_mul]
    rfl
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hi _) (sq_nonneg _)

end LinearMap.IsSymmetric
