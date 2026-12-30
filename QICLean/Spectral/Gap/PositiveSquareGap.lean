/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.EigenvalueGap

/-!
# Testing a positive operator's gap on eigenvectors

A bound above the kernel can be checked on eigenvectors with positive real eigenvalue.
This gives the converse to the quadratic square bound in `EigenvalueGap`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : E →ₗ[ℂ] E} {γ μ : ℝ} {v : E}

/-- A nonzero eigenvector of positive eigenvalue has strictly positive energy. -/
theorem re_inner_pos_of_apply_eq_smul (hμ : 0 < μ) (hv : v ≠ 0)
    (he : H v = (μ : ℂ) • v) : 0 < (⟪H v, v⟫_ℂ).re := by
  rw [he, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
    show (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
  exact mul_pos hμ (pow_pos (norm_pos_iff.mpr hv) _)

/-- Test the square inequality on one positive-energy eigenvector. -/
theorem le_of_square_of_apply_eq_smul (hμ : 0 < μ) (hv : v ≠ 0) (he : H v = (μ : ℂ) • v)
    (h : γ * (⟪H v, v⟫_ℂ).re ≤ (⟪H v, H v⟫_ℂ).re) : γ ≤ μ := by
  apply le_of_mul_le_mul_right _ (re_inner_pos_of_apply_eq_smul hμ hv he)
  exact h.trans_eq (by rw [he, inner_smul_right, Complex.re_ofReal_mul])

namespace IsPositive

variable [FiniteDimensional ℂ E]

/-- Test the gap above zero on positive-energy eigenvectors. -/
theorem forall_hasEigenvalue_of_pos_eigenvectors (hH : H.IsPositive)
    (h : ∀ μ : ℝ, 0 < μ → ∀ v : E, v ≠ 0 → H v = (μ : ℂ) • v → γ ≤ μ)
    (z : ℂ) (hz : Module.End.HasEigenvalue H z) : z = 0 ∨ (γ : ℂ) ≤ z := by
  obtain ⟨i, rfl⟩ := hH.isSymmetric.exists_eigenvalues_eq rfl hz
  rcases (hH.nonneg_eigenvalues rfl i).eq_or_lt with h0 | hp
  · exact .inl (Complex.ofReal_eq_zero.mpr h0.symm)
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  exact .inr (Complex.real_le_real.mpr (h _ hp v hv.2 hv.apply_eq_smul))

/-- The square inequality `H² ≥ γ H` gives a lower bound on every nonzero eigenvalue. -/
theorem forall_hasEigenvalue_of_quadraticForm_sq_ge (hH : H.IsPositive)
    (h : ∀ v, γ * (⟪H v, v⟫_ℂ).re ≤ (⟪H v, H v⟫_ℂ).re) :
    ∀ z : ℂ, Module.End.HasEigenvalue H z → z = 0 ∨ (γ : ℂ) ≤ z := by
  exact hH.forall_hasEigenvalue_of_pos_eigenvectors fun _ hμ v hv he ↦
    le_of_square_of_apply_eq_smul hμ hv he (h v)

/-- To prove `H² ≥ γ H` it suffices to bound the positive eigenvalues, for any sign of `γ`. -/
theorem quadraticForm_sq_ge_of_pos_eigenvectors (hH : H.IsPositive)
    (h : ∀ μ : ℝ, 0 < μ → ∀ v : E, v ≠ 0 → H v = (μ : ℂ) • v → γ ≤ μ) :
    ∀ v, γ * (⟪H v, v⟫_ℂ).re ≤ (⟪H v, H v⟫_ℂ).re := by
  rcases le_total 0 γ with hp | hn
  · exact hH.quadraticForm_sq_ge_of_forall_hasEigenvalue hp
      (hH.forall_hasEigenvalue_of_pos_eigenvectors h)
  intro v
  exact (mul_nonpos_of_nonpos_of_nonneg hn (hH.re_inner_nonneg_left v)).trans
    (inner_self_nonneg (𝕜 := ℂ))

end IsPositive
end LinearMap
