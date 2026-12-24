/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The gap of a positive operator under an expanding congruence

Let `H₀ ≥ 0` have the kernel `ℂ v₀` and gap `δ`, and let `R ≥ 1` be self-adjoint. If
`q² ⟨R x, H₀ R x⟩ ≤ ⟨x, H x⟩` for all `x`, then `⟨x, H x⟩ ≥ q² δ ‖x‖²` on the orthogonal complement
of `R⁻¹ v₀`. This is the step from `s = 0` to all `s` in the section "Relaxations on the assumption
of a uniform gap along the path" of Ge, Molnár and Cirac, arXiv:1508.00570v2, Supplemental
Material.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Adiabatic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The gap estimate under an expanding congruence. -/
theorem gap_of_expanding_congruence {H₀ H R : E →L[ℂ] E} {v₀ w : E} {q δ : ℝ}
    (hδ : 0 ≤ δ) (hH₀ : (H₀ : E →ₗ[ℂ] E).IsSymmetric) (hv₀ : ‖v₀‖ = 1) (hker : H₀ v₀ = 0)
    (hgap : ∀ y, ⟪v₀, y⟫_ℂ = 0 → δ * ‖y‖ ^ 2 ≤ (⟪y, H₀ y⟫_ℂ).re)
    (hR : ∀ y, ‖y‖ ≤ ‖R y‖) (hw : R w = v₀)
    (hH : ∀ x, q ^ 2 * (⟪R x, H₀ (R x)⟫_ℂ).re ≤ (⟪x, H x⟫_ℂ).re) {x : E}
    (hx : ⟪w, x⟫_ℂ = 0) : q ^ 2 * δ * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re := by
  set c := ⟪v₀, R x⟫_ℂ
  set y := R x - c • v₀ with hy
  have hvv : ⟪v₀, v₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₀]; simp
  have hvy : ⟪v₀, y⟫_ℂ = 0 := by
    rw [hy, inner_sub_right, inner_smul_right, hvv, mul_one, sub_self]
  have hHy : H₀ (R x) = H₀ y := by rw [hy, map_sub, map_smul, hker, smul_zero, sub_zero]
  have hvH : ⟪v₀, H₀ y⟫_ℂ = 0 := by
    have := hH₀ v₀ y
    simp only [ContinuousLinearMap.coe_coe, hker, inner_zero_left] at this
    exact this.symm
  have h1 : ⟪R x, H₀ (R x)⟫_ℂ = ⟪y, H₀ y⟫_ℂ := by
    rw [hHy, show R x = c • v₀ + y by rw [hy]; abel, inner_add_left, inner_smul_left, hvH,
      mul_zero, zero_add]
  have h2 : ‖x‖ ≤ ‖y‖ := by
    have h3 : y = R (x - c • w) := by rw [map_sub, map_smul, hw]
    have h4 : ‖x‖ ≤ ‖x - c • w‖ := by
      have h5 : ⟪c • w, x⟫_ℂ = 0 := by rw [inner_smul_left, hx, mul_zero]
      have h6 := norm_sub_pow_two (𝕜 := ℂ) x (c • w)
      rw [inner_eq_zero_symm.mp h5] at h6
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h6]
      simp
    rw [h3]
    exact h4.trans (hR _)
  calc q ^ 2 * δ * ‖x‖ ^ 2 ≤ q ^ 2 * (δ * ‖y‖ ^ 2) := by rw [mul_assoc]; gcongr
    _ ≤ q ^ 2 * (⟪y, H₀ y⟫_ℂ).re := by gcongr; exact hgap y hvy
    _ ≤ _ := h1 ▸ hH x

/-- A quadratic-form gap bounds the operator from below. -/
theorem norm_ge_of_quadratic_gap {H : E →L[ℂ] E} {Δ : ℝ} {x : E}
    (h : Δ * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re) : Δ * ‖x‖ ≤ ‖H x‖ := by
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have h1 := h.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm x (H x)))
    exact le_of_mul_le_mul_left (by linarith [show ‖x‖ * (Δ * ‖x‖) = Δ * ‖x‖ ^ 2 by ring]) h0

end Adiabatic
