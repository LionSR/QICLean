/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# The gap of a positive perturbation with a kernel of the same dimension

If `H₀ ≥ 0` has the gap `δ` above its kernel and `H ≥ 0` differs from it by at most `ε` in norm
and has a kernel of at least the same dimension, then every nonzero eigenvalue of `H` is at least
`δ - ε`. This is the step in arXiv:1508.00570v2, Supplemental Material, proof of Theorem
`thm:gap`, which compares the high-temperature parent terms with projections.

## Main results

* `ManyBody.forall_hasEigenvalue_of_finrank_ker_le`
-/

@[expose] public section

open Matrix Module
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Perturbation of the gap with kernels of equal dimension.** -/
theorem forall_hasEigenvalue_of_finrank_ker_le {H₀ H : Matrix n n ℂ} (hH₀ : H₀.PosSemidef)
    (hH : H.PosSemidef) {δ ε : ℝ}
    (hgap : ∀ μ : ℂ, End.HasEigenvalue (toEuclideanLin H₀) μ → μ = 0 ∨ (δ : ℂ) ≤ μ)
    (hε : ‖H - H₀‖ ≤ ε)
    (hdim : finrank ℂ (LinearMap.ker (toEuclideanLin H₀)) ≤
      finrank ℂ (LinearMap.ker (toEuclideanLin H))) {μ : ℂ}
    (hμ : End.HasEigenvalue (toEuclideanLin H) μ) : μ = 0 ∨ ((δ - ε : ℝ) : ℂ) ≤ μ := by
  obtain ⟨k, rfl⟩ := hH.isHermitian.hasEigenvalue_toEuclideanLin_iff.mp hμ
  set r := hH.isHermitian.eigenvalues k with hr
  have hr0 : 0 ≤ r := hH.eigenvalues_nonneg k
  rcases hr0.eq_or_lt with h0 | h0
  · left; exact_mod_cast h0.symm
  right
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hHx : toEuclideanLin H x = (r : ℂ) • x := hx.apply_eq_smul
  have hx0 : x ≠ 0 := hx.2
  have hsymm : (toEuclideanLin H).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian
  set K := LinearMap.ker (toEuclideanLin H)
  set K₀ := LinearMap.ker (toEuclideanLin H₀)
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hxK : x ∉ K := fun h ↦ hx0 (by
    have h1 := LinearMap.mem_ker.mp h
    rw [hHx] at h1
    exact (smul_eq_zero.mp h1).resolve_left hr0')
  -- a vector of `K + ℂ x` orthogonal to `K₀`
  have hlt : K < K ⊔ Submodule.span ℂ {x} :=
    lt_of_le_of_ne le_sup_left fun h ↦ hxK (h ▸ Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self x))
  have hdim1 := Submodule.finrank_lt_finrank_of_lt hlt
  have hdim2 := K₀.finrank_add_finrank_orthogonal
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ (K ⊔ Submodule.span ℂ {x}) ⊓ K₀ᗮ, z ≠ 0 := by
    by_contra! hcon
    have h1 : (K ⊔ Submodule.span ℂ {x}) ⊓ K₀ᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr hcon
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (K ⊔ Submodule.span ℂ {x}) K₀ᗮ
    rw [h1, finrank_bot] at h2
    have h3 := Submodule.finrank_le ((K ⊔ Submodule.span ℂ {x}) ⊔ K₀ᗮ)
    omega
  obtain ⟨hzK, hzK₀⟩ := Submodule.mem_inf.mp hz
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hzK
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hy' : toEuclideanLin H y = 0 := hy
  have hyx : ⟪y, x⟫_ℂ = 0 := by
    have h1 := hsymm y x
    rw [hy', inner_zero_left, hHx, inner_smul_right] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hr0'
  have hHz : toEuclideanLin H (y + c • x) = (r : ℂ) • c • x := by
    rw [map_add, hy', zero_add, map_smul, hHx, smul_comm]
  have hnorm : ‖y + c • x‖ ^ 2 = ‖y‖ ^ 2 + ‖c • x‖ ^ 2 := by
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) y (c • x)
      (by rw [inner_smul_right, hyx, mul_zero])
  have h1 : (⟪y + c • x, toEuclideanLin H (y + c • x)⟫_ℂ).re = r * ‖c • x‖ ^ 2 := by
    rw [hHz, inner_smul_right, inner_add_left, inner_smul_right (𝕜 := ℂ) y x c, hyx, mul_zero,
      zero_add, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    norm_cast
  have h2 := (forall_hasEigenvalue_iff_re_inner hH₀).mp hgap _ hzK₀
  have h3 : (⟪y + c • x, toEuclideanLin H₀ (y + c • x)⟫_ℂ).re -
      (⟪y + c • x, toEuclideanLin H (y + c • x)⟫_ℂ).re ≤ ε * ‖y + c • x‖ ^ 2 := by
    rw [← Complex.sub_re, ← inner_sub_right, ← LinearMap.sub_apply, ← map_sub]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h4 : ‖toEuclideanLin (H₀ - H) (y + c • x)‖ ≤ ‖H - H₀‖ * ‖y + c • x‖ := by
      rw [← norm_sub_rev, ← l2_opNorm_toEuclideanCLM]
      exact ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℂ) (H₀ - H)) _
    calc _ ≤ ‖y + c • x‖ * (ε * ‖y + c • x‖) := by gcongr; exact h4.trans (by gcongr)
      _ = _ := by ring
  have h5 : 0 < ‖y + c • x‖ ^ 2 := by positivity
  have h6 : (δ - ε) * ‖y + c • x‖ ^ 2 ≤ r * ‖y + c • x‖ ^ 2 := by
    have : r * ‖c • x‖ ^ 2 ≤ r * ‖y + c • x‖ ^ 2 := by
      rw [hnorm]; gcongr; linarith [sq_nonneg ‖y‖]
    linarith
  exact_mod_cast le_of_mul_le_mul_right h6 h5

end ManyBody
