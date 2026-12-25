/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.LowEnergy.HierarchyLevels
public import QICLean.Spectral.Eigenvalue.GlobalGap
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Vectors of low energy near a ground space

Elementary estimates that do not need a unique ground state: a unit vector of small energy is close
to a ground vector, and two low-energy vectors with small overlap span a space of low energy.

## Main results

* `Matrix.norm_inner_toEuclideanLin_self_sub_le_of_overlap`: expectation values in two unit vectors
  of overlap at least `1 - η` differ by at most `2 ‖M‖ √(2η)`.
* `Matrix.exists_ground_vector_sq_norm_inner_ge`: a unit vector of energy `E₀ + η Δ` has squared
  overlap at least `1 - η` with a unit vector in the ground space.
* `Matrix.re_inner_toEuclideanLin_add_le`: the energy of a unit vector in the span of two
  low-energy vectors.

## References

* Huang, *A polynomial-time algorithm for the ground state of one-dimensional gapped Hamiltonians*,
  arXiv:1406.6355v6, Lemmas 7, 23 and 25.
-/

@[expose] public section

open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Expectation values in two unit vectors `ψ`, `φ` with `|⟨ψ, φ⟩| ≥ 1 - η` differ by at most
`2 ‖M‖ √(2η)`. Huang, arXiv:1406.6355v6, Lemma 7. -/
theorem norm_inner_toEuclideanLin_self_sub_le_of_overlap (M : Matrix n n ℂ)
    {ψ φ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {η : ℝ}
    (h : 1 - η ≤ ‖⟪ψ, φ⟫_ℂ‖) :
    ‖⟪ψ, toEuclideanLin M ψ⟫_ℂ - ⟪φ, toEuclideanLin M φ⟫_ℂ‖ ≤ 2 * ‖M‖ * √(2 * η) := by
  -- Choose the phase of `φ` so that the overlap is nonnegative.
  obtain ⟨c, hc, hcr⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * ⟪ψ, φ⟫_ℂ = (‖⟪ψ, φ⟫_ℂ‖ : ℂ) :=
    RCLike.exists_norm_eq_mul_self (K := ℂ) ⟪ψ, φ⟫_ℂ |>.imp fun c hc ↦ ⟨hc.1, hc.2.symm⟩
  have hcc : starRingEnd ℂ c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  have hcφ : ‖c • φ‖ = 1 := by rw [norm_smul, hc, hφ, one_mul]
  have hexp : ⟪c • φ, toEuclideanLin M (c • φ)⟫_ℂ = ⟪φ, toEuclideanLin M φ⟫_ℂ := by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hcc, one_mul]
  have hdist : ‖ψ - c • φ‖ ≤ √(2 * η) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [@norm_sub_sq ℂ, hψ, hcφ, inner_smul_right, hcr, RCLike.re_to_complex, Complex.ofReal_re]
    linarith
  rw [← hexp, show ⟪ψ, toEuclideanLin M ψ⟫_ℂ - ⟪c • φ, toEuclideanLin M (c • φ)⟫_ℂ =
    ⟪ψ - c • φ, toEuclideanLin M ψ⟫_ℂ + ⟪c • φ, toEuclideanLin M (ψ - c • φ)⟫_ℂ by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring]
  have hM (x : EuclideanSpace ℂ n) : ‖toEuclideanLin M x‖ ≤ ‖M‖ * ‖x‖ := l2_opNorm_mulVec M x
  calc _ ≤ ‖ψ - c • φ‖ * (‖M‖ * ‖ψ‖) + ‖c • φ‖ * (‖M‖ * ‖ψ - c • φ‖) :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_inner_le_norm _ _).trans (by gcongr; exact hM _))
          ((norm_inner_le_norm _ _).trans (by gcongr; exact hM _)))
    _ = 2 * ‖M‖ * ‖ψ - c • φ‖ := by rw [hψ, hcφ]; ring
    _ ≤ _ := by gcongr

/-- **A low-energy vector is close to a ground vector.** Let `P` be an orthogonal projection with
`H - E₀ ≥ Δ (1 - P)` and `Δ > 0`; for the projection onto the ground space this is the gap
inequality. If a unit vector `ψ` has energy at most `E₀ + η Δ` and `η < 1`, then some unit vector in
the range of `P` has squared overlap at least `1 - η` with `ψ`. Huang, arXiv:1406.6355v6,
Lemma 23. -/
theorem exists_ground_vector_sq_norm_inner_ge {H P : Matrix n n ℂ} {E₀ Δ η : ℝ}
    (hP : IsStarProjection P) (hgap : (H - (E₀ : ℂ) • 1 - (Δ : ℂ) • (1 - P)).PosSemidef)
    (hΔ : 0 < Δ) {ψ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1)
    (hE : (⟪ψ, toEuclideanLin H ψ⟫_ℂ).re ≤ E₀ + η * Δ) (hη : η < 1) :
    ∃ Ω : EuclideanSpace ℂ n, ‖Ω‖ = 1 ∧ toEuclideanLin P Ω = Ω ∧ 1 - η ≤ ‖⟪ψ, Ω⟫_ℂ‖ ^ 2 := by
  set y := toEuclideanLin P ψ
  have hPy : toEuclideanLin P y = y := by
    apply WithLp.ofLp_injective 2
    change P *ᵥ (P *ᵥ WithLp.ofLp ψ) = P *ᵥ WithLp.ofLp ψ
    rw [mulVec_mulVec, hP.isIdempotentElem.eq]
  have hψy : ⟪ψ, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    have hsym := isSymmetric_toEuclideanLin_iff.mpr
      (show P.IsHermitian from hP.isSelfAdjoint)
    calc ⟪ψ, y⟫_ℂ = ⟪ψ, toEuclideanLin P y⟫_ℂ := by rw [hPy]
      _ = ⟪y, y⟫_ℂ := (hsym ψ y).symm
      _ = _ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hy2 : 1 - η ≤ ‖y‖ ^ 2 := by
    have h := (isPositive_toEuclideanLin_iff.mpr hgap).re_inner_nonneg_right ψ
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toLpLin_one,
      LinearMap.id_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ] at h
    change 0 ≤ (⟪ψ, toEuclideanLin H ψ⟫_ℂ - (E₀ : ℂ) * ((1 : ℝ) : ℂ) ^ 2 -
      (Δ : ℂ) * (((1 : ℝ) : ℂ) ^ 2 - ⟪ψ, y⟫_ℂ)).re at h
    rw [hψy] at h
    simp only [Complex.ofReal_one, one_pow, mul_one, Complex.sub_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.one_re] at h
    have : Δ * (1 - ‖y‖ ^ 2) ≤ Δ * η := by linarith
    linarith [le_of_mul_le_mul_left this hΔ]
  have hy0 : 0 < ‖y‖ := by
    rcases (norm_nonneg y).eq_or_lt with h | h
    · rw [← h] at hy2; norm_num at hy2; linarith
    · exact h
  refine ⟨((‖y‖⁻¹ : ℝ) : ℂ) • y, ?_, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy0.le),
      inv_mul_cancel₀ hy0.ne']
  · rw [map_smul, hPy]
  · rw [inner_smul_right, hψy, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      show ‖y‖⁻¹ * ‖y‖ ^ 2 = ‖y‖ by field_simp]
    exact hy2

/-- **Two low-energy vectors.** Let `H ≥ E₀` and let `ψ₀`, `ψ₁` be unit vectors of energy at most
`E₀ + δ`. A unit vector `α ψ₀ + β ψ₁` has energy at most `E₀ + 2 δ / (1 - |⟨ψ₀, ψ₁⟩|)`.
Huang, arXiv:1406.6355v6, Lemma 25. -/
theorem re_inner_toEuclideanLin_add_le {H : Matrix n n ℂ} {E₀ δ : ℝ}
    (hH : (H - (E₀ : ℂ) • 1).PosSemidef) {ψ₀ ψ₁ : EuclideanSpace ℂ n} (h0 : ‖ψ₀‖ = 1)
    (h1 : ‖ψ₁‖ = 1) (hE0 : (⟪ψ₀, toEuclideanLin H ψ₀⟫_ℂ).re ≤ E₀ + δ)
    (hE1 : (⟪ψ₁, toEuclideanLin H ψ₁⟫_ℂ).re ≤ E₀ + δ) (hov : ‖⟪ψ₀, ψ₁⟫_ℂ‖ < 1) {α β : ℂ}
    (hu : ‖α • ψ₀ + β • ψ₁‖ = 1) :
    (⟪α • ψ₀ + β • ψ₁, toEuclideanLin H (α • ψ₀ + β • ψ₁)⟫_ℂ).re ≤
      E₀ + 2 * δ / (1 - ‖⟪ψ₀, ψ₁⟫_ℂ‖) := by
  set G := H - (E₀ : ℂ) • (1 : Matrix n n ℂ)
  have hpos := isPositive_toEuclideanLin_iff.mpr hH
  have hG (x : EuclideanSpace ℂ n) : (⟪x, toEuclideanLin G x⟫_ℂ).re =
      (⟪x, toEuclideanLin H x⟫_ℂ).re - E₀ * ‖x‖ ^ 2 := by
    simp only [G, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toLpLin_one,
      LinearMap.id_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      Complex.sub_re, Complex.re_ofReal_mul]
    simp [← Complex.ofReal_pow]
  -- The parallelogram inequality for the form of `G`.
  have hpar : (⟪α • ψ₀ + β • ψ₁, toEuclideanLin G (α • ψ₀ + β • ψ₁)⟫_ℂ).re ≤
      2 * (⟪α • ψ₀, toEuclideanLin G (α • ψ₀)⟫_ℂ).re +
        2 * (⟪β • ψ₁, toEuclideanLin G (β • ψ₁)⟫_ℂ).re := by
    have h := hpos.re_inner_nonneg_right (α • ψ₀ - β • ψ₁)
    rw [RCLike.re_to_complex] at h
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      Complex.add_re, Complex.sub_re] at h ⊢
    linarith
  have hsc (c : ℂ) (x : EuclideanSpace ℂ n) : (⟪c • x, toEuclideanLin G (c • x)⟫_ℂ).re =
      ‖c‖ ^ 2 * (⟪x, toEuclideanLin G x⟫_ℂ).re := by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (starRingEnd ℂ c),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
  rw [hsc, hsc, hG, hG, hG, hu, h0, h1] at hpar
  -- The coefficients are bounded because the overlap is less than one.
  set s := ‖⟪ψ₀, ψ₁⟫_ℂ‖
  have hs : 0 < 1 - s := by linarith
  have hcoef : (‖α‖ ^ 2 + ‖β‖ ^ 2) * (1 - s) ≤ 1 := by
    have h := @norm_add_sq ℂ _ _ _ _ (α • ψ₀) (β • ψ₁)
    rw [hu, norm_smul, norm_smul, h0, h1, inner_smul_left, inner_smul_right,
      RCLike.re_to_complex] at h
    have hre : -(‖α‖ * ‖β‖ * s) ≤ (starRingEnd ℂ α * (β * ⟪ψ₀, ψ₁⟫_ℂ)).re := by
      have h2 := Complex.abs_re_le_norm (starRingEnd ℂ α * (β * ⟪ψ₀, ψ₁⟫_ℂ))
      rw [norm_mul, norm_mul, RCLike.norm_conj] at h2
      exact (by rw [mul_assoc] : -(‖α‖ * ‖β‖ * s) ≤ -(‖α‖ * (‖β‖ * s))).trans (abs_le.mp h2).1
    nlinarith [mul_nonneg (norm_nonneg ⟪ψ₀, ψ₁⟫_ℂ) (sq_nonneg (‖α‖ - ‖β‖))]
  have hδ : 0 ≤ δ := by
    have h := hpos.re_inner_nonneg_right ψ₀
    rw [RCLike.re_to_complex, hG, h0] at h
    linarith
  have hfinal : (‖α‖ ^ 2 + ‖β‖ ^ 2) * δ ≤ δ / (1 - s) := by
    rw [le_div_iff₀ hs]
    calc _ = (‖α‖ ^ 2 + ‖β‖ ^ 2) * (1 - s) * δ := by ring
      _ ≤ 1 * δ := by gcongr
      _ = δ := one_mul δ
  have ha := mul_le_mul_of_nonneg_left hE0 (sq_nonneg ‖α‖)
  have hb := mul_le_mul_of_nonneg_left hE1 (sq_nonneg ‖β‖)
  rw [mul_div_assoc]
  linarith

end Matrix
