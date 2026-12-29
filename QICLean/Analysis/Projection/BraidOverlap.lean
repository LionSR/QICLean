/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Projection.Geometry
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Overlap of antisymmetric subspaces for two adjacent exchanges

Let `S`, `T` be symmetric involutions satisfying `STS = TST`. The projections
`P = (1-S)/2` and `Q = (1-T)/2` need not have disjoint ranges. The component
antisymmetric under both contributes positively. After removing it, the
overlap is controlled by one application of the unitary `STS`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The projection onto the `-1` eigenspace of a symmetric involution. -/
def antiProjection (S : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := (1 / 2 : ℂ) • (1 - S)

theorem antiProjection_apply (S : E →ₗ[ℂ] E) (x : E) :
    antiProjection S x = (1 / 2 : ℂ) • (x - S x) := rfl

variable {S T : E →ₗ[ℂ] E}

theorem isSymmetricProjection_antiProjection (hS : S.IsSymmetric)
    (hSS : ∀ x, S (S x) = x) : (antiProjection S).IsSymmetricProjection := by
  refine ⟨LinearMap.ext fun x ↦ ?_, (IsSymmetric.one.sub hS).smul
    (by rw [map_div₀, map_one, map_ofNat])⟩
  simp only [mul_apply_eq_comp, antiProjection_apply, map_smul, map_sub, hSS]
  module

private theorem norm_involution (hS : S.IsSymmetric) (hSS : ∀ x, S (S x) = x) (x : E) :
    ‖S x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), hS, hSS, inner_self_eq_norm_sq]

/-- Adjacent exchanges satisfy the overlap estimate with coefficient one half
even when the common antisymmetric subspace is nonzero. -/
theorem antiProjection_overlap (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hSS : ∀ x, S (S x) = x) (hTT : ∀ x, T (T x) = x)
    (hbraid : ∀ x, S (T (S x)) = T (S (T x))) (x : E) :
    -(‖antiProjection S x‖ * ‖antiProjection T x‖) ≤
      2 * (⟪antiProjection S x, antiProjection T x⟫_ℂ).re := by
  let z := x - S x - T x + S (T x) + T (S x) - S (T (S x))
  have hSz : S z = -z := by
    simp only [z, map_sub, map_add, hSS]
    abel
  have hTz : T z = -z := by
    unfold z
    rw [hbraid]
    simp only [map_sub, map_add, hTT]
    abel
  have hz : 0 ≤ (⟪x, z⟫_ℂ).re := by
    have hs (y : E) : ⟪S y, z⟫_ℂ = -⟪y, z⟫_ℂ := by rw [hS, hSz, inner_neg_right]
    have ht (y : E) : ⟪T y, z⟫_ℂ = -⟪y, z⟫_ℂ := by rw [hT, hTz, inner_neg_right]
    have h : 0 ≤ (⟪x - S x - T x + S (T x) + T (S x) - S (T (S x)), z⟫_ℂ).re :=
      inner_self_nonneg (𝕜 := ℂ)
    simp only [inner_sub_left, inner_add_left, hs, ht, Complex.sub_re, Complex.add_re,
      Complex.neg_re] at h
    linarith
  let y := antiProjection T x
  have hid : antiProjection S y + antiProjection S y - antiProjection S (S (T (S y))) =
      (1 / 2 : ℂ) • z := by
    simp only [y, z, antiProjection_apply, map_smul, map_sub, hbraid, hTT]
    module
  have hc : 0 ≤ (⟪x, (1 / 2 : ℂ) • z⟫_ℂ).re := by
    rw [inner_smul_right, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul]
    exact mul_nonneg (by norm_num) hz
  have hp := (isSymmetricProjection_antiProjection hS hSS).isSymmetric
  rw [← hid, inner_sub_right, inner_add_right, ← hp, ← hp, Complex.sub_re, Complex.add_re] at hc
  have hl := re_inner_le_norm (𝕜 := ℂ) (-(antiProjection S x)) (S (T (S y)))
  rw [inner_neg_left, RCLike.re_to_complex, Complex.neg_re, norm_neg,
    norm_involution hS hSS, norm_involution hT hTT, norm_involution hS hSS] at hl
  change -(‖antiProjection S x‖ * ‖y‖) ≤ 2 * (⟪antiProjection S x, y⟫_ℂ).re
  linarith only [hl, hc]

end LinearMap
