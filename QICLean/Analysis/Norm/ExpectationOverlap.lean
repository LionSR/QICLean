/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import QICLean.Init.EmptyIndex

/-!
# Expectations in two overlapping unit vectors

For a symmetric operator `T` and unit vectors `φ, ψ`, the difference of the
expectations of `T` is controlled by the overlap and the two variances:
`|⟨φ|ψ⟩| |⟨T⟩_φ - ⟨T⟩_ψ| ≤ ‖(T - ⟨T⟩_φ)φ‖ + ‖(T - ⟨T⟩_ψ)ψ‖`.

This estimate can replace the trace-distance and fidelity argument of arXiv:2307.01696,
Supplemental Material, "Proof of Theorem 1" (eqs. (auxdp), (auxdp3), (inequax)).

The norm of a vector decreases when its component along a unit vector is removed
(`norm_sub_inner_smul_le`).

Moved from TNLean, `TNLean/Algebra/ExpectationOverlap.lean` at commit `49b78ed821`
(Apache-2.0). Changes: docstrings only.

Also includes rescaling estimates for an approximate contraction and the squared triangle
inequality `norm_sub_sq_le_two_mul_add` (used when comparing changing spectral targets in
AKLV, arXiv:1301.1162v1, Lemma `l:5`, lines 1025--1052).

Moved from `QICLean.Analysis.TensorProduct.TensorProductContraction`, which was moved from
TNLean, `TNLean/Algebra/TensorProductContraction.lean` at commit `49b78ed821` (Apache-2.0).
-/

@[expose] public section

section ExpectationOverlapSection

open scoped InnerProductSpace

/-- Removing its component along a unit vector `η` makes a vector orthogonal to `η`. -/
theorem inner_sub_inner_smul_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {η : E} (hη : ‖η‖ = 1) (v : E) : ⟪η, v - ⟪η, v⟫_ℂ • η⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hη]
  simp

/-- Removing the component along a unit vector does not increase the norm. -/
theorem norm_sub_inner_smul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {η : E} (hη : ‖η‖ = 1) (v : E) : ‖v - ⟪η, v⟫_ℂ • η‖ ≤ ‖v‖ := by
  have h0 : ⟪v - ⟪η, v⟫_ℂ • η, ⟪η, v⟫_ℂ • η⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_eq_zero_symm.1 (inner_sub_inner_smul_eq_zero hη v), mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [sub_add_cancel] at h
  nlinarith only [h, norm_nonneg v]

namespace LinearMap.IsSymmetric

/-- For a symmetric operator `T` and unit vectors `φ, ψ`,
`|⟨φ|ψ⟩| |⟨T⟩_φ - ⟨T⟩_ψ| ≤ ‖(T - ⟨T⟩_φ)φ‖ + ‖(T - ⟨T⟩_ψ)ψ‖`.

It can replace the trace-distance and fidelity argument of arXiv:2307.01696,
Supplemental Material, "Proof of Theorem 1", eqs. (auxdp), (auxdp3), (inequax). -/
lemma norm_inner_mul_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {φ ψ : E}
    (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    ‖⟪φ, ψ⟫_ℂ‖ * ‖⟪φ, T φ⟫_ℂ - ⟪ψ, T ψ⟫_ℂ‖ ≤
      ‖T φ - ⟪φ, T φ⟫_ℂ • φ‖ + ‖T ψ - ⟪ψ, T ψ⟫_ℂ • ψ‖ := by
  set a := ⟪φ, T φ⟫_ℂ
  set b := ⟪ψ, T ψ⟫_ℂ
  have ha : starRingEnd ℂ a = a := by
    simp only [a, ← hT φ φ]
    exact hT.conj_inner_sym φ φ
  have hid : (a - b) * ⟪φ, ψ⟫_ℂ =
      ⟪φ, T ψ - b • ψ⟫_ℂ - ⟪T φ - a • φ, ψ⟫_ℂ := by
    rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, ha,
      hT φ ψ]
    ring
  calc ‖⟪φ, ψ⟫_ℂ‖ * ‖a - b‖ = ‖(a - b) * ⟪φ, ψ⟫_ℂ‖ := by
        rw [norm_mul, mul_comm]
    _ = ‖⟪φ, T ψ - b • ψ⟫_ℂ - ⟪T φ - a • φ, ψ⟫_ℂ‖ := by rw [hid]
    _ ≤ ‖⟪φ, T ψ - b • ψ⟫_ℂ‖ + ‖⟪T φ - a • φ, ψ⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖φ‖ * ‖T ψ - b • ψ‖ + ‖T φ - a • φ‖ * ‖ψ‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = ‖T φ - a • φ‖ + ‖T ψ - b • ψ‖ := by rw [hφ, hψ]; ring

end LinearMap.IsSymmetric

/-- **Overlap under a perturbation.** Let `Γ` be a unit vector and `x` a vector with
`‖x‖ ≥ c > 0` and `|⟨Γ, x⟩| ≥ (1 - ε) ‖x‖`, `ε ≥ 0`. If `‖y - x‖ ≤ η`, then
`|⟨Γ, y⟩| ≥ (1 - ε - 2 η / c) ‖y‖`. This is the perturbation step in Landau, Vazirani and Vidick,
arXiv:1307.5143v1, `algo53.tex`, Claim `c:errorreduction`, line 589. -/
theorem mul_norm_le_norm_inner_of_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {Γ x y : E} {ε η c : ℝ} (hΓ : ‖Γ‖ = 1) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hc : 0 < c) (hcx : c ≤ ‖x‖) (hx : (1 - ε) * ‖x‖ ≤ ‖⟪Γ, x⟫_ℂ‖) (hxy : ‖y - x‖ ≤ η) :
    (1 - ε - 2 * η / c) * ‖y‖ ≤ ‖⟪Γ, y⟫_ℂ‖ := by
  have hin : ‖⟪Γ, x⟫_ℂ‖ - η ≤ ‖⟪Γ, y⟫_ℂ‖ := by
    have h1 : ‖⟪Γ, y - x⟫_ℂ‖ ≤ η := by
      refine (norm_inner_le_norm (𝕜 := ℂ) Γ (y - x)).trans ?_
      rw [hΓ, one_mul]
      exact hxy
    have h2 : ⟪Γ, x⟫_ℂ = ⟪Γ, y⟫_ℂ - ⟪Γ, y - x⟫_ℂ := by
      rw [inner_sub_right]
      ring
    have h3 := norm_sub_le ⟪Γ, y⟫_ℂ ⟪Γ, y - x⟫_ℂ
    rw [← h2] at h3
    linarith
  have hy : ‖y‖ ≤ ‖x‖ + η := by
    have e : x + (y - x) = y := by abel
    have h := norm_add_le x (y - x)
    rw [e] at h
    linarith
  rcases le_or_gt (1 - ε - 2 * η / c) 0 with ht | ht
  · have h0 := mul_le_mul_of_nonneg_right ht (norm_nonneg y)
    rw [zero_mul] at h0
    exact h0.trans (norm_nonneg _)
  · have hq : 2 * η ≤ 2 * η / c * ‖x‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith [mul_le_mul_of_nonneg_left hcx hη]
    have hq2 : 0 ≤ 2 * η / c * η := by positivity
    linarith [mul_le_mul_of_nonneg_left hy ht.le, mul_nonneg hε hη]

end ExpectationOverlapSection

section ApproximateContractionRescalingSection

section Rescaling

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
/-- An element within `δ` of an element of norm at most one has norm at most `1 + δ`. -/
theorem norm_le_one_add_of_norm_sub_le {A B : E} {δ : ℝ} (hB : ‖B‖ ≤ 1)
    (h : ‖A - B‖ ≤ δ) : ‖A‖ ≤ 1 + δ :=
  calc ‖A‖ = ‖(A - B) + B‖ := by rw [sub_add_cancel]
    _ ≤ ‖A - B‖ + ‖B‖ := norm_add_le _ _
    _ ≤ 1 + δ := by linarith

/-- Rescaling an element of norm at most `1 + δ` by `(1 + δ)⁻¹` gives norm at most one. -/
theorem norm_inv_one_add_smul_le_one {A : E} {δ : ℝ} (hδ : 0 ≤ δ) (hA : ‖A‖ ≤ 1 + δ) :
    ‖(((1 + δ)⁻¹ : ℝ) : ℂ) • A‖ ≤ 1 := by
  have hpos : 0 < 1 + δ := by linarith
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  calc (1 + δ)⁻¹ * ‖A‖ ≤ (1 + δ)⁻¹ * (1 + δ) := by gcongr
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Rescaling an element within `δ ≥ 0` of an element of norm at most one by `(1 + δ)⁻¹` gives
an element within `2δ` of it. -/
theorem norm_inv_one_add_smul_sub_le {A B : E} {δ : ℝ} (hδ : 0 ≤ δ) (hB : ‖B‖ ≤ 1)
    (h : ‖A - B‖ ≤ δ) : ‖(((1 + δ)⁻¹ : ℝ) : ℂ) • A - B‖ ≤ 2 * δ := by
  have hA := norm_le_one_add_of_norm_sub_le hB h
  have hpos : 0 < 1 + δ := by linarith
  have hscale : ‖(((1 + δ)⁻¹ : ℝ) : ℂ) • A - A‖ ≤ δ := by
    rw [show (((1 + δ)⁻¹ : ℝ) : ℂ) • A - A = ((((1 + δ)⁻¹ : ℝ) : ℂ) - 1) • A by
      rw [sub_smul, one_smul], norm_smul]
    have hc : ‖(((1 + δ)⁻¹ : ℝ) : ℂ) - 1‖ = δ / (1 + δ) := by
      rw [show (((1 + δ)⁻¹ : ℝ) : ℂ) - 1 = (((1 + δ)⁻¹ - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by
          rw [sub_nonpos]; exact inv_le_one_of_one_le₀ (by linarith))]
      field_simp
      ring
    rw [hc]
    calc δ / (1 + δ) * ‖A‖ ≤ δ / (1 + δ) * (1 + δ) := by gcongr
      _ = δ := by field_simp
  calc _ = ‖((((1 + δ)⁻¹ : ℝ) : ℂ) • A - A) + (A - B)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * δ := by linarith

end Rescaling

end ApproximateContractionRescalingSection

/-- The squared triangle inequality with factor two. -/
theorem norm_sub_sq_le_two_mul_add {F : Type*} [SeminormedAddCommGroup F]
    (x y z : F) : ‖x - z‖ ^ 2 ≤ 2 * (‖x - y‖ ^ 2 + ‖y - z‖ ^ 2) := by
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub x y z) 2).trans add_sq_le
