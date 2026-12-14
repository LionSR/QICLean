/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Init.Irreducible
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Expectations in two overlapping unit vectors

For a symmetric operator `T` and unit vectors `φ, ψ`, the difference of the
expectations of `T` is controlled by the overlap and the two variances:
`|⟨φ|ψ⟩| |⟨T⟩_φ - ⟨T⟩_ψ| ≤ ‖(T - ⟨T⟩_φ)φ‖ + ‖(T - ⟨T⟩_ψ)ψ‖`.

This estimate can replace the trace-distance and fidelity argument of arXiv:2307.01696,
Supplemental Material, "Proof of Theorem 1" (eqs. (auxdp), (auxdp3), (inequax)).

Moved from TNLean, `TNLean/Algebra/ExpectationOverlap.lean` at commit `49b78ed821`
(Apache-2.0). Changes: docstrings only.
-/

open scoped InnerProductSpace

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
      nlinarith [mul_le_mul_of_nonneg_left hcx hη]
    have hq2 : 0 ≤ 2 * η / c * η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hy ht.le, mul_nonneg hε hη]
