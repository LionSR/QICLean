/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.MixedTwist
import QICLean.Analysis.Exponential.BoundaryPhase
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Norm.MatrixToEuclidean
import Mathlib.Tactic.Linarith

/-!
# Closing the mixed twist

The mixed twist returns close to the initial matrix element of
`U`. At a period, conjugation of `U` by the opposite twist costs
a product of small standard deviations. The modulus of the initial
matrix element is dealt with without division, also at zero.
-/

public section

open SpectralFilter (hermitianUnitaryPath_mem_unitary hermitianUnitaryPath_neg_mul
  hermitianUnitaryPath_mul_neg)

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {Ω : EuclideanSpace ℂ n}
  {U L D W P P' : Matrix n n ℂ} {ν κ ε ζ δ : ℝ}

local notation "T" => toEuclideanCLM (n := n) (𝕜 := ℂ)
local notation "e" => hermitianUnitaryPath
variable {𝓐 𝓑 : StarSubalgebra ℂ (Matrix n n ℂ)}
  {A A' Qm B B' : Matrix n n ℂ} {s τ σ : ℝ}

/-- The mixed endpoint for an approximately conjugate unitary. -/
theorem norm_inner_mixed_sub_le (hΩ : ‖Ω‖ = 1)
    (hU : U ∈ unitaryGroup n ℂ) (hW : W ∈ unitaryGroup n ℂ)
    (hW' : ‖L - Uᴴ * W * U‖ ≤ τ) :
    ‖⟪Ω, T (U * (L * Wᴴ)) Ω⟫_ℂ - ⟪Ω, T U Ω⟫_ℂ‖ ≤
      τ + vectorVariance Ω U + 3 * vectorVariance Ω W := by
  have he : U * (L * Wᴴ) - W * U * Wᴴ = U * ((L - Uᴴ * W * U) * Wᴴ) := by
    rw [sub_mul, mul_sub, ← mul_assoc U (Uᴴ * W * U), ← mul_assoc U (Uᴴ * W),
      ← mul_assoc U Uᴴ, show U * Uᴴ = 1 from mem_unitaryGroup_iff.mp hU, one_mul]
  have h : ‖⟪Ω, T (U * (L * Wᴴ)) Ω⟫_ℂ - ⟪Ω, T (W * U * Wᴴ) Ω⟫_ℂ‖ ≤ τ := by
    rw [← inner_sub_right, ← _root_.sub_apply, ← map_sub, he]
    refine (norm_inner_le_of_unit hΩ _).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _)
        (CStarRing.norm_le_one_of_mem_unitary hU)).trans ((norm_mul_le _ _).trans ?_)))
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (CStarRing.norm_le_one_of_mem_unitary (Unitary.star_mem hW))).trans hW'
  rw [add_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h
    ((norm_inner_unitary_conj_sub_le hΩ hU hW).trans ?_))
  linarith [sq_nonneg (√(vectorVariance Ω W) - √(vectorVariance Ω U)),
    Real.sq_sqrt (vectorVariance_nonneg Ω U), Real.sq_sqrt (vectorVariance_nonneg Ω W)]

private theorem phase_of_mixed {w w' u z : ℂ} {x y : ℝ} (hw : ‖w‖ = 1) (hw' : w * w' = 1)
    (hu : ‖u‖ ≤ 1) (hν : 1 - ‖u‖ ^ 2 ≤ ν ^ 2)
    (h₁ : ‖z - w' * u‖ ≤ x) (h₂ : ‖z - u‖ ≤ y) :
    ‖w - 1‖ ≤ x + y + 2 * ν ^ 2 := by
  have h : ‖w - 1‖ * ‖u‖ ≤ x + y := by
    rw [← norm_mul, sub_mul, one_mul, show w * u - u = w * (u - w' * u) by
      rw [mul_sub, ← mul_assoc w w', hw', one_mul], norm_mul, hw, one_mul, norm_sub_rev]
    rw [norm_sub_rev] at h₁
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  have h₀ : ‖w - 1‖ ≤ 2 := by linarith [norm_sub_le w 1, norm_one (α := ℂ)]
  have h₃ : 1 - ‖u‖ ≤ ν ^ 2 := by linarith [mul_le_of_le_one_right (norm_nonneg u) hu]
  linarith [mul_le_mul h₀ h₃ (sub_nonneg.mpr hu) zero_le_two]

/-- A phase bound involving only one norm and the *initial*
charge variance. No bound on the conjugated variance is needed. -/
theorem norm_exp_mixedBoundary_sub_one_le
    (hΩ : ‖Ω‖ = 1) (hcomm : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑, Commute X Y)
    (hm₁ : ∀ X ∈ 𝓐, Commute X Qm) (hm₂ : ∀ Y ∈ 𝓑, Commute Qm Y)
    (hA : A ∈ 𝓐) (hA' : A' ∈ 𝓐) (hB : B ∈ 𝓑) (hB' : B' ∈ 𝓑)
    (hAH : A.IsHermitian) (hAH' : A'.IsHermitian) (hQ : Qm.IsHermitian)
    (hBH : B.IsHermitian) (hBH' : B'.IsHermitian) (hζ : 0 ≤ ζ)
    (hclus : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑,
      ‖⟪Ω, T (X * Y) Ω⟫_ℂ - ⟪Ω, T X Ω⟫_ℂ * ⟪Ω, T Y Ω⟫_ℂ‖ ≤ ζ * (‖X‖ * ‖Y‖))
    (hU : U ∈ unitaryGroup n ℂ) (hν : 0 ≤ ν) (hinv : vectorVariance Ω U ≤ ν ^ 2)
    (hκ : 0 ≤ κ) (hK : vectorVariance Ω (A + Qm + B) ≤ κ ^ 2)
    (hPU : ‖A' + Qm + B' - Uᴴ * (A + Qm + B) * U‖ ≤ ε)
    (hδ : ‖A' - A‖ ≤ δ) (hσ : √(vectorVariance Ω (A' - A)) ≤ σ)
    (hs : 0 ≤ s)
    (hQmi : e Qm s = 1) (hBs : ‖e B' s - Uᴴ * e B s * U‖ ≤ τ) :
    ‖Complex.exp (s * ⟪Ω, T (A' - A) Ω⟫_ℂ * Complex.I) - 1‖ ≤
      ((√(ν ^ 2 + 2 * (ε + (ν * σ + δ * ζ)) * s) + 2 * κ * s) ^ 2 - ν ^ 2) / 2 +
        (τ + ν ^ 2 + 3 * ((s * κ) ^ 2 + 2 * ζ)) + 2 * ν ^ 2 := by
  have h1 := norm_mixedTwist_sub_exp_le hΩ hcomm hm₂ hA hA' hB hB' hAH hAH' hQ hBH hBH'
    hζ hclus hU hν hinv hκ hK hPU hδ hσ hs
  have hw := hermitianUnitaryPath_mem_unitary hBH s
  have h₂ := norm_inner_mixed_sub_le hΩ hU hw hBs
  rw [SpectralFilter.hermitianUnitaryPath_conjTranspose hBH] at h₂
  have h₃ := (vectorVariance_boundaryUnitary_le hΩ hcomm hm₁ hm₂ hA hB hAH hQ hBH hζ hclus
    hκ hK hs hQmi).2
  have h₄ := h₂.trans (add_le_add (add_le_add le_rfl hinv)
    (mul_le_mul_of_nonneg_left h₃ (by norm_num)))
  have hd : ((⟪Ω, T (A' - A) Ω⟫_ℂ).re : ℂ) = ⟪Ω, T (A' - A) Ω⟫_ℂ :=
    (isSymmetric_toEuclideanLin_iff.mpr (hAH'.sub hAH)).coe_re_inner_self_apply Ω
  have hu := (norm_inner_le_of_unit hΩ U).trans (CStarRing.norm_le_one_of_mem_unitary hU)
  rw [vectorVariance_eq_of_mem_unitaryGroup hΩ hU] at hinv
  refine phase_of_mixed ?_ ?_ hu hinv h1 h₄
  · rw [← hd, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [← Complex.exp_add, mul_neg, neg_mul, add_neg_cancel, Complex.exp_zero]

end Matrix
