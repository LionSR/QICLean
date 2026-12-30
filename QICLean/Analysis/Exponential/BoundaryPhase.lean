/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.BoundaryTwist
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.Exponential.UnitaryEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closing the boundary phase

Control the phase at a period by a group commutator in expectation.
The clustering error enters linearly. A second estimate propagates
the state error along the path with no norm of the total charge.
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

open SpectralFilter (hermitianUnitaryPath_mem_unitary hermitianUnitaryPath_neg_mul
  hermitianUnitaryPath_mul_neg)

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "T" => toEuclideanCLM (n := n) (𝕜 := ℂ)
local notation "e" => hermitianUnitaryPath

variable {Ω : EuclideanSpace ℂ n}
variable {𝓐 𝓑 : StarSubalgebra ℂ (Matrix n n ℂ)}
  {A A' Qm B B' : Matrix n n ℂ} {s ν ζ κ ε σ δ a b : ℝ}
variable {P P' U : Matrix n n ℂ} {τ : ℝ}

/-- Both Hermitian paths follow the same scalar phase. The second
is close to a unitary conjugate of the first. -/
theorem exists_common_phase_of_conjugate (hΩ : ‖Ω‖ = 1)
    (hU : U ∈ unitaryGroup n ℂ) (hν : 0 ≤ ν) (hinv : vectorVariance Ω U ≤ ν ^ 2)
    (hP : P.IsHermitian) (hP' : P'.IsHermitian) (hκ : 0 ≤ κ) (hK : vectorVariance Ω P ≤ κ ^ 2)
    (hPU : ‖P' - Uᴴ * P * U‖ ≤ ε) (t : ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖T (e P t) Ω - c • Ω‖ ≤ |t| * κ ∧
      ‖T (e P' t) Ω - c • Ω‖ ≤ |t| * (κ + ε) + 2 * ν := by
  let l := (⟪Ω, T P Ω⟫_ℂ).re
  have hl : (l : ℂ) = ⟪Ω, T P Ω⟫_ℂ :=
    (isSymmetric_toEuclideanLin_iff.mpr hP).coe_re_inner_self_apply Ω
  let c := Complex.exp (t * l * Complex.I)
  have hc : ‖c‖ = 1 := by
    rw [show c = Complex.exp (((t * l : ℝ) : ℂ) * Complex.I) by simp [c],
      Complex.norm_exp_ofReal_mul_I]
  have h1 : ‖T (e P t) Ω - c • Ω‖ ≤ |t| * κ := by
    refine (norm_hermitianUnitaryPath_apply_sub_le hP l t Ω).trans ?_
    rw [hl]
    exact mul_le_mul_of_nonneg_left (norm_apply_sub_le_of_vectorVariance_le hκ hK) (abs_nonneg _)
  refine ⟨c, hc, h1, (norm_sub_le_norm_sub_add_norm_sub _ (T (e (Uᴴ * P * U) t) Ω) _).trans ?_⟩
  have h2 : ‖T (e P' t) Ω - T (e (Uᴴ * P * U) t) Ω‖ ≤ ε * |t| := by
    rw [← _root_.sub_apply, ← map_sub]
    refine (norm_toEuclideanCLM_apply_le _ _).trans ?_
    rw [hΩ, mul_one]
    exact (norm_hermitianUnitaryPath_sub_le hP'
      (isHermitian_conjTranspose_mul_mul U hP) _).trans
        (mul_le_mul_of_nonneg_right hPU (abs_nonneg _))
  have h3 : ‖e P t - c • (1 : Matrix n n ℂ)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hc, one_mul]
    have he := CStarRing.norm_le_one_of_mem_unitary (hermitianUnitaryPath_mem_unitary hP t)
    have ho : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary (one_mem _)
    linarith
  rw [hermitianUnitaryPath_conjTranspose_mul_mul hU] at h2 ⊢
  have h4 := norm_conj_apply_sub_le_variance hΩ hU (e P t) c
  have h5 : √(vectorVariance Ω U) ≤ ν := by
    rw [sqrt_vectorVariance]
    exact norm_apply_sub_le_of_vectorVariance_le hν hinv
  exact le_trans (add_le_add h2
    (h4.trans (add_le_add h1 (mul_le_mul h3 h5 (Real.sqrt_nonneg _) zero_le_two))))
    (le_of_eq (by ring))

/-- Both factors of the corrected total twist have small
variance at the common period of the middle charge. -/
theorem vectorVariance_boundaryUnitary_le (hΩ : ‖Ω‖ = 1)
    (hcomm : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑, Commute X Y)
    (hm₁ : ∀ X ∈ 𝓐, Commute X Qm) (hm₂ : ∀ Y ∈ 𝓑, Commute Qm Y)
    (hA : A ∈ 𝓐) (hB : B ∈ 𝓑)
    (hAH : A.IsHermitian) (hQ : Qm.IsHermitian) (hBH : B.IsHermitian) (hζ : 0 ≤ ζ)
    (hclus : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑,
      ‖⟪Ω, T (X * Y) Ω⟫_ℂ - ⟪Ω, T X Ω⟫_ℂ * ⟪Ω, T Y Ω⟫_ℂ‖ ≤ ζ * (‖X‖ * ‖Y‖))
    (hκ : 0 ≤ κ) (hK : vectorVariance Ω (A + Qm + B) ≤ κ ^ 2)
    (hs : 0 ≤ s) (hQmi : e Qm s = 1) :
    vectorVariance Ω (e A s) ≤ (s * κ) ^ 2 + 2 * ζ ∧
      vectorVariance Ω (e B s) ≤ (s * κ) ^ 2 + 2 * ζ := by
  let W := e A s
  have hW := hermitianUnitaryPath_mem_unitary hAH s
  have hV := hermitianUnitaryPath_mem_unitary hBH s
  have hP := (hAH.add hQ).add hBH
  have h1 : W * e B s = e (A + Qm + B) s := by
    rw [hermitianUnitaryPath_add_of_commute _ _
      ((hcomm A hA B hB).add_left (hm₂ B hB)), hermitianUnitaryPath_add_of_commute _ _
      (hm₁ A hA), hQmi, mul_one]
  have h2 := vectorVariance_left_le_of_mul hΩ hW hV
    ((hclus W (hermitianUnitaryPath_mem 𝓐 hA s) _ (hermitianUnitaryPath_mem 𝓑 hB s)).trans
      (mul_le_of_le_one_right hζ
        ((mul_le_of_le_one_left (norm_nonneg _) (CStarRing.norm_le_one_of_mem_unitary hW)).trans
          (CStarRing.norm_le_one_of_mem_unitary hV))))
  have h3 : vectorVariance Ω (W * e B s) ≤ (s * κ) ^ 2 := by
    rw [h1]
    let l := (⟪Ω, T (A + Qm + B) Ω⟫_ℂ).re
    have hl : (l : ℂ) = ⟪Ω, T (A + Qm + B) Ω⟫_ℂ :=
      (isSymmetric_toEuclideanLin_iff.mpr hP).coe_re_inner_self_apply Ω
    refine (vectorVariance_le hΩ _ (Complex.exp (s * l * Complex.I))).trans
      (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    refine (norm_hermitianUnitaryPath_apply_sub_le hP l s Ω).trans ?_
    rw [hl, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (norm_apply_sub_le_of_vectorVariance_le hκ hK) hs
  have hw := hermitianUnitaryPath_mem 𝓐 hA s
  have hv := hermitianUnitaryPath_mem 𝓑 hB s
  have h4 := (hcomm _ hw _ hv).eq
  refine ⟨h2.trans (add_le_add h3 le_rfl), ?_⟩
  refine (vectorVariance_left_le_of_mul hΩ hV hW (ζ := ζ) ?_).trans ?_
  · rw [← h4, mul_comm ⟪Ω, T (e B s) Ω⟫_ℂ]
    exact (hclus _ hw _ hv).trans (mul_le_of_le_one_right hζ
      ((mul_le_of_le_one_left (norm_nonneg _) (CStarRing.norm_le_one_of_mem_unitary hW)).trans
        (CStarRing.norm_le_one_of_mem_unitary hV)))
  rw [← h4]
  exact add_le_add h3 le_rfl

/-- A boundary twist at a common period. No square roots of
correlations occur in this estimate. -/
theorem norm_boundaryTwist_sub_one_le (hΩ : ‖Ω‖ = 1)
    (hcomm : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑, Commute X Y)
    (hm₁ : ∀ X ∈ 𝓐, Commute X Qm) (hm₂ : ∀ Y ∈ 𝓑, Commute Qm Y)
    (hA : A ∈ 𝓐) (hB : B ∈ 𝓑)
    (hAH : A.IsHermitian) (hQ : Qm.IsHermitian) (hBH : B.IsHermitian) (hζ : 0 ≤ ζ)
    (hclus : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑,
      ‖⟪Ω, T (X * Y) Ω⟫_ℂ - ⟪Ω, T X Ω⟫_ℂ * ⟪Ω, T Y Ω⟫_ℂ‖ ≤ ζ * (‖X‖ * ‖Y‖))
    (hU : U ∈ unitaryGroup n ℂ) (hinv : vectorVariance Ω U ≤ ν ^ 2)
    (hκ : 0 ≤ κ) (hK : vectorVariance Ω (A + Qm + B) ≤ κ ^ 2)
    (hs : 0 ≤ s) (hQmi : e Qm s = 1) (hAs : ‖e A' s - Uᴴ * e A s * U‖ ≤ τ) :
    ‖⟪Ω, T (e A' s * e A (-s)) Ω⟫_ℂ - 1‖ ≤
      τ + min 2 (4 * (ν ^ 2 + (s * κ) ^ 2 + 2 * ζ)) := by
  let W := e A s
  have hW := hermitianUnitaryPath_mem_unitary hAH s
  have h2 := (vectorVariance_boundaryUnitary_le hΩ hcomm hm₁ hm₂ hA hB hAH hQ hBH hζ hclus
    hκ hK hs hQmi).1
  have h4 : ‖⟪Ω, T (Uᴴ * W * U * Wᴴ) Ω⟫_ℂ - 1‖ ≤
      min 2 (4 * (ν ^ 2 + (s * κ) ^ 2 + 2 * ζ)) := by
    refine le_min ((norm_groupCommutator_sub_one_le hΩ hU hW).trans ?_)
      ((norm_groupCommutator_sub_one_le_variance hΩ hU hW).trans ?_)
    · unfold unitaryCommutatorBound
      linarith [sq_nonneg (max 0 (√(1 - vectorVariance Ω U) * √(1 - vectorVariance Ω W) -
        √(vectorVariance Ω U) * √(vectorVariance Ω W)))]
    · change vectorVariance Ω W ≤ _ at h2
      linarith
  have hWs : Wᴴ ∈ unitaryGroup n ℂ := Unitary.star_mem hW
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ h4)
  rw [← SpectralFilter.hermitianUnitaryPath_conjTranspose hAH, ← inner_sub_right,
    ← _root_.sub_apply, ← map_sub, ← sub_mul]
  exact (norm_inner_le_of_unit hΩ _).trans ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (CStarRing.norm_le_one_of_mem_unitary hWs)).trans hAs))

/-- Finite phase estimate at any common period. -/
theorem norm_exp_boundary_sub_one_le
    (hΩ : ‖Ω‖ = 1) (hcomm : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑, Commute X Y)
    (hm₁ : ∀ X ∈ 𝓐, Commute X Qm) (hm₂ : ∀ Y ∈ 𝓑, Commute Qm Y)
    (hA : A ∈ 𝓐) (hA' : A' ∈ 𝓐) (hB : B ∈ 𝓑) (hB' : B' ∈ 𝓑)
    (hAH : A.IsHermitian) (hAH' : A'.IsHermitian) (hQ : Qm.IsHermitian)
    (hBH : B.IsHermitian) (hBH' : B'.IsHermitian) (hζ : 0 ≤ ζ)
    (hclus : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑,
      ‖⟪Ω, T (X * Y) Ω⟫_ℂ - ⟪Ω, T X Ω⟫_ℂ * ⟪Ω, T Y Ω⟫_ℂ‖ ≤ ζ * (‖X‖ * ‖Y‖))
    (hU : U ∈ unitaryGroup n ℂ) (hν : 0 ≤ ν) (hinv : vectorVariance Ω U ≤ ν ^ 2)
    (hκ : 0 ≤ κ) (hK : vectorVariance Ω (A + Qm + B) ≤ κ ^ 2)
    (hδ : ‖A' - A‖ ≤ δ) (hσ : √(vectorVariance Ω (A' - A)) ≤ σ)
    (hs : 0 ≤ s) (hQmi : e Qm s = 1)
    (hPU : ‖A' + Qm + B' - Uᴴ * (A + Qm + B) * U‖ ≤ ε)
    (hAs : ‖e A' s - Uᴴ * e A s * U‖ ≤ τ) :
    ‖Complex.exp (s * ⟪Ω, T (A' - A) Ω⟫_ℂ * Complex.I) - 1‖ ≤
      twistError s δ σ ε ν κ ζ + (τ + min 2 (4 * (ν ^ 2 + (s * κ) ^ 2 + 2 * ζ))) := by
  have h1 := norm_boundaryTwist_sub_one_le hΩ hcomm hm₁ hm₂ hA hB hAH hQ hBH hζ hclus
    hU hinv hκ hK hs hQmi hAs
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ h1)
  rw [norm_sub_rev]
  refine norm_boundaryTwist_sub_exp_le hΩ hcomm hm₁ hm₂ hA hA' hB hB' hAH hAH' hQ hBH hBH'
    hζ hclus hδ hσ hs fun t ht ↦ ?_
  have h := exists_common_phase_of_conjugate hΩ hU hν hinv ((hAH.add hQ).add hBH)
    ((hAH'.add hQ).add hBH') hκ hK hPU (-t)
  rwa [abs_neg, abs_of_nonneg ht.1] at h

end Matrix
