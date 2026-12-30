/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.MixedCovariance
import QICLean.Analysis.Exponential.BoundaryTwist
import QICLean.Analysis.Exponential.TransferDerivative
import QICLean.Analysis.Exponential.TransportPhase
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Norm.MatrixToEuclidean
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Following the opposite twist in a mixed matrix element

For `P = A + Qm + B` and its approximate conjugate `P'`,
differentiate the expectation of `U L` with `L = exp(itB') exp(-itB)`.
The derivative splits into the small conjugation defect, a
covariance across the two algebras, and a commutator with `P`.
The last term is bounded by twice the product of the two standard
deviations. The scalar comparison turns this into a variance cost.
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

private theorem mixed_residual (hΩ : ‖Ω‖ = 1)
    (hU : U ∈ unitaryGroup n ℂ) (hν : 0 ≤ ν) (hinv : vectorVariance Ω U ≤ ν ^ 2)
    (hL : L ∈ unitaryGroup n ℂ) (hP : P.IsHermitian) (hκ : 0 ≤ κ) (hK : vectorVariance Ω P ≤ κ ^ 2)
    (hPU : ‖P' - Uᴴ * P * U‖ ≤ ε)
    (hD : Commute D L) (hσ : √(vectorVariance Ω D) ≤ σ)
    (hDL : ‖⟪Ω, T (D * L) Ω⟫_ℂ - ⟪Ω, T D Ω⟫_ℂ * ⟪Ω, T L Ω⟫_ℂ‖ ≤ ζ) :
    ‖⟪Ω, T (U * (P' * L - L * P - D * L)) Ω⟫_ℂ +
      ⟪Ω, T D Ω⟫_ℂ * ⟪Ω, T (U * L) Ω⟫_ℂ‖ ≤
      ε + (ν * σ + ζ) + 2 * κ * √(1 - ‖⟪Ω, T (U * L) Ω⟫_ℂ‖ ^ 2) := by
  let E := U * (P' - Uᴴ * P * U) * L
  let C := P * (U * L) - U * L * P
  have hE : ‖⟪Ω, T E Ω⟫_ℂ‖ ≤ ε :=
    (norm_inner_le_of_unit hΩ E).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (CStarRing.norm_le_one_of_mem_unitary hL)).trans
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
          (CStarRing.norm_le_one_of_mem_unitary hU)).trans hPU))))
  have hC := norm_inner_commutator_le_variance hΩ hP (mul_mem hU hL)
  rw [vectorVariance_eq_of_mem_unitaryGroup hΩ (mul_mem hU hL)] at hC
  have hκ' : √(vectorVariance Ω P) ≤ κ := by
    rw [sqrt_vectorVariance]
    exact norm_apply_sub_le_of_vectorVariance_le hκ hK
  have hν' : √(vectorVariance Ω U) ≤ ν := by
    rw [sqrt_vectorVariance]
    exact norm_apply_sub_le_of_vectorVariance_le hν hinv
  have hD' := (norm_inner_unitary_centered_le hΩ hU hL hD).trans
    (add_le_add (mul_le_mul hν' hσ (Real.sqrt_nonneg _) hν) hDL)
  have he : U * (P' * L - L * P - D * L) = E - U * (D * L) + C := by
    unfold E C
    rw [mul_sub U P', ← mul_assoc U (Uᴴ * P), ← mul_assoc U Uᴴ,
      show U * Uᴴ = 1 from mem_unitaryGroup_iff.mp hU, one_mul]
    noncomm_ring
  rw [he, map_add, map_sub, _root_.add_apply, _root_.sub_apply, inner_add_right, inner_sub_right,
    show ∀ a b c d : ℂ, a - b + c + d = a - (b - d) + c by intros; ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add hE hD')) (hC.trans ?_))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ' zero_le_two)
    (Real.sqrt_nonneg _)

/-- Mixed twist estimate. Only the measured boundary needs norm
control. The error in the generator of the full evolution enters
without a factor depending on the size of either charge. -/
theorem norm_mixedTwist_sub_exp_le
    (hΩ : ‖Ω‖ = 1) (hcomm : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑, Commute X Y)
    (hm₂ : ∀ Y ∈ 𝓑, Commute Qm Y)
    (hA : A ∈ 𝓐) (hA' : A' ∈ 𝓐) (hB : B ∈ 𝓑) (hB' : B' ∈ 𝓑)
    (hAH : A.IsHermitian) (hAH' : A'.IsHermitian) (hQ : Qm.IsHermitian)
    (hBH : B.IsHermitian) (hBH' : B'.IsHermitian) (hζ : 0 ≤ ζ)
    (hclus : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑,
      ‖⟪Ω, T (X * Y) Ω⟫_ℂ - ⟪Ω, T X Ω⟫_ℂ * ⟪Ω, T Y Ω⟫_ℂ‖ ≤ ζ * (‖X‖ * ‖Y‖))
    (hU : U ∈ unitaryGroup n ℂ) (hν : 0 ≤ ν) (hinv : vectorVariance Ω U ≤ ν ^ 2)
    (hκ : 0 ≤ κ) (hK : vectorVariance Ω (A + Qm + B) ≤ κ ^ 2)
    (hPU : ‖A' + Qm + B' - Uᴴ * (A + Qm + B) * U‖ ≤ ε)
    (hδ : ‖A' - A‖ ≤ δ) (hσ : √(vectorVariance Ω (A' - A)) ≤ σ)
    (hs : 0 ≤ s) :
    ‖⟪Ω, T (U * (e B' s * e B (-s))) Ω⟫_ℂ -
      Complex.exp (s * (-⟪Ω, T (A' - A) Ω⟫_ℂ) * Complex.I) * ⟪Ω, T U Ω⟫_ℂ‖ ≤
      ((√(ν ^ 2 + 2 * (ε + (ν * σ + δ * ζ)) * s) + 2 * κ * s) ^ 2 - ν ^ 2) / 2 := by
  let χ (t : ℝ) := ⟪Ω, T (U * (e B' t * e B (-t))) Ω⟫_ℂ
  let χ' (t : ℝ) := Complex.I * ⟪Ω, T (U * (e B' t * (B' - B) * e B (-t))) Ω⟫_ℂ
  let d := (⟪Ω, T (A' - A) Ω⟫_ℂ).re
  have hd : (d : ℂ) = ⟪Ω, T (A' - A) Ω⟫_ℂ :=
    (isSymmetric_toEuclideanLin_iff.mpr (hAH'.sub hAH)).coe_re_inner_self_apply Ω
  have h0 : χ 0 = ⟪Ω, T U Ω⟫_ℂ := by simp [χ, hermitianUnitaryPath_zero]
  have hu := (norm_inner_le_of_unit hΩ U).trans (CStarRing.norm_le_one_of_mem_unitary hU)
  have hε := (norm_nonneg _).trans hPU
  have hδ₀ := (norm_nonneg _).trans hδ
  have hσ₀ := (Real.sqrt_nonneg _).trans hσ
  rw [← hd, ← Complex.ofReal_neg]
  rw [vectorVariance_eq_of_mem_unitaryGroup hΩ hU] at hinv
  refine Complex.norm_sub_exp_le_of_covariance (a := -d) (χ' := χ') h0 hu hinv
    (hasDerivAt_inner_mul_path Ω U B B') hs (by positivity) (by positivity)
    (by positivity) (fun t _ ↦ ?_)
  let L := e B' t * e B (-t)
  have hl : L ∈ 𝓑 := mul_mem (hermitianUnitaryPath_mem 𝓑 hB' t)
    (hermitianUnitaryPath_mem 𝓑 hB (-t))
  have hL : L ∈ unitaryGroup n ℂ := mul_mem (hermitianUnitaryPath_mem_unitary hBH' _)
    (hermitianUnitaryPath_mem_unitary hBH _)
  have hD := sub_mem hA' hA
  have hc := (hclus _ hD _ hl).trans ((mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (norm_nonneg _) (CStarRing.norm_le_one_of_mem_unitary hL)).trans
      hδ) hζ).trans_eq (mul_comm _ _))
  have h1 : e B' t * (B' - B) * e B (-t) =
      (A' + Qm + B') * L - L * (A + Qm + B) - (A' - A) * L := by
    have hb' : Commute (e B' t) B' :=
      (((Commute.refl B').smul_left Complex.I).smul_left t).exp_left
    have hb : Commute B (e B (-t)) :=
      (((Commute.refl B).smul_right Complex.I).smul_right (-t)).exp_right
    have h2 : e B' t * (B' - B) * e B (-t) = B' * L - L * B := by
      unfold L
      rw [mul_sub, sub_mul, hb'.eq, mul_assoc, mul_assoc (e B' t) B, hb.eq, mul_assoc]
    rw [h2, add_mul, add_mul, mul_add, mul_add, sub_mul, (hcomm _ hA _ hl).eq, (hm₂ _ hl).eq]
    abel
  rw [← vectorVariance_eq_of_mem_unitaryGroup hΩ hU] at hinv
  unfold χ' χ
  rw [Complex.ofReal_neg, hd, mul_assoc Complex.I, ← mul_sub, neg_mul, sub_neg_eq_add,
    norm_mul, Complex.norm_I, one_mul, h1]
  exact mixed_residual hΩ hU hν hinv hL ((hAH.add hQ).add hBH) hκ hK hPU
    (hcomm _ hD _ hl) hσ hc

end Matrix
