/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.CenteredTransfer
public import QICLean.Analysis.Exponential.TransferDerivative
import QICLean.Analysis.Exponential.ProjectedEvolution
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.Exponential.UnitaryEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Evolution of the boundary twist

Subtract the transport expectation from its generator before
transferring the derivative to the other side. This replaces
an operator norm in the linear term by a standard deviation.
Integrate the time-dependent errors over the entire interval.
-/

@[expose] public section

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

/-- The derivative of `⟨Ω, U e^{itA'} e^{-itA} Ω⟩`. -/
theorem hasDerivAt_inner_mul_path (Ω : EuclideanSpace ℂ n) (U A A' : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ⟪Ω, T (U * (e A' t * e A (-t))) Ω⟫_ℂ)
      (Complex.I * ⟪Ω, T (U * (e A' t * (A' - A) * e A (-t))) Ω⟫_ℂ) t := by
  have h1 := MatrixEvolution.hasDerivAt_hermitianUnitaryPath_mul_neg A' A t
  let φ : Matrix n n ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ ⟪Ω, T (U * M) Ω⟫_ℂ
      map_add' := fun M N ↦ by rw [mul_add, map_add, _root_.add_apply, inner_add_right]
      map_smul' := fun r M ↦ by
        rw [mul_smul_comm, ← Complex.coe_smul, map_smul, _root_.smul_apply, inner_smul_right]
        exact (Complex.real_smul).symm }
  have h2 := (LinearMap.toContinuousLinearMap φ).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : (Complex.I • (e A' t * (A' - A) * e A' (-t))) * (e A' t * e A (-t)) =
      Complex.I • (e A' t * (A' - A) * e A (-t)) := by
    rw [smul_mul_assoc, mul_assoc (e A' t * (A' - A)), ← mul_assoc (e A' (-t)),
      hermitianUnitaryPath_neg_mul, one_mul]
  have h4 : φ (Complex.I • (e A' t * (A' - A) * e A (-t))) =
      Complex.I * ⟪Ω, T (U * (e A' t * (A' - A) * e A (-t))) Ω⟫_ℂ := by
    change ⟪Ω, T _ Ω⟫_ℂ = _
    rw [mul_smul_comm, map_smul, _root_.smul_apply, inner_smul_right]
  exact h2.congr_deriv ((congrArg φ h3).trans h4)

/-- Integrated transfer error. The first branch needs only the
operator norm bound `δ` on the difference of the two generators.
The second also uses its standard deviation `σ`. -/
noncomputable def twistError (s δ σ ε ν κ ζ : ℝ) : ℝ :=
  let I := 2 * ν * s + (2 * κ + ε) * s ^ 2 / 2
  let J := κ * ν * s ^ 2 + κ * (κ + ε) * s ^ 3 / 3
  s * δ * ζ + min (2 * δ * I) (σ * I + 2 * δ * J)

private theorem twist_residual
    (hΩ : ‖Ω‖ = 1) (hcomm : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑, Commute X Y)
    (hm₁ : ∀ X ∈ 𝓐, Commute X Qm) (hm₂ : ∀ Y ∈ 𝓑, Commute Qm Y)
    (hA : A ∈ 𝓐) (hA' : A' ∈ 𝓐) (hB : B ∈ 𝓑) (hB' : B' ∈ 𝓑)
    (hAH : A.IsHermitian) (hAH' : A'.IsHermitian) (hQ : Qm.IsHermitian)
    (hBH : B.IsHermitian) (hBH' : B'.IsHermitian) (hζ : 0 ≤ ζ)
    (hclus : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑,
      ‖⟪Ω, T (X * Y) Ω⟫_ℂ - ⟪Ω, T X Ω⟫_ℂ * ⟪Ω, T Y Ω⟫_ℂ‖ ≤ ζ * (‖X‖ * ‖Y‖))
    (hδ : ‖A' - A‖ ≤ δ) (hσ : √(vectorVariance Ω (A' - A)) ≤ σ)
    {c : ℂ} (hc : ‖c‖ = 1) {t : ℝ} (h : ‖T (e (A + Qm + B) (-t)) Ω - c • Ω‖ ≤ a)
    (h' : ‖T (e (A' + Qm + B') (-t)) Ω - c • Ω‖ ≤ b) :
    ‖⟪Ω, T (e A' t * (A' - A) * e A (-t)) Ω⟫_ℂ -
      ⟪Ω, T (A' - A) Ω⟫_ℂ * ⟪Ω, T (e A' t * 1 * e A (-t)) Ω⟫_ℂ‖ ≤
      δ * ζ + min (2 * δ * (a + b)) (σ * (a + b) + 2 * δ * a * b) := by
  let D := A' - A
  let d := ⟪Ω, T D Ω⟫_ℂ
  let X := D - d • (1 : Matrix n n ℂ)
  have ha := (norm_nonneg _).trans h
  have hb := (norm_nonneg _).trans h'
  have hD : D ∈ 𝓐 := sub_mem hA' hA
  have hDH : D.IsHermitian := hAH'.sub hAH
  have hX : X ∈ 𝓐 := sub_mem hD (SMulMemClass.smul_mem _ (one_mem _))
  have hXH : X.IsHermitian := by
    apply hDH.sub
    apply isHermitian_one.smul
    have hd : (d.re : ℂ) = d :=
      (isSymmetric_toEuclideanLin_iff.mpr hDH).coe_re_inner_self_apply Ω
    rw [← hd]
    exact Complex.conj_ofReal _
  have hXn : ‖X‖ ≤ 2 * δ := (norm_sub_inner_smul_le hΩ D).trans
    (mul_le_mul_of_nonneg_left hδ zero_le_two)
  have hXv : ‖T X Ω‖ ≤ σ := by
    rw [sqrt_vectorVariance] at hσ
    unfold X
    rw [map_sub, _root_.sub_apply, map_smul, _root_.smul_apply, map_one, one_apply_eq_self]
    exact hσ
  have htr := norm_transfer_le_of_commute hΩ hAH hQ hBH hAH' hBH' (hm₁ _ hA)
    (hcomm _ hA _ hB) (hm₂ _ hB) (hm₁ _ hA') (hcomm _ hA' _ hB') (hm₂ _ hB') (hm₁ _ hX)
    (hcomm _ hX _ hB) (hcomm _ hX _ hB') hXH hc h h'
  have hY' := hermitianUnitaryPath_mem 𝓑 hB' (-t)
  have hY := mul_mem hY' (hermitianUnitaryPath_mem 𝓑 hB t)
  have hY₁ : ‖e B' (-t) * e B t‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary
    (mul_mem (hermitianUnitaryPath_mem_unitary hBH' _) (hermitianUnitaryPath_mem_unitary hBH _))
  have hZ : ‖⟪Ω, T (e B' (-t) * X * e B t) Ω⟫_ℂ‖ ≤ δ * ζ := by
    rw [← (hcomm _ hX _ hY').eq, mul_assoc]
    unfold X
    rw [sub_mul, smul_mul_assoc, one_mul, map_sub, _root_.sub_apply, map_smul,
      _root_.smul_apply, inner_sub_right, inner_smul_right, mul_comm δ]
    exact (hclus D hD _ hY).trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (norm_nonneg _) hY₁).trans hδ) hζ)
  have he : ⟪Ω, T (e A' t * D * e A (-t)) Ω⟫_ℂ -
      d * ⟪Ω, T (e A' t * 1 * e A (-t)) Ω⟫_ℂ = ⟪Ω, T (e A' t * X * e A (-t)) Ω⟫_ℂ := by
    symm
    unfold X
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, map_sub, _root_.sub_apply, map_smul,
      _root_.smul_apply, inner_sub_right, inner_smul_right]
  rw [he]
  refine (norm_le_norm_add_norm_sub (⟪Ω, T (e B' (-t) * X * e B t) Ω⟫_ℂ) _).trans
    (add_le_add hZ ?_)
  rw [norm_sub_rev]
  refine htr.trans ?_
  have hσ₀ := (norm_nonneg _).trans hXv
  have hδ₀ := (norm_nonneg _).trans hδ
  gcongr

/-- The expectation of the boundary twist follows a scalar phase.
The error keeps the smaller of a norm and a fluctuation estimate. -/
theorem norm_boundaryTwist_sub_exp_le
    (hΩ : ‖Ω‖ = 1) (hcomm : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑, Commute X Y)
    (hm₁ : ∀ X ∈ 𝓐, Commute X Qm) (hm₂ : ∀ Y ∈ 𝓑, Commute Qm Y)
    (hA : A ∈ 𝓐) (hA' : A' ∈ 𝓐) (hB : B ∈ 𝓑) (hB' : B' ∈ 𝓑)
    (hAH : A.IsHermitian) (hAH' : A'.IsHermitian) (hQ : Qm.IsHermitian)
    (hBH : B.IsHermitian) (hBH' : B'.IsHermitian) (hζ : 0 ≤ ζ)
    (hclus : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑,
      ‖⟪Ω, T (X * Y) Ω⟫_ℂ - ⟪Ω, T X Ω⟫_ℂ * ⟪Ω, T Y Ω⟫_ℂ‖ ≤ ζ * (‖X‖ * ‖Y‖))
    (hδ : ‖A' - A‖ ≤ δ) (hσ : √(vectorVariance Ω (A' - A)) ≤ σ)
    (hs : 0 ≤ s)
    (hp : ∀ t ∈ Set.Icc 0 s, ∃ c : ℂ, ‖c‖ = 1 ∧
      ‖T (e (A + Qm + B) (-t)) Ω - c • Ω‖ ≤ t * κ ∧
      ‖T (e (A' + Qm + B') (-t)) Ω - c • Ω‖ ≤ t * (κ + ε) + 2 * ν) :
    ‖⟪Ω, T (e A' s * e A (-s)) Ω⟫_ℂ -
      Complex.exp (s * ⟪Ω, T (A' - A) Ω⟫_ℂ * Complex.I)‖ ≤ twistError s δ σ ε ν κ ζ := by
  let χ (t : ℝ) := ⟪Ω, T (e A' t * 1 * e A (-t)) Ω⟫_ℂ
  let χ' (t : ℝ) := Complex.I * ⟪Ω, T (e A' t * (A' - A) * e A (-t)) Ω⟫_ℂ
  let d := (⟪Ω, T (A' - A) Ω⟫_ℂ).re
  have hd : (d : ℂ) = ⟪Ω, T (A' - A) Ω⟫_ℂ :=
    (isSymmetric_toEuclideanLin_iff.mpr (hAH'.sub hAH)).coe_re_inner_self_apply Ω
  have h0 : χ 0 = 1 := by simp [χ, hermitianUnitaryPath_zero, hΩ]
  have h1 (t : ℝ) (ht : t ∈ Set.Icc 0 s) :
      ‖χ' t - Complex.I * d * χ t‖ ≤
        δ * ζ + min (2 * δ * (t * κ + (t * (κ + ε) + 2 * ν)))
          (σ * (t * κ + (t * (κ + ε) + 2 * ν)) + 2 * δ * (t * κ) * (t * (κ + ε) + 2 * ν)) := by
    obtain ⟨c, hc, h, h'⟩ := hp t ht
    unfold χ' χ
    rw [hd, mul_assoc Complex.I, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
    exact twist_residual hΩ hcomm hm₁ hm₂ hA hA' hB hB' hAH hAH' hQ hBH hBH' hζ hclus
      hδ hσ hc h h'
  have hχ : ∀ t, HasDerivAt χ (χ' t) t := by
    simpa only [χ, χ', mul_one, one_mul] using hasDerivAt_inner_mul_path Ω 1 A A'
  have hh (p q r : ℝ) := Complex.norm_sub_exp_le_of_quadratic (a := d) (p := p) (q := q)
    (r := r) (χ' := χ') h0 hχ hs
  rw [← hd, ← mul_one (e A' s), twistError]
  dsimp only
  rw [← min_add_add_left]
  refine le_min ?_ ?_
  · refine le_trans (hh (δ * ζ + 4 * δ * ν) (2 * δ * (2 * κ + ε)) 0
      (fun t ht ↦ (h1 t ht).trans ?_)) (le_of_eq (by ring))
    exact (add_le_add le_rfl (min_le_left _ _)).trans_eq (by ring)
  · refine le_trans (hh (δ * ζ + 2 * σ * ν) (σ * (2 * κ + ε) + 4 * δ * κ * ν)
      (2 * δ * κ * (κ + ε)) (fun t ht ↦ (h1 t ht).trans ?_)) (le_of_eq (by ring))
    exact (add_le_add le_rfl (min_le_right _ _)).trans_eq (by ring)

end Matrix
