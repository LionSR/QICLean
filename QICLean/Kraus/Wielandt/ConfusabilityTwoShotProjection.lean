/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityOutputSupportCompression
public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
import QICLean.Kraus.Wielandt.ConfusabilityBilinearFlag
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Algebra.Matrix.RankOneFactorization
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityGrassmannSlice
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotSlice

/-!
# Two-shot codimension-31 upgrades (\(D \le 15\) and general \(D\)) and \(D = 8\) projection locks

Develops **Engine H** (without trace preservation) for a positivity-improving Kraus family \(K\):
1. \(\dim_{\mathbb{C}} W_P \le 24\) (rank-\(7\)) and two-shot codimension-\(31\) closure for
   \(D \le 15\) and arbitrary \(D\) when \(S_1(K)\) avoids rank \(\le D - 7\).
2. At \(D = 8\) two-shot: \(31 \le \dim W_X, \dim W_Y \le 33\), \(\operatorname{rank}(P' C) \ge 3\)
   when \(K_{P'} \neq \{0\}\), \(r - 12 \le \dim K_{P'}\), the \(r \ge 16\) lock
   \(\dim K_{P'} = \dim K_{1 - P'} = 4\), closures for \(1 \le \dim K_{Q'} \le 2\) (all \(r\)) and
   \(\le 3\) (\(r \ge 16\)), and \(\dim(R_F W_X Q_F) \le 12\) when \(\dim K_F \ge 4\).

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder BigOperators
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Mat8" => Matrix (Fin 8) (Fin 8) ℂ

/-! ### Two-shot support and kernel preliminaries -/

private lemma hasKShotZeroErrorBit_two_of_ortho_tp {ι : Type*} [Fintype ι]
    (K : ι → Mat) {X Y : Mat} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K, (Yᴴ * A * X * Bᵀ).trace = 0) :
    HasKShotZeroErrorBit 2 (mapLM K) := by
  rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
  refine ⟨fun x ↦ Y (x 0) (x 1), fun x ↦ X (x 0) (x 1),
    fun h0 ↦ hYne (by ext a b; exact congrFun h0 ![a, b]),
    fun h0 ↦ hXne (by ext a b; exact congrFun h0 ![a, b]), fun M hM ↦ ?_⟩
  rw [show M = ![M 0, M 1] by ext j; fin_cases j <;> rfl]
  exact (twoShot_trace_eq (fun x ↦ Y (x 0) (x 1)) (fun x ↦ X (x 0) (x 1)) (M 0) (M 1)).symm.trans
    (horth (M 0) (hM 0) (M 1) (hM 1))

private lemma isUnit_of_rank_eq_dim {X : Mat} (hXD : X.rank = D) : IsUnit X :=
  (isUnit_iff_rank_eq_card X).2 (by rwa [Fintype.card_fin])

/-! ### Two-shot codimension-31 upgrades (\(D \le 15\) and arbitrary \(D\)) -/

private lemma not_hasKShotZeroErrorBit_two_of_codim_le_thirtyOne_of_rank7_sel {ι : Type*}
    [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 31)
    (hsel : ∀ P : Mat, Pᴴ = P → P * P = P → P.rank = 7 →
      ∃ B ∈ wordSpan K 1, B * P ≠ 0 ∧ (B * P).rank ≤ 5) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  have hadd := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
  have hW31 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 31 := by omega
  have hcore : ∀ X Y : Mat, X ≠ 0 → Y ≠ 0 → X.rank ≤ Y.rank →
      (∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K, (Yᴴ * A * X * Bᵀ).trace = 0) →
      False := fun X Y hXne hYne hXY horth ↦ by
    obtain ⟨hX5, hY5, _, _, _, h48⟩ := rank_bounds_of_twoShot_ortho K hPI hXne hYne horth
    have hsum := twoShot_dim_sum_slices K horth; dsimp only at hsum
    have h1le : Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ Mat) ≤ 31 :=
      (Submodule.finrank_mono inf_le_left).trans hW31
    have h2le : Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤ 31 :=
      (Submodule.finrank_mono inf_le_left).trans hW31
    have hXle7 : X.rank ≤ 7 := by by_contra h; nlinarith only [hXY, hsum, h1le, h2le, h]
    have hnot56 : ¬ X.rank ≤ 6 := fun hX6 ↦ by
      have hg1 := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq K hPI Xᵀ Yᵀ
      have hg2 := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq K hPI X Y
      dsimp only at hg1 hg2; rw [rank_transpose] at hg1
      have := Nat.pow_le_pow_left (show X.rank - 2 ≤ 4 by omega) 2; omega
    have hX7 : X.rank = 7 := by omega
    have hslice : ∀ A B : Mat, A.rank = 7 →
        (B.rank = 7 → Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal
          (confusabilitySpan K) ⊓ LinearMap.range (rectTwoSidedMul A Bᴴ) : Submodule ℂ Mat) ≤ 24) ∧
        2 * Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
          LinearMap.range (rectTwoSidedMul A Bᴴ) : Submodule ℂ Mat) ≤ 55 := fun A B hA7 ↦ by
      obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
        exists_orthProj_onto_submodule (LinearMap.range A.mulVecLin)
      have hP7 := hPrank.trans ((Matrix.finrank_range_mulVecLin A).trans hA7)
      obtain ⟨C, hC, hCPne, hCPle⟩ := hsel P hPh hPidem hP7
      have hCPpos := one_le_rank_of_ne_zero hCPne
      refine ⟨fun hB7 ↦ ?_, ?_⟩
      · have hle := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI A B hC
        rw [hA7, hB7, rank_mul_eq_of_range_eq hPrange] at hle; omega
      · have hWP := finrank_projSupportedSubmodule_le_of_mem_wordSpan_one K hPI P hC
        rw [hP7] at hWP
        have hg := two_mul_finrank_inf_range_rectTwoSidedMul_le K A B hPh hPidem hPrange
        dsimp only at hg; omega
    have h1 := hslice Xᵀ Yᵀ (by rwa [rank_transpose]); have h2 := hslice X Y hX7
    by_cases hY7 : Y.rank = 7
    · have := h1.1 (by rwa [rank_transpose]); have := h2.1 hY7; rw [hX7, hY7] at hsum; omega
    · have := h1.2; have := h2.2; rw [hX7] at hsum; omega
  intro hbit; obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho K hbit
  rcases le_total X.rank Y.rank with hXY | hYX
  · exact hcore X Y hXne hYne hXY horth
  · exact hcore Y X hYne hXne hYX (twoShot_ortho_swap K horth)

/-- **Two-shot codimension-\(31\) closure for \(D \le 15\) (Engine H1, without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_le_fifteen_of_codim_le_thirtyOne (hD : D ≤ 15)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 31) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) :=
  not_hasKShotZeroErrorBit_two_of_codim_le_thirtyOne_of_rank7_sel K hPI hcodim fun P _ _ hP7 ↦
    exists_mem_wordSpan_one_mul_proj_rank_le K hPI (P := P) (r := 5)
      (by have : 7 ≤ D := hP7 ▸ rank_le_height P; omega) (by rw [hP7]; omega)

/-- **Arbitrary-\(D\) two-shot codimension-\(31\) closure avoiding rank \(\le D - 7\) (Engine H2,
without trace preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_codim_le_thirtyOne_of_rank_gt_sub_seven
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hno : ∀ A ∈ wordSpan K 1, A ≠ 0 → D - 7 < A.rank)
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 31) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) :=
  not_hasKShotZeroErrorBit_two_of_codim_le_thirtyOne_of_rank7_sel K hPI hcodim
    fun P _ hPidem hP7 ↦ by
      have h7D : 7 ≤ D := hP7 ▸ rank_le_height P
      let g := (LinearMap.mulRight ℂ P).domRestrict (wordSpan K 1)
      have hg_inj : Function.Injective g := (injective_iff_map_eq_zero _).mpr fun ⟨A, hA⟩ hAP ↦ by
        apply Subtype.ext; dsimp only; by_contra hAne
        have hle : A.rank ≤ D - 7 :=
          (congrArg Matrix.rank (by simp [mul_sub, show A * P = 0 from hAP]) :
            A.rank = (A * (1 - P)).rank).trans_le
            ((rank_mul_le_right A (1 - P)).trans_eq (by rw [rank_one_sub_idem hPidem, hP7]))
        have := hno A hA hAne; omega
      have hkr := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
      by_contra hall; push Not at hall
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat)) (B := P) (t := 5)
        (U := LinearMap.range g)
        (by rintro _ ⟨⟨A, _⟩, rfl⟩; exact ⟨A, by simp [g, rectTwoSidedMul]⟩)
        (by rintro _ ⟨⟨A, hA⟩, rfl⟩ hne; exact hall A hA hne)
      rw [LinearMap.finrank_range_of_inj hg_inj, Matrix.rank_one, Fintype.card_fin, hP7] at h
      change krausRank K ≤ _ at h; omega

/-! ### \(D = 8\) two-shot output-support bounds and left-projection rigidity -/

private lemma finrank_orth_twoCopyOutputSupport_le_thirtyThree_tp {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    {X Y : Mat8} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K, (Yᴴ * A * X * Bᵀ).trace = 0) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)) ≤ 33 := by
  have hbit := hasKShotZeroErrorBit_two_of_ortho_tp K hXne hYne horth
  obtain ⟨hX8, _⟩ := rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI hXne hYne horth
  obtain ⟨B, hB, hB4⟩ := exists_rank_four_mem_wordSpan_one_of_twoShot_eq_eight K hPI hbit
  have hWX3 := (twoCopyOutputSupport_properties_of_twoShot_ortho K hPI hXne hYne horth).2.2.2.1
  have h₁ := finrank_le_add_finrank_inf_ker_mulLeft K hPI
    ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)) (C := Bᵀ)
    (isUnit_of_rank_eq_dim hX8)
    (fun Z hZ A hA ↦ (mem_orth_twoCopyOutputSupport_iff K X Z).mp hZ A hA B hB)
  have h₂ := finrank_inf_ker_mulLeft_le_of_three_le_rank (P := 1) Bᵀ (fun Z _ ↦ one_mul Z) hWX3
  rw [mul_one, rank_one_mat] at h₂
  rw [rank_transpose, hB4] at h₁ h₂
  omega

/-- **Universal \(D = 8\) two-shot output-support dimension bounds (Engine H3, without trace
preservation).** -/
theorem finrank_orth_twoCopyOutputSupport_bounds_of_twoShot_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    {X Y : Mat8} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K, (Yᴴ * A * X * Bᵀ).trace = 0) :
    31 ≤ Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)) ∧
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)) ≤ 33 ∧
    31 ≤ Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K Y)) ∧
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K Y)) ≤
      33 := by
  have hX33 := finrank_orth_twoCopyOutputSupport_le_thirtyThree_tp K hPI hXne hYne horth
  have hY33 := finrank_orth_twoCopyOutputSupport_le_thirtyThree_tp K hPI hYne hXne
    (twoShot_ortho_swap K horth)
  have h64 := (twoCopyOutputSupport_properties_of_twoShot_ortho K hPI hXne hYne horth).2.2.1
  omega

/-- **No-rank-\(\le 2\) left-projection theorem at \(D = 8\) two-shot (Engine H4, without trace
preservation).** -/
theorem two_lt_rank_mul_wordSpan_one_of_twoShot_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K)) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {P' : Mat8} (hP'idem : P' * P' = P') (hP'4 : P'.rank = 4)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) ≠ ⊥)
    {C : Mat8} (hC : C ∈ wordSpan K 1) (hP'Cne : P' * C ≠ 0) : 2 < (P' * C).rank := by
  by_contra hle
  have hP'Cpos := one_le_rank_of_ne_zero hP'Cne
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho K hbit
  have hX := isUnit_of_rank_eq_dim
    (rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI hXne hYne horth).1
  have hWX31 :=
    (finrank_orth_twoCopyOutputSupport_bounds_of_twoShot_eq_eight K hPI hXne hYne horth).1
  have hWX3 := (twoCopyOutputSupport_properties_of_twoShot_ortho K hPI hXne hYne horth).2.2.2.1
  obtain ⟨B, ⟨hB, hP'B⟩, hBne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  have hBP' : Bᵀ * P'ᵀ = 0 := by
    rw [← transpose_mul, show P' * B = 0 from hP'B, transpose_zero]
  have hB4 : B.rank = 4 := by
    have h₁ := four_le_rank_of_mem_wordSpan_one_of_twoShot (le_refl 8) K hPI hbit B hB hBne
    have h₂ := rank_mul_add_rank_le_of_mul_eq_zero (P := 1) (one_mul P'ᵀ) hBP'
    rw [mul_one, rank_one_mat, rank_transpose, rank_transpose] at h₂
    omega
  have hrange : LinearMap.range P'ᵀ.mulVecLin = LinearMap.ker Bᵀ.mulVecLin :=
    range_eq_ker_of_mul_eq_zero hBP' (by rw [rank_transpose, rank_transpose]; omega)
  have hP'tidem : P'ᵀ * P'ᵀ = P'ᵀ := by rw [← transpose_mul, hP'idem]
  set WX := (Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)
  have h₁ := finrank_le_add_finrank_inf_ker_mulLeft K hPI WX (C := Bᵀ) hX
    fun Z hZ A hA ↦ (mem_orth_twoCopyOutputSupport_iff K X Z).1 hZ A hA B hB
  set W₁ := WX ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Bᵀ)
  have hW₁ : ∀ Z ∈ W₁, P'ᵀ * Z = Z := fun Z hZ ↦
    proj_mul_eq_self_of_range_eq_ker hP'tidem hrange hZ.2
  have h₂ := finrank_le_add_finrank_inf_ker_mulLeft K hPI W₁ (C := (P' * C)ᵀ) hX
    fun Z hZ A hA ↦ by
      rw [transpose_mul, trace_mul_comm, mul_assoc (A * X), mul_assoc Cᵀ, hW₁ Z hZ, ← mul_assoc,
        trace_mul_comm]
      exact (mem_orth_twoCopyOutputSupport_iff K X Z).1 hZ.1 A hA C hC
  have h₃ := finrank_inf_ker_mulLeft_le_of_three_le_rank (S := W₁) (P' * C)ᵀ hW₁
    fun Z hZ ↦ hWX3 Z hZ.1
  rw [transpose_mul, mul_assoc, hP'tidem, ← transpose_mul, rank_transpose, rank_transpose,
    hP'4] at h₃
  rw [rank_transpose, hB4] at h₁
  rw [rank_transpose] at h₂
  omega

/-- **Left-kernel lower bound \(r - 12 \le \dim K_{P'}\) at \(D = 8\) two-shot (Engine H5,
without trace preservation).** -/
theorem sub_twelve_le_finrank_leftKernel_of_twoShot_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K)) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {P' : Mat8} (hP'idem : P' * P' = P') (hP'4 : P'.rank = 4)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) ≠ ⊥) :
    krausRank K - 12 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) := by
  have hrn := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulLeft ℂ P')
  have hran_le : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulLeft ℂ P')) ≤ 12 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P') (B := (1 : Mat8)) (t := 2)
      (U := (wordSpan K 1).map (LinearMap.mulLeft ℂ P'))
      (by rintro _ ⟨C, _, rfl⟩; exact ⟨C, by simp [rectTwoSidedMul]⟩)
      (by rintro _ ⟨C, hC, rfl⟩ hne; exact two_lt_rank_mul_wordSpan_one_of_twoShot_eq_eight
            K hPI hbit hP'idem hP'4 hKne hC hne)
    rw [hP'4, Matrix.rank_one, Fintype.card_fin] at h; omega
  change Module.finrank ℂ _ + _ = krausRank K at hrn; omega

/-- **Range/complement left-kernel lock at \(D = 8, r \ge 16\) two-shot (Engine H6, without trace
preservation).** -/
theorem finrank_rangeKernel_eq_four_of_twoShot_eq_eight_of_sixteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {B P' : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8)
        = 4 ∧
      Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) : Submodule ℂ Mat8) = 4 := by
  have hP'4 : P'.rank = 4 := by
    rwa [← Matrix.finrank_range_mulVecLin P', hP'range, Matrix.finrank_range_mulVecLin B]
  have hQ'h : (1 - P')ᴴ = 1 - P' := by simp [hP'h]
  have hQ'idem : (1 - P') * (1 - P') = 1 - P' := by simp [mul_sub, sub_mul, hP'idem]
  have hQ'4 : (1 - P').rank = 4 := by rw [rank_one_sub_idem hP'idem, hP'4]
  have hP'B : P' * B = B := proj_mul_eq_self_of_range_eq hP'idem hP'range
  have hKQ'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) :
      Submodule ℂ Mat8) ≠ ⊥ := fun h0 ↦ (fun hB0 ↦ by rw [hB0, rank_zero] at hB4; omega)
    ((Submodule.mem_bot ℂ).mp (h0 ▸ show B ∈ wordSpan K 1 ⊓
      LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) from ⟨hB, by simp [sub_mul, hP'B]⟩))
  have hKQ'_ge := sub_twelve_le_finrank_leftKernel_of_twoShot_eq_eight
    K hPI hbit hQ'idem hQ'4 hKQ'ne
  have hKQ'_le := finrank_leftKernel_le_four_of_twoShot_eq_eight K hPI hbit hQ'h hQ'idem hQ'4
  have hKP'_le := finrank_leftKernel_le_four_of_twoShot_eq_eight K hPI hbit hP'h hP'idem hP'4
  have hker_eq := ker_mulLeft_conjTranspose_eq_of_range_eq hP'h hP'range
  have hKP'_ge : 4 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) := by
    by_contra hlt
    exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_leftKernel_le_three
      K hPI hr hB hB4 (by rw [hker_eq]; omega) hbit
  omega

/-- **Unconditional \(D = 8\) two-shot closure for \(1 \le \dim K_{Q'} \le 2\) (without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_pos_leftKernel_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    {Q' : Mat8} (hQ'idem : Q' * Q' = Q') (hQ'4 : Q'.rank = 4)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat8) ≠ ⊥)
    (hK2 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat8) ≤ 2) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  have := sub_twelve_le_finrank_leftKernel_of_twoShot_eq_eight K hPI hbit hQ'idem hQ'4 hKne
  have := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI; omega

/-- **\(D = 8, r \ge 16\) two-shot closure for \(1 \le \dim K_{Q'} \le 3\) (without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_pos_leftKernel_le_three
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K)
    {Q' : Mat8} (hQ'idem : Q' * Q' = Q') (hQ'4 : Q'.rank = 4)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat8) ≠ ⊥)
    (hK3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat8) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  have := sub_twelve_le_finrank_leftKernel_of_twoShot_eq_eight K hPI hbit hQ'idem hQ'4 hKne
  omega

/-! ### Bilinear output-compression ceiling at \(\dim_{\mathbb{C}} K_F \ge 4\) -/

/-- **Bilinear output-compression ceiling at \(D = 8\) for \(\dim K_F \ge 4\) (Engine H7, without
trace preservation).** -/
theorem finrank_outputCompression_le_twelve_of_four_le_leftKernel {ι : Type*}
    (K : ι → Mat8) {X P : Mat8} (hX8 : X.rank = 8)
    (hno3 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 4 ≤ A.rank)
    (hPh : Pᴴ = P) (hPidem : P * P = P) (hP4 : P.rank = 4)
    (hKF4 : 4 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P) : Submodule ℂ Mat8)) :
    Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)).map
        (rectTwoSidedMul (1 - P)ᵀ (1 - P))) ≤ 12 := by
  have hQ4 : (1 - P).rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  have h := finrank_outputCompression_add_lt K (isUnit_of_rank_eq_dim hX8) hPh hPidem
    (fun A hA _ hAne ↦ hQ4.trans_le (hno3 A hA hAne)) (s := 2) (by omega) (by omega) (by omega)
  rw [hQ4] at h
  omega

end Kraus

end
