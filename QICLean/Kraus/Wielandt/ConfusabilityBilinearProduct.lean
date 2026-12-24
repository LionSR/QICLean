/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
import QICLean.Kraus.Wielandt.ConfusabilityKernelCompression
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilitySharpBounds

/-!
# Codimension bounds at \(D = 6, r \ge 14\) and \(D = 5, r \ge 12\)

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file couples the kernel-block
compression with the two-drop bound `Kraus.finrank_mulSpan_ge_of_two_drops` for spans of products:

1. **The case \(D = 6, \operatorname{krausRank}(K) \ge 14\):**
   \(\dim_{\mathbb{C}} S(K)^\perp \le 8\) if every nonzero matrix in \(S_1(K)\) has rank at least
   \(3\) and \(S(K)^\perp\) contains a rank-\(3\) matrix, and
   \(\dim_{\mathbb{C}} S(K)^\perp \le 10\) in every case.
2. **The case \(D = 5, \operatorname{krausRank}(K) \ge 12\):**
   \(\dim_{\mathbb{C}} S(K)^\perp \le 4\).

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* In `Kraus`:
`finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_fourteen_le_krausRank_of_rank_ge_three`
  (rank-\(\ge 3\) Kraus branch),
  `Kraus.finrank_orthogonal_confusabilitySpan_le_ten_of_eq_six_of_fourteen_le_krausRank`.
* `Kraus.finrank_orthogonal_confusabilitySpan_le_four_of_eq_five_of_twelve_le_krausRank`.

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Local helpers -/

private lemma finrank_ker_mulRight_proj_ge_and_orth_eq {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {B Z₀ P : Mat} (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K))
    (hBZ₀ : B * Z₀ = 0) (hPh : Pᴴ = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hZ₀P : Z₀.rank = P.rank) :
    krausRank K - (D - 1) * (Z₀.rank - 1) ≤
      Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) ∧
    Module.finrank ℂ
        ((Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K) ⊓
          LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) +
      krausRank K =
    D * P.rank + Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) := by
  refine ⟨?_, ?_⟩
  · rw [← ker_mulRight_eq_of_range_eq
      (range_eq_of_range_eq_ker_of_rank_le hPrange hBZ₀ hZ₀P.ge)]
    exact finrank_ker_mulRight_wordSpan_one_ge K hPI hZ₀
  · have hident := finrank_orth_conjKrausSpan_inf_range_mulRight_eq K P
    rw [hPh] at hident
    have hrnP : _ = krausRank K := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ P)
    omega

/-! ### Complete \(D = 6, r \ge 14\) zero-error closure -/

/-- **Codimension at most \(8\) at \(D = 6\) when \(\operatorname{krausRank}(K) \ge 14\),
\(S_1(K)\) avoids rank \(\le 2\), and \(S(K)^\perp\) contains a rank-three element (without trace
preservation).** -/
theorem
  finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_fourteen_le_krausRank_of_rank_ge_three
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 14 ≤ krausRank K)
    (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank)
    {Z₀ : Matrix (Fin 6) (Fin 6) ℂ}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 8 := by
  obtain ⟨B, hB, hBne, hBZ₀, hBle⟩ :=
    exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀ hZ₀3
  have hB3 : B.rank = 3 := by have := hno2 B hB hBne; omega
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  have hP3 : P.rank = 3 := by
    have hrn := Matrix.rank_add_finrank_ker B
    omega
  set Q : Matrix (Fin 6) (Fin 6) ℂ := 1 - P
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
  set KP : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ) :=
    wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  obtain ⟨hKP_ge, hVeq⟩ := finrank_ker_mulRight_proj_ge_and_orth_eq K hPI hZ₀ hBZ₀ hPh hPrange
    (by omega)
  rw [hZ₀3] at hKP_ge; rw [hP3] at hVeq
  change _ ≤ Module.finrank ℂ KP at hKP_ge
  change _ + _ = _ + Module.finrank ℂ KP at hVeq
  have hKP_le4 : Module.finrank ℂ KP ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (B := Q) (t := 2) (U := KP)
      (fun A hA ↦ ⟨A, by
        change 1 * A * (1 - P) = A; simp [Matrix.mul_sub, show A * P = 0 from hA.2]⟩)
      (fun A hA hne ↦ by have := hno2 A hA.1 hne; omega)
    rw [rank_one_mat, hQ3] at h; omega
  have hKP4 : Module.finrank ℂ KP = 4 := by omega
  have hr14 : krausRank K = 14 := by omega
  have hV8 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) = 8 := by omega
  have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = Q.rank := fun A hA hAP hAne ↦ by
    have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, hAP]
    have hAle : A.rank ≤ Q.rank := hAQ ▸ Matrix.rank_mul_le_right A Q
    have hAge := hno2 A hA hAne; omega
  have hq4 := finrank_range_projCompress_le K hPh hPidem hKPrank
    (show 6 < 2 * Module.finrank ℂ KP by omega)
  rw [show (1 - P).rank = 3 from hQ3] at hq4
  obtain ⟨hdimW, hU'_le, hU'_rank, _, _, hKB_le, hprod_mem⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set U' : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ) :=
    (W ⊓ LinearMap.ker (rectTwoSidedMul Q Q)).map (LinearMap.mulLeft ℂ Q)
  have hU'_le2 : Module.finrank ℂ U' ≤ 2 := by
    by_contra hlt
    have hProd := finrank_mulSpan_ge_of_two_drops hPh hPidem
      (Q := Q) (by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPidem]) (KP := KP) (U := U') (by omega)
      (fun A hA hAne ↦ inj_on_range_of_mul_proj_zero_rank hA.2 (hKPrank A hA.1 hA.2 hAne))
      hU'_le hU'_rank (by omega) (by rw [hP3, hQ3]; omega)
    have hle_V : Submodule.span ℂ {X : Matrix (Fin 6) (Fin 6) ℂ | ∃ A ∈ KP, ∃ M ∈ U', X = A * M} ≤
        ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
          LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) := by
      rw [Submodule.span_le]; rintro _ ⟨A, hA, M, hM, rfl⟩; exact hprod_mem A hA.1 hA.2 M hM
    have hle8 := (Submodule.finrank_mono hle_V).trans_eq hV8
    omega
  have hKB2 := hKB_le (by omega)
  omega

/-- **Codimension at most \(10\) at \(D = 6\) for all \(\operatorname{krausRank}(K) \ge 14\)
(without trace preservation).** -/
theorem finrank_orthogonal_confusabilitySpan_le_ten_of_eq_six_of_fourteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 14 ≤ krausRank K) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 10 := by
  have hbranch2 : ∀ {B}, B ∈ wordSpan K 1 → B.rank = 2 →
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 10 :=
   fun {_} hB hB2 ↦
   finrank_orthogonal_confusabilitySpan_le_ten_of_eq_six_of_rank_eq_two_of_fourteen_le_krausRank
     K hPI hr hB hB2
  have hbranch3 : (∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank) →
      ∀ {Z}, Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) → Z.rank = 3 →
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 8 :=
   fun hno2 {_} hZ hZ3 ↦
   finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_fourteen_le_krausRank_of_rank_ge_three
     K hPI hr hno2 hZ hZ3
  by_cases h1 : ∃ A ∈ wordSpan K 1, A.rank = 1
  · obtain ⟨A, hA, hA1⟩ := h1
    exact (finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_exists_rank_one
      K hPI hA hA1).trans (by omega)
  · push Not at h1
    by_cases h2 : ∃ B ∈ wordSpan K 1, B.rank = 2
    · obtain ⟨B, hB, hB2⟩ := h2
      exact hbranch2 hB hB2
    · push Not at h2
      have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
        have hpos := one_le_rank_of_ne_zero hAne
        have hn1 := h1 A hA; have hn2 := h2 A hA; omega
      by_cases hex3 :
          ∃ Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K), Z.rank = 3
      · obtain ⟨Z, hZ, hZ3⟩ := hex3
        exact (hbranch3 hno2 hZ hZ3).trans (by omega)
      · push Not at hex3
        have hle := finrank_le_mul_sub_of_forall_rank_gt (m := 6) (n := 6) (r := 3)
          ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) fun Z hZ hZne ↦ by
            have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
              ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
            have hne := hex3 Z hZ; omega
        omega

/-! ### Sharpened \(D = 5, r \ge 12\) bound -/

/-- **Codimension at most \(4\) at \(D = 5\) for \(\operatorname{krausRank}(K) \ge 12\) (without
trace preservation).** -/
theorem finrank_orthogonal_confusabilitySpan_le_four_of_eq_five_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 5) (Fin 5) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 12 ≤ krausRank K) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 5)).orthogonal (confusabilitySpan K)) ≤ 4 := by
  by_cases h1 : ∃ A ∈ wordSpan K 1, A.rank = 1
  · obtain ⟨A, hA, hA1⟩ := h1
    exact (finrank_orthogonal_confusabilitySpan_le_three_of_eq_five_of_exists_rank_one
      K hPI hA hA1).trans (by omega)
  · push Not at h1
    by_cases hex3 :
        ∃ Z ∈ (Matrix.traceBilinForm (Fin 5)).orthogonal (confusabilitySpan K), Z.rank = 3
    · obtain ⟨Z₀, hZ₀, hZ₀3⟩ := hex3
      obtain ⟨B, hB, hBne, hBZ₀, hBle⟩ :=
        exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀ hZ₀3
      have hBpos := one_le_rank_of_ne_zero hBne
      have hB2 : B.rank = 2 := by have := h1 B hB; omega
      obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
        exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
      have hP3 : P.rank = 3 := by
        have hrn := Matrix.rank_add_finrank_ker B
        omega
      set Q : Matrix (Fin 5) (Fin 5) ℂ := 1 - P
      have hQ2 : Q.rank = 2 := by rw [rank_one_sub_idem hPidem, hP3]
      set KP : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) :=
        wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
      obtain ⟨hKP_ge, hVeq⟩ := finrank_ker_mulRight_proj_ge_and_orth_eq K hPI hZ₀ hBZ₀ hPh hPrange
        (by omega)
      rw [hZ₀3] at hKP_ge; rw [hP3] at hVeq
      change _ ≤ Module.finrank ℂ KP at hKP_ge
      change _ + _ = _ + Module.finrank ℂ KP at hVeq
      have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = Q.rank :=
        fun A hA hAP hAne ↦ by
          have hApos := one_le_rank_of_ne_zero hAne
          have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, hAP]
          have hAle : A.rank ≤ Q.rank := hAQ ▸ Matrix.rank_mul_le_right A Q
          have hn1 := h1 A hA; omega
      have hKP_le4 : Module.finrank ℂ KP ≤ 4 := by
        have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
          (A := (1 : Matrix (Fin 5) (Fin 5) ℂ)) (B := Q) (t := 1) (U := KP)
          (fun A hA ↦ ⟨A, by
        change 1 * A * (1 - P) = A; simp [Matrix.mul_sub, show A * P = 0 from hA.2]⟩)
          (fun A hA hne ↦ by have := hKPrank A hA.1 hA.2 hne; omega)
        rw [rank_one_mat, hQ2] at h; omega
      have hKP4 : Module.finrank ℂ KP = 4 := by omega
      have hr12 : krausRank K = 12 := by omega
      have hV7 : Module.finrank ℂ
          ((Matrix.traceBilinForm (Fin 5)).orthogonal (conjKrausSpan K) ⊓
            LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) = 7 := by omega
      have hq1 := finrank_range_projCompress_le K hPh hPidem hKPrank
        (show 5 < 2 * Module.finrank ℂ KP by omega)
      rw [show (1 - P).rank = 2 from hQ2] at hq1
      obtain ⟨hdimW, hU'_le, hU'_rank, _, _, hKB_le, hprod_mem⟩ :=
        finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
      set W := (Matrix.traceBilinForm (Fin 5)).orthogonal (confusabilitySpan K)
      set U' : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) :=
        (W ⊓ LinearMap.ker (rectTwoSidedMul Q Q)).map (LinearMap.mulLeft ℂ Q)
      have hU'_le1 : Module.finrank ℂ U' ≤ 1 := by
        by_contra hlt
        have hProd := finrank_mulSpan_ge_of_two_drops hPh hPidem
          (Q := Q) (by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPidem]) (KP := KP) (U := U')
          (by omega)
          (fun A hA hAne ↦ inj_on_range_of_mul_proj_zero_rank hA.2 (hKPrank A hA.1 hA.2 hAne))
          hU'_le hU'_rank (by omega) (by rw [hP3, hQ2]; omega)
        have hle_V : Submodule.span ℂ
            {X : Matrix (Fin 5) (Fin 5) ℂ | ∃ A ∈ KP, ∃ M ∈ U', X = A * M} ≤
            ((Matrix.traceBilinForm (Fin 5)).orthogonal (conjKrausSpan K) ⊓
              LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) := by
          rw [Submodule.span_le]; rintro _ ⟨A, hA, M, hM, rfl⟩; exact hprod_mem A hA.1 hA.2 M hM
        have hle7 := (Submodule.finrank_mono hle_V).trans_eq hV7
        omega
      have hKB1 := hKB_le (by omega)
      omega
    · push Not at hex3
      have hle := finrank_le_mul_sub_of_forall_rank_gt (m := 5) (n := 5) (r := 3)
        ((Matrix.traceBilinForm (Fin 5)).orthogonal (confusabilitySpan K)) fun Z hZ hZne ↦ by
          have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
            ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
          have hne := hex3 Z hZ; omega
      omega

end Kraus

end
