/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
import QICLean.Kraus.Wielandt.ConfusabilityFullSpanProduct
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Algebra.Matrix.RankOneFactorization
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityBilinearFlag
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityDualCompression
import QICLean.Kraus.Wielandt.ConfusabilityFullRankForcing
import QICLean.Kraus.Wielandt.ConfusabilityGramCompression
import QICLean.Kraus.Wielandt.ConfusabilityKernelCompression
import QICLean.Kraus.Wielandt.ConfusabilitySharpBounds
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotSlice

/-!
# \(D = 6, r \ge 12\) codimension collapse, left-kernel forcing, and exact structural lock

Advances the trace-preservation-free \(D = 6\) zero-error theory from the Gram-span and
full-span bilinear bounds:
1. **Unconditional \(D = 6, r \ge 12\) codimension-\(12\) ceiling:** every positivity-improving
   Kraus family \(K\) on \(M_6(\mathbb{C})\) with \(\operatorname{krausRank}(K) \ge 12\)
   satisfies \(\dim_{\mathbb{C}} S(K)^\perp \le 12\) and \(\dim_{\mathbb{C}} S(K) \ge 24\).
2. **Regularized zero-error closure for \(\dim_{\mathbb{C}} S(K)^\perp \ge 12\) at
   \(D = 6, r \ge 12\):** eliminates the entire \(\dim_{\mathbb{C}} S(K)^\perp \ge 12\)
   regime under \(C_0(E_K) > 0\) (and for powers \(E_K^n\)).
3. **Rank-\(2\) left-projection forcing at \(D = 6\) (all Kraus ranks):** under a \(k\)-shot
   zero-error bit, any rank-\(3\) orthogonal projection \(P'\) with
   \(K_{1 - P'}^{\mathrm{left}} \neq \{0\}\) forces \(\operatorname{rank}(P' A) \ge 2\) for all
   \(A \in S_1(K)\) with \(P' A \neq 0\), giving
   \(\dim_{\mathbb{C}} K_{P'}^{\mathrm{left}} \ge \operatorname{krausRank}(K) - 10\) and
   eliminating \(\dim_{\mathbb{C}} K_{1 - P'}^{\mathrm{left}} = 1\) at \(r \ge 12\).
4. **Exact \(D = 6, r \ge 12\) structural lock:** under \(C_0(E_K) > 0\), every invariant is
   frozen to a unique integer: \(r = 12\), \(\dim_{\mathbb{C}} W = 11\),
   \(\dim_{\mathbb{C}} S(K) = 25\), \(\dim_{\mathbb{C}} K_P = 3\),
   \(\dim_{\mathbb{C}}(Q W Q) = 5\), \(\dim_{\mathbb{C}} U' = 3\),
   \(\dim_{\mathbb{C}} K_B = 3\), \(\dim_{\mathbb{C}}(B W) = 8\),
   \(W_0 = K_B \oplus K_B^\dagger\), and
   \(2 \le \dim_{\mathbb{C}} K_{P'}^{\mathrm{left}},
   \dim_{\mathbb{C}} K_{1 - P'}^{\mathrm{left}} \le 4\).

**Scope restriction (general dimension \(D \ge 6\)):** closes \(\dim_{\mathbb{C}} S(K^{[n]})^\perp
\ge 12\) and freezes all \(D = 6, r \ge 12\) invariants to exact integers; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Unconditional \(D = 6, r \ge 12\) codimension-\(12\) ceiling and closure -/

/-- **Unconditional \(D = 6, r \ge 12\) codimension-\(12\) ceiling (without trace preservation).**
For every positivity-improving finite Kraus family \(K\) on \(M_6(\mathbb{C})\) with
\(\operatorname{krausRank}(K) \ge 12\), \(\dim_{\mathbb{C}} S(K)^\perp \le 12\). -/
theorem finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 12 := by
  by_cases hr13 : 13 ≤ krausRank K
  · exact (finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_thirteen_le_krausRank
      K hPI hr13).trans (by omega)
  · have hr12 : krausRank K = 12 := by omega
    by_cases hle2 : ∃ A ∈ wordSpan K 1, A ≠ 0 ∧ A.rank ≤ 2
    · obtain ⟨A, hA, hAne, hA2⟩ := hle2
      exact (finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
        K hPI hA hAne hA2).trans (by omega)
    · push Not at hle2
      have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
        have := hle2 A hA hAne; omega
      set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
      by_cases hex3 : ∃ Z₀ ∈ W, Z₀.rank = 3
      · obtain ⟨Z₀, hZ₀, hZ₀3⟩ := hex3
        obtain ⟨B, hB, hBne, hBZ₀, hBle⟩ :=
          exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀ hZ₀3
        have hB3 : B.rank = 3 := by have := hno2 B hB hBne; omega
        obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
          exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
        have hP3 : P.rank = 3 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
          rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn
          omega
        obtain ⟨P₂, hP₂h, hP₂idem, hP₂rank, hP₂range⟩ :=
          exists_orthProj_onto_submodule (LinearMap.range Z₀ᴴ.mulVecLin)
        have hP₂3 : P₂.rank = 3 := by
          rw [hP₂rank, Matrix.finrank_range_mulVecLin, rank_conjTranspose, hZ₀3]
        set KP : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
        set KP₂ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P₂)
        by_cases hKP4 : 4 ≤ Module.finrank ℂ KP
        · exact finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_four_le_rightKernel
            K hPI hPh hPidem hP3 hKP4
        · by_cases hKP₂4 : 4 ≤ Module.finrank ℂ KP₂
          · exact finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_four_le_rightKernel
              K hPI hP₂h hP₂idem hP₂3 hKP₂4
          · have hZ₀hP : Z₀ᴴ * P = Z₀ᴴ := by
              simpa only [conjTranspose_mul, hPh] using congrArg conjTranspose
                (proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
                  rw [hPrange]; change B *ᵥ Z₀.col j = 0
                  rw [← mulVec_single_one Z₀ j, mulVec_mulVec, hBZ₀, zero_mulVec])
            have hgrn := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ Z₀ᴴ)
            have hran_le : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ)) ≤
                Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
                  LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) :=
              Submodule.finrank_mono fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ ⟨mul_mem_orth_conjKrausSpan K hA
                (conjTranspose_mem_orthogonal_confusabilitySpan K hZ₀), A * Z₀ᴴ, by
                change (A * Z₀ᴴ) * P = A * Z₀ᴴ; rw [mul_assoc, hZ₀hP]⟩
            have hker_le : Module.finrank ℂ
                (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ Z₀ᴴ) : Submodule ℂ Mat6) ≤
                Module.finrank ℂ KP₂ :=
              Submodule.finrank_mono fun A ⟨hA, hAZ⟩ ↦ ⟨hA, by
                change A * P₂ = 0; ext i j
                obtain ⟨v, hv⟩ : P₂.col j ∈ LinearMap.range Z₀ᴴ.mulVecLin :=
                  hP₂range ▸ ⟨Pi.single j 1, by ext a; simp⟩
                exact congrFun (show A *ᵥ P₂.col j = 0 by
                  rw [← hv, mulVecLin_apply, mulVec_mulVec, show A * Z₀ᴴ = 0 from hAZ,
                    zero_mulVec]) i⟩
            have hident := finrank_orth_conjKrausSpan_inf_range_mulRight_eq K P
            rw [hPh, hP3] at hident
            have hrnP := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ P)
            change Module.finrank ℂ _ + Module.finrank ℂ _ = krausRank K at hgrn
            change Module.finrank ℂ _ + Module.finrank ℂ KP = krausRank K at hrnP
            have hKPeq3 : Module.finrank ℂ KP = 3 := by omega
            by_cases hQ5 : 5 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P)))
            · exact (finrank_offDiag_le_three_of_eq_six_of_five_le_projCompress
                K hPI hr hno2 hB hB3 hPh hPidem hPrange hKPeq3 hQ5).2.2.2.trans (by omega)
            · obtain ⟨hdimW, _, _, hU'_le4, _, hKB_le, _⟩ :=
                finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration
                  K hPI hB hPh hPidem hPrange
              change Module.finrank ℂ W =
                Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) + _ + _ at hdimW
              rw [hB3, hP3] at hU'_le4; have := hKB_le (by omega); omega
      · push Not at hex3
        have := finrank_le_mul_sub_of_forall_rank_gt (m := 6) (n := 6) (r := 3) W fun Z hZ hne ↦ by
          have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
            ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
          have := hex3 Z hZ; omega
        omega

/-- **Unconditional \(D = 6, r \ge 12\) confusability-span lower bound (without trace
preservation).** For every positivity-improving finite Kraus family \(K\) on \(M_6(\mathbb{C})\)
with \(\operatorname{krausRank}(K) \ge 12\), \(\dim_{\mathbb{C}} S(K) \ge 24\). -/
theorem twentyFour_le_finrank_confusabilitySpan_of_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) :
    24 ≤ Module.finrank ℂ (confusabilitySpan K) := by
  have h12 := finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_twelve_le_krausRank
    K hPI hr
  have := finrank_orthogonal_confusabilitySpan_add_finrank K; omega

/-- **Regularized zero-error closure for \(\dim_{\mathbb{C}} S(K)^\perp \ge 12\) at
\(D = 6, r \ge 12\) (without trace preservation).** If \(E_K\) is positivity-improving on
\(M_6(\mathbb{C})\), \(\operatorname{krausRank}(K) \ge 12\), and
\(\dim_{\mathbb{C}} S(K)^\perp \ge 12\), then \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_twelve_le_krausRank_of_twelve_le_codim
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K)
    (hW12 : 12 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := fun hcap ↦ by
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  have hex3 : ∃ Z₀ ∈ W, Z₀.rank = 3 := by
    by_contra hall; push Not at hall
    have := finrank_le_mul_sub_of_forall_rank_gt (m := 6) (n := 6) (r := 3) W fun Z hZ hne ↦ by
      have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
        ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
      have := hall Z hZ; omega
    omega
  obtain ⟨Z₀, hZ₀, hZ₀3⟩ := hex3
  obtain ⟨B, hB, hBne, hBZ₀, _⟩ :=
    exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀ hZ₀3
  obtain ⟨P, hPh, hPidem, _, hPrange⟩ := exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hst := struct_of_succShot_eq_six_of_twelve_le_krausRank K hPI hr hcap
    hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP'h hP'idem hP'range
  dsimp only at hst
  have h11 : Module.finrank ℂ W ≤ 11 :=
    (finrank_offDiag_le_three_of_eq_six_of_five_le_projCompress
      K hPI hr hst.2.1 hB hst.2.2.2.2.1 hPh hPidem hPrange hst.2.2.2.2.2.1
      hst.2.2.2.2.2.2.1).2.2.2
  omega

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_eq_six_of_twelve_le_krausRank_of_twelve_le_codim`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_twelve_le_krausRank_of_twelve_le_codim
    {ι : Type*} [Fintype ι] (K : ι → Mat6) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) (hr : 12 ≤ krausRank (block K n))
    (hW12 : 12 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan (block K n)))) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_twelve_le_krausRank_of_twelve_le_codim
    (block K n) hPI hr hW12

/-! ### Left-projection rank-\(2\) forcing and \(\dim K_{1 - P'}^{\mathrm{left}} = 1\) closure -/

/-- **Rank-\(2\) left-projection forcing at \(D = 6\) (all Kraus ranks, without trace
preservation).** If \(E_K\) is positivity-improving on \(M_6(\mathbb{C})\), admits a \(k\)-shot
zero-error bit, and \(P' \in M_6(\mathbb{C})\) is a rank-\(3\) orthogonal projection with
\(K_{1 - P'}^{\mathrm{left}} = \{B \in S_1(K) : (1 - P') B = 0\} \neq \{0\}\), then every
\(A \in S_1(K)\) with \(P' A \neq 0\) satisfies \(\operatorname{rank}(P' A) \ge 2\). -/
theorem two_le_rank_mul_wordSpan_one_of_hasKShot_eq_six {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {k : ℕ} (hbit : HasKShotZeroErrorBit k (mapLM K))
    {P' : Mat6} (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'3 : P'.rank = 3)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) : Submodule ℂ Mat6) ≠ ⊥)
    {A : Mat6} (hA : A ∈ wordSpan K 1) (hP'Ane : P' * A ≠ 0) :
    2 ≤ (P' * A).rank := by
  by_contra hle
  have hS := one_lt_rank_of_mem_confusabilitySpan_of_hasKShot_eq_six K hPI hbit
  have hpos := one_le_rank_of_ne_zero hP'Ane
  obtain ⟨u, w, hu, hw, hEq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one (P' * A) (by omega)
  have huP' : P' *ᵥ u = u := by
    have h1 : P' * vecMulVec u w = vecMulVec u w := by rw [← hEq, ← mul_assoc, hP'idem]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw; funext i
    have hent := congrFun (congrFun h1 i) j₀
    rw [mul_vecMulVec, vecMulVec_apply, vecMulVec_apply] at hent
    exact mul_right_cancel₀ hj₀ hent
  obtain ⟨B, ⟨hB, hQ'B⟩, hBne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  have hP'B : P' * B = B := by
    have h1 : (1 - P') * B = 0 := hQ'B
    rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
  have hBge3 : 3 ≤ B.rank := by
    by_contra h2
    exact not_hasKShotZeroErrorBit_of_eq_six_of_exists_rank_le_two K hPI hB hBne (by omega) k hbit
  have hran_le : LinearMap.range B.mulVecLin ≤ LinearMap.range P'.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨B *ᵥ v, by change P' *ᵥ (B *ᵥ v) = B *ᵥ v; rw [mulVec_mulVec, hP'B]⟩
  have hran_eq : LinearMap.range B.mulVecLin = LinearMap.range P'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hran_le
      (le_antisymm (Submodule.finrank_mono hran_le) (by
        rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
        omega))
  have hBhu_ne : Bᴴ *ᵥ u ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv⟩ : u ∈ LinearMap.range B.mulVecLin := hran_eq.symm ▸ ⟨u, huP'⟩
    have hdot : dotProduct (star u) u = 0 := calc
      dotProduct (star u) u = dotProduct (star (B *ᵥ v)) u := by rw [show B *ᵥ v = u from hv]
      _ = dotProduct (star v) (Bᴴ *ᵥ u) := by rw [star_mulVec, ← dotProduct_mulVec]
      _ = 0 := by rw [h0, dotProduct_zero]
    exact hu (eq_zero_of_dotProduct_star_self_zero hdot)
  have hBhP' : Bᴴ * P' = Bᴴ := by
    simpa only [conjTranspose_mul, hP'h] using congrArg conjTranspose hP'B
  have hBhA_eq : Bᴴ * A = vecMulVec (Bᴴ *ᵥ u) w := by
    calc Bᴴ * A = (Bᴴ * P') * A := by rw [hBhP']
      _ = Bᴴ * (P' * A) := by rw [mul_assoc]
      _ = Bᴴ * vecMulVec u w := by rw [hEq]
      _ = vecMulVec (Bᴴ *ᵥ u) w := mul_vecMulVec Bᴴ u w
  have hBhA_ne : Bᴴ * A ≠ 0 := fun h0 ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hBhu_ne
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
    have hent := congrFun (congrFun (hBhA_eq.symm.trans h0) i₀) j₀
    rw [vecMulVec_apply] at hent; exact mul_ne_zero hi₀ hj₀ hent
  have hgt1 := hS (Bᴴ * A) (conjTranspose_mul_mem_confusabilitySpan K hB hA) hBhA_ne
  have hle1 : (Bᴴ * A).rank ≤ 1 := hBhA_eq ▸ Matrix.rank_vecMulVec_le (Bᴴ *ᵥ u) w
  omega

/-- **Left-kernel dimension lower bound at \(D = 6\) (all Kraus ranks, without trace
preservation).** Under `HasKShotZeroErrorBit k (mapLM K)`, for any rank-\(3\) orthogonal
projection \(P' \in M_6(\mathbb{C})\) with \(K_{1 - P'}^{\mathrm{left}} \neq \{0\}\),
\(\operatorname{krausRank}(K) - 10 \le \dim_{\mathbb{C}} K_{P'}^{\mathrm{left}}\). -/
theorem sub_ten_le_finrank_leftKernel_of_hasKShot_eq_six {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {k : ℕ} (hbit : HasKShotZeroErrorBit k (mapLM K))
    {P' : Mat6} (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'3 : P'.rank = 3)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) : Submodule ℂ Mat6) ≠ ⊥) :
    krausRank K - 10 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) := by
  have hrn := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulLeft ℂ P')
  have hran_le : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulLeft ℂ P')) ≤ 10 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P') (B := (1 : Mat6)) (t := 1)
      (U := (wordSpan K 1).map (LinearMap.mulLeft ℂ P'))
      (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, by simp [rectTwoSidedMul]⟩)
      (by rintro _ ⟨A, hA, rfl⟩ hne
          change 1 < (P' * A).rank
          have := two_le_rank_mul_wordSpan_one_of_hasKShot_eq_six
            K hPI hbit hP'h hP'idem hP'3 hKne hA hne; omega)
    rw [hP'3, Matrix.rank_one, Fintype.card_fin] at h; omega
  change Module.finrank ℂ _ + _ = krausRank K at hrn; omega

/-- **\(D = 6, r \ge 12\) regularized closure for \(\dim K_{Q'}^{\mathrm{left}} = 1\) (without
trace preservation).** If \(E_K\) is positivity-improving on \(M_6(\mathbb{C})\) with
\(\operatorname{krausRank}(K) \ge 12\) and a rank-\(3\) orthogonal projection \(Q'\) satisfies
\(\dim_{\mathbb{C}} K_{Q'}^{\mathrm{left}} = 1\), then \(C_0(E_K) = 0\). -/
theorem
  not_hasRegularizedZeroErrorCapacity_of_eq_six_of_twelve_le_krausRank_of_pos_leftKernel_le_one
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K)
    {Q' : Mat6} (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat6) ≠ ⊥)
    (hKle1 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat6) ≤ 1) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := fun ⟨k, _, hbit⟩ ↦ by
  set P' : Mat6 := 1 - Q'
  have hP'h : P'ᴴ = P' := by simp [P', hQ'h]
  have hP'idem : P' * P' = P' := by simp [P', mul_sub, sub_mul, hQ'idem]
  have hP'3 : P'.rank = 3 := by rw [rank_one_sub_idem hQ'idem, hQ'3]
  have h1P' : 1 - P' = Q' := by simp [P']
  have hge2 := sub_ten_le_finrank_leftKernel_of_hasKShot_eq_six
    K hPI hbit hP'h hP'idem hP'3 (by rw [h1P']; exact hKne)
  have hKP'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≠ ⊥ :=
    fun h0 ↦ by rw [h0, finrank_bot] at hge2; omega
  have hge2' := sub_ten_le_finrank_leftKernel_of_hasKShot_eq_six
    K hPI hbit hQ'h hQ'idem hQ'3 hKP'ne
  omega

/-- Blocked-power form of the positive rank-\(3\) left-kernel closure at \(D = 6, r \ge 12\). -/
theorem
  not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_twelve_le_krausRank_of_pos_leftKernel_le_one
    {ι : Type*} [Fintype ι] (K : ι → Mat6) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) (hr : 12 ≤ krausRank (block K n))
    {Q' : Mat6} (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hKne : (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') :
      Submodule ℂ Mat6) ≠ ⊥)
    (hKle1 : Module.finrank ℂ (wordSpan (block K n) 1 ⊓
      LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat6) ≤ 1) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact
    not_hasRegularizedZeroErrorCapacity_of_eq_six_of_twelve_le_krausRank_of_pos_leftKernel_le_one
      (block K n) hPI hr hQ'h hQ'idem hQ'3 hKne hKle1

/-! ### Direct-sum splitting of the off-diagonal compression kernel and \(D = 6, r \ge 12\) lock -/

/-- **Direct-sum splitting of the off-diagonal compression kernel (without trace preservation).**
For any positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\), matrix \(B\), and
orthogonal projection \(P\) of rank at most \(3\) onto \(\ker B\), whenever
\(\dim_{\mathbb{C}} W = \dim_{\mathbb{C}}(Q W Q) + 2 \dim_{\mathbb{C}} K_B\) (with \(Q = 1 - P\)),
the compression kernel \(W_0 = \{Z \in W : Q Z Q = 0\}\) splits as the direct sum
\(W_0 = K_B \oplus K_{B^\dagger}\) with \(K_B \cap K_{B^\dagger} = \{0\}\). -/
theorem ker_projCompress_eq_sup_kerMulLeft_kerMulRight_of_rank_le_three
    {D : ℕ} {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) {B P : Matrix (Fin D) (Fin D) ℂ}
    (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank ≤ 3)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hdim :
      let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
      Module.finrank ℂ W =
        Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) +
          2 * Module.finrank ℂ
            (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) :
              Submodule ℂ (Matrix (Fin D) (Fin D) ℂ))) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let KB : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) :=
      W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let KBadj : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) :=
      W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
    W₀ = KB ⊔ KBadj ∧ KB ⊓ KBadj = ⊥ := by
  intro W W₀ KB KBadj
  change Module.finrank ℂ W =
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) + 2 * Module.finrank ℂ KB at hdim
  have hPZ_of_BZ : ∀ Z : Matrix (Fin D) (Fin D) ℂ, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0
      rw [← mulVec_single_one Z j, mulVec_mulVec, hBZ, zero_mulVec]
  have hKB_le : KB ≤ W₀ := fun Z ⟨hZW, hBZ⟩ ↦ by
    refine ⟨⟨Z, hZW⟩, ?_, rfl⟩
    change (1 - P) * Z * (1 - P) = 0
    rw [sub_mul, one_mul, hPZ_of_BZ Z hBZ, sub_self, zero_mul]
  have hKBadj_le : KBadj ≤ W₀ := fun Z ⟨hZW, hZBh⟩ ↦ by
    have hBZh : B * Zᴴ = 0 := by
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Bᴴ = 0 from hZBh)
    have hZP : Z * P = Z := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hPh] using
        congrArg conjTranspose (hPZ_of_BZ Zᴴ hBZh)
    refine ⟨⟨Z, hZW⟩, ?_, rfl⟩
    change (1 - P) * Z * (1 - P) = 0
    rw [mul_assoc, mul_sub, mul_one, hZP, sub_self, mul_zero]
  have hdisj : KB ⊓ KBadj = ⊥ := by
    rw [eq_bot_iff]; intro Z ⟨⟨hZW, hBZ⟩, ⟨_, hZBh⟩⟩
    have hPZ : P * Z = Z := hPZ_of_BZ Z hBZ
    have hBZh : B * Zᴴ = 0 := by
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Bᴴ = 0 from hZBh)
    have hZP : Z * P = Z := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hPh] using
        congrArg conjTranspose (hPZ_of_BZ Zᴴ hBZh)
    have hWP0 : projSupportedSubmodule W P = ⊥ := Submodule.finrank_eq_zero.mp
      (finrank_projSupportedSubmodule_eq_zero_of_rank_le_three K hPI hPh hP3)
    exact hWP0 ▸ (⟨hZW, hPZ, hZP⟩ : Z ∈ projSupportedSubmodule W P)
  have hKBadj_eq : Module.finrank ℂ KBadj = Module.finrank ℂ KB := finrank_eq_of_conjTranspose_iff
    (fun Z hZ ↦ ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZ.1, by
      change Zᴴ * Bᴴ = 0; rw [← conjTranspose_mul, show B * Z = 0 from hZ.2, conjTranspose_zero]⟩)
    (fun Z hZ ↦ ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZ.1, by
      change B * Zᴴ = 0
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Bᴴ = 0 from hZ.2)⟩)
  have hW₀_eq_dim : Module.finrank ℂ W₀ = 2 * Module.finrank ℂ KB := by
    have hrn :=
      LinearMap.finrank_range_add_finrank_ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)
    rw [show LinearMap.range ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W) =
          W.map (rectTwoSidedMul (1 - P) (1 - P)) by ext M; simp,
        ← Submodule.finrank_map_subtype_eq W] at hrn
    change Module.finrank ℂ _ + Module.finrank ℂ W₀ = Module.finrank ℂ W at hrn; omega
  have hW₀_eq : W₀ = KB ⊔ KBadj := (Submodule.eq_of_le_of_finrank_eq (sup_le hKB_le hKBadj_le) (by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq KB KBadj
    rw [hdisj, finrank_bot, add_zero] at hgr; omega)).symm
  exact ⟨hW₀_eq, hdisj⟩

/-- **Exact \(D = 6, r \ge 12\) structural lock (without trace preservation).** Under
\(C_0(E_K) > 0\) at \(D = 6, \operatorname{krausRank}(K) \ge 12\), all structural invariants
around any rank-\(3\) pair \((Z_0, B)\) with \(B Z_0 = 0\) and orthogonal projections
\(P\) onto \(\ker B\) and \(P'\) onto \(\operatorname{ran} B\) freeze to unique integers:
\(r = 12\), \(\dim W = 11\), \(\dim S(K) = 25\), \(\dim K_P = 3\),
\(\dim(Q W Q) = 5\), \(\dim U' = 3\), \(\dim K_B = 3\), \(\dim(B W) = 8\),
\(W_0 = K_B \oplus K_B^\dagger\), and \(2 \le \dim K_{P'}^{\mathrm{left}},
\dim K_{1 - P'}^{\mathrm{left}} \le 4\). -/
theorem exactStruct_of_succShot_eq_six_of_twelve_le_krausRank {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {Z₀ B P P' : Mat6}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) (hB : B ∈ wordSpan K 1) (hBne : B ≠ 0) (hBZ₀ : B * Z₀ = 0)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    let KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let KBadj : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
    krausRank K = 12 ∧ (∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank) ∧
    Module.finrank ℂ W = 11 ∧ Module.finrank ℂ (confusabilitySpan K) = 25 ∧
    B.rank = 3 ∧
    Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)
      = 3 ∧
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) = 5 ∧
    Module.finrank ℂ U' = 3 ∧
    Module.finrank ℂ KB = 3 ∧
    Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) = 8 ∧
    W₀ = KB ⊔ KBadj ∧ KB ⊓ KBadj = ⊥ ∧
    2 ≤ Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6)
      ∧ Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 4 ∧
    2 ≤ Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) : Submodule ℂ Mat6) ∧
    Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) : Submodule ℂ Mat6) ≤ 4 := by
  intro W W₀ U' KB KBadj
  obtain ⟨hr12, hno2, hW11, _, hB3, hKP3, hQ5, _, hU'3, _, _, _, hKP'2, hKP'4⟩ :=
    struct_of_succShot_eq_six_of_twelve_le_krausRank K hPI hr hcap
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP'h hP'idem hP'range
  obtain ⟨hQeq5, hU'le3, hKBle3, hWle11⟩ :=
    finrank_offDiag_le_three_of_eq_six_of_five_le_projCompress
      K hPI hr hno2 hB hB3 hPh hPidem hPrange hKP3 hQ5
  change 11 ≤ Module.finrank ℂ W at hW11
  change Module.finrank ℂ W ≤ 11 at hWle11
  change 3 ≤ Module.finrank ℂ U' at hU'3
  change Module.finrank ℂ U' ≤ 3 at hU'le3
  change Module.finrank ℂ KB ≤ 3 at hKBle3
  change Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) = 5 at hQeq5
  have hWeq11 : Module.finrank ℂ W = 11 := by omega
  have hS25 : Module.finrank ℂ (confusabilitySpan K) = 25 := by
    have := finrank_orthogonal_confusabilitySpan_add_finrank K
    change Module.finrank ℂ W + _ = 6 * 6 at this; omega
  have hU'eq3 : Module.finrank ℂ U' = 3 := by omega
  obtain ⟨hdimW, _, _, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  change Module.finrank ℂ W = Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) +
    Module.finrank ℂ U' + Module.finrank ℂ KB at hdimW
  have hKBeq3 : Module.finrank ℂ KB = 3 := by omega
  have hBWeq8 : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) = 8 := by
    have := finrank_map_add_inf_ker W (LinearMap.mulLeft ℂ B)
    change Module.finrank ℂ _ + Module.finrank ℂ KB = Module.finrank ℂ W at this; omega
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin P, hPrange]
    omega
  have hP'3 : P'.rank = 3 := by
    rwa [← Matrix.finrank_range_mulVecLin P', hP'range, Matrix.finrank_range_mulVecLin B]
  obtain ⟨hW₀_eq, hdisj⟩ := ker_projCompress_eq_sup_kerMulLeft_kerMulRight_of_rank_le_three
    K hPI hPh hPidem (by omega) hPrange (by
      change Module.finrank ℂ W =
        Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) + 2 * Module.finrank ℂ KB
      omega)
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  have hKQ'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) :
      Submodule ℂ Mat6) ≠ ⊥ := fun h0 ↦ hBne <| (Submodule.mem_bot ℂ).mp (h0 ▸
    (⟨hB, by change (1 - P') * B = 0; simp [sub_mul, hP'B]⟩ :
      B ∈ wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P'))))
  have hKQ'ge2 : 2 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) : Submodule ℂ Mat6) := by
    by_contra h1
    have hQ'h : (1 - P')ᴴ = 1 - P' := by simp [hP'h]
    have hQ'idem : (1 - P') * (1 - P') = 1 - P' := by simp [mul_sub, sub_mul, hP'idem]
    have hQ'3 : (1 - P').rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
    exact
      not_hasRegularizedZeroErrorCapacity_of_eq_six_of_twelve_le_krausRank_of_pos_leftKernel_le_one
        K hPI hr hQ'h hQ'idem hQ'3 hKQ'ne (by omega) hcap
  have hKQ'le4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) : Submodule ℂ Mat6) ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P') (B := (1 : Mat6)) (t := 2)
      (U := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')))
      (fun A hA ↦ ⟨A, by
        change P' * A * 1 = A; rw [mul_one]
        have h1 : (1 - P') * A = 0 := hA.2
        rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm⟩)
      (fun A hA hne ↦ by have := hno2 A hA.1 hne; omega)
    rw [hP'3, Matrix.rank_one, Fintype.card_fin] at h; omega
  exact ⟨hr12, hno2, hWeq11, hS25, hB3, hKP3, hQeq5, hU'eq3, hKBeq3, hBWeq8, hW₀_eq, hdisj,
    hKP'2, hKP'4, hKQ'ge2, hKQ'le4⟩

end Kraus

end
