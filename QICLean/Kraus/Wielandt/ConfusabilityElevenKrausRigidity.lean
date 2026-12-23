/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityFlagProduct
import QICLean.Kraus.Wielandt.ConfusabilityLeftKernelRigidity

/-!
# \(D = 6\) unconditional \(\dim W \le 13\) right-kernel ceiling and exact \(\dim W = 14\) lock

Advances the trace-preservation-free \(D = 6\) theory in the \(r = 11\) regime:
1. **Unconditional \(D = 6\) codimension-\(13\) ceiling when \(\dim K_P^{\mathrm{right}} \ge 3\):**
   for every positivity-improving finite Kraus family \(K\) on \(M_6(\mathbb{C})\) (without
   assuming trace preservation or \(C_0(E_K) > 0\)), if any rank-\(3\) orthogonal projection
   \(P \in M_6(\mathbb{C})\) has \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \ge 3\), then
   \(\dim_{\mathbb{C}} S(K)^\perp \le 13\).
2. **Exact unconditional structural lock at \(D = 6, r = 11, \dim_{\mathbb{C}} S(K)^\perp = 14\):**
   whenever \(E_K\) is positivity-improving on \(M_6(\mathbb{C})\) with
   \(\dim_{\mathbb{C}} S(K)^\perp \ge 14\), every invariant around any rank-\(3\) pair
   \((Z_0, B)\) with \(B Z_0 = 0\) and orthogonal projections \(P\) onto \(\ker B\), \(P_2\) onto
   \(\operatorname{ran}(Z_0^\dagger)\), and \(P'\) onto \(\operatorname{ran}(B)\) is frozen
   unconditionally (without assuming \(C_0(E_K) > 0\)) to unique exact integers:
   \(r = 11\), \(\dim W = 14\), \(\dim S(K) = 22\), \(S_1(K)\) avoids ranks \(1, 2\),
   \(\operatorname{rank}(B) = 3\),
   \(\dim K_P^{\mathrm{right}} = \dim K_{P_2}^{\mathrm{right}} = 2\), exact surjectivity
   \(S_1(K) \cdot Z_0^\dagger = V \cap \operatorname{ran}(M \mapsto M P)\) of dimension \(9\),
   \(\dim K_B = 4\), \(\dim U' = 4\), exact surjectivity
   \(B W = V \cap \operatorname{ran}(Z \mapsto B Z)\) of dimension \(10\),
   \(\dim K_{P'}^{\mathrm{left}} = 3\), \(\dim(Q W Q) = 6\), and
   \(W_0 = K_B \oplus K_{B^\dagger}\) (\(K_B \cap K_{B^\dagger} = \{0\}\)).

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six_of_three_le_rightKernel`
* `rankThreePair_dimensions_of_krausRank_eq_eleven`
* `exactStruct_of_eq_six_of_fourteen_le_codim`

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Unconditional \(D = 6\) codimension-\(13\) ceiling for large right kernels -/

/-- **Unconditional \(D = 6\) codimension-\(13\) ceiling when a rank-\(3\) right kernel has
dimension \(\ge 3\) (without trace preservation).** For every positivity-improving finite Kraus
family \(K\) on \(M_6(\mathbb{C})\) and any rank-\(3\) orthogonal projection
\(P \in M_6(\mathbb{C})\) with \(\dim_{\mathbb{C}}\{A \in S_1(K) : A P = 0\} \ge 3\),
\(\dim_{\mathbb{C}} S(K)^\perp \le 13\). -/
theorem finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six_of_three_le_rightKernel
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 13 := by
  by_cases hle2 : ∃ A ∈ wordSpan K 1, A ≠ 0 ∧ A.rank ≤ 2
  · obtain ⟨A, hA, hAne, hA2⟩ := hle2
    exact (finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
      K hPI hA hAne hA2).trans (by omega)
  · push Not at hle2
    have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
      have := hle2 A hA hAne; omega
    have hQ3 : (1 - P).rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
    have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank :=
      fun A hA hAP hAne ↦ by
        have hAQ : A * (1 - P) = A := by simp [mul_sub, hAP]
        have hle := hAQ ▸ rank_mul_le_right A (1 - P)
        have hge := hno2 A hA hAne; omega
    have hKPne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) :
        Submodule ℂ Mat6) ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hKP3; omega
    obtain ⟨B, ⟨hB, hBP⟩, hBne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKPne
    have hB3 : B.rank = 3 := (hKPrank B hB hBP hBne).trans hQ3
    have hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq
        (by rintro _ ⟨v, rfl⟩; simp [mulVec_mulVec, show B * P = 0 from hBP])
        (by have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
            rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn
            rw [Matrix.finrank_range_mulVecLin P]
            omega)
    have hq5 := finrank_range_projCompress_le_five_of_eq_six_of_three_le_rightKernel
      K hPh hPidem hP3 hKPrank hKP3
    obtain ⟨hdimW, _, _, hU'le, _, hKBle, _⟩ :=
      finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
    rw [hB3, hP3] at hU'le; have := hKBle (by omega); omega

/-! ### Exact unconditional structural lock at \(D = 6, r = 11, \dim W = 14\) -/

/-- **Rank-\(3\) pairs for eleven Kraus operators at \(D = 6\).** Let \(K\) be a
positivity-improving Kraus family on \(M_6(\mathbb{C})\) with \(r = 11\) such that \(S_1(K)\)
avoids ranks \(1, 2\) and every rank-\(3\) orthogonal projection has right kernel of dimension at
most \(2\) in \(S_1(K)\). For a rank-\(3\) pair \((Z_0, B)\) with \(Z_0 \in S(K)^\perp\),
\(B \in S_1(K) \setminus \{0\}\) and \(B Z_0 = 0\), and orthogonal projections \(P\) onto
\(\ker B\), \(P_2\) onto \(\operatorname{ran}(Z_0^\dagger)\) and \(P'\) onto
\(\operatorname{ran}(B)\), the right kernels of \(P\) and \(P_2\) have dimension \(2\),
\(S_1(K) \cdot Z_0^\dagger = V \cap \operatorname{ran}(M \mapsto M P)\) has dimension \(9\), and
the dimensions of \(W = S(K)^\perp\), \(K_B\), \(U'\), \(Q W Q\), \(B W\),
\(V \cap \operatorname{ran}(Z \mapsto B Z)\) and \(K_{P'}^{\mathrm{left}}\) satisfy the stated
linear relations. -/
theorem rankThreePair_dimensions_of_krausRank_eq_eleven
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr11 : krausRank K = 11) (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank)
    (hright : ∀ P : Mat6, Pᴴ = P → P * P = P → P.rank = 3 → Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) ≤ 2)
    {Z₀ B P P₂ P' : Mat6}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) (hB : B ∈ wordSpan K 1) (hBne : B ≠ 0) (hBZ₀ : B * Z₀ = 0)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP₂h : P₂ᴴ = P₂) (hP₂idem : P₂ * P₂ = P₂)
    (hP₂range : LinearMap.range P₂.mulVecLin = LinearMap.range Z₀ᴴ.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    let KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    B.rank = 3 ∧ P.rank = 3 ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) = 2 ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P₂) : Submodule ℂ Mat6) = 2 ∧
    (wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ) =
      (V ⊓ LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) ∧
    Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ)) = 9 ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 3 ∧
    Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) + 11 =
      18 + Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ∧
    W.map (LinearMap.mulLeft ℂ B) ≤
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) ∧
    Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) + Module.finrank ℂ KB =
      Module.finrank ℂ W ∧
    Module.finrank ℂ W =
      Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) +
        Module.finrank ℂ U' + Module.finrank ℂ KB ∧
    Module.finrank ℂ U' ≤ 4 ∧ Module.finrank ℂ KB ≤ Module.finrank ℂ U' := by
  intro W V W₀ U' KB
  have hBrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hBrn
  have hB3 : B.rank = 3 := by
    have hker3 : 3 ≤ Module.finrank ℂ (LinearMap.ker B.mulVecLin) := by
      rw [← hZ₀3, ← Matrix.finrank_range_mulVecLin Z₀]
      exact Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; simp [mulVec_mulVec, hBZ₀])
    have := hno2 B hB hBne
    omega
  have hP3 : P.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin P, hPrange]
    omega
  have hP₂3 : P₂.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin P₂, hP₂range, Matrix.finrank_range_mulVecLin,
      rank_conjTranspose, hZ₀3]
  have hP'3 : P'.rank = 3 := by
    rwa [← Matrix.finrank_range_mulVecLin P', hP'range, Matrix.finrank_range_mulVecLin B]
  set KP : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  set KP₂ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P₂)
  have hKP_le2 : Module.finrank ℂ KP ≤ 2 := hright P hPh hPidem hP3
  have hKP₂_le2 : Module.finrank ℂ KP₂ ≤ 2 := hright P₂ hP₂h hP₂idem hP₂3
  have hPZ_of_BZ : ∀ Z : Mat6, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0; rw [← col_mul_eq_mulVec_col, hBZ]; rfl
  have hZ₀hP : Z₀ᴴ * P = Z₀ᴴ := by
    simpa only [conjTranspose_mul, hPh] using congrArg conjTranspose (hPZ_of_BZ Z₀ hBZ₀)
  have hSZ_le_VP : (wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ) ≤
      (V ⊓ LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨mul_mem_orth_conjKrausSpan K hA
        (conjTranspose_mem_orthogonal_confusabilitySpan K hZ₀),
      A * Z₀ᴴ, by change (A * Z₀ᴴ) * P = A * Z₀ᴴ; rw [mul_assoc, hZ₀hP]⟩
  have hkerZ_le : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ Z₀ᴴ) :
      Submodule ℂ Mat6) ≤ KP₂ := fun A ⟨hA, hAZ⟩ ↦ ⟨hA, by
    change A * P₂ = 0; ext i j
    obtain ⟨v, hv⟩ : P₂.col j ∈ LinearMap.range Z₀ᴴ.mulVecLin :=
      hP₂range ▸ ⟨Pi.single j 1, by ext a; simp⟩
    exact congrFun (show A *ᵥ P₂.col j = 0 by
      rw [← hv, mulVecLin_apply, mulVec_mulVec, show A * Z₀ᴴ = 0 from hAZ, zero_mulVec]) i⟩
  have hgrn := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ Z₀ᴴ)
  have hidentR := finrank_orth_conjKrausSpan_inf_range_mulRight_eq K P
  rw [hPh, hP3] at hidentR
  change Module.finrank ℂ
      (V ⊓ LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) +
    Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P)) = 3 * 6 at hidentR
  have hrnP := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ P)
  change Module.finrank ℂ _ + Module.finrank ℂ _ = krausRank K at hgrn
  change Module.finrank ℂ _ + Module.finrank ℂ KP = krausRank K at hrnP
  have hmono1 := Submodule.finrank_mono hSZ_le_VP
  have hmono2 := Submodule.finrank_mono hkerZ_le
  have hKP2 : Module.finrank ℂ KP = 2 := by omega
  have hKP₂2 : Module.finrank ℂ KP₂ = 2 := by omega
  have hSZ9 :
      Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ)) = 9 := by omega
  have hSZ_eq_VP : (wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ) =
      (V ⊓ LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) :=
    Submodule.eq_of_le_of_finrank_eq hSZ_le_VP (by omega)
  have hKP'le3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 3 :=
    finrank_leftKernel_le_three_of_eq_six_of_krausRank_eq_eleven K hPI hr11 hP'h hP'3
  have hidentL := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem hP'range
  rw [hB3] at hidentL
  change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) +
    krausRank K = 3 * 6 + Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) at hidentL
  have hBW_le_VB : W.map (LinearMap.mulLeft ℂ B) ≤
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) := by
    rintro _ ⟨Z, hZW, rfl⟩; exact ⟨mul_mem_orth_conjKrausSpan K hB hZW, Z, rfl⟩
  have hBW_mono := Submodule.finrank_mono hBW_le_VB
  have hrnB := finrank_map_add_inf_ker W (LinearMap.mulLeft ℂ B)
  change Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) + Module.finrank ℂ KB =
    Module.finrank ℂ W at hrnB
  obtain ⟨hdimW, _, _, hU'le, _, hKBleU', _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  change Module.finrank ℂ W =
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) +
      Module.finrank ℂ U' + Module.finrank ℂ KB at hdimW
  change Module.finrank ℂ U' ≤ (B.rank - 1) * (P.rank - 1) at hU'le
  change P.rank ≤ 3 → Module.finrank ℂ KB ≤ Module.finrank ℂ U' at hKBleU'
  rw [hB3, hP3] at hU'le; have hKBle := hKBleU' (by omega)
  exact ⟨hB3, hP3, hKP2, hKP₂2, hSZ_eq_VP, hSZ9, hKP'le3, by omega, hBW_le_VB, hrnB, hdimW,
    by omega, hKBle⟩

/-- **Exact unconditional \(D = 6, r = 11, \dim_{\mathbb{C}} S(K)^\perp = 14\) structural lock
(without trace preservation or \(C_0(E_K) > 0\)).** For every positivity-improving finite Kraus
family \(K\) on \(M_6(\mathbb{C})\) with \(\dim_{\mathbb{C}} S(K)^\perp \ge 14\) and any
rank-\(3\) pair \((Z_0, B)\) with \(Z_0 \in S(K)^\perp\), \(B \in S_1(K) \setminus \{0\}\),
\(B Z_0 = 0\), and orthogonal projections \(P\) onto \(\ker B\), \(P_2\) onto
\(\operatorname{ran}(Z_0^\dagger)\), and \(P'\) onto \(\operatorname{ran}(B)\), every invariant
freezes unconditionally to an exact integer:
\(r = 11\), \(\dim W = 14\), \(\dim S(K) = 22\), \(S_1(K)\) avoids ranks \(1, 2\),
\(\operatorname{rank}(B) = 3\),
\(\dim K_P^{\mathrm{right}} = \dim K_{P_2}^{\mathrm{right}} = 2\),
\(S_1(K) \cdot Z_0^\dagger = V \cap \operatorname{ran}(M \mapsto M P)\) (dimension \(9\)),
\(\dim K_B = 4\), \(\dim U' = 4\), \(B W = V \cap \operatorname{ran}(Z \mapsto B Z)\)
(dimension \(10\)), \(\dim K_{P'}^{\mathrm{left}} = 3\), \(\dim(Q W Q) = 6\), and
\(W_0 = K_B \oplus K_{B^\dagger}\) (\(K_B \cap K_{B^\dagger} = \{0\}\)). -/
theorem exactStruct_of_eq_six_of_fourteen_le_codim
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW14 : 14 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {Z₀ B P P₂ P' : Mat6}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) (hB : B ∈ wordSpan K 1) (hBne : B ≠ 0) (hBZ₀ : B * Z₀ = 0)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP₂h : P₂ᴴ = P₂) (hP₂idem : P₂ * P₂ = P₂)
    (hP₂range : LinearMap.range P₂.mulVecLin = LinearMap.range Z₀ᴴ.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    let KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let KBadj : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
    krausRank K = 11 ∧ (∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank) ∧
    Module.finrank ℂ W = 14 ∧ Module.finrank ℂ (confusabilitySpan K) = 22 ∧
    B.rank = 3 ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) = 2 ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P₂) : Submodule ℂ Mat6) = 2 ∧
    (wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ) =
      (V ⊓ LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) ∧
    Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ)) = 9 ∧
    Module.finrank ℂ KB = 4 ∧
    Module.finrank ℂ U' = 4 ∧
    W.map (LinearMap.mulLeft ℂ B) =
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) ∧
    Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) = 10 ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) = 3 ∧
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) = 6 ∧
    W₀ = KB ⊔ KBadj ∧ KB ⊓ KBadj = ⊥ := by
  intro W V W₀ U' KB KBadj
  have hWle14 : Module.finrank ℂ W ≤ 14 := by
    have h := finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt (D := 6) (by omega) K hPI
    have hsq : Nat.sqrt (2 * 6 - 2) = 3 :=
      Nat.eq_of_le_of_lt_succ (Nat.le_sqrt.mpr (by omega)) (Nat.sqrt_lt.mpr (by omega))
    rw [hsq] at h; exact h
  have hWeq14 : Module.finrank ℂ W = 14 := le_antisymm hWle14 hW14
  have hS22 : Module.finrank ℂ (confusabilitySpan K) = 22 := by
    have := finrank_orthogonal_confusabilitySpan_add_finrank K
    change Module.finrank ℂ W + _ = 6 * 6 at this; omega
  have hr_ge11 : 11 ≤ krausRank K := by
    have := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI; omega
  have hr_lt12 : krausRank K < 12 := by
    by_contra h
    have := finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_twelve_le_krausRank
      K hPI (by omega)
    change Module.finrank ℂ W ≤ 12 at this; omega
  have hr11 : krausRank K = 11 := by omega
  have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h
    have := finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
      K hPI hA hAne (by omega)
    change Module.finrank ℂ W ≤ 11 at this; omega
  have hright : ∀ R : Mat6, Rᴴ = R → R * R = R → R.rank = 3 → Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ R) : Submodule ℂ Mat6) ≤ 2 :=
    fun R hRh hRidem hR3 ↦ by
      by_contra h
      have := finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six_of_three_le_rightKernel
        K hPI hRh hRidem hR3 (by omega)
      change Module.finrank ℂ W ≤ 13 at this; omega
  obtain ⟨hB3, hP3, hKP2, hKP₂2, hSZ_eq_VP, hSZ9, hKP'le3, hVB, hBW_le_VB, hrnB, hdimW, hU'le,
    hKBle⟩ := rankThreePair_dimensions_of_krausRank_eq_eleven K hPI hr11 hno2 hright hZ₀ hZ₀3 hB
      hBne hBZ₀ hPh hPidem hPrange hP₂h hP₂idem hP₂range hP'h hP'idem hP'range
  change Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) + Module.finrank ℂ KB =
    Module.finrank ℂ W at hrnB
  change Module.finrank ℂ W =
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) +
      Module.finrank ℂ U' + Module.finrank ℂ KB at hdimW
  change Module.finrank ℂ U' ≤ 4 at hU'le
  change Module.finrank ℂ KB ≤ Module.finrank ℂ U' at hKBle
  change W.map (LinearMap.mulLeft ℂ B) ≤
    (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) at hBW_le_VB
  have hBW_mono := Submodule.finrank_mono hBW_le_VB
  change Module.finrank ℂ
    (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) + 11 = _ at hVB
  have hKB4 : Module.finrank ℂ KB = 4 := by omega
  have hU'4 : Module.finrank ℂ U' = 4 := by omega
  have hBW10 : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) = 10 := by omega
  have hVB10 : Module.finrank ℂ
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) = 10 := by omega
  have hBW_eq_VB : W.map (LinearMap.mulLeft ℂ B) =
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) :=
    Submodule.eq_of_le_of_finrank_eq hBW_le_VB (by omega)
  have hKP'3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') :
        Submodule ℂ Mat6) = 3 := by omega
  have hQ6 : Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) = 6 := by omega
  obtain ⟨hW₀_eq, hdisj⟩ := ker_projCompress_eq_sup_kerMulLeft_kerMulRight_of_rank_le_three
    K hPI hPh hPidem (by omega) hPrange (by
      change Module.finrank ℂ W =
        Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) + 2 * Module.finrank ℂ KB
      omega)
  exact ⟨hr11, hno2, hWeq14, hS22, hB3, hKP2, hKP₂2, hSZ_eq_VP, hSZ9, hKB4, hU'4, hBW_eq_VB,
    hBW10, hKP'3, hQ6, hW₀_eq, hdisj⟩

end Kraus

end
