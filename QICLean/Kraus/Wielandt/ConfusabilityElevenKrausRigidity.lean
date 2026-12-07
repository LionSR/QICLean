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
   \(\dim_{\mathbb{C}} S(K)^\perp \le 13\) and \(\dim_{\mathbb{C}} S(K) \ge 23\). In particular,
   no channel (or blocked power \(E_K^n\)) with \(\dim_{\mathbb{C}} S(K)^\perp \ge 14\) and
   \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \ge 3\) exists (hence \(C_0(E_K) = 0\)).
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

**Scope restriction (general dimension \(D \ge 6\)):** closes \(\dim K_P^{\mathrm{right}} \ge 3\)
at \(\dim_{\mathbb{C}} S(K^{[n]})^\perp = 14\) and freezes every invariant of the extreme
\(D = 6, r = 11, \dim_{\mathbb{C}} S(K^{[n]})^\perp = 14\) boundary to exact integers; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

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
            rw [Module.finrank_pi, Fintype.card_fin] at hrn
            change P.rank = _; change B.rank + _ = 6 at hrn; omega)
    have hq5 := finrank_range_projCompress_le_five_of_eq_six_of_three_le_rightKernel
      K hPh hPidem hP3 hKPrank hKP3
    obtain ⟨hdimW, _, _, hU'le, _, hKBle, _⟩ :=
      finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
    rw [hB3, hP3] at hU'le; have := hKBle (by omega); omega

/-- **Unconditional \(D = 6\) confusability-span lower bound \(\ge 23\) when a rank-\(3\) right
kernel has dimension \(\ge 3\) (without trace preservation).** -/
theorem twentyThree_le_finrank_confusabilitySpan_of_eq_six_of_three_le_rightKernel
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)) :
    23 ≤ Module.finrank ℂ (confusabilitySpan K) := by
  have h13 := finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six_of_three_le_rightKernel
    K hPI hPh hPidem hP3 hKP3
  have := finrank_orthogonal_confusabilitySpan_add_finrank K; omega

/-- **Closure of \(\dim_{\mathbb{C}} S(K)^\perp \ge 14\) with \(\dim K_P^{\mathrm{right}} \ge 3\)
at \(D = 6\) (without trace preservation).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_fourteen_le_codim_of_three_le_rightKernel
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW14 : 14 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := fun _ ↦ by
  have h13 := finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six_of_three_le_rightKernel
    K hPI hPh hPidem hP3 hKP3
  omega

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_eq_six_of_fourteen_le_codim_of_three_le_rightKernel`. -/
theorem
    not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_fourteen_le_codim_of_three_le_rightKernel
    {ι : Type*} [Fintype ι] (K : ι → Mat6) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hW14 : 14 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan (block K n))))
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_fourteen_le_codim_of_three_le_rightKernel
    (block K n) hPI hW14 hPh hPidem hP3 hKP3

/-! ### Exact unconditional structural lock at \(D = 6, r = 11, \dim W = 14\) -/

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
theorem exactStruct_of_eq_six_of_eleven_krausRank_of_fourteen_codim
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
  have hBrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hBrn
  have hB3 : B.rank = 3 := by
    have hker3 : 3 ≤ Module.finrank ℂ (LinearMap.ker B.mulVecLin) :=
      hZ₀3 ▸ Submodule.finrank_mono
        (by rintro _ ⟨v, rfl⟩; simp [mulVec_mulVec, hBZ₀])
    have := hno2 B hB hBne; change B.rank + _ = 6 at hBrn; omega
  have hP3 : P.rank = 3 := by
    change B.rank + _ = 6 at hBrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 3
    rw [hPrange]; omega
  have hP₂3 : P₂.rank = 3 := by
    change Module.finrank ℂ (LinearMap.range P₂.mulVecLin) = 3
    rw [hP₂range]; change Z₀ᴴ.rank = 3; rw [rank_conjTranspose, hZ₀3]
  have hP'3 : P'.rank = 3 := by
    change Module.finrank ℂ (LinearMap.range P'.mulVecLin) = 3; rw [hP'range]; exact hB3
  set KP : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  set KP₂ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P₂)
  have hKP_le2 : Module.finrank ℂ KP ≤ 2 := by
    by_contra h
    have := finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six_of_three_le_rightKernel
      K hPI hPh hPidem hP3 (by change 3 ≤ Module.finrank ℂ KP; omega)
    change Module.finrank ℂ W ≤ 13 at this; omega
  have hKP₂_le2 : Module.finrank ℂ KP₂ ≤ 2 := by
    by_contra h
    have := finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six_of_three_le_rightKernel
      K hPI hP₂h hP₂idem hP₂3 (by change 3 ≤ Module.finrank ℂ KP₂; omega)
    change Module.finrank ℂ W ≤ 13 at this; omega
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
  have hVP9 : Module.finrank ℂ
      (V ⊓ LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) = 9 := by omega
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
  have hKB_le : KB ≤ W₀ := fun Z ⟨hZW, hBZ⟩ ↦ ⟨⟨Z, hZW⟩, by
    change (1 - P) * Z * (1 - P) = 0; rw [sub_mul, one_mul, hPZ_of_BZ Z hBZ, sub_self, zero_mul],
    rfl⟩
  have hKBadj_le : KBadj ≤ W₀ := fun Z ⟨hZW, hZBh⟩ ↦ by
    have hBZh : B * Zᴴ = 0 := by
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Bᴴ = 0 from hZBh)
    have hZP : Z * P = Z := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hPh] using
        congrArg conjTranspose (hPZ_of_BZ Zᴴ hBZh)
    exact ⟨⟨Z, hZW⟩, by change (1 - P) * Z * (1 - P) = 0
                        rw [mul_assoc, mul_sub, mul_one, hZP, sub_self, mul_zero], rfl⟩
  have hdisj : KB ⊓ KBadj = ⊥ := by
    rw [eq_bot_iff]; rintro Z ⟨⟨hZW, hBZ⟩, ⟨_, hZBh⟩⟩
    have hPZ : P * Z = Z := hPZ_of_BZ Z hBZ
    have hBZh : B * Zᴴ = 0 := by
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Bᴴ = 0 from hZBh)
    have hZP : Z * P = Z := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hPh] using
        congrArg conjTranspose (hPZ_of_BZ Zᴴ hBZh)
    have hWP0 : projSupportedSubmodule W P = ⊥ := Submodule.finrank_eq_zero.mp
      (finrank_projSupportedSubmodule_eq_zero_of_rank_le_three K hPI hPh (by omega))
    exact hWP0 ▸ (⟨hZW, hPZ, hZP⟩ : Z ∈ projSupportedSubmodule W P)
  have hKBadj4 : Module.finrank ℂ KBadj = 4 := hKB4 ▸ finrank_eq_of_conjTranspose_iff
    (fun Z hZ ↦ ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZ.1, by
      change Zᴴ * Bᴴ = 0
      rw [← conjTranspose_mul, show B * Z = 0 from hZ.2, conjTranspose_zero]⟩)
    (fun Z hZ ↦ ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZ.1, by
      change B * Zᴴ = 0
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Bᴴ = 0 from hZ.2)⟩)
  have hW₀8 : Module.finrank ℂ W₀ = 8 := by
    have hrn :=
      LinearMap.finrank_range_add_finrank_ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)
    rw [show LinearMap.range ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W) =
          W.map (rectTwoSidedMul (1 - P) (1 - P)) by ext M; simp,
        ← Submodule.finrank_map_subtype_eq W] at hrn
    change Module.finrank ℂ _ + Module.finrank ℂ W₀ = Module.finrank ℂ W at hrn; omega
  have hW₀_eq : W₀ = KB ⊔ KBadj :=
    (Submodule.eq_of_le_of_finrank_eq (sup_le hKB_le hKBadj_le) (by
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq KB KBadj
      rw [hdisj, finrank_bot, add_zero] at hgr; omega)).symm
  exact ⟨hr11, hno2, hWeq14, hS22, hB3, hKP2, hKP₂2, hSZ_eq_VP, hSZ9, hKB4, hU'4, hBW_eq_VB,
    hBW10, hKP'3, hQ6, hW₀_eq, hdisj⟩

end Kraus

end
