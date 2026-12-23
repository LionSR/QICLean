/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotEightUniversalLock
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourDegenerate

/-!
# Exact \(D = 8, r = 15, \dim W = 33\) two-shot lock and frontier reduction

Freezes every filtration, projection-kernel, and block invariant of the remaining
\(D = 8, \dim_{\mathbb{C}} W \ge 33\) two-shot zero-error regime (without trace preservation),
closes the remaining boundary regimes \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \le 3\) and
\(\dim_{\mathbb{C}} W_P \le 3\), and reduces every surviving configuration directly to the
\((8, 4), \dim_{\mathbb{C}} T = 4\) non-scalar two-dimensional-quotient Gram-span frontier:

1. **Exact \(D = 8, r = 15, \dim W = 33\) two-shot lock
   (`Kraus.exactLock_of_twoShot_eq_eight_of_thirtyThree_le_codim`):** for every rank-\(4\)
   operator \(B \in S_1(K)\) with orthogonal projections \(P\) onto \(\ker B\) and \(P'\) onto
   \(\operatorname{ran} B\), freezes \(\dim_{\mathbb{C}} W = 33\), \(\operatorname{krausRank}(K)
   = 15\), \(\dim_{\mathbb{C}} K_B = 12\), \(\dim_{\mathbb{C}}(Q W Q) = 12\),
   \(\dim_{\mathbb{C}}(S(K) \cap Q M_8 Q) = 4\), \(\dim_{\mathbb{C}} U' = 9\),
   \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} = 4\) (with full output span \(\mathbb{C}^8\)),
   \(\dim_{\mathbb{C}}(P' S_1(K) P) = 7\), \(\dim_{\mathbb{C}} S_0 = 8\),
   \(\dim_{\mathbb{C}} \mathcal{A}_{21} = 4\), \(\dim_{\mathbb{C}} \mathcal{A}_{12} = 4\),
   \(\dim_{\mathbb{C}} W_P = 4\), and \(\dim_{\mathbb{C}} \mathcal{B} = 8\).
2. **Boundary two-shot closures at \(D = 8, \dim W \ge 33\):** closes \(\dim_{\mathbb{C}}
   K_P^{\mathrm{right}} \le 3\) and \(\dim_{\mathbb{C}} W_P \le 3\) without trace preservation.
3. **Reduction to the \((8, 4)\) two-dimensional-quotient frontier
   (`Kraus.exists_nonscalar_distinct_twoDimQuotient_of_twoShot_eq_eight_of_thirtyThree_le_codim`):**
   compresses \(K_P^{\mathrm{right}}\) to a \(4\)-dimensional constant-rank-\(4\) subspace in
   \(M_{8 \times 4}(\mathbb{C})\) with \(4\)-dimensional rank-\(\ge 3\) Gram span and applies
   `exists_nonscalar_distinct_twoDimQuotient_of_gramSpan_le_four_of_eq_eight_four`.

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exactLock_of_twoShot_eq_eight_of_thirtyThree_le_codim`
* `Kraus.not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_rightKernel_le_three`
* `Kraus.not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_projSupported_le_three`
* `Kraus.exists_nonscalar_distinct_twoDimQuotient_of_twoShot_eq_eight_of_thirtyThree_le_codim`

## References

* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat8" => Matrix (Fin 8) (Fin 8) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-! ### Exact \(D = 8, r = 15, \dim W = 33\) two-shot integer lock -/

private theorem two_le_rank_of_nonzero_kernel_compression
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hPh : Pᴴ = P)
    (hPZ_of_BZ : ∀ Z : Mat8, B * Z = 0 → P * Z = Z) (hBQ : B * (1 - P) = B) :
    let W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
    let KB : Submodule ℂ Mat8 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    ∀ Y ∈ KB.map (rectTwoSidedMul P (1 - P)), Y ≠ 0 → 2 ≤ Y.rank := by
  intro W KB
  let Q : Mat8 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  rintro _ ⟨Z, hZ, rfl⟩ hne
  have hPZ : P * Z = Z := hPZ_of_BZ Z hZ.2
  have hZ'W : Zᴴ ∈ W := conjTranspose_mem_orthogonal_confusabilitySpan K hZ.1
  have hZ'P : Zᴴ * P = Zᴴ := by
    simpa [conjTranspose_mul, hPh] using congrArg conjTranspose hPZ
  have hQZh : Q * Zᴴ = (P * Z * Q)ᴴ := by
    simp [conjTranspose_mul, hPh, hQh, mul_assoc, hZ'P]
  have hBZ'_mem := mul_mem_orth_conjKrausSpan K hB hZ'W
  have hBZ'_eq : B * Zᴴ = B * (P * Z * Q)ᴴ := by rw [← hQZh, ← mul_assoc, hBQ]
  have hBZ'_ne : B * Zᴴ ≠ 0 := fun h0 ↦ hne <| by
    have hPZh : P * Zᴴ = Zᴴ := hPZ_of_BZ Zᴴ h0
    have hQZh0 : Q * Zᴴ = 0 := by simp [Q, sub_mul, hPZh]
    rw [hQZh] at hQZh0
    change P * Z * Q = 0
    simpa using congrArg conjTranspose hQZh0
  have hge2 := one_lt_rank_of_mem_orth_conjKrausSpan K hPI hBZ'_mem hBZ'_ne
  have hle : (B * Zᴴ).rank ≤ (P * Z * Q).rank := by
    rw [hBZ'_eq, ← rank_conjTranspose (P * Z * Q)]
    exact rank_mul_le_right B (P * Z * Q)ᴴ
  change 2 ≤ (P * Z * Q).rank; omega

private theorem finrank_compressed_right_kernel_le_one
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    (hW33 : 33 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)))
    {B P Q' : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hQ'idem : Q' * Q' = Q') (hQ'4 : Q'.rank = 4) (hQ'B : Q' * B = 0) :
    let KP : Submodule ℂ Mat8 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
    Module.finrank ℂ (KP ⊓ LinearMap.ker (rectTwoSidedMul Q' (1 - P)) : Submodule ℂ Mat8) ≤ 1 := by
  intro KP
  let Q : Mat8 := 1 - P
  have hle : (KP ⊓ LinearMap.ker (rectTwoSidedMul Q' Q) : Submodule ℂ Mat8) ≤
      Submodule.span ℂ ({B} : Set Mat8) := by
    intro A ⟨hAKP, hQ'AQ⟩
    have hAQ : A * Q = A := by simp [Q, mul_sub, show A * P = 0 from hAKP.2]
    have hQ'A : Q' * A = 0 := by rw [← hAQ, ← mul_assoc]; exact hQ'AQ
    by_contra hnot
    have hBne : B ≠ 0 := fun hB0 ↦ by rw [hB0, Matrix.rank_zero] at hB4; omega
    have hli : LinearIndependent ℂ ![B, A] :=
      (LinearIndependent.pair_iff' hBne).mpr fun c h ↦
        hnot (h ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl))
    have hinter1 := finrank_ker_inf_ker_le_one_of_twoShot_eq_eight_of_thirtyThree_le_codim
      K hPI hbit hW33 hQ'idem hQ'4 hB hQ'B hAKP.1 hQ'A hli
    have hker_le : LinearMap.ker B.mulVecLin ≤
        (LinearMap.ker B.mulVecLin ⊓ LinearMap.ker A.mulVecLin : Submodule ℂ (Fin 8 → ℂ)) := by
      intro v hv; refine ⟨hv, ?_⟩
      obtain ⟨w, hw⟩ : v ∈ LinearMap.range P.mulVecLin := hPrange.symm ▸ hv
      change A *ᵥ v = 0
      rw [← hw, mulVecLin_apply, mulVec_mulVec, show A * P = 0 from hAKP.2, zero_mulVec]
    have hkerB4 : Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 4 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin, hB4] at hrn
      omega
    have := Submodule.finrank_mono hker_le; omega
  exact (Submodule.finrank_mono hle).trans (by
    have hBne : B ≠ 0 := fun hB0 ↦ by rw [hB0, Matrix.rank_zero] at hB4; omega
    rw [finrank_span_singleton hBne])

/-- **Exact \(D = 8, r = 15, \dim W = 33\) two-shot integer lock (without trace preservation).**
Under `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8\) with \(\dim_{\mathbb{C}} W \ge 33\), every
rank-\(4\) operator \(B \in S_1(K)\) with orthogonal projections \(P\) onto \(\ker B\) and \(P'\)
onto \(\operatorname{ran} B\) freezes every filtration, kernel, and block invariant to exact
integers: \(\dim_{\mathbb{C}} W = 33\), \(\operatorname{krausRank}(K) = 15\),
\(\dim_{\mathbb{C}} K_B = 12\), \(\dim_{\mathbb{C}}(Q W Q) = 12\),
\(\dim_{\mathbb{C}}(S(K) \cap Q M_8 Q) = 4\), \(\dim_{\mathbb{C}} U' = 9\),
\(\dim_{\mathbb{C}} K_P^{\mathrm{right}} = 4\) (with full output span \(\mathbb{C}^8\)),
\(\dim_{\mathbb{C}}(P' S_1(K) P) = 7\), \(\dim_{\mathbb{C}} S_0 = 8\),
\(\dim_{\mathbb{C}} \mathcal{A}_{21} = 4\), \(\dim_{\mathbb{C}} \mathcal{A}_{12} = 4\),
\(\dim_{\mathbb{C}} W_P = 4\), and \(\dim_{\mathbb{C}} \mathcal{B} = 8\). -/
theorem exactLock_of_twoShot_eq_eight_of_thirtyThree_le_codim {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    (hW33 : 33 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)))
    {B P P' : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    let KB : Submodule ℂ Mat8 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let KP : Submodule ℂ Mat8 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
    let S₀ : Submodule ℂ Mat8 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P)
    Module.finrank ℂ W = 33 ∧ krausRank K = 15 ∧
    Module.finrank ℂ KB = 12 ∧
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) = 12 ∧
    Module.finrank ℂ
      (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul (1 - P) (1 - P)) :
        Submodule ℂ Mat8) = 4 ∧
    Module.finrank ℂ U' = 9 ∧
    Module.finrank ℂ KP = 4 ∧
    Submodule.span ℂ {w : Fin 8 → ℂ |
      ∃ A ∈ KP, ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v} = ⊤ ∧
    Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) = 7 ∧
    Module.finrank ℂ S₀ = 8 ∧
    Module.finrank ℂ (S₀.map (rectTwoSidedMul (1 - P') P)) = 4 ∧
    Module.finrank ℂ (S₀.map (rectTwoSidedMul P' (1 - P))) = 4 ∧
    Module.finrank ℂ (projSupportedSubmodule W P) = 4 ∧
    Module.finrank ℂ (KB.map (rectTwoSidedMul P (1 - P))) = 8 := by
  intro W W₀ U' KB KP S₀
  have hfilt := exactFiltration_of_twoShot_eq_eight_of_thirtyThree_le_codim K hPI hbit hW33
    hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range
  have huniv := universal_projCompress_eq_twelve_of_twoShot_eq_eight K hPI hbit
    hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range
  have hW_eq33 : Module.finrank ℂ W = 33 := hfilt.1
  have hr_eq15 : krausRank K = 15 := hfilt.2.1
  have hKB12 : Module.finrank ℂ KB = 12 := hfilt.2.2.2.2.1
  have hKP'4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) = 4 :=
    hfilt.2.2.2.2.2.1
  have hWP_le4 : Module.finrank ℂ (projSupportedSubmodule W P) ≤ 4 :=
    hfilt.2.2.2.2.2.2.2.2.1
  have hAP_ge3 : ∀ A ∈ wordSpan K 1, A * P ≠ 0 → 3 ≤ (A * P).rank := huniv.1
  have hQ12 : Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) = 12 := huniv.2.2.1
  have hSQ4 : Module.finrank ℂ
      (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul (1 - P) (1 - P)) :
        Submodule ℂ Mat8) = 4 := huniv.2.2.2.1
  have hU'_add_KB : Module.finrank ℂ U' + Module.finrank ℂ KB = Module.finrank ℂ W - 12 :=
    huniv.2.2.2.2.1
  have hU'9 : Module.finrank ℂ U' = 9 := by omega
  obtain ⟨hKP4, hfull⟩ := huniv.2.2.2.2.2 hU'9
  change Module.finrank ℂ KP = 4 at hKP4
  -- Exact dimensions of S₁₁, S₀, A₂₁, A₁₂
  set Q : Mat8 := 1 - P; set Q' : Mat8 := 1 - P'
  have hP4 : P.rank = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  have hP'4 : P'.rank = 4 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin, hB4]
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQ4 : Q.rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'4 : Q'.rank = 4 := by rw [rank_one_sub_idem hP'idem, hP'4]
  have hle16 := finrank_s11_add_uprime_le_sixteen_of_eq_eight K hB hB4 hPh hPidem hPrange
    hP'h hP'idem hP'range
  change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) +
    Module.finrank ℂ U' ≤ 16 at hle16
  have hrnS₀ := finrank_map_add_inf_ker (wordSpan K 1) (rectTwoSidedMul P' P)
  change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) +
    Module.finrank ℂ S₀ = krausRank K at hrnS₀
  set A₂₁ : Submodule ℂ Mat8 := S₀.map (rectTwoSidedMul Q' P)
  have hA₂₁_no2 : ∀ X ∈ A₂₁, X ≠ 0 → 3 ≤ X.rank := by
    rintro _ ⟨A, hA, rfl⟩ hne
    have hEq : Q' * A * P = A * P := by
      simp [Q', sub_mul, show P' * A * P = 0 from hA.2]
    change 3 ≤ (Q' * A * P).rank
    rw [hEq]; exact hAP_ge3 A hA.1 (hEq ▸ hne)
  have hA₂₁_le4 : Module.finrank ℂ A₂₁ ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q') (B := P) (t := 2)
      (U := A₂₁) (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
      (fun X hX hne ↦ by have := hA₂₁_no2 X hX hne; omega)
    rw [hQ'4, hP4] at h; omega
  have hker₂₁ : (S₀ ⊓ LinearMap.ker (rectTwoSidedMul Q' P) : Submodule ℂ Mat8) = KP := by
    ext A; simp only [Submodule.mem_inf, LinearMap.mem_ker, rectTwoSidedMul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulRight_apply, S₀, KP]; constructor
    · rintro ⟨⟨hA, hP'AP⟩, hQ'AP⟩; refine ⟨hA, ?_⟩
      calc A * P = P' * A * P + Q' * A * P := by simp [Q', sub_mul]
        _ = 0 := by rw [hP'AP, hQ'AP, add_zero]
    · rintro ⟨hA, hAP⟩; exact ⟨⟨hA, by rw [mul_assoc, hAP, mul_zero]⟩,
        by rw [mul_assoc, hAP, mul_zero]⟩
  have hrn₂₁ := finrank_map_add_inf_ker S₀ (rectTwoSidedMul Q' P)
  rw [hker₂₁] at hrn₂₁
  change Module.finrank ℂ A₂₁ + Module.finrank ℂ KP = Module.finrank ℂ S₀ at hrn₂₁
  have hS₁₁_7 : Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) = 7 := by omega
  have hS₀_8 : Module.finrank ℂ S₀ = 8 := by omega
  have hA₂₁_4 : Module.finrank ℂ A₂₁ = 4 := by omega
  have hker₁₂ : (S₀ ⊓ LinearMap.ker (rectTwoSidedMul P' Q) : Submodule ℂ Mat8) =
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) := by
    ext A; simp only [Submodule.mem_inf, LinearMap.mem_ker, rectTwoSidedMul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulLeft_apply, S₀]; constructor
    · rintro ⟨⟨hA, hP'AP⟩, hP'AQ⟩; refine ⟨hA, ?_⟩
      calc P' * A = P' * A * P + P' * A * Q := by simp [Q, mul_sub]
        _ = 0 := by rw [hP'AP, hP'AQ, add_zero]
    · rintro ⟨hA, hP'A⟩; exact ⟨⟨hA, by rw [hP'A, zero_mul]⟩, by rw [hP'A, zero_mul]⟩
  have hrn₁₂ := finrank_map_add_inf_ker S₀ (rectTwoSidedMul P' Q)
  rw [hker₁₂] at hrn₁₂
  have hA₁₂_4 : Module.finrank ℂ (S₀.map (rectTwoSidedMul P' Q)) = 4 := by omega
  -- Bilinear orthogonality lock: dim W_P = 4 and dim Bblk = 8
  have hBP : B * P = 0 := by
    ext i j
    have hcol : P.col j ∈ LinearMap.ker B.mulVecLin := hPrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    have h1 : B *ᵥ P.col j = 0 := hcol
    simpa [← col_mul_eq_mulVec_col] using congrFun h1 i
  have hBQ : B * Q = B := by simp [Q, mul_sub, hBP]
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  have hQ'B : Q' * B = 0 := by simp [Q', sub_mul, hP'B]
  have hPZ_of_BZ : ∀ Z : Mat8, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0
      rw [← col_mul_eq_mulVec_col, hBZ]; rfl
  set Bblk : Submodule ℂ Mat8 := KB.map (rectTwoSidedMul P Q)
  have hkerBblk : (KB ⊓ LinearMap.ker (rectTwoSidedMul P Q) : Submodule ℂ Mat8) =
      projSupportedSubmodule W P := by
    ext Z; simp only [Submodule.mem_inf, LinearMap.mem_ker, rectTwoSidedMul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulLeft_apply, KB, projSupportedSubmodule, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hZW, hBZ⟩, hPZQ⟩
      have hPZ : P * Z = Z := hPZ_of_BZ Z hBZ
      have hZP : Z * P = Z := by
        have h1 : Z * (1 - P) = 0 := by simpa [Q, hPZ] using hPZQ
        rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
      exact ⟨hZW, hPZ, hZP⟩
    · rintro ⟨hZW, hPZ, hZP⟩
      refine ⟨⟨hZW, by rw [← hPZ, ← mul_assoc, hBP, zero_mul]⟩, ?_⟩
      simp [Q, mul_sub, hPZ, hZP]
  have hrnBblk := finrank_map_add_inf_ker KB (rectTwoSidedMul P Q)
  rw [hkerBblk] at hrnBblk
  change Module.finrank ℂ Bblk + Module.finrank ℂ (projSupportedSubmodule W P) =
    Module.finrank ℂ KB at hrnBblk
  have hBblk_no1 : ∀ Y ∈ Bblk, Y ≠ 0 → 2 ≤ Y.rank :=
    two_le_rank_of_nonzero_kernel_compression K hPI hB hPh hPZ_of_BZ hBQ
  -- Construct singular nonzero M₀ ∈ C₂₂ = KP.map (rectTwoSidedMul Q' Q)
  set C₂₂ : Submodule ℂ Mat8 := KP.map (rectTwoSidedMul Q' Q)
  have hkerC₂₂_le1 : Module.finrank ℂ (KP ⊓ LinearMap.ker (rectTwoSidedMul Q' Q) :
      Submodule ℂ Mat8) ≤ 1 :=
    finrank_compressed_right_kernel_le_one K hPI hbit hW33 hB hB4 hPrange hQ'idem hQ'4 hQ'B
  have hrnC₂₂ := finrank_map_add_inf_ker KP (rectTwoSidedMul Q' Q)
  change Module.finrank ℂ C₂₂ + _ = Module.finrank ℂ KP at hrnC₂₂
  obtain ⟨M₀, ⟨C, hCKP, hCeq⟩, hM₀_ne, hM₀_le3⟩ :=
    exists_rank_le_of_lt_finrank_of_le_range_rectTwoSidedMul (t := 3)
      (show C₂₂ ≤ LinearMap.range (rectTwoSidedMul Q' Q) from fun _ ⟨A, _, hEq⟩ ↦ ⟨A, hEq⟩)
      (by rw [hQ'4, hQ4]; omega)
  have hBblk_le8 : Module.finrank ℂ Bblk ≤ 8 := by
    by_contra hgt
    refine not_rank_three_bilinear_orth_of_finrank_ge_thirteen hPh hPidem hP4 hP'h hP'idem hP'4
      ⟨C, hCeq⟩ hM₀_ne hM₀_le3
      (show A₂₁ ≤ LinearMap.range (rectTwoSidedMul Q' P) from fun _ ⟨A, _, hEq⟩ ↦ ⟨A, hEq⟩)
      (show Bblk ≤ LinearMap.range (rectTwoSidedMul P Q) from fun _ ⟨Z, _, hEq⟩ ↦ ⟨Z, hEq⟩)
      hA₂₁_no2 hBblk_no1 ?_ (by omega)
    rintro _ ⟨A, hA, rfl⟩ _ ⟨Z, hZ, rfl⟩
    have hCQ : C * Q = C := by simp [Q, mul_sub, show C * P = 0 from hCKP.2]
    have hQCh : Q * Cᴴ = Cᴴ := by
      simpa [conjTranspose_mul, hQh] using congrArg conjTranspose hCQ
    have hQ'AP : Q' * A * P = A * P := by
      simp [Q', sub_mul, show P' * A * P = 0 from hA.2]
    have hPZ : P * Z = Z := hPZ_of_BZ Z hZ.2
    have hM₀h : M₀ᴴ = Cᴴ * Q' := by
      rw [← hCeq]; change (Q' * C * Q)ᴴ = Cᴴ * Q'
      simp [conjTranspose_mul, hQh, hQ'h, mul_assoc, hQCh]
    have htr : (M₀ᴴ * (Q' * A * P) * (P * Z * Q)).trace = (Cᴴ * A * Z).trace := by
      calc (M₀ᴴ * (Q' * A * P) * (P * Z * Q)).trace
          = (Cᴴ * Q' * (Q' * A * P) * (P * Z * Q)).trace := by rw [hM₀h]
        _ = (Cᴴ * (Q' * Q') * A * (P * P) * Z * Q).trace := by simp only [mul_assoc]
        _ = (Cᴴ * (Q' * A * P) * Z * Q).trace := by rw [hQ'idem, hPidem]; simp only [mul_assoc]
        _ = (Cᴴ * A * (P * Z) * Q).trace := by rw [hQ'AP]; simp only [mul_assoc]
        _ = (Cᴴ * A * Z * Q).trace := by rw [hPZ]
        _ = (Q * (Cᴴ * A * Z)).trace := by rw [trace_mul_comm]
        _ = (Cᴴ * A * Z).trace := by simp only [← mul_assoc, hQCh]
    change (M₀ᴴ * (Q' * A * P) * (P * Z * Q)).trace = 0
    rw [htr]
    exact (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1 (Cᴴ * A)
      (conjTranspose_mul_mem_confusabilitySpan K hCKP.1 hA.1)
  have hWP_eq4 : Module.finrank ℂ (projSupportedSubmodule W P) = 4 := by omega
  have hBblk_eq8 : Module.finrank ℂ Bblk = 8 := by omega
  exact ⟨hW_eq33, hr_eq15, hKB12, hQ12, hSQ4, hU'9, hKP4, hfull, hS₁₁_7, hS₀_8,
    hA₂₁_4, hA₁₂_4, hWP_eq4, hBblk_eq8⟩

/-! ### Boundary two-shot closures at \(D = 8, \dim W \ge 33\) -/

/-- **\(D = 8, \dim W \ge 33\) two-shot closure for \(\dim K_P^{\mathrm{right}} \le 3\) (without
trace preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_rightKernel_le_three
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : Module.finrank ℂ (confusabilitySpan K) + 33 ≤ 8 ^ 2)
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hKP3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  have hadd := finrank_orthogonal_confusabilitySpan_add_finrank K
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hKP4 := (exactLock_of_twoShot_eq_eight_of_thirtyThree_le_codim K hPI hbit (by omega)
    hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range).2.2.2.2.2.2.1
  omega

/-- **\(D = 8, \dim W \ge 33\) two-shot closure for \(\dim W_P \le 3\) (without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_projSupported_le_three
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : Module.finrank ℂ (confusabilitySpan K) + 33 ≤ 8 ^ 2)
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hWP3 : Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)) P) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  have hadd := finrank_orthogonal_confusabilitySpan_add_finrank K
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hWP4 := (exactLock_of_twoShot_eq_eight_of_thirtyThree_le_codim K hPI hbit (by omega)
    hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range).2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

/-! ### Reduction of \(D = 8, \dim W \ge 33\) to the \((8, 4)\) two-dimensional-quotient frontier -/

/-- **Reduction of \(D = 8, \dim W \ge 33\) two-shot to the \((8, 4)\) two-dimensional-quotient
Gram-span frontier (without trace preservation).** Under `HasKShotZeroErrorBit 2 (mapLM K)` at
\(D = 8\) with \(\dim_{\mathbb{C}} W \ge 33\), any rank-\(4\) operator \(B \in S_1(K)\) with
orthogonal projection \(P\) onto \(\ker B\) produces a normalized \(4\)-dimensional
constant-rank-\(4\) subspace \(K' \subseteq M_{8 \times 4}(\mathbb{C})\) in the surviving
\((8, 4), \dim_{\mathbb{C}} T' = 4\) non-scalar, distinct-eigenvalue, non-scalar-pencil,
two-dimensional-quotient frontier. -/
theorem exists_nonscalar_distinct_twoDimQuotient_of_twoShot_eq_eight_of_thirtyThree_le_codim
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    (hW33 : 33 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)))
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    ∃ K' : Submodule ℂ Mat84, ∃ p : Fin 4 → ℝ, ∃ U₂ V₂ U₃ V₃ : Mat4,
      Module.finrank ℂ K' = 4 ∧
      (∀ A ∈ K', A ≠ 0 → A.rank = 4) ∧
      Module.finrank ℂ
        (Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B}) = 4 ∧
      (∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B},
        X ≠ 0 → 3 ≤ X.rank) ∧
      (∀ j, 0 < p j) ∧ Function.Injective p ∧
      stackMat4 1 0 ∈ K' ∧ stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ K' ∧
      stackMat4 U₂ V₂ ∈ K' ∧ stackMat4 U₃ V₃ ∈ K' ∧
      LinearIndependent ℂ
        ![stackMat4 1 0, stackMat4 0 (diagonal fun j ↦ (p j : ℂ)),
          stackMat4 U₂ V₂, stackMat4 U₃ V₃] ∧
      (∀ lam : ℂ,
        ¬ (diagonal (fun j ↦ (p j : ℂ)) * V₂ - lam • U₂ ∈
            Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4) ∧
           diagonal (fun j ↦ (p j : ℂ)) * V₃ - lam • U₃ ∈
            Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4))) ∧
      ¬ ((∃ a₂ a₃ : ℂ, (a₂ ≠ 0 ∨ a₃ ≠ 0) ∧ a₂ • U₂ + a₃ • U₃ ∈
            Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4)) ∧
         (∃ b₂ b₃ : ℂ, (b₂ ≠ 0 ∨ b₃ ≠ 0) ∧
            b₂ • (diagonal (fun j ↦ (p j : ℂ)) * V₂) +
              b₃ • (diagonal (fun j ↦ (p j : ℂ)) * V₃) ∈
            Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4))) := by
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hlock := exactLock_of_twoShot_eq_eight_of_thirtyThree_le_codim K hPI hbit hW33
    hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range
  have hSQ4 : Module.finrank ℂ
      (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul (1 - P) (1 - P)) :
        Submodule ℂ Mat8) = 4 := hlock.2.2.2.2.1
  have hKP4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) = 4 :=
    hlock.2.2.2.2.2.2.1
  have hP4 : P.rank = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  set Q : Mat8 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQ4 : Q.rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  obtain ⟨VQ, -, hdim, hrank, hT_le, hTno2⟩ := exists_basisColMatrix_rightKernel K hPh hPidem hQ4
    (fun A hA _ hAne ↦
      four_le_rank_of_mem_wordSpan_one_of_twoShot (le_refl 8) K hPI hbit A hA hAne)
    (two_lt_rank_of_mem_confusabilitySpan_of_twoShot_eq_eight K hPI hbit)
  exact (exists_nonscalar_distinct_twoDimQuotient_of_gramSpan_le_four_of_eq_eight_four
    (hdim.trans hKP4) hrank (((Submodule.finrank_mono hT_le).trans
      (Submodule.finrank_map_le _ _)).trans_eq hSQ4) hTno2).2

end Kraus

end
