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
2. **Boundary two-shot closures at \(D = 8, \dim W \ge 33\) (single-channel and blocked-power
   forms):** closes \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \le 3\) and
   \(\dim_{\mathbb{C}} W_P \le 3\) without trace preservation.
3. **Reduction to the \((8, 4)\) two-dimensional-quotient frontier
   (`Kraus.exists_nonscalar_distinct_twoDimQuotient_of_twoShot_eq_eight_of_thirtyThree_le_codim`):**
   compresses \(K_P^{\mathrm{right}}\) to a \(4\)-dimensional constant-rank-\(4\) subspace in
   \(M_{8 \times 4}(\mathbb{C})\) with \(4\)-dimensional rank-\(\ge 3\) Gram span and applies
   `exists_nonscalar_distinct_twoDimQuotient_of_gramSpan_le_four_of_eq_eight_four`.

**Scope restriction (general dimension \(D \ge 6\)):** establishes the exact integer lock and
Gram-span frontier reduction for the \(D = 8, r = 15, \dim W = 33\) two-shot regime; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exactLock_of_twoShot_eq_eight_of_thirtyThree_le_codim`
* `Kraus.not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_rightKernel_le_three`
  (and `_pow` form)
* `Kraus.not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_projSupported_le_three`
  (and `_pow` form)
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

/-! ### Singular element in a \(4 \times 4\) block subspace -/

private lemma exists_rank_le_three_in_rect_eight {Q Q' : Mat8}
    (hQidem : Q * Q = Q) (hQ4 : Q.rank = 4)
    (hQ'idem : Q' * Q' = Q') (hQ'4 : Q'.rank = 4)
    {S : Submodule ℂ Mat8} (hSle : S ≤ LinearMap.range (rectTwoSidedMul Q' Q))
    (hS2 : 2 ≤ Module.finrank ℂ S) :
    ∃ M ∈ S, M ≠ 0 ∧ M.rank ≤ 3 := by
  let bS := Module.finBasis ℂ S
  let i0 : Fin (Module.finrank ℂ S) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℂ S) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
  let X₁ : Mat8 := (bS i0).1; let X₂ : Mat8 := (bS i1).1
  have hX₁ne : X₁ ≠ 0 := fun h0 ↦ bS.ne_zero i0 (Subtype.ext h0)
  by_cases h1 : X₁.rank ≤ 3
  · exact ⟨X₁, (bS i0).2, hX₁ne, h1⟩
  · have hfix : ∀ X ∈ S, Q' * X * Q = X := fun X hX ↦ by
      obtain ⟨Z, rfl⟩ := hSle hX
      change Q' * (Q' * Z * Q) * Q = Q' * Z * Q
      rw [← mul_assoc Q' (Q' * Z), ← mul_assoc Q' Q', hQ'idem, mul_assoc, hQidem]
    have hX₁4 : X₁.rank = 4 := le_antisymm
      ((hfix X₁ (bS i0).2 ▸ rank_mul_le_right (Q' * X₁) Q).trans_eq hQ4) (by omega)
    have hXQ : ∀ X ∈ S, X * Q = X := fun X hX ↦ by
      rw [← hfix X hX, mul_assoc, hQidem]
    have hQ'X : ∀ X ∈ S, Q' * X = X := fun X hX ↦ by
      rw [← hfix X hX, ← mul_assoc Q' (Q' * X), ← mul_assoc Q' Q', hQ'idem]
    have hran_le : ∀ X ∈ S, ∀ v : Fin 8 → ℂ, X *ᵥ v ∈ LinearMap.range Q'.mulVecLin := fun X hX v ↦
      ⟨X *ᵥ v, by change Q' *ᵥ (X *ᵥ v) = X *ᵥ v; rw [mulVec_mulVec, hQ'X X hX]⟩
    let f₁ : LinearMap.range Q.mulVecLin →ₗ[ℂ] LinearMap.range Q'.mulVecLin :=
      { toFun := fun v ↦ ⟨X₁ *ᵥ v.1, hran_le X₁ (bS i0).2 v.1⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [mulVec_add])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [mulVec_smul]) }
    let f₂ : LinearMap.range Q.mulVecLin →ₗ[ℂ] LinearMap.range Q'.mulVecLin :=
      { toFun := fun v ↦ ⟨X₂ *ᵥ v.1, hran_le X₂ (bS i1).2 v.1⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [mulVec_add])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [mulVec_smul]) }
    have hf₁_ran : Module.finrank ℂ (LinearMap.range f₁) = 4 := by
      have h1 : (LinearMap.range f₁).map (LinearMap.range Q'.mulVecLin).subtype =
          LinearMap.range X₁.mulVecLin := by
        ext y; simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype]
        constructor
        · rintro ⟨_, ⟨⟨v, _⟩, rfl⟩, rfl⟩; exact ⟨v, rfl⟩
        · rintro ⟨v, rfl⟩
          refine ⟨⟨X₁ *ᵥ v, hran_le X₁ (bS i0).2 v⟩, ⟨⟨Q *ᵥ v, ⟨v, rfl⟩⟩, Subtype.ext ?_⟩, rfl⟩
          change X₁ *ᵥ (Q *ᵥ v) = X₁ *ᵥ v; rw [mulVec_mulVec, hXQ X₁ (bS i0).2]
      rw [← Submodule.finrank_map_subtype_eq (LinearMap.range Q'.mulVecLin), h1]; exact hX₁4
    have hf₁_inj : Function.Injective f₁ := by
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
      have hrn := LinearMap.finrank_range_add_finrank_ker f₁
      rw [hf₁_ran] at hrn; change 4 + _ = Q.rank at hrn; omega
    let e₁ : LinearMap.range Q.mulVecLin ≃ₗ[ℂ] LinearMap.range Q'.mulVecLin :=
      LinearEquiv.ofBijective f₁ ⟨hf₁_inj, LinearMap.range_eq_top.mp
        (Submodule.eq_top_of_finrank_eq (by rw [hf₁_ran]; change 4 = Q'.rank; omega))⟩
    have : Nontrivial (LinearMap.range Q.mulVecLin) :=
      (Module.finrank_pos_iff (R := ℂ)).mp (by change 0 < Q.rank; omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (e₁.symm.toLinearMap.comp f₂)
    obtain ⟨⟨v, hvQ⟩, hv⟩ := hμ.exists_hasEigenvector
    have hvne : v ≠ 0 := fun h0 ↦ hv.2 (Subtype.ext h0)
    let M : Mat8 := X₂ - μ • X₁
    have hMS : M ∈ S := S.sub_mem (bS i1).2 (S.smul_mem μ (bS i0).2)
    have hMne : M ≠ 0 := fun h0 ↦ by
      have hsub : bS i1 - μ • bS i0 = 0 := Subtype.ext h0
      have hlin := Fintype.linearIndependent_iff.mp bS.linearIndependent
        (fun k ↦ if k = i1 then (1 : ℂ) else if k = i0 then -μ else 0) (by
          rw [Finset.sum_eq_add i1 i0 h01.symm
            (fun k _ ⟨h1, h2⟩ ↦ by simp [h1, h2]) (fun h ↦ absurd (Finset.mem_univ _) h)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [h01, ← sub_eq_add_neg, hsub]) i1
      simp at hlin
    have hMv : M *ᵥ v = 0 := by
      have h1 := congrArg (fun x ↦ (e₁ x).1) hv.apply_eq_smul
      have h2 : (e₁ ((e₁.symm.toLinearMap.comp f₂) ⟨v, hvQ⟩)).1 = X₂ *ᵥ v := by
        simp [LinearMap.comp_apply, e₁.apply_symm_apply, f₂]
      have h3 : (e₁ (μ • ⟨v, hvQ⟩)).1 = μ • (X₁ *ᵥ v) := by rw [e₁.map_smul]; rfl
      rw [h2, h3] at h1; rw [sub_mulVec, smul_mulVec, h1, sub_self]
    have hkerQ_le : LinearMap.ker Q.mulVecLin ≤ LinearMap.ker M.mulVecLin := fun u hu ↦ by
      change M *ᵥ u = 0
      rw [← hXQ M hMS, ← mulVec_mulVec, show Q *ᵥ u = 0 from hu, mulVec_zero]
    have hv_not : v ∉ LinearMap.ker Q.mulVecLin := fun hv0 ↦ hvne <| by
      obtain ⟨w, rfl⟩ := hvQ
      have hQw : Q *ᵥ (Q *ᵥ w) = Q *ᵥ w := by rw [mulVec_mulVec, hQidem]
      exact hQw.symm.trans hv0
    have hlt : LinearMap.ker Q.mulVecLin < LinearMap.ker M.mulVecLin :=
      lt_of_le_of_ne hkerQ_le fun hEq ↦ hv_not (hEq ▸ hMv)
    have hkerQ4 : Module.finrank ℂ (LinearMap.ker Q.mulVecLin) = 4 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn; change Q.rank + _ = 8 at hrn; omega
    have hkerM5 : 5 ≤ Module.finrank ℂ (LinearMap.ker M.mulVecLin) := by
      have := Submodule.finrank_lt_finrank_of_lt hlt; omega
    have hrnM := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrnM
    change M.rank + _ = 8 at hrnM
    exact ⟨M, hMS, hMne, by omega⟩

/-! ### Exact \(D = 8, r = 15, \dim W = 33\) two-shot integer lock -/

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
    change B.rank + _ = 8 at hrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 4
    rw [hPrange]; omega
  have hP'4 : P'.rank = 4 := by
    change Module.finrank ℂ (LinearMap.range P'.mulVecLin) = 4; rw [hP'range]; exact hB4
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
  have hBblk_no1 : ∀ Y ∈ Bblk, Y ≠ 0 → 2 ≤ Y.rank := by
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
  -- Construct singular nonzero M₀ ∈ C₂₂ = KP.map (rectTwoSidedMul Q' Q)
  set C₂₂ : Submodule ℂ Mat8 := KP.map (rectTwoSidedMul Q' Q)
  have hkerC₂₂_le1 : Module.finrank ℂ (KP ⊓ LinearMap.ker (rectTwoSidedMul Q' Q) :
      Submodule ℂ Mat8) ≤ 1 := by
    have hle : (KP ⊓ LinearMap.ker (rectTwoSidedMul Q' Q) : Submodule ℂ Mat8) ≤
        Submodule.span ℂ ({B} : Set Mat8) := by
      intro A ⟨hAKP, hQ'AQ⟩
      have hAQ : A * Q = A := by simp [Q, mul_sub, show A * P = 0 from hAKP.2]
      have hQ'A : Q' * A = 0 := by rw [← hAQ, ← mul_assoc]; exact hQ'AQ
      by_contra hnot
      have hli : LinearIndependent ℂ ![B, A] := by
        rw [Fintype.linearIndependent_iff]; intro c hc j
        have h0 : c 0 • B + c 1 • A = 0 := by simpa [Fin.sum_univ_two] using hc
        have hc1 : c 1 = 0 := by
          by_contra h1
          have hAeq : A = (-(c 0 / c 1)) • B := by
            ext r s; have hrs := congrFun (congrFun h0 r) s
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
              at hrs ⊢
            field_simp [h1]; linear_combination hrs
          exact hnot (hAeq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        rw [hc1, zero_smul, add_zero] at h0
        have hBne : B ≠ 0 := fun hB0 ↦ by rw [hB0, Matrix.rank_zero] at hB4; omega
        have hc0 : c 0 = 0 := (smul_eq_zero.mp h0).resolve_right hBne
        fin_cases j <;> assumption
      have hinter1 := finrank_ker_inf_ker_le_one_of_twoShot_eq_eight_of_thirtyThree_le_codim
        K hPI hbit hW33 hQ'idem hQ'4 hB hQ'B hAKP.1 hQ'A hli
      have hker_le : LinearMap.ker B.mulVecLin ≤
          (LinearMap.ker B.mulVecLin ⊓ LinearMap.ker A.mulVecLin : Submodule ℂ (Fin 8 → ℂ)) := by
        intro v hv; refine ⟨hv, ?_⟩
        obtain ⟨w, hw⟩ : v ∈ LinearMap.range P.mulVecLin := hPrange.symm ▸ hv
        change A *ᵥ v = 0
        rw [← hw, mulVecLin_apply, mulVec_mulVec, show A * P = 0 from hAKP.2, zero_mulVec]
      have hkerB4 : Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 4 := by
        rw [← hPrange]; exact hP4
      have := Submodule.finrank_mono hker_le; omega
    exact (Submodule.finrank_mono hle).trans (by
      have hBne : B ≠ 0 := fun hB0 ↦ by rw [hB0, Matrix.rank_zero] at hB4; omega
      rw [finrank_span_singleton hBne])
  have hrnC₂₂ := finrank_map_add_inf_ker KP (rectTwoSidedMul Q' Q)
  change Module.finrank ℂ C₂₂ + _ = Module.finrank ℂ KP at hrnC₂₂
  obtain ⟨M₀, ⟨C, hCKP, hCeq⟩, hM₀_ne, hM₀_le3⟩ := exists_rank_le_three_in_rect_eight hQidem hQ4
    hQ'idem hQ'4 (show C₂₂ ≤ LinearMap.range (rectTwoSidedMul Q' Q) from
      fun _ ⟨A, _, hEq⟩ ↦ ⟨A, hEq⟩) (by omega)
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

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_rightKernel_le_three`. -/
theorem
    not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_thirtyThree_le_codim_of_rightKernel_le_three
    {ι : Type*} [Fintype ι] (K : ι → Mat8) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : Module.finrank ℂ (confusabilitySpan (block K n)) + 33 ≤ 8 ^ 2)
    {B P : Mat8} (hB : B ∈ wordSpan (block K n) 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hKP3 : Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_rightKernel_le_three
    (block K n) hPI hcodim hB hB4 hPh hPidem hPrange hKP3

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

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_projSupported_le_three`. -/
theorem
    not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_thirtyThree_le_codim_of_projSupported_le_three
    {ι : Type*} [Fintype ι] (K : ι → Mat8) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : Module.finrank ℂ (confusabilitySpan (block K n)) + 33 ≤ 8 ^ 2)
    {B P : Mat8} (hB : B ∈ wordSpan (block K n) 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hWP3 : Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan (block K n))) P) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_projSupported_le_three
    (block K n) hPI hcodim hB hB4 hPh hPidem hPrange hWP3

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
    change B.rank + _ = 8 at hrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 4
    rw [hPrange]; omega
  set Q : Mat8 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQ4 : Q.rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  set KP : Submodule ℂ Mat8 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  have hKPrank : ∀ A ∈ KP, A ≠ 0 → A.rank = Q.rank := fun A hA hAne ↦ by
    have hAQ : A * Q = A := by simp [Q, mul_sub, show A * P = 0 from hA.2]
    have hge4 : 4 ≤ A.rank := by
      by_contra h3
      exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
        (le_refl 8) K hPI hA.1 hAne (by omega) hbit
    have hle4 : A.rank ≤ 4 := (hAQ ▸ rank_mul_le_right A Q).trans_eq hQ4
    omega
  let bQ := Module.finBasisOfFinrankEq ℂ (LinearMap.range Q.mulVecLin) hQ4
  let VQ : Mat84 := basisColMatrix bQ
  have hVQ_ran := (basisColMatrix_spec bQ).2.2
  let rVQ : Mat8 →ₗ[ℂ] Mat84 :=
    { toFun := fun A ↦ A * VQ, map_add' := fun _ _ ↦ Matrix.add_mul _ _ _,
      map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ }
  have hrVQ_inj : Function.Injective (rVQ.domRestrict KP) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨A, hA⟩ h0 ↦ Subtype.ext <|
      eq_zero_of_mul_basisColMatrix_eq_zero
        (by simp [Q, mul_sub, show A * P = 0 from hA.2]) bQ h0
  set Krect : Submodule ℂ Mat84 := KP.map rVQ
  have hKrect_dim : Module.finrank ℂ Krect = 4 := by
    rw [show Krect = LinearMap.range (rVQ.domRestrict KP) by ext M; simp [Krect],
      LinearMap.finrank_range_of_inj hrVQ_inj]; exact hKP4
  have hKrect_rank : ∀ A ∈ Krect, A ≠ 0 → A.rank = 4 := by
    rintro _ ⟨A, hA, rfl⟩ hne
    have hAne : A ≠ 0 := fun h0 ↦ hne (by simp [rVQ, h0])
    exact rank_mul_basisColMatrix_of_mul_proj_zero hA.2 (hKPrank A hA hAne) bQ
  set S_Q : Submodule ℂ Mat8 := confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q)
  set T : Submodule ℂ Mat4 := Submodule.span ℂ {X : Mat4 | ∃ A ∈ Krect, ∃ C ∈ Krect, X = Aᴴ * C}
  have hT_le : T ≤ S_Q.map (rectTwoSidedMul VQᴴ VQ) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨C, hC, rfl⟩, rfl⟩
    have hAQ : A * Q = A := by simp [Q, mul_sub, show A * P = 0 from hA.2]
    have hCQ : C * Q = C := by simp [Q, mul_sub, show C * P = 0 from hC.2]
    have hQAh : Q * Aᴴ = Aᴴ := by simpa [conjTranspose_mul, hQh] using congrArg conjTranspose hAQ
    refine ⟨Aᴴ * C, ⟨conjTranspose_mul_mem_confusabilitySpan K hA.1 hC.1, Aᴴ * C, by
      change Q * (Aᴴ * C) * Q = Aᴴ * C; rw [← mul_assoc, hQAh, mul_assoc, hCQ]⟩, ?_⟩
    change VQᴴ * (Aᴴ * C) * VQ = (A * VQ)ᴴ * (C * VQ); simp [conjTranspose_mul, Matrix.mul_assoc]
  have hT4 : Module.finrank ℂ T ≤ 4 :=
    ((Submodule.finrank_mono hT_le).trans (Submodule.finrank_map_le _ _)).trans (le_of_eq hSQ4)
  have hS2 : ∀ A ∈ confusabilitySpan K, A ≠ 0 → 2 < A.rank := by
    obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
      (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K 2).mp hbit
    have hne : ∀ f : (Fin 2 → Fin 8) → ℂ, f ≠ 0 → (Matrix.of fun a b ↦ f ![a, b]) ≠ 0 :=
      fun f hf h0 ↦ hf <| funext fun x ↦ by
        rw [show x = ![x 0, x 1] by ext j; fin_cases j <;> rfl]; exact congrFun (congrFun h0 _) _
    let X : Mat8 := Matrix.of fun c d ↦ ψ ![c, d]
    let Y : Mat8 := Matrix.of fun a b ↦ φ ![a, b]
    have hXY : ∀ A ∈ confusabilitySpan K, ∀ C ∈ confusabilitySpan K,
        (Yᴴ * A * X * Cᵀ).trace = 0 := fun A hA C hC ↦
      (twoShot_trace_eq φ ψ A C).trans (horth ![A, C] fun j ↦ by fin_cases j <;> simpa)
    obtain ⟨hX8, hY8⟩ :=
      rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI (hne ψ hψ) (hne φ hφ) hXY
    exact fun A hA hAne ↦ Nat.lt_of_lt_of_le (by decide)
      (three_le_rank_of_mem_confusabilitySpan_of_fullRank_twoShot K hPI hX8 hY8 hXY hA hAne)
  have hTno2 : ∀ X ∈ T, X ≠ 0 → 3 ≤ X.rank := fun X hXT hXne ↦ by
    obtain ⟨Y, ⟨hYS, Z, hZY⟩, rfl⟩ := hT_le hXT
    have hQYQ : Q * Y * Q = Y := by
      have h1 : Q * Z * Q = Y := hZY
      rw [← h1, ← Matrix.mul_assoc Q (Q * Z), ← Matrix.mul_assoc Q Q, hQidem, Matrix.mul_assoc,
        hQidem]
    have hYne : Y ≠ 0 := fun h0 ↦ hXne (by simp [rectTwoSidedMul, h0])
    have hY_ge3 : 3 ≤ Y.rank := hS2 Y hYS hYne
    have hYQ_ran : LinearMap.range (Y * VQ).mulVecLin = LinearMap.range Y.mulVecLin := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨c, rfl⟩; exact ⟨VQ *ᵥ c, by simp [mulVec_mulVec]⟩
      · rintro _ ⟨v, rfl⟩
        obtain ⟨c, hc⟩ : Q *ᵥ v ∈ LinearMap.range VQ.mulVecLin := hVQ_ran.symm ▸ ⟨v, rfl⟩
        refine ⟨c, ?_⟩
        change (Y * VQ) *ᵥ c = Y *ᵥ v
        rw [← mulVec_mulVec, show VQ *ᵥ c = Q *ᵥ v from hc, mulVec_mulVec,
          show Y * Q = Y by rw [← hQYQ, Matrix.mul_assoc, hQidem]]
    have hVQh_inj : ∀ z ∈ LinearMap.range (Y * VQ).mulVecLin, VQᴴ *ᵥ z = 0 → z = 0 := by
      intro z hz h0
      have hzQ : z ∈ LinearMap.range Q.mulVecLin := by
        rw [hYQ_ran] at hz; obtain ⟨v, rfl⟩ := hz
        exact ⟨Y *ᵥ v, by
          change Q *ᵥ (Y *ᵥ v) = Y *ᵥ v
          rw [mulVec_mulVec, show Q * Y = Y by
            rw [← hQYQ, ← Matrix.mul_assoc Q (Q * Y), ← Matrix.mul_assoc Q Q, hQidem]]⟩
      obtain ⟨c, hc⟩ : z ∈ LinearMap.range VQ.mulVecLin := hVQ_ran.symm ▸ hzQ
      refine eq_zero_of_dotProduct_star_self_zero ?_
      rw [← hc, mulVecLin_apply, star_mulVec, ← dotProduct_mulVec,
        show VQᴴ *ᵥ (VQ *ᵥ c) = 0 by rw [show VQ *ᵥ c = z from hc]; exact h0, dotProduct_zero]
    have hker_zero :
        LinearMap.ker (VQᴴ.mulVecLin.domRestrict (LinearMap.range (Y * VQ).mulVecLin)) = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨z, hz⟩ h0; rw [Submodule.mem_bot]
      exact Subtype.ext (hVQh_inj z hz h0)
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (VQᴴ.mulVecLin.domRestrict (LinearMap.range (Y * VQ).mulVecLin))
    have hran_eq : LinearMap.range (VQᴴ.mulVecLin.domRestrict
        (LinearMap.range (Y * VQ).mulVecLin)) = LinearMap.range (VQᴴ * Y * VQ).mulVecLin := by
      ext u; constructor
      · rintro ⟨⟨_, ⟨c, rfl⟩⟩, rfl⟩; exact ⟨c, by simp [mulVec_mulVec, Matrix.mul_assoc]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨⟨(Y * VQ) *ᵥ c, ⟨c, rfl⟩⟩, by simp [mulVec_mulVec, Matrix.mul_assoc]⟩
    rw [hran_eq, hker_zero, finrank_bot, add_zero, hYQ_ran] at hrn
    change 3 ≤ (VQᴴ * Y * VQ).rank
    change (VQᴴ * Y * VQ).rank = Y.rank at hrn; omega
  exact (exists_nonscalar_distinct_twoDimQuotient_of_gramSpan_le_four_of_eq_eight_four
    hKrect_dim hKrect_rank hT4 hTno2).2

end Kraus

end
