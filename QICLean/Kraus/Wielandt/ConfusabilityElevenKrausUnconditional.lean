/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
import QICLean.Kraus.Wielandt.ConfusabilityElevenKrausLeftKernel
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityElevenKrausRigidity
import QICLean.Kraus.Wielandt.ConfusabilityKernelCompression
import QICLean.Kraus.Wielandt.ConfusabilityRightProjectionRigidity

/-!
# Unconditional \(D = 6, r = 11, \dim W = 14\) \(S_0\)-block filtration and rank-\(3\) lock

Establishes the unconditional (no trace preservation, no \(C_0(E_K) > 0\)) \(S_0\)-block filtration,
bilinear orthogonality, and full compressed rank \(\operatorname{rank}(Q' C Q) = 3\) on the
extremal \(D = 6, r = 11, \dim_{\mathbb{C}} S(K)^\perp = 14\) boundary:

1. **Exact unconditional \(S_0\)-block lock:** for \(S_0 = \{A \in S_1(K) : P' A P = 0\}\),
   \(\dim(P' S_1(K) P) = 5\) (filling \((B U')^\perp\) inside \(P' M_6 P\)), \(\dim S_0 = 6\),
   \(\dim \mathcal{A}_{21} = 4\) (avoiding rank \(1\)), and \(\dim \mathcal{A}_{12} = 3\).
2. **Bilinear orthogonality and block structure of \(\mathcal{B}\):** for every
   \(C \in K_P^{\mathrm{right}} \setminus \mathbb{C} B\), the compressed block \(C_{22} = Q' C Q\)
   is nonzero, \(\mathcal{B} = \{P Z Q : Z \in K_B\}\) has exact dimension \(4\) and avoids
   rank \(1\), and \(\operatorname{tr}(C_{22}^\dagger X Y) = 0\) for all \(X \in \mathcal{A}_{21}\)
   and \(Y \in \mathcal{B}\).
3. **Full compressed rank \(\operatorname{rank}(Q' C Q) = 3\):** compressing the bilinear
   orthogonality against the range and row-space projections of \(C_{22}\) rules out
   \(\operatorname{rank}(C_{22}) \in \{1, 2\}\), forcing \(\operatorname{rank}(Q' C Q) = 3\).

**Scope restriction (general dimension \(D \ge 6\)):** establishes the unconditional \(S_0\)-block
filtration, bilinear orthogonality, and rank-\(3\) compressed-block lock on the extremal
\(D = 6, r = 11, \dim_{\mathbb{C}} S(K^{[n]})^\perp = 14\) boundary; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.s0_block_filtration_exact_of_eq_six_of_fourteen_le_codim`
* `Kraus.bilinear_orthogonality_of_eq_six_of_fourteen_le_codim`
* `Kraus.bilinear_orthogonality_and_rank_three_of_eq_six_of_fourteen_le_codim`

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

/-! ### Auxiliary projection-rank identities -/

lemma finrank_range_rectTwoSidedMul_eq (A B : Mat6) (hBh : Bᴴ = B) :
    Module.finrank ℂ (LinearMap.range (rectTwoSidedMul A B)) = A.rank * B.rank := by
  have hsum := finrank_map_add_finrank_inf_range_eq (⊥ : Submodule ℂ Mat6) A B
  dsimp only at hsum
  have horthBot : (Matrix.traceBilinForm (Fin 6)).orthogonal (⊥ : Submodule ℂ Mat6) = ⊤ :=
    eq_top_iff.mpr fun _ _ ↦ (LinearMap.BilinForm.mem_orthogonal_iff).mpr fun X hX ↦ by
      rw [(Submodule.mem_bot ℂ).mp hX, map_zero, LinearMap.zero_apply]
  rw [Submodule.map_bot, finrank_bot, zero_add, horthBot, top_inf_eq, hBh,
    mulLeft_comp_mulRight_eq_rectTwoSidedMul A B] at hsum
  exact hsum

private lemma proj_ids_of_rank_three {B P P' : Mat6} (hB3 : B.rank = 3)
    (hPidem : P * P = P) (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    P.rank = 3 ∧ P'.rank = 3 ∧ (1 - P).rank = 3 ∧ (1 - P').rank = 3 ∧
    B * P = 0 ∧ B * (1 - P) = B ∧ P' * B = B ∧ (1 - P') * B = 0 := by
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  have hP'3 : P'.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin, hB3]
  have hBP : B * P = 0 := Matrix.ext fun i j ↦ by
    have hcol : P.col j ∈ LinearMap.ker B.mulVecLin :=
      hPrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    have h1 : (B * P) i j = (B *ᵥ P.col j) i := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, col_apply]
    rw [h1, show B *ᵥ P.col j = 0 from hcol]; rfl
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  exact ⟨hP3, hP'3, by rw [rank_one_sub_idem hPidem, hP3],
    by rw [rank_one_sub_idem hP'idem, hP'3],
    hBP, by simp [mul_sub, hBP], hP'B, by simp [sub_mul, hP'B]⟩

/-- Rank is additive on \(Q = (Q - E) + E\) for nested idempotents \(E \le Q\). -/
lemma rank_sub_proj_eq {Q E : Mat6} (hQidem : Q * Q = Q) (hEidem : E * E = E)
    (hQE : Q * E = E) (hEQ : E * Q = E) : (Q - E).rank + E.rank = Q.rank := by
  have hsup : LinearMap.range (Q - E).mulVecLin ⊔ LinearMap.range E.mulVecLin =
      LinearMap.range Q.mulVecLin := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨(Q - E) *ᵥ v, by
        change Q *ᵥ ((Q - E) *ᵥ v) = (Q - E) *ᵥ v; rw [mulVec_mulVec, mul_sub, hQidem, hQE]⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨E *ᵥ v, by change Q *ᵥ (E *ᵥ v) = E *ᵥ v; rw [mulVec_mulVec, hQE]⟩
    · rintro _ ⟨v, rfl⟩; change Q *ᵥ v ∈ _
      rw [show Q *ᵥ v = (Q - E) *ᵥ v + E *ᵥ v by simp [sub_mulVec]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩)
        (Submodule.mem_sup_right ⟨v, rfl⟩)
  have hinf : LinearMap.range (Q - E).mulVecLin ⊓ LinearMap.range E.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; rintro w ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩; rw [Submodule.mem_bot]
    have hEw : E *ᵥ ((Q - E) *ᵥ u) = (Q - E) *ᵥ u := by
      have hv' : E *ᵥ v = (Q - E) *ᵥ u := hv
      rw [← hv', mulVec_mulVec, hEidem]
    change (Q - E) *ᵥ u = 0
    rw [← hEw, mulVec_mulVec, show E * (Q - E) = 0 by simp [mul_sub, hEQ, hEidem], zero_mulVec]
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (Q - E).mulVecLin) (LinearMap.range E.mulVecLin)
  rw [hsup, hinf, finrank_bot, add_zero, Matrix.finrank_range_mulVecLin,
    Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin] at hgr
  exact hgr.symm

/-! ### Exact unconditional \(S_0\)-block lock -/

/-- **Exact unconditional \(S_0\)-block filtration lock at \(D = 6, r = 11, \dim W = 14\).**
Without assuming \(C_0(E_K) > 0\) or trace preservation, for
\(S_0 = \{A \in S_1(K) : P' A P = 0\}\):
* \(P' S_1(K) P\) is Hilbert--Schmidt orthogonal to \(B U'\) and has exact dimension \(5\),
  forming the exact orthogonal complement of \(B U'\) inside \(P' M_6(\mathbb{C}) P\);
* \(\dim_{\mathbb{C}} S_0 = 6\);
* \(\mathcal{A}_{21} = Q' S_0 P\) has exact dimension \(4\) and avoids rank \(1\);
* \(\mathcal{A}_{12} = P' S_0 Q\) has exact dimension \(3\). -/
theorem s0_block_filtration_exact_of_eq_six_of_fourteen_le_codim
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
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    let S₁₁ : Submodule ℂ Mat6 := (wordSpan K 1).map (rectTwoSidedMul P' P)
    let BU' : Submodule ℂ Mat6 := U'.map (LinearMap.mulLeft ℂ B)
    let S₀ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P)
    let A₂₁ : Submodule ℂ Mat6 := S₀.map (rectTwoSidedMul (1 - P') P)
    let A₁₂ : Submodule ℂ Mat6 := S₀.map (rectTwoSidedMul P' (1 - P))
    (∀ A ∈ wordSpan K 1, ∀ M ∈ U', ((P' * A * P)ᴴ * (B * M)).trace = 0) ∧
    Module.finrank ℂ S₁₁ = 5 ∧
    S₁₁ ⊔ BU' = LinearMap.range (rectTwoSidedMul P' P) ∧
    S₁₁ ⊓ BU' = ⊥ ∧
    Module.finrank ℂ S₀ = 6 ∧
    Module.finrank ℂ A₂₁ = 4 ∧
    (∀ X ∈ A₂₁, X ≠ 0 → 2 ≤ X.rank) ∧
    Module.finrank ℂ A₁₂ = 3 := by
  intro W W₀ U' S₁₁ BU' S₀ A₂₁ A₁₂
  obtain ⟨hr11, _, _, _, hB3, hKP2, _, _, _, hKB4, hU'4, _, _, hKP'3, _, _, _⟩ :=
    exactStruct_of_eq_six_of_fourteen_le_codim K hPI hW14
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP₂h hP₂idem hP₂range
      hP'h hP'idem hP'range
  obtain ⟨hP3, hP'3, _, hQ'3, _, hBQ, hP'B, _⟩ :=
    proj_ids_of_rank_three hB3 hPidem hPrange hP'idem hP'range
  set Q : Mat6 := 1 - P; set Q' : Mat6 := 1 - P'
  obtain ⟨_, hU'_le, _, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  have hMP_of_U' : ∀ M ∈ U', M * P = M := fun M hM ↦ by
    obtain ⟨C, rfl⟩ := hU'_le hM; change Q * C * P * P = Q * C * P; rw [mul_assoc, hPidem]
  have horth : ∀ A ∈ wordSpan K 1, ∀ M ∈ U', ((P' * A * P)ᴴ * (B * M)).trace = 0 := by
    rintro A hA M hM; have hMP := hMP_of_U' M hM
    rcases hM with ⟨Z, ⟨⟨Z', hZ'W⟩, _, hZZ'⟩, hMZ⟩
    have hBM : B * M = B * Z' := by
      rw [show M = Q * Z' by change Q * Z = M at hMZ; change Z' = Z at hZZ'; rw [← hMZ, hZZ'],
        ← mul_assoc, hBQ]
    calc ((P' * A * P)ᴴ * (B * M)).trace
        = (P * (Aᴴ * (P' * (B * M)))).trace := by
            simp only [conjTranspose_mul, hPh, hP'h, mul_assoc]
      _ = (Aᴴ * (P' * (B * (M * P)))).trace := by rw [trace_mul_comm P]; simp only [mul_assoc]
      _ = ((Aᴴ * B) * Z').trace := by
            rw [hMP, hBM, ← mul_assoc P' B Z', hP'B, ← mul_assoc Aᴴ B Z']
      _ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ'W (Aᴴ * B)
            (conjTranspose_mul_mem_confusabilitySpan K hA hB)
  have hBU'_inj : Function.Injective ((LinearMap.mulLeft ℂ B).domRestrict U') :=
    (injective_iff_map_eq_zero _).mpr fun ⟨M, hMU'⟩ hBM ↦ Subtype.ext <| by
      obtain ⟨C, hC⟩ := hU'_le hMU'
      have hQM : Q * M = M := by
        rw [← hC]; change Q * (Q * C * P) = Q * C * P
        rw [← mul_assoc, ← mul_assoc, show Q * Q = Q by simp [Q, mul_sub, sub_mul, hPidem]]
      have hPM : P * M = M := proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
        rw [hPrange]; change B *ᵥ M.col j = 0
        rw [← col_mul_eq_mulVec_col, show B * M = 0 from hBM]; rfl
      calc M = (1 - P) * M := hQM.symm
        _ = 0 := by rw [sub_mul, one_mul, hPM, sub_self]
  have hBU'_fin : Module.finrank ℂ BU' = 4 := by
    rw [show BU' = LinearMap.range ((LinearMap.mulLeft ℂ B).domRestrict U') by ext X; simp [BU'],
      LinearMap.finrank_range_of_inj hBU'_inj]; exact hU'4
  have hdisj : S₁₁ ⊓ BU' = ⊥ := by
    rw [eq_bot_iff]; rintro X ⟨⟨A, hA, hXA⟩, ⟨M, hMU', hBM⟩⟩; rw [Submodule.mem_bot]
    refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
    have h0 := horth A hA M hMU'
    have hX1 : P' * A * P = X := hXA; have hX2 : B * M = X := hBM; rwa [hX1, hX2] at h0
  have hsup_le : S₁₁ ⊔ BU' ≤ LinearMap.range (rectTwoSidedMul P' P) :=
    sup_le (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
      (by rintro _ ⟨M, hMU', rfl⟩; refine ⟨B * M, ?_⟩
          change P' * (B * M) * P = B * M; rw [← mul_assoc, hP'B, mul_assoc, hMP_of_U' M hMU'])
  have hran9 : Module.finrank ℂ (LinearMap.range (rectTwoSidedMul P' P)) = 9 := by
    rw [finrank_range_rectTwoSidedMul_eq P' P hPh, hP'3, hP3]
  have hgr_sup := Submodule.finrank_sup_add_finrank_inf_eq S₁₁ BU'
  rw [hdisj, finrank_bot, add_zero] at hgr_sup
  have hS₁₁_le5 : Module.finrank ℂ S₁₁ ≤ 5 := by
    have := (Submodule.finrank_mono hsup_le).trans_eq hran9; omega
  have hrnS₀ := finrank_map_add_inf_ker (wordSpan K 1) (rectTwoSidedMul P' P)
  change Module.finrank ℂ S₁₁ + Module.finrank ℂ S₀ = krausRank K at hrnS₀
  have hker₂₁ : (S₀ ⊓ LinearMap.ker (rectTwoSidedMul Q' P) : Submodule ℂ Mat6) =
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) := by
    ext A; simp only [Submodule.mem_inf, LinearMap.mem_ker, rectTwoSidedMul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulRight_apply, S₀]; constructor
    · rintro ⟨⟨hA, hP'AP⟩, hQ'AP⟩; refine ⟨hA, ?_⟩
      calc A * P = P' * A * P + Q' * A * P := by simp [Q', sub_mul, mul_assoc]
        _ = 0 := by rw [hP'AP, hQ'AP, add_zero]
    · rintro ⟨hA, hAP⟩; exact ⟨⟨hA, by rw [mul_assoc, hAP, mul_zero]⟩,
        by rw [mul_assoc, hAP, mul_zero]⟩
  have hA₂₁_rn := finrank_map_add_inf_ker S₀ (rectTwoSidedMul Q' P)
  rw [hker₂₁] at hA₂₁_rn
  change Module.finrank ℂ A₂₁ + _ = Module.finrank ℂ S₀ at hA₂₁_rn
  have hKBne : (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) ≠ ⊥ :=
    fun h0 ↦ by rw [h0, finrank_bot] at hKB4; omega
  have hA₂₁_no1 : ∀ X ∈ A₂₁, X ≠ 0 → 2 ≤ X.rank := by
    rintro _ ⟨A, ⟨hA, hP'AP⟩, rfl⟩ hne
    have hEq : Q' * A * P = A * P := by
      change (1 - P') * A * P = A * P
      rw [sub_mul, one_mul, sub_mul, show P' * A * P = 0 from hP'AP, sub_zero]
    change 2 ≤ (Q' * A * P).rank; rw [hEq]
    exact two_le_rank_mulRight_of_eq_six_of_kerMulLeft_ne_bot K hPI hPidem hP3 hPrange hKBne hA
      (hEq ▸ hne)
  have hA₂₁_le4 : Module.finrank ℂ A₂₁ ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q') (B := P) (t := 1)
      (U := A₂₁) (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
      (fun X hX hne ↦ by have := hA₂₁_no1 X hX hne; omega)
    rw [hQ'3, hP3] at h; omega
  have hker₁₂ : (S₀ ⊓ LinearMap.ker (rectTwoSidedMul P' Q) : Submodule ℂ Mat6) =
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) := by
    ext A; simp only [Submodule.mem_inf, LinearMap.mem_ker, rectTwoSidedMul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulLeft_apply, S₀]; constructor
    · rintro ⟨⟨hA, hP'AP⟩, hP'AQ⟩; refine ⟨hA, ?_⟩
      calc P' * A = P' * A * P + P' * A * Q := by simp [Q, mul_sub]
        _ = 0 := by rw [hP'AP, hP'AQ, add_zero]
    · rintro ⟨hA, hP'A⟩; exact ⟨⟨hA, by rw [hP'A, zero_mul]⟩, by rw [hP'A, zero_mul]⟩
  have hA₁₂_rn := finrank_map_add_inf_ker S₀ (rectTwoSidedMul P' Q)
  rw [hker₁₂] at hA₁₂_rn
  change Module.finrank ℂ A₁₂ + _ = Module.finrank ℂ S₀ at hA₁₂_rn
  exact ⟨horth, by omega, Submodule.eq_of_le_of_finrank_eq hsup_le (by omega), hdisj,
    by omega, by omega, hA₂₁_no1, by omega⟩

/-! ### Unconditional bilinear orthogonality and \(\operatorname{rank}(Q' C Q) = 3\) -/

/-- **Unconditional bilinear orthogonality and rank-\(\ge 2\) block structure of \(\mathcal{B}\)
at \(D = 6, r = 11, \dim W = 14\).** For \(C \in K_P^{\mathrm{right}} \setminus \mathbb{C} B\),
the compressed block \(C_{22} = Q' C Q\) is nonzero, the block space
\(\mathcal{B} = \{P Z Q : Z \in K_B\}\) has exact dimension \(4\) and avoids rank \(1\), and
\(\operatorname{tr}(C_{22}^\dagger X Y) = 0\) for all \(X \in \mathcal{A}_{21}\) and
\(Y \in \mathcal{B}\). -/
theorem bilinear_orthogonality_of_eq_six_of_fourteen_le_codim
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW14 : 14 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {Z₀ B P P₂ P' C : Mat6}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) (hB : B ∈ wordSpan K 1) (hBne : B ≠ 0) (hBZ₀ : B * Z₀ = 0)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP₂h : P₂ᴴ = P₂) (hP₂idem : P₂ * P₂ = P₂)
    (hP₂range : LinearMap.range P₂.mulVecLin = LinearMap.range Z₀ᴴ.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin)
    (hC : C ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6))
    (hCnotB : C ∉ Submodule.span ℂ ({B} : Set Mat6)) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let S₀ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P)
    let KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let A₂₁ : Submodule ℂ Mat6 := S₀.map (rectTwoSidedMul (1 - P') P)
    let Bblk : Submodule ℂ Mat6 := KB.map (rectTwoSidedMul P (1 - P))
    let C₂₂ : Mat6 := (1 - P') * C * (1 - P)
    C₂₂ ≠ 0 ∧
    Module.finrank ℂ Bblk = 4 ∧
    (∀ Y ∈ Bblk, Y ≠ 0 → 2 ≤ Y.rank) ∧
    (∀ X ∈ A₂₁, ∀ Y ∈ Bblk, (C₂₂ᴴ * X * Y).trace = 0) := by
  intro W S₀ KB A₂₁ Bblk C₂₂
  obtain ⟨_, _, _, _, hB3, _, _, _, _, hKB4, _, _, _, _, _, _, hKB_disj⟩ :=
    exactStruct_of_eq_six_of_fourteen_le_codim K hPI hW14
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP₂h hP₂idem hP₂range
      hP'h hP'idem hP'range
  obtain ⟨hP3, _, _, hQ'3, hBP, hBQ, _, hQ'B⟩ :=
    proj_ids_of_rank_three hB3 hPidem hPrange hP'idem hP'range
  set Q : Mat6 := 1 - P; set Q' : Mat6 := 1 - P'
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hCQ : C * Q = C := by simp [Q, mul_sub, show C * P = 0 from hC.2]
  have hPZ_of_BZ : ∀ Z : Mat6, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0; rw [← col_mul_eq_mulVec_col, hBZ]; rfl
  have hC₂₂_ne : C₂₂ ≠ 0 := fun h0 ↦ by
    have hQ'C : Q' * C = 0 := by have h1 : Q' * C * Q = 0 := h0; rwa [mul_assoc, hCQ] at h1
    have hliBC : LinearIndependent ℂ ![B, C] := by
      rw [Fintype.linearIndependent_iff]; intro a ha t
      have hsum : a 0 • B + a 1 • C = 0 := by simpa [Fin.sum_univ_two] using ha
      have ha1 : a 1 = 0 := by
        by_contra hne
        have hCeq : C = (-(a 0 / a 1)) • B := by
          ext i j; have hij := congrFun (congrFun hsum i) j
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
          field_simp [hne]; linear_combination hij
        exact hCnotB (hCeq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self B))
      rw [ha1, zero_smul, add_zero] at hsum
      fin_cases t; exacts [(smul_eq_zero.mp hsum).resolve_right hBne, ha1]
    have hle1 := (pairwise_ker_inter_le_one_and_disjoint_of_eq_six_of_fourteen_le_codim
      K hPI hW14 hQ'h hQ'idem hQ'3 hB hQ'B hC.1 hQ'C hliBC).1
    have hPle : LinearMap.range P.mulVecLin ≤
        (LinearMap.ker B.mulVecLin ⊓ LinearMap.ker C.mulVecLin :
          Submodule ℂ (Fin 6 → ℂ)) := by
      rintro _ ⟨v, rfl⟩
      exact ⟨by change B *ᵥ (P *ᵥ v) = 0; rw [mulVec_mulVec, hBP, zero_mulVec],
        by change C *ᵥ (P *ᵥ v) = 0; rw [mulVec_mulVec, show C * P = 0 from hC.2]; simp⟩
    have hP_le1 := Submodule.finrank_mono hPle
    rw [Matrix.finrank_range_mulVecLin] at hP_le1
    omega
  have hBblk_inj : Function.Injective ((rectTwoSidedMul P Q).domRestrict KB) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨Z, hZKB⟩ hPZQ ↦ Subtype.ext <| by
      have hPZ : P * Z = Z := hPZ_of_BZ Z hZKB.2
      have hZQ : Z * Q = 0 := by simpa [hPZ] using (show P * Z * Q = 0 from hPZQ)
      have hZP : Z * P = Z := (sub_eq_zero.mp (by simpa [Q, mul_sub] using hZQ)).symm
      have hZBh : Z * Bᴴ = 0 := by
        rw [← hZP, mul_assoc,
          show P * Bᴴ = 0 by simpa [conjTranspose_mul, hPh] using congrArg conjTranspose hBP,
          mul_zero]
      have hmem : Z ∈ (KB ⊓ (W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ) :
          Submodule ℂ Mat6)) := ⟨hZKB, hZKB.1, hZBh⟩
      exact (Submodule.mem_bot ℂ).mp (hKB_disj ▸ hmem)
  have hBblk_4 : Module.finrank ℂ Bblk = 4 := by
    rw [show Bblk = LinearMap.range ((rectTwoSidedMul P Q).domRestrict KB) by ext X; simp [Bblk, Q],
      LinearMap.finrank_range_of_inj hBblk_inj]; exact hKB4
  have hBblk_no1 : ∀ Y ∈ Bblk, Y ≠ 0 → 2 ≤ Y.rank := by
    rintro _ ⟨Z, hZKB, rfl⟩ hne
    have hYeq : P * Z * Q = Z * Q := by rw [hPZ_of_BZ Z hZKB.2]
    have hBZh_V := mul_mem_orth_conjKrausSpan K hB
      (conjTranspose_mem_orthogonal_confusabilitySpan K hZKB.1)
    have hBZh_ne : B * Zᴴ ≠ 0 := fun h0 ↦ hne <| by
      have hZP : Z * P = Z := by
        simpa [conjTranspose_mul, hPh] using congrArg conjTranspose (hPZ_of_BZ Zᴴ h0)
      change P * Z * Q = 0; rw [hYeq, show Q = 1 - P from rfl, mul_sub, mul_one, hZP, sub_self]
    have hge2 := one_lt_rank_of_mem_orth_conjKrausSpan K hPI hBZh_V hBZh_ne
    have hrk_le : (B * Zᴴ).rank ≤ (P * Z * Q).rank := by
      have hEq : B * Zᴴ = B * (P * Z * Q)ᴴ := by
        rw [hYeq, conjTranspose_mul, hQh, ← mul_assoc, hBQ]
      rw [hEq, ← rank_conjTranspose (P * Z * Q)]; exact rank_mul_le_right B (P * Z * Q)ᴴ
    change 2 ≤ (P * Z * Q).rank; omega
  have hbilin : ∀ X ∈ A₂₁, ∀ Y ∈ Bblk, (C₂₂ᴴ * X * Y).trace = 0 := by
    rintro _ ⟨A, hAS₀, rfl⟩ _ ⟨Z, hZKB, rfl⟩
    have hQCh : Q * Cᴴ = Cᴴ := by
      simpa [conjTranspose_mul, hQh] using congrArg conjTranspose hCQ
    have hQ'AP : Q' * A * P = A * P := by
      change (1 - P') * A * P = A * P
      rw [sub_mul, one_mul, sub_mul, show P' * A * P = 0 from hAS₀.2, sub_zero]
    have hPZ : P * Z = Z := hPZ_of_BZ Z hZKB.2
    have hQ'2AP : Q' * (Q' * A * P) = A * P := by
      rw [← mul_assoc, ← mul_assoc, hQ'idem]; exact hQ'AP
    change ((Q' * C * Q)ᴴ * (Q' * A * P) * (P * Z * Q)).trace = 0
    calc ((Q' * C * Q)ᴴ * (Q' * A * P) * (P * Z * Q)).trace
        = ((Q * Cᴴ) * (Q' * (Q' * A * P)) * ((P * Z) * Q)).trace := by
            simp only [conjTranspose_mul, hQh, hQ'h, mul_assoc]
      _ = ((Cᴴ * A * Z) * Q).trace := by
            rw [hQCh, hQ'2AP, hPZ, ← mul_assoc Cᴴ A P, mul_assoc (Cᴴ * A) P (Z * Q),
              ← mul_assoc P Z Q, hPZ, ← mul_assoc (Cᴴ * A) Z Q]
      _ = (Q * (Cᴴ * A * Z)).trace := trace_mul_comm _ Q
      _ = ((Cᴴ * A) * Z).trace := by rw [← mul_assoc Q, ← mul_assoc Q, hQCh]
      _ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hZKB.1 (Cᴴ * A)
            (conjTranspose_mul_mem_confusabilitySpan K hC.1 hAS₀.1)
  exact ⟨hC₂₂_ne, hBblk_4, hBblk_no1, hbilin⟩

/-- **Unconditional bilinear orthogonality and invertibility of \(Q' C Q\) at
\(D = 6, r = 11, \dim W = 14\).** For every \(C \in K_P^{\mathrm{right}} \setminus \mathbb{C} B\),
the compressed block \(C_{22} = Q' C Q\) is nonzero, satisfies
\(\operatorname{tr}(C_{22}^\dagger X Y) = 0\) for all \(X \in \mathcal{A}_{21}\) and
\(Y \in \mathcal{B} = \{P Z Q : Z \in K_B\}\) (where \(\dim_{\mathbb{C}} \mathcal{B} = 4\) avoids
rank \(1\)), and has full compressed rank \(\operatorname{rank}(Q' C Q) = 3\). -/
theorem bilinear_orthogonality_and_rank_three_of_eq_six_of_fourteen_le_codim
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW14 : 14 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {Z₀ B P P₂ P' C : Mat6}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) (hB : B ∈ wordSpan K 1) (hBne : B ≠ 0) (hBZ₀ : B * Z₀ = 0)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP₂h : P₂ᴴ = P₂) (hP₂idem : P₂ * P₂ = P₂)
    (hP₂range : LinearMap.range P₂.mulVecLin = LinearMap.range Z₀ᴴ.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin)
    (hC : C ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6))
    (hCnotB : C ∉ Submodule.span ℂ ({B} : Set Mat6)) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let S₀ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P)
    let KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let A₂₁ : Submodule ℂ Mat6 := S₀.map (rectTwoSidedMul (1 - P') P)
    let Bblk : Submodule ℂ Mat6 := KB.map (rectTwoSidedMul P (1 - P))
    let C₂₂ : Mat6 := (1 - P') * C * (1 - P)
    C₂₂ ≠ 0 ∧
    Module.finrank ℂ Bblk = 4 ∧
    (∀ Y ∈ Bblk, Y ≠ 0 → 2 ≤ Y.rank) ∧
    (∀ X ∈ A₂₁, ∀ Y ∈ Bblk, (C₂₂ᴴ * X * Y).trace = 0) ∧
    C₂₂.rank = 3 := by
  intro W S₀ KB A₂₁ Bblk C₂₂
  obtain ⟨_, _, _, _, hB3, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    exactStruct_of_eq_six_of_fourteen_le_codim K hPI hW14
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP₂h hP₂idem hP₂range
      hP'h hP'idem hP'range
  obtain ⟨_, _, _, _, _, hA₂₁_4, hA₂₁_no1, _⟩ :=
    s0_block_filtration_exact_of_eq_six_of_fourteen_le_codim K hPI hW14
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP₂h hP₂idem hP₂range
      hP'h hP'idem hP'range
  obtain ⟨hC₂₂_ne, hBblk_4, hBblk_no1, hbilin⟩ :=
    bilinear_orthogonality_of_eq_six_of_fourteen_le_codim K hPI hW14
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP₂h hP₂idem hP₂range
      hP'h hP'idem hP'range hC hCnotB
  obtain ⟨hP3, _, hQ3, hQ'3, _, _, _, _⟩ :=
    proj_ids_of_rank_three hB3 hPidem hPrange hP'idem hP'range
  set Q : Mat6 := 1 - P; set Q' : Mat6 := 1 - P'
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hC₂₂_le3 : C₂₂.rank ≤ 3 :=
    (rank_mul_le_left (Q' * C) Q).trans ((rank_mul_le_left Q' C).trans_eq hQ'3)
  have hC₂₂_ge3 : 3 ≤ C₂₂.rank := by
    by_contra hlt
    have hrC_pos : 1 ≤ C₂₂.rank := one_le_rank_of_ne_zero hC₂₂_ne
    set rC := C₂₂.rank
    obtain ⟨PE, hPEh, hPEidem, hPErank, hPErange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.range C₂₂.mulVecLin)
    obtain ⟨PF, hPFh, hPFidem, hPFrank, hPFrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.range C₂₂ᴴ.mulVecLin)
    have hPErk : PE.rank = rC := by simpa only [Matrix.finrank_range_mulVecLin] using hPErank
    have hPFrk : PF.rank = rC :=
      (hPFrank.trans (Matrix.finrank_range_mulVecLin _)).trans (rank_conjTranspose C₂₂)
    have hQ'PE : Q' * PE = PE := proj_mul_eq_self_of_col_mem_range hQ'idem fun j ↦ by
      obtain ⟨v, hv⟩ : PE.col j ∈ LinearMap.range C₂₂.mulVecLin :=
        hPErange ▸ ⟨Pi.single j 1, by ext a; simp⟩
      rw [← hv]; exact ⟨(C * Q) *ᵥ v, by
        change Q' *ᵥ ((C * Q) *ᵥ v) = (Q' * C * Q) *ᵥ v; simp [mulVec_mulVec, mul_assoc]⟩
    have hPEQ' : PE * Q' = PE := by
      simpa [conjTranspose_mul, hPEh, hQ'h] using congrArg conjTranspose hQ'PE
    have hQPF : Q * PF = PF := proj_mul_eq_self_of_col_mem_range hQidem fun j ↦ by
      obtain ⟨v, hv⟩ : PF.col j ∈ LinearMap.range C₂₂ᴴ.mulVecLin :=
        hPFrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
      rw [← hv]; exact ⟨(Cᴴ * Q') *ᵥ v, by
        change Q *ᵥ ((Cᴴ * Q') *ᵥ v) = (Q' * C * Q)ᴴ *ᵥ v
        simp [conjTranspose_mul, hQh, hQ'h, mulVec_mulVec, mul_assoc]⟩
    have hPFQ : PF * Q = PF := by
      simpa [conjTranspose_mul, hPFh, hQh] using congrArg conjTranspose hQPF
    have hPFC22h : PF * C₂₂ᴴ = C₂₂ᴴ :=
      proj_mul_eq_self_of_col_mem_range hPFidem fun j ↦
        hPFrange.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
    set R₁ : Mat6 := Q' - PE; set R₂ : Mat6 := Q - PF
    have hR₁_rank : R₁.rank = 3 - rC := by
      have h := rank_sub_proj_eq hQ'idem hPEidem hQ'PE hPEQ'
      change R₁.rank + PE.rank = Q'.rank at h; omega
    have hR₂_rank : R₂.rank = 3 - rC := by
      have h := rank_sub_proj_eq hQidem hPFidem hQPF hPFQ
      change R₂.rank + PF.rank = Q.rank at h; omega
    let f₁ := LinearMap.mulLeft ℂ C₂₂ᴴ; let f₂ := LinearMap.mulRight ℂ PF
    have hker1_le : (A₂₁ ⊓ LinearMap.ker f₁ : Submodule ℂ Mat6) ≤
        LinearMap.range (rectTwoSidedMul R₁ P) := by
      rintro X ⟨⟨A, _, rfl⟩, hC22hX⟩
      have hPEX : PE * (Q' * A * P) = 0 := Matrix.ext fun i j ↦ by
        obtain ⟨v, hv⟩ : PE.col i ∈ LinearMap.range C₂₂.mulVecLin :=
          hPErange ▸ ⟨Pi.single i 1, by ext a; simp⟩
        have h1 : (PE * (Q' * A * P)) i j =
            dotProduct (star (PE.col i)) ((Q' * A * P).col j) := by
          simp only [Matrix.mul_apply, dotProduct, Pi.star_apply, col_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [show star (PE k i) = PE i k by
              simpa [conjTranspose_apply] using congrFun (congrFun hPEh i) k]
        rw [h1, ← hv, mulVecLin_apply, star_mulVec, ← dotProduct_mulVec,
          show C₂₂ᴴ *ᵥ (Q' * A * P).col j = 0 by
            rw [← col_mul_eq_mulVec_col, show C₂₂ᴴ * (Q' * A * P) = 0 from hC22hX]; rfl,
          dotProduct_zero]; rfl
      refine ⟨Q' * A * P, ?_⟩
      change R₁ * (Q' * A * P) * P = Q' * A * P
      have hR1X : R₁ * (Q' * A * P) = Q' * A * P := by
        calc (Q' - PE) * (Q' * A * P) = Q' * (Q' * A * P) - PE * (Q' * A * P) := sub_mul Q' PE _
          _ = Q' * A * P := by rw [← mul_assoc, ← mul_assoc, hQ'idem, hPEX, sub_zero]
      rw [hR1X, mul_assoc, hPidem]
    have hker1_dim : Module.finrank ℂ
        (A₂₁ ⊓ LinearMap.ker f₁ : Submodule ℂ Mat6) ≤ 2 * (2 - rC) := by
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := R₁) (B := P) (t := 1)
        (U := A₂₁ ⊓ LinearMap.ker f₁) hker1_le
        (fun X hX hne ↦ by have := hA₂₁_no1 X hX.1 hne; omega)
      rw [hR₁_rank, hP3] at h; omega
    have hker2_le : (Bblk ⊓ LinearMap.ker f₂ : Submodule ℂ Mat6) ≤
        LinearMap.range (rectTwoSidedMul P R₂) := by
      rintro Y ⟨⟨Z, _, rfl⟩, hYPF⟩
      refine ⟨P * Z * Q, ?_⟩
      change P * (P * Z * Q) * R₂ = P * Z * Q
      have hYPF' : P * Z * Q * PF = 0 := hYPF
      calc P * (P * Z * Q) * (Q - PF) = (P * P) * Z * (Q * (Q - PF)) := by simp only [mul_assoc]
        _ = P * Z * (Q - PF) := by rw [hPidem, mul_sub, hQidem, hQPF]
        _ = P * Z * Q - P * Z * PF := by rw [mul_sub]
        _ = P * Z * Q := by
              rw [show P * Z * PF = P * Z * Q * PF by rw [mul_assoc (P * Z), hQPF], hYPF', sub_zero]
    have hker2_dim : Module.finrank ℂ
        (Bblk ⊓ LinearMap.ker f₂ : Submodule ℂ Mat6) ≤ 2 * (2 - rC) := by
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := R₂) (t := 1)
        (U := Bblk ⊓ LinearMap.ker f₂) hker2_le
        (fun Y hY hne ↦ by have := hBblk_no1 Y hY.1 hne; omega)
      rw [hP3, hR₂_rank] at h; omega
    have hrn1 := finrank_map_add_inf_ker A₂₁ f₁
    have hrn2 := finrank_map_add_inf_ker Bblk f₂
    let M₁ : Submodule ℂ Mat6 := A₂₁.map f₁
    let M₂ : Submodule ℂ Mat6 :=
      { carrier := {M | Mᴴ ∈ Bblk.map f₂}
        zero_mem' := ⟨0, Bblk.zero_mem, by simp⟩
        add_mem' := fun h1 h2 ↦ by
          change (_ + _)ᴴ ∈ Bblk.map f₂; rw [conjTranspose_add]
          exact (Bblk.map f₂).add_mem h1 h2
        smul_mem' := fun c X h ↦ by
          change (c • X)ᴴ ∈ Bblk.map f₂; rw [conjTranspose_smul]
          exact (Bblk.map f₂).smul_mem (star c) h }
    have hM₂_dim : Module.finrank ℂ M₂ = Module.finrank ℂ (Bblk.map f₂) :=
      finrank_eq_of_conjTranspose_iff
        (fun M h ↦ by change (Mᴴ)ᴴ ∈ Bblk.map f₂; simpa using h) (fun _ h ↦ h)
    have hM₁_le : M₁ ≤ LinearMap.range (rectTwoSidedMul PF P) := by
      rintro _ ⟨_, ⟨A, _, rfl⟩, rfl⟩
      refine ⟨C₂₂ᴴ * (Q' * A * P), ?_⟩
      change PF * (C₂₂ᴴ * (Q' * A * P)) * P = C₂₂ᴴ * (Q' * A * P)
      rw [← mul_assoc PF, hPFC22h, mul_assoc, mul_assoc, hPidem]
    have hM₂_le : M₂ ≤ LinearMap.range (rectTwoSidedMul PF P) := by
      rintro M ⟨_, ⟨Z, _, rfl⟩, hMeq⟩
      have h2 := congrArg conjTranspose (show Mᴴ = (P * Z * Q) * PF from hMeq.symm)
      rw [conjTranspose_conjTranspose, conjTranspose_mul, hPFh] at h2
      have h3 : (P * Z * Q)ᴴ * P = (P * Z * Q)ᴴ := by
        simp only [conjTranspose_mul, hPh, mul_assoc, hPidem]
      refine ⟨(P * Z * Q)ᴴ, ?_⟩
      change PF * (P * Z * Q)ᴴ * P = M; rw [mul_assoc, h3, ← h2]
    have hM_disj : M₁ ⊓ M₂ = ⊥ := by
      rw [eq_bot_iff]; rintro M ⟨⟨X, hXA, hMX⟩, ⟨Y, hYB, hMY⟩⟩; rw [Submodule.mem_bot]
      refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
      calc (Mᴴ * M).trace = ((Y * PF) * (C₂₂ᴴ * X)).trace := by rw [← hMY, ← hMX]; rfl
        _ = (Y * ((PF * C₂₂ᴴ) * X)).trace := by simp only [mul_assoc]
        _ = (C₂₂ᴴ * X * Y).trace := by rw [hPFC22h, trace_mul_comm Y, mul_assoc]
        _ = 0 := hbilin X hXA Y hYB
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq M₁ M₂
    rw [hM_disj, finrank_bot, add_zero] at hgr
    have hran_amb : Module.finrank ℂ (LinearMap.range (rectTwoSidedMul PF P)) = 3 * rC := by
      rw [finrank_range_rectTwoSidedMul_eq PF P hPh, hPFrk, hP3, mul_comm]
    have hle_amb := (Submodule.finrank_mono (sup_le hM₁_le hM₂_le)).trans_eq hran_amb
    change Module.finrank ℂ M₁ + _ = Module.finrank ℂ A₂₁ at hrn1
    rw [hA₂₁_4] at hrn1; rw [hBblk_4] at hrn2; omega
  exact ⟨hC₂₂_ne, hBblk_4, hBblk_no1, hbilin, le_antisymm hC₂₂_le3 hC₂₂_ge3⟩

end Kraus

end
