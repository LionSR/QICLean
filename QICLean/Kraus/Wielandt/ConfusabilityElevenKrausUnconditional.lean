/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityElevenKrausLeftKernel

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

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.s0_block_filtration_exact_of_eq_six_of_fourteen_le_codim`

## References

* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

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

end Kraus

end
