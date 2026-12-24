/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
public import QICLean.Kraus.Wielandt.ConfusabilityKrausRankBound
import QICLean.Kraus.Wielandt.ConfusabilityElevenKrausRigidity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityExactStructure
import QICLean.Kraus.Wielandt.ConfusabilityFlagProduct
import QICLean.Kraus.Wielandt.ConfusabilityFullRankForcing
import QICLean.Kraus.Wielandt.ConfusabilityRightProjectionRigidity
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotSlice

/-!
# Unconditional \(D = 6, r = 11, \dim W = 14\) left-kernel rigidity and structural inheritance

Establishes the unconditional (no trace preservation, no \(C_0(E_K) > 0\)) left-kernel structural
inheritance, dual left-kernel freeze, and pairwise kernel-intersection ceiling on the extremal
\(D = 6, r = 11, \dim_{\mathbb{C}} S(K)^\perp = 14\) boundary:

1. **Left-kernel structural inheritance:** for any rank-\(3\) orthogonal projection
   \(R' \in M_6(\mathbb{C})\) and any nonzero \(D \in K_{R'}^{\mathrm{left}}\),
   \(\operatorname{rank}(D) = 3\), \(\operatorname{ran}(D) = \operatorname{ran}(1 - R')\),
   \(D\) admits a rank-\(3\) annihilator \(Z_D \in W\), \(\dim K_{1 - R'}^{\mathrm{left}} = 3\),
   and \(D\) inherits the complete exact structural lock.
2. **Dual left-kernel freeze:** for any rank-\(3\) pair \((Z_0, B)\) with orthogonal projections
   \(P, P_2, P'\) (\(Q' = 1 - P'\)), both \(\dim K_{P'}^{\mathrm{left}} = 3\) and
   \(\dim K_{Q'}^{\mathrm{left}} = 3\) are frozen unconditionally, and every nonzero element of
   either left kernel inherits the full exact structural lock.
3. **Pairwise kernel-intersection ceiling and annihilator disjointness:** any linearly independent
   \(C_1, C_2 \in K_{R'}^{\mathrm{left}}\) satisfy \(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2)
   \le 1\) and \(K_{C_1} \cap K_{C_2} = \{0\}\).

**Scope restriction (general dimension \(D \ge 6\)):** establishes the unconditional left-kernel
inheritance, dual left-kernel freeze, and pairwise kernel-intersection bounds on the extremal
\(D = 6, r = 11, \dim_{\mathbb{C}} S(K^{[n]})^\perp = 14\) boundary; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exactStruct_of_mem_leftKernel_of_eq_six_of_fourteen_le_codim`
* `Kraus.finrank_dualLeftKernel_eq_three_and_inherit_of_eq_six_of_fourteen_le_codim`
* `Kraus.pairwise_ker_inter_le_one_and_disjoint_of_eq_six_of_fourteen_le_codim`

## References

* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Auxiliary unconditional \(D = 6, \dim W = 14\) invariants -/

private lemma basicInvariants_of_eq_six_of_fourteen_le_codim {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW14 : 14 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))) :
    krausRank K = 11 ∧ (∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank) ∧
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) = 14 := by
  have hWle14 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 14 := by
    have h := finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt (D := 6) (by omega) K hPI
    have hsq : Nat.sqrt (2 * 6 - 2) = 3 :=
      Nat.eq_of_le_of_lt_succ (Nat.le_sqrt.mpr (by omega)) (Nat.sqrt_lt.mpr (by omega))
    rw [hsq] at h; exact h
  have hr_ge11 : 11 ≤ krausRank K := by
    have := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI; omega
  have hr_lt12 : krausRank K < 12 := by
    by_contra h
    have := finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_twelve_le_krausRank
      K hPI (by omega)
    omega
  have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h
    have := finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
      K hPI hA hAne (by omega)
    omega
  exact ⟨by omega, hno2, le_antisymm hWle14 hW14⟩

/-! ### Left-kernel structural inheritance and dual left-kernel freeze -/

/-- **Unconditional left-kernel structural inheritance at \(D = 6, r = 11, \dim W = 14\).** For
every positivity-improving finite Kraus family \(K\) on \(M_6(\mathbb{C})\) with
\(\dim_{\mathbb{C}} S(K)^\perp \ge 14\) (without trace preservation or \(C_0(E_K) > 0\)), any
rank-\(3\) orthogonal projection \(R'\) and any nonzero \(D \in K_{R'}^{\mathrm{left}}\) obey
\(\operatorname{rank}(D) = 3\), \(\operatorname{ran}(D) = \operatorname{ran}(1 - R')\),
\(\dim_{\mathbb{C}} K_{1 - R'}^{\mathrm{left}} = 3\), admit a rank-\(3\) annihilator
\(Z_D \in K_D\), and inherit the complete exact structural lock for \((Z_D, D, P_D, 1 - R')\). -/
theorem exactStruct_of_mem_leftKernel_of_eq_six_of_fourteen_le_codim
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW14 : 14 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {R' D PD : Mat6} (hR'h : R'ᴴ = R') (hR'idem : R' * R' = R') (hR'3 : R'.rank = 3)
    (hD : D ∈ wordSpan K 1) (hR'D : R' * D = 0) (hDne : D ≠ 0)
    (hPDh : PDᴴ = PD) (hPDidem : PD * PD = PD)
    (hPDrange : LinearMap.range PD.mulVecLin = LinearMap.ker D.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - PD) (1 - PD)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - PD))
    let KD : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ D)
    let KDadj : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Dᴴ)
    D.rank = 3 ∧
    LinearMap.range D.mulVecLin = LinearMap.range (1 - R').mulVecLin ∧
    (∃ ZD ∈ W, ZD.rank = 3 ∧ D * ZD = 0) ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ PD) : Submodule ℂ Mat6) = 2 ∧
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PD) (1 - PD))) = 6 ∧
    Module.finrank ℂ U' = 4 ∧
    Module.finrank ℂ KD = 4 ∧
    W.map (LinearMap.mulLeft ℂ D) =
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ D) : Submodule ℂ Mat6) ∧
    Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ D)) = 10 ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - R')) : Submodule ℂ Mat6) = 3 ∧
    W₀ = KD ⊔ KDadj ∧ KD ⊓ KDadj = ⊥ := by
  intro W V W₀ U' KD KDadj
  obtain ⟨hr11, hno2, hW14eq⟩ := basicInvariants_of_eq_six_of_fourteen_le_codim K hPI hW14
  change Module.finrank ℂ W = 14 at hW14eq
  set R'' : Mat6 := 1 - R'
  have hR''h : R''ᴴ = R'' := by simp [R'', hR'h]
  have hR''idem : R'' * R'' = R'' := by simp [R'', mul_sub, sub_mul, hR'idem]
  have hR''3 : R''.rank = 3 := by rw [rank_one_sub_idem hR'idem, hR'3]
  have hR''D : R'' * D = D := by simp [R'', sub_mul, hR'D]
  have hD3 : D.rank = 3 :=
    le_antisymm ((hR''D ▸ rank_mul_le_left R'' D).trans_eq hR''3) (hno2 D hD hDne)
  have hDrange : LinearMap.range D.mulVecLin = LinearMap.range R''.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨D *ᵥ v, by
            change R'' *ᵥ (D *ᵥ v) = D *ᵥ v; rw [mulVec_mulVec, hR''D]⟩)
      (by simp only [Matrix.finrank_range_mulVecLin, hD3, hR''3])
  have hKR''_le3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ R'') : Submodule ℂ Mat6) ≤ 3 :=
    finrank_leftKernel_le_three_of_eq_six_of_krausRank_eq_eleven K hPI hr11 hR''h hR''3
  have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hR''h hR''idem hDrange.symm
  change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ D) : Submodule ℂ Mat6) +
    krausRank K = D.rank * 6 + Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ R'') : Submodule ℂ Mat6) at hident
  have hDW_le : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ D)) ≤
      Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ D) : Submodule ℂ Mat6) :=
    Submodule.finrank_mono fun _ ⟨Z, hZW, hEq⟩ ↦
      hEq ▸ ⟨mul_mem_orth_conjKrausSpan K hD hZW, Z, rfl⟩
  have hrnD := finrank_map_add_inf_ker W (LinearMap.mulLeft ℂ D)
  change Module.finrank ℂ _ + Module.finrank ℂ KD = Module.finrank ℂ W at hrnD
  have hKD_ne : KD ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hrnD; rw [hD3, hr11] at hident; omega
  obtain ⟨ZD, hZDKD, hZDne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKD_ne
  have hZD3 : ZD.rank = 3 := by
    have hge3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZDne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZDKD.1)
    have hle3 : ZD.rank ≤ 3 := by
      have hsub : LinearMap.range ZD.mulVecLin ≤ LinearMap.ker D.mulVecLin := by
        rintro _ ⟨v, rfl⟩; change D *ᵥ (ZD *ᵥ v) = 0
        rw [mulVec_mulVec, show D * ZD = 0 from hZDKD.2, zero_mulVec]
      have hker3 : Module.finrank ℂ (LinearMap.ker D.mulVecLin) = 3 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn
        omega
      rw [← Matrix.finrank_range_mulVecLin ZD]
      exact (Submodule.finrank_mono hsub).trans_eq hker3
    omega
  obtain ⟨P₂, hP₂h, hP₂idem, _, hP₂range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range ZDᴴ.mulVecLin)
  obtain ⟨_, _, _, _, _, hKPD2, _, _, _, hKD4, hU'4, hDW_eq, hDW10, hKR''3, hQ6, hW₀eq,
    hdisj⟩ := exactStruct_of_eq_six_of_fourteen_le_codim K hPI hW14
      hZDKD.1 hZD3 hD hDne hZDKD.2 hPDh hPDidem hPDrange hP₂h hP₂idem hP₂range
      hR''h hR''idem hDrange.symm
  exact ⟨hD3, hDrange, ⟨ZD, hZDKD.1, hZD3, hZDKD.2⟩, hKPD2, hQ6, hU'4, hKD4, hDW_eq, hDW10,
    hKR''3, hW₀eq, hdisj⟩

/-- **Unconditional dual left-kernel freeze and symmetric inheritance at
\(D = 6, r = 11, \dim W = 14\).** For any rank-\(3\) pair \((Z_0, B)\) with orthogonal
projections \(P, P_2, P'\) (\(Q' = 1 - P'\)), both \(\dim_{\mathbb{C}} K_{P'}^{\mathrm{left}} = 3\)
and \(\dim_{\mathbb{C}} K_{Q'}^{\mathrm{left}} = 3\) are frozen unconditionally, and every nonzero
element of either \(K_{P'}^{\mathrm{left}}\) or \(K_{Q'}^{\mathrm{left}}\) inherits the full exact
structural lock. -/
theorem finrank_dualLeftKernel_eq_three_and_inherit_of_eq_six_of_fourteen_le_codim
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
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) = 3 ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) : Submodule ℂ Mat6) = 3 ∧
    (∀ D ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6),
      D ≠ 0 → ∀ PD : Mat6, PDᴴ = PD → PD * PD = PD →
        LinearMap.range PD.mulVecLin = LinearMap.ker D.mulVecLin →
        D.rank = 3 ∧ LinearMap.range D.mulVecLin = LinearMap.range (1 - P').mulVecLin ∧
        Module.finrank ℂ
          (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ D) : Submodule ℂ Mat6) = 4 ∧
        W.map (LinearMap.mulLeft ℂ D) =
          (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ D) : Submodule ℂ Mat6) ∧
        Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ D)) = 10 ∧
        Module.finrank ℂ
          (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ PD) : Submodule ℂ Mat6) = 2 ∧
        Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PD) (1 - PD))) = 6) ∧
    (∀ C ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) :
        Submodule ℂ Mat6),
      C ≠ 0 → ∀ PC : Mat6, PCᴴ = PC → PC * PC = PC →
        LinearMap.range PC.mulVecLin = LinearMap.ker C.mulVecLin →
        C.rank = 3 ∧ LinearMap.range C.mulVecLin = LinearMap.range P'.mulVecLin ∧
        Module.finrank ℂ
          (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat6) = 4 ∧
        W.map (LinearMap.mulLeft ℂ C) =
          (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat6) ∧
        Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ C)) = 10 ∧
        Module.finrank ℂ
          (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ PC) : Submodule ℂ Mat6) = 2 ∧
        Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PC) (1 - PC))) = 6) := by
  intro W V
  obtain ⟨_, _, _, _, hB3, _, _, _, _, _, _, _, _, hKP'3, _, _, _⟩ :=
    exactStruct_of_eq_six_of_fourteen_le_codim K hPI hW14
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP₂h hP₂idem hP₂range
      hP'h hP'idem hP'range
  have hP'3 : P'.rank = 3 := by
    rwa [← Matrix.finrank_range_mulVecLin P', hP'range, Matrix.finrank_range_mulVecLin B]
  set Q' : Mat6 := 1 - P'
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  have hKP'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') :
      Submodule ℂ Mat6) ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hKP'3; omega
  obtain ⟨D₀, hD₀, hD₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKP'ne
  obtain ⟨PD₀, hPD₀h, hPD₀idem, _, hPD₀range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker D₀.mulVecLin)
  obtain ⟨_, _, _, _, _, _, _, _, _, hKQ'3, _, _⟩ :=
    exactStruct_of_mem_leftKernel_of_eq_six_of_fourteen_le_codim K hPI hW14
      hP'h hP'idem hP'3 hD₀.1 hD₀.2 hD₀ne hPD₀h hPD₀idem hPD₀range
  refine ⟨hKP'3, hKQ'3, fun D hD hDne PD hPDh hPDidem hPDrange ↦ ?_,
    fun C hC hCne PC hPCh hPCidem hPCrange ↦ ?_⟩
  · obtain ⟨h1, h2, _, h3, h4, _, h5, h6, h7, _, _, _⟩ :=
      exactStruct_of_mem_leftKernel_of_eq_six_of_fourteen_le_codim K hPI hW14
        hP'h hP'idem hP'3 hD.1 hD.2 hDne hPDh hPDidem hPDrange
    exact ⟨h1, h2, h5, h6, h7, h3, h4⟩
  · obtain ⟨h1, h2, _, h3, h4, _, h5, h6, h7, _, _, _⟩ :=
      exactStruct_of_mem_leftKernel_of_eq_six_of_fourteen_le_codim K hPI hW14
        hQ'h hQ'idem hQ'3 hC.1 hC.2 hCne hPCh hPCidem hPCrange
    rw [show 1 - Q' = P' by simp [Q']] at h2
    exact ⟨h1, h2, h5, h6, h7, h3, h4⟩

/-! ### Pairwise kernel-intersection ceiling and annihilator disjointness -/

/-- **Unconditional pairwise kernel-intersection ceiling and annihilator disjointness at
\(D = 6, r = 11, \dim W = 14\).** For any rank-\(3\) orthogonal projection \(R'\)
and any linearly independent \(C_1, C_2 \in K_{R'}^{\mathrm{left}}\),
\(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) \le 1\) and \(K_{C_1} \cap K_{C_2} = \{0\}\). -/
theorem pairwise_ker_inter_le_one_and_disjoint_of_eq_six_of_fourteen_le_codim
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW14 : 14 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {R' C₁ C₂ : Mat6} (hR'h : R'ᴴ = R') (hR'idem : R' * R' = R') (hR'3 : R'.rank = 3)
    (hC₁ : C₁ ∈ wordSpan K 1) (hR'C₁ : R' * C₁ = 0)
    (hC₂ : C₂ ∈ wordSpan K 1) (hR'C₂ : R' * C₂ = 0)
    (hli : LinearIndependent ℂ ![C₁, C₂]) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
      Submodule ℂ (Fin 6 → ℂ)) ≤ 1 ∧
    ((W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C₁) : Submodule ℂ Mat6) ⊓
      (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C₂) : Submodule ℂ Mat6)) = ⊥ := by
  intro W
  obtain ⟨_, hno2, _⟩ := basicInvariants_of_eq_six_of_fourteen_le_codim K hPI hW14
  have hC₁ne : C₁ ≠ 0 := hli.ne_zero 0
  obtain ⟨P₁, hP₁h, hP₁idem, hP₁rank, hP₁range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker C₁.mulVecLin)
  obtain ⟨hC₁3, hranC₁, _, _, _, _, hKC₁4, _, _, _, _, _⟩ :=
    exactStruct_of_mem_leftKernel_of_eq_six_of_fourteen_le_codim
      K hPI hW14 hR'h hR'idem hR'3 hC₁ hR'C₁ hC₁ne hP₁h hP₁idem hP₁range
  have hkerC₁3 : Module.finrank ℂ (LinearMap.ker C₁.mulVecLin) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker C₁.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn
    omega
  have hP₁3 : P₁.rank = 3 := hP₁rank.trans hkerC₁3
  have hC₂P₁_ne : C₂ * P₁ ≠ 0 := fun h0 ↦ by
    set R'' : Mat6 := 1 - R'; set Q₁ : Mat6 := 1 - P₁
    have hR''3 : R''.rank = 3 := by rw [rank_one_sub_idem hR'idem, hR'3]
    have hQ₁3 : Q₁.rank = 3 := by rw [rank_one_sub_idem hP₁idem, hP₁3]
    have hranC₂_le : LinearMap.range C₂.mulVecLin ≤ LinearMap.range R''.mulVecLin := by
      rintro _ ⟨v, rfl⟩; exact ⟨C₂ *ᵥ v, by
        change R'' *ᵥ (C₂ *ᵥ v) = C₂ *ᵥ v
        rw [mulVec_mulVec]; simp [R'', sub_mul, hR'C₂]⟩
    have hker_le : LinearMap.ker C₁.mulVecLin ≤ LinearMap.ker C₂.mulVecLin := fun v hv ↦ by
      obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hv
      change C₂ *ᵥ v = 0; rw [← hw, mulVecLin_apply, mulVec_mulVec, h0, zero_mulVec]
    let f₁ := (C₁.mulVecLin.domRestrict (LinearMap.range Q₁.mulVecLin)).codRestrict
      (LinearMap.range R''.mulVecLin) fun v ↦ hranC₁ ▸ ⟨v.val, rfl⟩
    let f₂ := (C₂.mulVecLin.domRestrict (LinearMap.range Q₁.mulVecLin)).codRestrict
      (LinearMap.range R''.mulVecLin) fun v ↦ hranC₂_le ⟨v.val, rfl⟩
    have hkerQ : ∀ v ∈ LinearMap.range Q₁.mulVecLin,
        v ∈ LinearMap.ker C₁.mulVecLin → v = 0 := by
      rintro v ⟨u, hu⟩ hvK
      obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hvK
      have hPv : P₁ *ᵥ v = v := by rw [← hw, mulVecLin_apply, mulVec_mulVec, hP₁idem]
      rw [← hPv, ← hu, mulVecLin_apply, mulVec_mulVec,
        show P₁ * Q₁ = 0 by simp [Q₁, mul_sub, hP₁idem], zero_mulVec]
    have hf₁_inj : Function.Injective f₁ := (injective_iff_map_eq_zero _).mpr fun v hfv ↦
      Subtype.ext (hkerQ v.val v.property (congrArg Subtype.val hfv))
    let e₁ := LinearEquiv.ofBijective f₁ ⟨hf₁_inj, LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hf₁_inj).trans
        (by rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, hQ₁3, hR''3])))⟩
    have : Nontrivial (LinearMap.range Q₁.mulVecLin) :=
      Module.finrank_pos_iff.mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (e₁.symm.toLinearMap.comp f₂)
    obtain ⟨⟨v, hvQ⟩, hveig⟩ := hμ.exists_hasEigenvector
    have hCcomb_v : (C₂ - μ • C₁) *ᵥ v = 0 := by
      have h1 := congrArg (fun x ↦ (e₁ x).val) hveig.apply_eq_smul
      have h2 : (e₁ ((e₁.symm.toLinearMap.comp f₂) ⟨v, hvQ⟩)).val = C₂ *ᵥ v := by
        simp [LinearMap.comp_apply, e₁.apply_symm_apply, f₂]
      have h3 : (e₁ (μ • ⟨v, hvQ⟩)).val = μ • (C₁ *ᵥ v) := by rw [e₁.map_smul]; rfl
      rw [h2, h3] at h1; rw [sub_mulVec, smul_mulVec, h1, sub_self]
    have hcomb_ne : C₂ - μ • C₁ ≠ 0 := fun h0 ↦ one_ne_zero <|
      Fintype.linearIndependent_iff.mp hli ![-μ, 1] (by
        simpa [Fin.sum_univ_two, sub_eq_add_neg, add_comm] using h0) 1
    have hlt_ker : LinearMap.ker C₁.mulVecLin < LinearMap.ker (C₂ - μ • C₁).mulVecLin :=
      lt_of_le_of_ne
        (fun w hw ↦ by
          change (C₂ - μ • C₁) *ᵥ w = 0
          rw [sub_mulVec, smul_mulVec, show C₂ *ᵥ w = 0 from hker_le hw,
            show C₁ *ᵥ w = 0 from hw, smul_zero, sub_self])
        (fun hEq ↦ hveig.2 (Subtype.ext (hkerQ v hvQ (hEq ▸ hCcomb_v))))
    have hrn := LinearMap.finrank_range_add_finrank_ker (C₂ - μ • C₁).mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have hge3 := hno2 (C₂ - μ • C₁)
      ((wordSpan K 1).sub_mem hC₂ ((wordSpan K 1).smul_mem μ hC₁)) hcomb_ne
    have hker4 := Submodule.finrank_lt_finrank_of_lt hlt_ker
    rw [Matrix.finrank_range_mulVecLin] at hrn
    omega
  have hKC₁ne : (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C₁) :
      Submodule ℂ Mat6) ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hKC₁4; omega
  have hge2 := two_le_rank_mulRight_of_eq_six_of_kerMulLeft_ne_bot
    K hPI hP₁idem hP₁3 hP₁range hKC₁ne hC₂ hC₂P₁_ne
  let g := C₂.mulVecLin.domRestrict (LinearMap.ker C₁.mulVecLin)
  have hgran : LinearMap.range g = LinearMap.range (C₂ * P₁).mulVecLin := by
    ext y; constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hv
      exact ⟨w, by
        change (C₂ * P₁) *ᵥ w = C₂ *ᵥ v
        rw [← mulVec_mulVec, show P₁ *ᵥ w = v from hw]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨⟨P₁ *ᵥ w, hP₁range ▸ ⟨w, rfl⟩⟩, by simp [g, mulVec_mulVec]⟩
  have hker_eq : (LinearMap.ker g).map (LinearMap.ker C₁.mulVecLin).subtype =
      (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
        Submodule ℂ (Fin 6 → ℂ)) := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, Submodule.mem_inf, g]
    exact ⟨by rintro ⟨⟨v, hv1⟩, hv2, rfl⟩; exact ⟨hv1, hv2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨v, h1⟩, h2, rfl⟩⟩
  have hrng := LinearMap.finrank_range_add_finrank_ker g
  rw [hgran, ← Submodule.finrank_map_subtype_eq (LinearMap.ker C₁.mulVecLin), hker_eq] at hrng
  have hle1 : Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
      Submodule ℂ (Fin 6 → ℂ)) ≤ 1 := by
    rw [Matrix.finrank_range_mulVecLin (C₂ * P₁)] at hrng
    omega
  refine ⟨hle1, ?_⟩
  rw [eq_bot_iff]; rintro Z ⟨⟨hZW, hC₁Z⟩, ⟨_, hC₂Z⟩⟩; rw [Submodule.mem_bot]
  by_contra hZne
  have hge3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
    ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZW)
  have hran_le : LinearMap.range Z.mulVecLin ≤
      (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
        Submodule ℂ (Fin 6 → ℂ)) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨by change C₁ *ᵥ (Z *ᵥ v) = 0
              rw [mulVec_mulVec, show C₁ * Z = 0 from hC₁Z, zero_mulVec],
      by change C₂ *ᵥ (Z *ᵥ v) = 0
         rw [mulVec_mulVec, show C₂ * Z = 0 from hC₂Z, zero_mulVec]⟩
  have hle1' : Z.rank ≤ 1 := by
    rw [← Matrix.finrank_range_mulVecLin Z]
    exact (Submodule.finrank_mono hran_le).trans hle1
  omega

end Kraus

end
