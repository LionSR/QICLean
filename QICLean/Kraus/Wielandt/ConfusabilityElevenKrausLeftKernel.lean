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

The use of these results for zero-error capacities is described in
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
    let W₀ := W ⊓ LinearMap.ker (rectTwoSidedMul (1 - PD) (1 - PD))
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
    range_eq_of_mul_eq_self_of_rank_le hR''D (hR''3.trans hD3.symm).le
  have hKR''_le3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ R'') : Submodule ℂ Mat6) ≤ 3 :=
    finrank_leftKernel_le_three_of_eq_six_of_krausRank_eq_eleven K hPI hr11 hR''h hR''3
  have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hR''h hDrange.symm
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
        have hrn := Matrix.rank_add_finrank_ker D
        omega
      rw [← Matrix.finrank_range_mulVecLin ZD]
      exact (Submodule.finrank_mono hsub).trans_eq hker3
    omega
  obtain ⟨P₂, hP₂h, hP₂idem, _, hP₂range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range ZDᴴ.mulVecLin)
  obtain ⟨_, _, _, _, _, hKPD2, _, _, _, hKD4, hU'4, hDW_eq, hDW10, hKR''3, hQ6, hW₀eq,
    hdisj⟩ := exactStruct_of_eq_six_of_fourteen_le_codim K hPI hW14
      hZDKD.1 hZD3 hD hDne hZDKD.2 hPDh hPDidem hPDrange hP₂h hP₂idem hP₂range
      hR''h hDrange.symm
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
      hP'h hP'range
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
  have h := finrank_ker_inf_ker_add_le_of_linearIndependent (k := 2) hR'idem
    (fun A hA hAne ↦ by have := hno2 A hA hAne; omega) hC₁ hR'C₁ hC₂ hR'C₂ hli
    fun P₁ hP₁h hP₁idem hP₁3 hP₁range hne ↦ by
      obtain ⟨_, _, _, _, _, _, hKC₁4, _⟩ :=
        exactStruct_of_mem_leftKernel_of_eq_six_of_fourteen_le_codim
          K hPI hW14 hR'h hR'idem hR'3 hC₁ hR'C₁ (hli.ne_zero 0) hP₁h hP₁idem hP₁range
      exact two_le_rank_mulRight_of_eq_six_of_kerMulLeft_ne_bot K hPI hP₁idem
        (hP₁3.trans hR'3) hP₁range (fun h0 ↦ by rw [h0, finrank_bot] at hKC₁4; omega) hC₂ hne
  have hle1 : Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
      Submodule ℂ (Fin 6 → ℂ)) ≤ 1 := by omega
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
