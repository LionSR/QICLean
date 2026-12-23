/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilitySixDimThirteenRightKernel

/-!
# \(D = 6, r = 12\) exact \(S_0\)-block lock and dual left-kernel symmetry

Applies the rank-\(2\) bilinear orthogonality obstruction
(`not_rank_two_bilinear_orth_of_finrank_ge_seven`) on the \(D = 6, r = 12, C_0(E_K) > 0\)
frontier (without assuming trace preservation):

1. **Exact \(S_0\)-block lock
   (`Kraus.finrank_s0_eq_six_of_succShot_eq_six_of_twelve_le_krausRank`):** eliminates
   \(\dim_{\mathbb{C}} S_0(B) = 7\) across every \(d_- \in \{2, 3, 4\}\) (since
   \(\dim_{\mathbb{C}} \mathcal{A}_{21} = 4\) and \(\dim_{\mathbb{C}} \mathcal{B} = 3\) violate
   the rank-\(2\) bilinear ceiling \(6\) against a rank-\(2\) element of \(C_{22}\)), locking
   \(\dim_{\mathbb{C}} S_0(B) = 6\), \(\dim_{\mathbb{C}}(P' S_1(K) P) = 6\),
   \(\dim_{\mathbb{C}} \mathcal{A}_{21} = 3\), \(\dim_{\mathbb{C}} \mathcal{A}_{12} = 6 - d_-\),
   and \(\dim_{\mathbb{C}}(V \cap \operatorname{ran}(Z \mapsto P' Z P)) = 3\) for every rank-\(3\)
   \(B \in S_1(K)\).
2. **Dual bilinear orthogonality
   (`Kraus.dual_bilinear_orth_of_succShot_eq_six_of_twelve_le_krausRank`):** establishes
   \(\operatorname{tr}((P' D P)^\dagger (P' A Q)(Q Z' P)) = 0\) for all
   \(D \in K_{Q'}^{\mathrm{left}}\), \(A \in S_0(B)\), and \(Z' \in K_{B^\dagger}\), with
   \(\mathcal{D}_{11} = P' K_{Q'}^{\mathrm{left}} P\) of dimension \(d_+ - 1\) avoiding rank \(1\)
   and \(\mathcal{B}^\dagger = Q K_{B^\dagger} P\) of dimension \(3\) avoiding rank \(1\).
3. **Dual left-kernel symmetry and pure Type I forcing
   (`Kraus.dual_leftKernel_eq_two_iff_and_typeI_of_succShot_eq_six_of_twelve_le_krausRank`):**
   proves \(d_- = 2 \iff d_+ = 2\) (eliminating \((2, 3), (3, 2), (2, 4), (4, 2)\)) and forces
   every linearly independent pair \(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) to be pure Type I
   (\(\ker C_1 \cap \ker C_2 = \{0\}\)) when \(d_- = 2\).

**Scope restriction (general dimension \(D \ge 6\)):** locks the \(S_0\)-block dimensions and
dual left-kernel symmetry on the remaining \(D = 6, r = 12\) frontier; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.finrank_s0_eq_six_of_succShot_eq_six_of_twelve_le_krausRank`
* `Kraus.dual_bilinear_orth_of_succShot_eq_six_of_twelve_le_krausRank`
* `Kraus.dual_leftKernel_eq_two_iff_and_typeI_of_succShot_eq_six_of_twelve_le_krausRank`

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

/-! ### Auxiliary rank-drop and two-sided duality lemmas -/

private lemma exists_rank_le_two_in_rect_six {A R : Mat6}
    (hAidem : A * A = A) (hA3 : A.rank = 3) (hR3 : R.rank = 3)
    {S : Submodule ℂ Mat6} (hS2 : 2 ≤ Module.finrank ℂ S)
    (hSA : ∀ M ∈ S, M * (1 - A) = 0)
    (hSran : ∀ M ∈ S, LinearMap.range M.mulVecLin ≤ LinearMap.range R.mulVecLin) :
    ∃ M ∈ S, M ≠ 0 ∧ M.rank ≤ 2 := by
  set B : Mat6 := 1 - A
  have hBidem : B * B = B := by simp [B, mul_sub, sub_mul, hAidem]
  have hB3 : B.rank = 3 := by rw [rank_one_sub_idem hAidem, hA3]
  have hBA : B * A = 0 := by simp [B, sub_mul, hAidem]
  let bM := Module.finBasis ℂ S
  let j0 : Fin (Module.finrank ℂ S) := ⟨0, by omega⟩
  let j1 : Fin (Module.finrank ℂ S) := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  let M₁ : Mat6 := (bM j0).val; let M₂ : Mat6 := (bM j1).val
  have hM₁_ne : M₁ ≠ 0 := fun h0 ↦ bM.linearIndependent.ne_zero j0 (Subtype.ext h0)
  by_cases hM₁_rk3 : M₁.rank = 3
  · let g₁ := (M₁.mulVecLin.domRestrict (LinearMap.range A.mulVecLin)).codRestrict
      (LinearMap.range R.mulVecLin) fun v ↦ hSran M₁ (bM j0).property ⟨v.val, rfl⟩
    let g₂ := (M₂.mulVecLin.domRestrict (LinearMap.range A.mulVecLin)).codRestrict
      (LinearMap.range R.mulVecLin) fun v ↦ hSran M₂ (bM j1).property ⟨v.val, rfl⟩
    have hg₁_inj : Function.Injective g₁ := (injective_iff_map_eq_zero _).mpr fun ⟨v, hvA⟩ hgv ↦
      Subtype.ext <| by
        have hkerM₁ : LinearMap.range B.mulVecLin = LinearMap.ker M₁.mulVecLin :=
          Submodule.eq_of_le_of_finrank_eq
            (by rintro _ ⟨w, rfl⟩; simp [mulVec_mulVec, hSA M₁ (bM j0).property])
            (by have hrn := LinearMap.finrank_range_add_finrank_ker M₁.mulVecLin
                rw [Module.finrank_pi, Fintype.card_fin] at hrn
                rw [Matrix.finrank_range_mulVecLin]
                rw [Matrix.finrank_range_mulVecLin] at hrn
                omega)
        have hBv : B *ᵥ v = v := by
          obtain ⟨w, hw⟩ : v ∈ LinearMap.range B.mulVecLin :=
            hkerM₁.symm ▸ (congrArg Subtype.val hgv)
          rw [← hw, mulVecLin_apply, mulVec_mulVec, hBidem]
        obtain ⟨u, hu⟩ := hvA; change v = 0
        rw [← hBv, ← hu, mulVecLin_apply, mulVec_mulVec, hBA, zero_mulVec]
    let eg₁ := LinearEquiv.ofBijective g₁ ⟨hg₁_inj, LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hg₁_inj).trans
        (by simp only [Matrix.finrank_range_mulVecLin]; omega)))⟩
    have : Nontrivial (LinearMap.range A.mulVecLin) :=
      (Module.finrank_pos_iff (R := ℂ)).mp (by simp only [Matrix.finrank_range_mulVecLin]; omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (eg₁.symm.toLinearMap.comp g₂)
    obtain ⟨⟨v, hvA⟩, hveig⟩ := hμ.exists_hasEigenvector
    let M₀ : Mat6 := M₂ - μ • M₁
    have hM₀_mem : M₀ ∈ S := S.sub_mem (bM j1).property (S.smul_mem μ (bM j0).property)
    have hM₀_ne : M₀ ≠ 0 := fun h0 ↦ by
      have hsub : bM j1 - μ • bM j0 = 0 := Subtype.ext h0
      have hr1 := congrArg (fun x ↦ bM.repr x j1) hsub
      rw [map_sub, LinearEquiv.map_smul, bM.repr_self, bM.repr_self] at hr1
      simp [hj01.symm] at hr1
    have hM₀_v : M₀ *ᵥ v = 0 := by
      have h1 := congrArg (fun x ↦ (eg₁ x).val) hveig.apply_eq_smul
      have h2 : (eg₁ ((eg₁.symm.toLinearMap.comp g₂) ⟨v, hvA⟩)).val = M₂ *ᵥ v := by
        simp [LinearMap.comp_apply, eg₁.apply_symm_apply, g₂]
      have h3 : (eg₁ (μ • ⟨v, hvA⟩)).val = μ • (M₁ *ᵥ v) := by rw [eg₁.map_smul]; rfl
      rw [h2, h3] at h1; rw [sub_mulVec, smul_mulVec, h1, sub_self]
    have hv_notB : v ∉ LinearMap.range B.mulVecLin := fun ⟨w, hw⟩ ↦ hveig.2 <| Subtype.ext <| by
      have hBv : B *ᵥ v = v := by rw [← hw, mulVecLin_apply, mulVec_mulVec, hBidem]
      obtain ⟨u, hu⟩ := hvA; change v = 0
      rw [← hBv, ← hu, mulVecLin_apply, mulVec_mulVec, hBA, zero_mulVec]
    have hlt_ker : LinearMap.range B.mulVecLin < LinearMap.ker M₀.mulVecLin :=
      lt_of_le_of_ne
        (by rintro _ ⟨w, rfl⟩; simp [mulVec_mulVec, hSA M₀ hM₀_mem])
        (fun hEq ↦ hv_notB (hEq ▸ hM₀_v))
    have hker4 := Submodule.finrank_lt_finrank_of_lt hlt_ker
    have hrn := LinearMap.finrank_range_add_finrank_ker M₀.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hker4; rw [Matrix.finrank_range_mulVecLin] at hrn
    exact ⟨M₀, hM₀_mem, hM₀_ne, by omega⟩
  · have hle3 : M₁.rank ≤ 3 :=
      (show M₁ * A = M₁ by
        have h1 : M₁ * (1 - A) = 0 := hSA M₁ (bM j0).property
        rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm) ▸
        (rank_mul_le_right M₁ A).trans_eq hA3
    exact ⟨M₁, (bM j0).property, hM₁_ne, by omega⟩

private lemma finrank_orth_conjKrausSpan_inf_rect_eq_nine {ι : Type*} (K : ι → Mat6)
    {P' P : Mat6} (hP'h : P'ᴴ = P') (hP'3 : P'.rank = 3)
    (hPh : Pᴴ = P) (hP3 : P.rank = 3) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (rectTwoSidedMul P' P) : Submodule ℂ Mat6) +
      Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) = 9 := by
  have hsum := finrank_map_add_finrank_inf_range_eq (conjKrausSpan K) P' P
  dsimp only at hsum
  rw [hPh, mulLeft_comp_mulRight_eq_rectTwoSidedMul P P',
    mulLeft_comp_mulRight_eq_rectTwoSidedMul P' P, hP'3, hP3] at hsum
  have hconj : Module.finrank ℂ ((conjKrausSpan K).map (rectTwoSidedMul P P')) =
      Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) :=
    finrank_eq_of_conjTranspose_iff
      (fun N hN ↦ by
        rcases hN with ⟨A, hA, rfl⟩
        exact ⟨Aᴴ, (mem_conjKrausSpan_iff K Aᴴ).mpr (by simpa using hA), by
          change P * Aᴴ * P' = (P' * A * P)ᴴ
          simp [conjTranspose_mul, hP'h, hPh, mul_assoc]⟩)
      (fun M hM ↦ by
        rcases hM with ⟨B, hB, rfl⟩
        exact ⟨Bᴴ, (mem_conjKrausSpan_iff K B).mp hB, by
          change P' * Bᴴ * P = (P * B * P')ᴴ
          simp [conjTranspose_mul, hP'h, hPh, mul_assoc]⟩)
  omega

private lemma blockB_finrank_and_no_rank_one {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {B P : Mat6} (hB : B ∈ wordSpan K 1) (hB3 : B.rank = 3)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let Bblk : Submodule ℂ Mat6 := KB.map (rectTwoSidedMul P (1 - P))
    Module.finrank ℂ Bblk = 3 ∧ ∀ Y ∈ Bblk, Y ≠ 0 → 2 ≤ Y.rank := by
  intro W KB Bblk
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hP'3 : P'.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin]
    exact hB3
  set Q' : Mat6 := 1 - P'
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  have hQ'B : Q' * B = 0 := by simp [Q', sub_mul, hP'B]
  have hBne : B ≠ 0 := fun h0 ↦ by rw [h0, rank_zero] at hB3; omega
  obtain ⟨_, _, _, _, _, _, hKB3, _, _, hdisjKB, _, _, _, _⟩ :=
    exactStruct_of_mem_leftKernel_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hQ'h hQ'idem hQ'3 hB hQ'B hBne hPh hPidem hPrange
  change Module.finrank ℂ KB = 3 at hKB3
  set Q : Mat6 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hBP : B * P = 0 := Matrix.ext fun i j ↦ by
    have hcol : P.col j ∈ LinearMap.ker B.mulVecLin := hPrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    have h1 : (B * P) i j = (B *ᵥ P.col j) i := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, col_apply]
    rw [h1, show B *ᵥ P.col j = 0 from hcol]; rfl
  have hBQ : B * Q = B := by simp [Q, mul_sub, hBP]
  have hPZ_of_BZ : ∀ Z : Mat6, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0; rw [← col_mul_eq_mulVec_col, hBZ]; rfl
  have hBblk_inj : Function.Injective ((rectTwoSidedMul P Q).domRestrict KB) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨Z, hZKB⟩ hPZQ ↦ Subtype.ext <| by
      have hPZ : P * Z = Z := hPZ_of_BZ Z hZKB.2
      have hZQ : Z * Q = 0 := by simpa [hPZ] using (show P * Z * Q = 0 from hPZQ)
      have hZP : Z * P = Z := (sub_eq_zero.mp (by simpa [Q, mul_sub] using hZQ)).symm
      have hZBh : Z * Bᴴ = 0 := by
        rw [← hZP, mul_assoc,
          show P * Bᴴ = 0 by simpa [conjTranspose_mul, hPh] using congrArg conjTranspose hBP,
          mul_zero]
      exact (Submodule.mem_bot ℂ).mp (hdisjKB ▸ ⟨hZKB, hZKB.1, hZBh⟩)
  have hBblk_3 : Module.finrank ℂ Bblk = 3 := by
    rw [show Bblk = LinearMap.range ((rectTwoSidedMul P Q).domRestrict KB) by ext X; simp [Bblk, Q],
      LinearMap.finrank_range_of_inj hBblk_inj]; exact hKB3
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
  exact ⟨hBblk_3, hBblk_no1⟩

/-! ### Exact \(S_0\)-block lock at \(D = 6, r \ge 12\) -/

/-- **Exact \(S_0\)-block lock at \(D = 6, r \ge 12\) (without trace preservation).** Under
\(C_0(E_K) > 0\) at \(D = 6, \operatorname{krausRank}(K) \ge 12\), for every rank-\(3\)
\(B \in S_1(K)\) with orthogonal projections \(P\) onto \(\ker B\) and \(P'\) onto
\(\operatorname{ran} B\):
\(\dim_{\mathbb{C}} S_0(B) = 6\), \(\dim_{\mathbb{C}}(P' S_1(K) P) = 6\),
\(\dim_{\mathbb{C}} \mathcal{A}_{21} = 3\), \(\dim_{\mathbb{C}} \mathcal{A}_{12} + d_- = 6\)
(with \(d_- = \dim_{\mathbb{C}} K_{P'}^{\mathrm{left}}\)), and
\(\dim_{\mathbb{C}}(V \cap \operatorname{ran}(Z \mapsto P' Z P)) = 3\). -/
theorem finrank_s0_eq_six_of_succShot_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {B P P' : Mat6} (hB : B ∈ wordSpan K 1) (hB3 : B.rank = 3)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
    let S₀ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P)
    let A₂₁ : Submodule ℂ Mat6 := S₀.map (rectTwoSidedMul (1 - P') P)
    let A₁₂ : Submodule ℂ Mat6 := S₀.map (rectTwoSidedMul P' (1 - P))
    let dMinus := Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6)
    Module.finrank ℂ S₀ = 6 ∧
    Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) = 6 ∧
    Module.finrank ℂ A₂₁ = 3 ∧
    Module.finrank ℂ A₁₂ + dMinus = 6 ∧
    Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' P) : Submodule ℂ Mat6) = 3 := by
  intro V S₀ A₂₁ A₁₂ dMinus
  have hBne : B ≠ 0 := fun h0 ↦ by rw [h0, rank_zero] at hB3; omega
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  have hP'3 : P'.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin]
    exact hB3
  set Q : Mat6 := 1 - P; set Q' : Mat6 := 1 - P'
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  have hQ'B : Q' * B = 0 := by simp [Q', sub_mul, hP'B]
  obtain ⟨_, _, ⟨Z₀, hZ₀, hZ₀3, hBZ₀⟩, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    exactStruct_of_mem_leftKernel_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hQ'h hQ'idem hQ'3 hB hQ'B hBne hPh hPidem hPrange
  have hr12 : krausRank K = 12 :=
    (exactStruct_of_succShot_eq_six_of_twelve_le_krausRank K hPI hr hcap
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP'h hP'idem hP'range).1
  obtain ⟨_, _, hS₀_ge6, hS₀_le7, hA₂₁_no1, hA₂₁_sum, _, _, _, hA₁₂_sum, _, _⟩ :=
    finrank_zeroDiagBlock_bounds_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP'h hP'idem hP'range
  obtain ⟨hbilin, hC₂₂_2, hC₂₂_no1⟩ :=
    bilinear_orth_zeroDiagBlock_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP'h hP'idem hP'range
  set KP : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  set C₂₂ : Submodule ℂ Mat6 := KP.map (rectTwoSidedMul Q' Q)
  obtain ⟨hBblk_3, hBblk_no1⟩ :=
    blockB_finrank_and_no_rank_one K hPI hr hcap hB hB3 hPh hPidem hPrange
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
  set Bblk : Submodule ℂ Mat6 := KB.map (rectTwoSidedMul P Q)
  have hS₀_eq6 : Module.finrank ℂ S₀ = 6 := by
    change 6 ≤ Module.finrank ℂ S₀ at hS₀_ge6
    change Module.finrank ℂ S₀ ≤ 7 at hS₀_le7
    change Module.finrank ℂ A₂₁ + 3 = Module.finrank ℂ S₀ at hA₂₁_sum
    change Module.finrank ℂ Bblk = 3 at hBblk_3
    by_contra hne6
    have hA₂₁_4 : Module.finrank ℂ A₂₁ = 4 := by omega
    obtain ⟨M₀, hM₀C₂₂, hM₀ne, hM₀le2⟩ := exists_rank_le_two_in_rect_six (S := C₂₂) hQidem hQ3 hQ'3
      (by omega)
      (by rintro _ ⟨C, _, rfl⟩; change Q' * C * Q * (1 - Q) = 0
          rw [mul_assoc (Q' * C), show Q * (1 - Q) = 0 by simp [mul_sub, hQidem], mul_zero])
      (by rintro _ ⟨C, _, rfl⟩ _ ⟨v, rfl⟩
          exact ⟨(C * Q) *ᵥ v, by
            change Q' *ᵥ ((C * Q) *ᵥ v) = (Q' * C * Q) *ᵥ v; simp [mulVec_mulVec, mul_assoc]⟩)
    have hM₀_rk2 : M₀.rank = 2 := by have := hC₂₂_no1 M₀ hM₀C₂₂ hM₀ne; omega
    obtain ⟨C₀, hC₀KP, hM₀_eq⟩ := hM₀C₂₂
    exact not_rank_two_bilinear_orth_of_finrank_ge_seven (A₂₁ := A₂₁) (Bblk := Bblk)
      hPh hPidem hP3 hP'h hP'idem hP'3
      (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
      (by rintro _ ⟨Z, _, rfl⟩; exact ⟨Z, rfl⟩)
      hA₂₁_no1 hBblk_no1 ⟨C₀, hM₀_eq⟩ hM₀_rk2
      (by rintro _ ⟨A, hA, rfl⟩ _ ⟨Z, hZ, rfl⟩
          rw [← hM₀_eq]; exact hbilin C₀ hC₀KP A hA Z hZ)
      (by omega)
  have hrnS₀ := finrank_map_add_inf_ker (wordSpan K 1) (rectTwoSidedMul P' P)
  change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) +
    Module.finrank ℂ S₀ = krausRank K at hrnS₀
  have hsum9 := finrank_orth_conjKrausSpan_inf_rect_eq_nine K hP'h hP'3 hPh hP3
  change Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' P) : Submodule ℂ Mat6) +
    Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) = 9 at hsum9
  change Module.finrank ℂ A₂₁ + 3 = Module.finrank ℂ S₀ at hA₂₁_sum
  change Module.finrank ℂ A₁₂ + dMinus = Module.finrank ℂ S₀ at hA₁₂_sum
  exact ⟨hS₀_eq6, by omega, by omega, by omega, by omega⟩

/-! ### Dual bilinear orthogonality on \(P' K_{Q'}^{\mathrm{left}} P\) -/

/-- **Dual bilinear orthogonality at \(D = 6, r \ge 12\) (without trace preservation).** Under
\(C_0(E_K) > 0\) at \(D = 6, \operatorname{krausRank}(K) \ge 12\), for every rank-\(3\)
\(B \in S_1(K)\) with orthogonal projections \(P\) onto \(\ker B\) (\(Q = 1 - P\)) and \(P'\)
onto \(\operatorname{ran} B\) (\(Q' = 1 - P'\)):
* \(\operatorname{tr}((P' D P)^\dagger (P' A Q)(Q Z' P)) = 0\) for all
  \(D \in K_{Q'}^{\mathrm{left}}\), \(A \in S_0(B)\), and \(Z' \in K_{B^\dagger}\);
* \(\mathcal{D}_{11} = P' K_{Q'}^{\mathrm{left}} P\) has dimension \(d_+ - 1\)
  (\(d_+ = \dim_{\mathbb{C}} K_{Q'}^{\mathrm{left}}\)) and avoids rank \(1\);
* \(\mathcal{B}^\dagger = Q K_{B^\dagger} P\) has dimension \(3\) and avoids rank \(1\). -/
theorem dual_bilinear_orth_of_succShot_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {B P P' : Mat6} (hB : B ∈ wordSpan K 1) (hB3 : B.rank = 3)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let KQ' : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P'))
    let S₀ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P)
    let KBadj : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
    let D₁₁ : Submodule ℂ Mat6 := KQ'.map (rectTwoSidedMul P' P)
    let BblkAdj : Submodule ℂ Mat6 := KBadj.map (rectTwoSidedMul (1 - P) P)
    (∀ D ∈ KQ', ∀ A ∈ S₀, ∀ Z' ∈ KBadj,
      ((P' * D * P)ᴴ * (P' * A * (1 - P)) * ((1 - P) * Z' * P)).trace = 0) ∧
    Module.finrank ℂ D₁₁ + 1 = Module.finrank ℂ KQ' ∧
    (∀ X ∈ D₁₁, X ≠ 0 → 2 ≤ X.rank) ∧
    Module.finrank ℂ BblkAdj = 3 ∧
    (∀ Y ∈ BblkAdj, Y ≠ 0 → 2 ≤ Y.rank) := by
  intro W KQ' S₀ KBadj D₁₁ BblkAdj
  have hBne : B ≠ 0 := fun h0 ↦ by rw [h0, rank_zero] at hB3; omega
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  have hP'3 : P'.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin]
    exact hB3
  set Q : Mat6 := 1 - P; set Q' : Mat6 := 1 - P'
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  have hQ'B : Q' * B = 0 := by simp [Q', sub_mul, hP'B]
  have hBP : B * P = 0 := Matrix.ext fun i j ↦ by
    have hcol : P.col j ∈ LinearMap.ker B.mulVecLin := hPrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    have h1 : (B * P) i j = (B *ᵥ P.col j) i := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, col_apply]
    rw [h1, show B *ᵥ P.col j = 0 from hcol]; rfl
  have hPZ_of_BZ : ∀ Z : Mat6, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0; rw [← col_mul_eq_mulVec_col, hBZ]; rfl
  have hP'D_of_KQ' : ∀ D ∈ KQ', P' * D = D := fun D hD ↦ by
    have h1 : (1 - P') * D = 0 := hD.2; rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
  have hZ'P_of_KBadj : ∀ Z' ∈ KBadj, Z' * P = Z' := fun Z' hZ' ↦ by
    have hBZ'h : B * Z'ᴴ = 0 := by
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z' * Bᴴ = 0 from hZ'.2)
    simpa [conjTranspose_mul, hPh] using congrArg conjTranspose (hPZ_of_BZ Z'ᴴ hBZ'h)
  have hbilin : ∀ D ∈ KQ', ∀ A ∈ S₀, ∀ Z' ∈ KBadj,
      ((P' * D * P)ᴴ * (P' * A * Q) * (Q * Z' * P)).trace = 0 := fun D hD A hA Z' hZ' ↦ by
    have hDhP' : Dᴴ * P' = Dᴴ := by
      simpa [conjTranspose_mul, hP'h] using congrArg conjTranspose (hP'D_of_KQ' D hD)
    have hP'AQ : P' * A * Q = P' * A := by
      change P' * A * (1 - P) = P' * A
      rw [mul_sub, mul_one, show P' * A * P = 0 from hA.2, sub_zero]
    have hZ'P : Z' * P = Z' := hZ'P_of_KBadj Z' hZ'
    calc ((P' * D * P)ᴴ * (P' * A * Q) * (Q * Z' * P)).trace
        = (P * ((Dᴴ * P') * (P' * A * Q) * Q) * (Z' * P)).trace := by
            simp only [conjTranspose_mul, hPh, hP'h, mul_assoc]
      _ = (P * (Dᴴ * A * Z')).trace := by
            rw [hZ'P, mul_assoc (Dᴴ * P') (P' * A * Q) Q, mul_assoc (P' * A) Q Q, hQidem,
              hP'AQ, ← mul_assoc (Dᴴ * P') P' A, mul_assoc Dᴴ P' P', hP'idem, hDhP',
              mul_assoc P (Dᴴ * A) Z']
      _ = ((Dᴴ * A * Z') * P).trace := trace_mul_comm P _
      _ = ((Dᴴ * A) * Z').trace := by rw [mul_assoc (Dᴴ * A), hZ'P]
      _ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ'.1 (Dᴴ * A)
            (conjTranspose_mul_mem_confusabilitySpan K hD.1 hA.1)
  set Dker : Submodule ℂ Mat6 := KQ' ⊓ LinearMap.ker (rectTwoSidedMul P' P)
  have hBmem : B ∈ Dker := ⟨⟨hB, hQ'B⟩, by change P' * B * P = 0; rw [mul_assoc, hBP, mul_zero]⟩
  have hDker_ge1 : 1 ≤ Module.finrank ℂ Dker := by
    have : Dker ≠ ⊥ := fun h0 ↦ hBne ((Submodule.mem_bot ℂ).mp (h0 ▸ hBmem))
    by_contra h0; exact this (Submodule.finrank_eq_zero.mp (by omega))
  have hDker_le1 : Module.finrank ℂ Dker ≤ 1 := by
    by_contra h2
    let bD := Module.finBasis ℂ Dker
    let i0 : Fin (Module.finrank ℂ Dker) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank ℂ Dker) := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
    let C₁ : Mat6 := (bD i0).val; let C₂ : Mat6 := (bD i1).val
    have hli : LinearIndependent ℂ ![C₁, C₂] := by
      rw [Fintype.linearIndependent_iff]; intro a ha t
      have h0 : a 0 • bD i0 + a 1 • bD i1 = 0 := Subtype.ext <| by
        simpa [Fin.sum_univ_two, C₁, C₂] using ha
      have hr0 := congrArg (fun x ↦ bD.repr x i0) h0
      have hr1 := congrArg (fun x ↦ bD.repr x i1) h0
      simp only [map_add, LinearEquiv.map_smul, map_zero, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, bD.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h01.symm,
        mul_one, mul_zero, add_zero, zero_add] at hr0 hr1
      fin_cases t; exacts [hr0, hr1]
    have hDP_zero : ∀ D ∈ Dker, D * P = 0 := fun D hD ↦ by
      have h1 : P' * D * P = 0 := hD.2; rwa [hP'D_of_KQ' D hD.1] at h1
    have hle1 := finrank_ker_inf_ker_le_one_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hQ'h hQ'idem hQ'3 (bD i0).property.1.1 (bD i0).property.1.2
      (bD i1).property.1.1 (bD i1).property.1.2 hli
    have hPle : LinearMap.range P.mulVecLin ≤
        (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin : Submodule ℂ (Fin 6 → ℂ)) := by
      rintro _ ⟨v, rfl⟩
      exact ⟨by change C₁ *ᵥ (P *ᵥ v) = 0
                rw [mulVec_mulVec, hDP_zero C₁ (bD i0).property, zero_mulVec],
             by change C₂ *ᵥ (P *ᵥ v) = 0
                rw [mulVec_mulVec, hDP_zero C₂ (bD i1).property, zero_mulVec]⟩
    have hP_le1 := Submodule.finrank_mono hPle
    change Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
      Submodule ℂ (Fin 6 → ℂ)) ≤ 1 at hle1
    rw [Matrix.finrank_range_mulVecLin] at hP_le1; omega
  have hrnD := finrank_map_add_inf_ker KQ' (rectTwoSidedMul P' P)
  change Module.finrank ℂ D₁₁ + Module.finrank ℂ Dker = Module.finrank ℂ KQ' at hrnD
  obtain ⟨_, _, _, _, _, _, hKB3, _, _, _, _, _, _, _⟩ :=
    exactStruct_of_mem_leftKernel_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hQ'h hQ'idem hQ'3 hB hQ'B hBne hPh hPidem hPrange
  have hKBne : (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hKB3; omega
  have hD₁₁_no1 : ∀ X ∈ D₁₁, X ≠ 0 → 2 ≤ X.rank := by
    rintro _ ⟨D, hD, rfl⟩ hne
    have hEq : P' * D * P = D * P := by rw [hP'D_of_KQ' D hD]
    change 2 ≤ (P' * D * P).rank; rw [hEq]
    exact two_le_rank_mulRight_of_eq_six_of_kerMulLeft_ne_bot K hPI hPidem hP3 hPrange hKBne
      hD.1 (hEq ▸ hne)
  obtain ⟨hBblk_3, hBblk_no1⟩ :=
    blockB_finrank_and_no_rank_one K hPI hr hcap hB hB3 hPh hPidem hPrange
  set Bblk : Submodule ℂ Mat6 :=
    (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6).map (rectTwoSidedMul P Q)
  have hBblkAdj_iff : ∀ M : Mat6, M ∈ BblkAdj ↔ Mᴴ ∈ Bblk := fun M ↦ by
    constructor
    · rintro ⟨Z', hZ', rfl⟩
      refine ⟨Z'ᴴ, ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZ'.1, ?_⟩, ?_⟩
      · change B * Z'ᴴ = 0
        simpa [conjTranspose_mul] using congrArg conjTranspose (show Z' * Bᴴ = 0 from hZ'.2)
      · change P * Z'ᴴ * Q = (Q * Z' * P)ᴴ
        simp [conjTranspose_mul, hPh, hQh, mul_assoc]
    · rintro ⟨Z, hZ, hEq⟩
      refine ⟨Zᴴ, ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZ.1, ?_⟩, ?_⟩
      · change Zᴴ * Bᴴ = 0
        rw [← conjTranspose_mul, show B * Z = 0 from hZ.2, conjTranspose_zero]
      · have h := congrArg conjTranspose hEq
        change Q * Zᴴ * P = M
        simpa [rectTwoSidedMul, conjTranspose_mul, hPh, hQh, mul_assoc] using h
  have hBblkAdj_3 : Module.finrank ℂ BblkAdj = 3 := by
    have heq := finrank_eq_of_conjTranspose_iff
      (fun M hM ↦ (hBblkAdj_iff Mᴴ).mpr (by simpa using hM))
      (fun M hM ↦ (hBblkAdj_iff M).mp hM)
    exact heq.trans hBblk_3
  have hBblkAdj_no1 : ∀ Y ∈ BblkAdj, Y ≠ 0 → 2 ≤ Y.rank := fun Y hY hYne ↦ by
    rw [← rank_conjTranspose Y]
    exact hBblk_no1 Yᴴ ((hBblkAdj_iff Y).mp hY) (fun h0 ↦ hYne (by
      simpa using congrArg conjTranspose h0))
  exact ⟨hbilin, by omega, hD₁₁_no1, hBblkAdj_3, hBblkAdj_no1⟩

/-! ### Dual left-kernel symmetry and pure Type I forcing -/

private lemma not_rank_two_in_D11_of_dMinus_eq_two {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {B P P' : Mat6} (hB : B ∈ wordSpan K 1) (hB3 : B.rank = 3)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin)
    (hdMinus2 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) = 2)
    {D : Mat6} (hD : D ∈ wordSpan K 1) (hQ'D : (1 - P') * D = 0)
    (hDrk2 : (P' * D * P).rank = 2) : False := by
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  have hP'3 : P'.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin]
    exact hB3
  set Q : Mat6 := 1 - P; set Q' : Mat6 := 1 - P'
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  have hQ'B : Q' * B = 0 := by simp [Q', sub_mul, hP'B]
  have hBne : B ≠ 0 := fun h0 ↦ by rw [h0, rank_zero] at hB3; omega
  obtain ⟨_, _, ⟨Z₀, hZ₀, hZ₀3, hBZ₀⟩, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    exactStruct_of_mem_leftKernel_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hQ'h hQ'idem hQ'3 hB hQ'B hBne hPh hPidem hPrange
  obtain ⟨_, _, _, hA₁₂_sum, _⟩ :=
    finrank_s0_eq_six_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hB hB3 hPh hPidem hPrange hP'h hP'idem hP'range
  obtain ⟨_, _, _, _, _, _, _, _, hA₁₂_no1, _, _, _⟩ :=
    finrank_zeroDiagBlock_bounds_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP'h hP'idem hP'range
  obtain ⟨hbilin, _, _, hBblkAdj_3, hBblkAdj_no1⟩ :=
    dual_bilinear_orth_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hB hB3 hPh hPidem hPrange hP'h hP'idem hP'range
  set S₀ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P)
  set A₁₂ : Submodule ℂ Mat6 := S₀.map (rectTwoSidedMul P' Q)
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set KBadj : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
  set BblkAdj : Submodule ℂ Mat6 := KBadj.map (rectTwoSidedMul Q P)
  have hA₁₂_4 : Module.finrank ℂ A₁₂ = 4 := by
    change Module.finrank ℂ A₁₂ + _ = 6 at hA₁₂_sum; omega
  have h1Q : 1 - Q = P := by simp [Q]
  have h1Q' : 1 - Q' = P' := by simp [Q']
  exact not_rank_two_bilinear_orth_of_finrank_ge_seven hQh hQidem hQ3 hQ'h hQ'idem hQ'3
    (by rw [h1Q']; rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
    (by rw [h1Q]; rintro _ ⟨Z', _, rfl⟩; exact ⟨Z', rfl⟩)
    hA₁₂_no1 hBblkAdj_no1 (by rw [h1Q', h1Q]; exact ⟨D, rfl⟩) hDrk2
    (by rintro _ ⟨A, hA, rfl⟩ _ ⟨Z', hZ', rfl⟩
        exact hbilin D ⟨hD, hQ'D⟩ A hA Z' hZ')
    (by omega)

private lemma dPlus_eq_two_of_dMinus_eq_two {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {Q' : Mat6} (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hKQ'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat6) ≠ ⊥)
    (hdMinus2 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - Q')) : Submodule ℂ Mat6) = 2) :
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat6) = 2 := by
  set P' : Mat6 := 1 - Q'
  have hP'h : P'ᴴ = P' := by simp [P', hQ'h]
  have hP'idem : P' * P' = P' := by simp [P', mul_sub, sub_mul, hQ'idem]
  have hP'3 : P'.rank = 3 := by rw [rank_one_sub_idem hQ'idem, hQ'3]
  have h1P' : 1 - P' = Q' := by simp [P']
  obtain ⟨B, ⟨hB, hQ'B⟩, hBne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKQ'ne
  obtain ⟨P, hPh, hPidem, _, hPrange⟩ := exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  obtain ⟨hB3, hBrange, _, _, _, _, _, _, _, _, _, _, hKQ'2, _⟩ :=
    exactStruct_of_mem_leftKernel_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hQ'h hQ'idem hQ'3 hB hQ'B hBne hPh hPidem hPrange
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  obtain ⟨_, hD₁₁_sum, hD₁₁_no1, _, _⟩ :=
    dual_bilinear_orth_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hB hB3 hPh hPidem hPrange hP'h hP'idem hBrange.symm
  set KQ' : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')
  set D₁₁ : Submodule ℂ Mat6 := KQ'.map (rectTwoSidedMul P' P)
  by_contra hne2
  have hD₁₁_ge2 : 2 ≤ Module.finrank ℂ D₁₁ := by
    rw [h1P'] at hD₁₁_sum
    change Module.finrank ℂ D₁₁ + 1 = Module.finrank ℂ KQ' at hD₁₁_sum
    change 2 ≤ Module.finrank ℂ KQ' at hKQ'2; omega
  obtain ⟨M₀, hM₀D₁₁, hM₀ne, hM₀le2⟩ := exists_rank_le_two_in_rect_six hPidem hP3 hP'3 hD₁₁_ge2
    (by rintro _ ⟨D, _, rfl⟩; change P' * D * P * (1 - P) = 0
        rw [mul_assoc (P' * D), show P * (1 - P) = 0 by simp [mul_sub, hPidem], mul_zero])
    (by rintro _ ⟨D, _, rfl⟩ _ ⟨v, rfl⟩
        exact ⟨(D * P) *ᵥ v, by
          change P' *ᵥ ((D * P) *ᵥ v) = (P' * D * P) *ᵥ v; simp [mulVec_mulVec, mul_assoc]⟩)
  have hM₀_rk2 : M₀.rank = 2 := by
    have := hD₁₁_no1 M₀ (by rw [h1P']; exact hM₀D₁₁) hM₀ne; omega
  obtain ⟨D, hDKQ', hM₀_eq⟩ := hM₀D₁₁
  have hDrk2 : (P' * D * P).rank = 2 := by
    change P' * D * P = M₀ at hM₀_eq; rw [hM₀_eq]; exact hM₀_rk2
  exact not_rank_two_in_D11_of_dMinus_eq_two K hPI hr hcap hB hB3 hPh hPidem hPrange
    hP'h hP'idem hBrange.symm hdMinus2 hDKQ'.1 (by rw [h1P']; exact hDKQ'.2) hDrk2

/-- **Dual left-kernel symmetry and pure Type I forcing at \(D = 6, r \ge 12\) (without trace
preservation).** Under \(C_0(E_K) > 0\) at \(D = 6, \operatorname{krausRank}(K) \ge 12\), for any
rank-\(3\) orthogonal projection \(Q' \in M_6(\mathbb{C})\) with
\(K_{Q'}^{\mathrm{left}} \neq \{0\}\):
* \(d_- = 2 \iff d_+ = 2\) (where \(d_- = \dim_{\mathbb{C}} K_{1 - Q'}^{\mathrm{left}}\) and
  \(d_+ = \dim_{\mathbb{C}} K_{Q'}^{\mathrm{left}}\));
* when \(d_- = 2\), every linearly independent pair \(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) is
  pure Type I (\(\ker C_1 \cap \ker C_2 = \{0\}\)). -/
theorem dual_leftKernel_eq_two_iff_and_typeI_of_succShot_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {Q' : Mat6} (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hKQ'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat6) ≠ ⊥) :
    let KQ' : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')
    let KP' : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - Q'))
    (Module.finrank ℂ KP' = 2 ↔ Module.finrank ℂ KQ' = 2) ∧
    (Module.finrank ℂ KP' = 2 →
      ∀ C₁ ∈ KQ', ∀ C₂ ∈ KQ', LinearIndependent ℂ ![C₁, C₂] →
        (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
          Submodule ℂ (Fin 6 → ℂ)) = ⊥) := by
  intro KQ' KP'
  set P' : Mat6 := 1 - Q'
  have hP'h : P'ᴴ = P' := by simp [P', hQ'h]
  have hP'idem : P' * P' = P' := by simp [P', mul_sub, sub_mul, hQ'idem]
  have hP'3 : P'.rank = 3 := by rw [rank_one_sub_idem hQ'idem, hQ'3]
  have h1P' : 1 - P' = Q' := by simp [P']
  have hKP'ne : KP' ≠ ⊥ := by
    obtain ⟨B, ⟨hB, hQ'B⟩, hBne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKQ'ne
    obtain ⟨P, hPh, hPidem, _, hPrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hKP'2, _, _, _⟩ :=
      exactStruct_of_mem_leftKernel_of_succShot_eq_six_of_twelve_le_krausRank
        K hPI hr hcap hQ'h hQ'idem hQ'3 hB hQ'B hBne hPh hPidem hPrange
    change 2 ≤ Module.finrank ℂ KP' at hKP'2
    exact fun h0 ↦ by rw [h0, finrank_bot] at hKP'2; omega
  refine ⟨⟨dPlus_eq_two_of_dMinus_eq_two K hPI hr hcap hQ'h hQ'idem hQ'3 hKQ'ne, fun hKQ'2 ↦ ?_⟩,
    fun hKP'2 C₁ hC₁ C₂ hC₂ hli ↦ ?_⟩
  · exact dPlus_eq_two_of_dMinus_eq_two K hPI hr hcap hP'h hP'idem hP'3 hKP'ne
      (by rwa [h1P'])
  · have hle1 := finrank_ker_inf_ker_le_one_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hQ'h hQ'idem hQ'3 hC₁.1 hC₁.2 hC₂.1 hC₂.2 hli
    refine Submodule.finrank_eq_zero.mp ?_
    by_contra hne0
    have hinter1 : Module.finrank ℂ
        (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
          Submodule ℂ (Fin 6 → ℂ)) = 1 := by omega
    have hC₁ne : C₁ ≠ 0 := hli.ne_zero 0
    obtain ⟨P₁, hP₁h, hP₁idem, _, hP₁range⟩ :=
      exists_orthProj_onto_submodule (LinearMap.ker C₁.mulVecLin)
    obtain ⟨hC₁3, hranC₁, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      exactStruct_of_mem_leftKernel_of_succShot_eq_six_of_twelve_le_krausRank
        K hPI hr hcap hQ'h hQ'idem hQ'3 hC₁.1 hC₁.2 hC₁ne hP₁h hP₁idem hP₁range
    have hkerC₁3 : Module.finrank ℂ (LinearMap.ker C₁.mulVecLin) = 3 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker C₁.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      rw [Matrix.finrank_range_mulVecLin] at hrn
      omega
    let g := C₂.mulVecLin.domRestrict (LinearMap.ker C₁.mulVecLin)
    have hgran : LinearMap.range g = LinearMap.range (C₂ * P₁).mulVecLin := by
      ext y; constructor
      · rintro ⟨⟨v, hv⟩, rfl⟩
        obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hv
        exact ⟨w, by change (C₂ * P₁) *ᵥ w = C₂ *ᵥ v
                     rw [← mulVec_mulVec, show P₁ *ᵥ w = v from hw]⟩
      · rintro ⟨w, rfl⟩
        exact ⟨⟨P₁ *ᵥ w, hP₁range ▸ ⟨w, rfl⟩⟩, by simp [g, mulVec_mulVec]⟩
    have hker_eq : (LinearMap.ker g).map (LinearMap.ker C₁.mulVecLin).subtype =
        (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin : Submodule ℂ (Fin 6 → ℂ)) := by
      ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        Submodule.coe_subtype, Submodule.mem_inf, g]
      exact ⟨by rintro ⟨⟨v, hv1⟩, hv2, rfl⟩; exact ⟨hv1, hv2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨v, h1⟩, h2, rfl⟩⟩
    have hrng := LinearMap.finrank_range_add_finrank_ker g
    rw [hgran, ← Submodule.finrank_map_subtype_eq (LinearMap.ker C₁.mulVecLin), hker_eq] at hrng
    have hC₂P₁_2 : (C₂ * P₁).rank = 2 := by rw [Matrix.finrank_range_mulVecLin] at hrng; omega
    have hP'C₂ : P' * C₂ = C₂ := by simp [P', sub_mul, show Q' * C₂ = 0 from hC₂.2]
    exact not_rank_two_in_D11_of_dMinus_eq_two K hPI hr hcap hC₁.1 hC₁3 hP₁h hP₁idem hP₁range
      hP'h hP'idem hranC₁.symm hKP'2 hC₂.1 (by rw [h1P']; exact hC₂.2)
      (by rw [hP'C₂]; exact hC₂P₁_2)

end Kraus

end
