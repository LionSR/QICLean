/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilitySixDimThirteenRightKernel
public import QICLean.Kraus.Wielandt.ConfusabilitySixDimThirteenTypeI

/-!
# \(D = 6, \dim W = 13\) left-kernel closure (\(d_- \le 2\)) and rank-\(3\) annihilators

Establishes rank-\(3\) annihilator existence, pairwise kernel-intersection bounds, the
\(S_{11}\)--\(U'\) orthogonality ceiling, and the closure of \(d_- \le 2\) on the remaining
\(D = 6, r = 11, \dim_{\mathbb{C}} S(K)^\perp = 13\) multi-shot frontier (without assuming
trace preservation):

1. **Rank-\(3\) annihilator existence
   (`Kraus.exists_rank_three_annihilator_of_eq_six_of_thirteen_le_codim`):** at \(D = 6\) with
   \(\dim_{\mathbb{C}} W \ge 13\), every rank-\(3\) Kraus operator \(B \in S_1(K)\) admits a
   rank-\(3\) annihilator \(Z_0 \in W\) with \(B Z_0 = 0\).
2. **Pairwise kernel-intersection ceiling
   (`Kraus.finrank_ker_inf_ker_le_one_of_hasKShot_eq_six_of_thirteen_le_codim`):** under any
   \(k\)-shot zero-error bit at \(D = 6, \dim W \ge 13\), any linearly independent pair
   \(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) satisfies \(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2)
   \le 1\).
3. **\(S_{11}\)--\(U'\) orthogonality ceiling
   (`Kraus.finrank_s11_add_uprime_le_nine_of_eq_six`):** for any rank-\(3\) \(B \in S_1(K)\)
   with orthogonal projections \(P\) onto \(\ker B\) and \(P'\) onto \(\operatorname{ran} B\),
   \(\dim_{\mathbb{C}}(P' S_1(K) P) + \dim_{\mathbb{C}} U' \le 9\).
4. **\(D = 6, \dim W \ge 13, d_- \le 2\) closure
   (`Kraus.not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two`):**
   if \(K_{1 - P'}^{\mathrm{left}} \neq \{0\}\) and \(\dim_{\mathbb{C}} K_{P'}^{\mathrm{left}}
   \le 2\) for a rank-\(3\) orthogonal projection \(P'\), then every nonzero
   \(C \in K_{1 - P'}^{\mathrm{left}}\) saturates \(C W = V \cap \operatorname{ran}(Z \mapsto
   P' Z)\) of dimension \(9\) with \(\dim(V \cap \operatorname{ran}(Z \mapsto P' Z P_C)) = 4\).
   Choosing linearly independent \(C_1, C_2 \in K_{1 - P'}^{\mathrm{left}}\) closes the Type II
   case via `not_typeII_slices_of_finrank_sum_ge` (\(9 + 2 \le 4 + 4 + 4\)) and the Type I case
   via `not_typeI_nine_dim_slices_eq_four_of_dagClosed`, yielding \(C_0(E_K) = 0\) (and its
   blocked-power form).

**Scope restriction (general dimension \(D \ge 6\)):** closes \(d_- \le 2\) on the
\(D = 6, r = 11, \dim W = 13\) frontier; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_rank_three_annihilator_of_eq_six_of_thirteen_le_codim`
* `Kraus.finrank_ker_inf_ker_le_one_of_hasKShot_eq_six_of_thirteen_le_codim`
* `Kraus.finrank_s11_add_uprime_le_nine_of_eq_six`
* `Kraus.not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two`
* `Kraus.not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two`
  (and blocked-power `_pow` form)

## References

* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

local notation "Mat36" => Matrix (Fin 3) (Fin 6) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Rank-\(3\) annihilators, pairwise kernel intersections, and \(S_{11}\)--\(U'\) bound -/

private lemma finrank_orth_rect_add_map_eq_nine {ι : Type*} (K : ι → Mat6)
    {P' P : Mat6} (hP'h : P'ᴴ = P') (hP'3 : P'.rank = 3) (hPh : Pᴴ = P) (hP3 : P.rank = 3) :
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

/-- **Rank-\(3\) annihilator existence at \(D = 6, \dim W \ge 13\) (without trace preservation).**
For every positivity-improving Kraus family \(K\) on \(M_6(\mathbb{C})\) with
\(\dim_{\mathbb{C}} S(K)^\perp \ge 13\) and every rank-\(3\) operator \(B \in S_1(K)\), there
exists \(Z_0 \in S(K)^\perp\) of rank \(3\) with \(B Z_0 = 0\). -/
theorem exists_rank_three_annihilator_of_eq_six_of_thirteen_le_codim {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {B : Mat6} (hB : B ∈ wordSpan K 1) (hB3 : B.rank = 3) :
    ∃ Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K),
      Z₀.rank = 3 ∧ B * Z₀ = 0 := by
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
  have hWle13 := finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six K hPI
  have hWeq13 : Module.finrank ℂ W = 13 := le_antisymm hWle13 hW13
  have hr11 : krausRank K = 11 := by
    have hge := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
    have hlt : krausRank K < 12 := by
      by_contra h
      have := finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_twelve_le_krausRank
        K hPI (by omega)
      change Module.finrank ℂ W ≤ 12 at this; omega
    omega
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hP'3 : P'.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin]
    exact hB3
  have hKP'le3 := finrank_leftKernel_le_three_of_eq_six_of_krausRank_eq_eleven K hPI hr11 hP'h hP'3
  have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem hP'range
  rw [hB3, hr11] at hident
  change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) +
    11 = _ at hident
  have hBW_le : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) ≤
      Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) :=
    Submodule.finrank_mono fun _ ⟨Z, hZW, hEq⟩ ↦ hEq ▸ ⟨mul_mem_orth_conjKrausSpan K hB hZW, Z, rfl⟩
  have hrn := finrank_map_add_inf_ker W (LinearMap.mulLeft ℂ B)
  have hKB_ne : (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hrn; omega
  obtain ⟨Z₀, hZ₀KB, hZ₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKB_ne
  have hZ₀_ge3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZ₀ne
    ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ₀KB.1)
  have hZ₀_le3 : Z₀.rank ≤ 3 := by
    have hsub : LinearMap.range Z₀.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
      rintro _ ⟨v, rfl⟩; change B *ᵥ (Z₀ *ᵥ v) = 0
      rw [mulVec_mulVec, show B * Z₀ = 0 from hZ₀KB.2, zero_mulVec]
    have hker3 : Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 3 := by
      have hr := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hr
      rw [Matrix.finrank_range_mulVecLin] at hr
      omega
    rw [← Matrix.finrank_range_mulVecLin]
    exact (Submodule.finrank_mono hsub).trans_eq hker3
  exact ⟨Z₀, hZ₀KB.1, by omega, hZ₀KB.2⟩

/-- **Pairwise kernel-intersection ceiling at \(D = 6, \dim W \ge 13\) (without trace
preservation).** Under any \(k\)-shot zero-error bit at \(D = 6\) with
\(\dim_{\mathbb{C}} S(K)^\perp \ge 13\), any linearly independent pair
\(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) for a rank-\(3\) orthogonal projection \(Q'\) satisfies
\(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) \le 1\). -/
theorem finrank_ker_inf_ker_le_one_of_hasKShot_eq_six_of_thirteen_le_codim
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {Q' C₁ C₂ : Mat6} (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hC₁ : C₁ ∈ wordSpan K 1) (hQ'C₁ : Q' * C₁ = 0)
    (hC₂ : C₂ ∈ wordSpan K 1) (hQ'C₂ : Q' * C₂ = 0)
    (hli : LinearIndependent ℂ ![C₁, C₂]) :
    Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
      Submodule ℂ (Fin 6 → ℂ)) ≤ 1 := by
  have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h
    have := finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
      K hPI hA hAne (by omega)
    omega
  set P' : Mat6 := 1 - Q'
  have hP'3 : P'.rank = 3 := by rw [rank_one_sub_idem hQ'idem, hQ'3]
  have hC₁ne : C₁ ≠ 0 := hli.ne_zero 0; have hC₂ne : C₂ ≠ 0 := hli.ne_zero 1
  have hP'C₁ : P' * C₁ = C₁ := by simp [P', sub_mul, hQ'C₁]
  have hP'C₂ : P' * C₂ = C₂ := by simp [P', sub_mul, hQ'C₂]
  have hC₁3 : C₁.rank = 3 := le_antisymm ((hP'C₁ ▸ rank_mul_le_left P' C₁).trans_eq hP'3)
    (hno2 C₁ hC₁ hC₁ne)
  have hC₂3 : C₂.rank = 3 := le_antisymm ((hP'C₂ ▸ rank_mul_le_left P' C₂).trans_eq hP'3)
    (hno2 C₂ hC₂ hC₂ne)
  have hranC₁ : LinearMap.range C₁.mulVecLin = LinearMap.range P'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨C₁ *ᵥ v, by
            change P' *ᵥ (C₁ *ᵥ v) = C₁ *ᵥ v; rw [mulVec_mulVec, hP'C₁]⟩)
      (by simp only [Matrix.finrank_range_mulVecLin]; omega)
  have hranC₂ : LinearMap.range C₂.mulVecLin = LinearMap.range P'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨C₂ *ᵥ v, by
            change P' *ᵥ (C₂ *ᵥ v) = C₂ *ᵥ v; rw [mulVec_mulVec, hP'C₂]⟩)
      (by simp only [Matrix.finrank_range_mulVecLin]; omega)
  obtain ⟨P₁, _, hP₁idem, hP₁rank, hP₁range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker C₁.mulVecLin)
  have hkerC₁3 : Module.finrank ℂ (LinearMap.ker C₁.mulVecLin) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker C₁.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    omega
  have hP₁3 : P₁.rank = 3 := hP₁rank.trans hkerC₁3
  have hC₂P₁_ne : C₂ * P₁ ≠ 0 := fun h0 ↦ by
    set Q₁ : Mat6 := 1 - P₁
    have hQ₁3 : Q₁.rank = 3 := by rw [rank_one_sub_idem hP₁idem, hP₁3]
    have hker_le : LinearMap.ker C₁.mulVecLin ≤ LinearMap.ker C₂.mulVecLin := fun v hv ↦ by
      obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hv
      change C₂ *ᵥ v = 0; rw [← hw, mulVecLin_apply, mulVec_mulVec, h0, zero_mulVec]
    let f₁ : LinearMap.range Q₁.mulVecLin →ₗ[ℂ] LinearMap.range P'.mulVecLin :=
      (C₁.mulVecLin.domRestrict _).codRestrict _ fun v ↦ hranC₁ ▸ ⟨v.val, rfl⟩
    let f₂ : LinearMap.range Q₁.mulVecLin →ₗ[ℂ] LinearMap.range P'.mulVecLin :=
      (C₂.mulVecLin.domRestrict _).codRestrict _ fun v ↦ hranC₂ ▸ ⟨v.val, rfl⟩
    have hf₁_inj : Function.Injective f₁ :=
      (injective_iff_map_eq_zero _).mpr fun ⟨v, hvQ⟩ hfv ↦ Subtype.ext <| by
        have hPv : P₁ *ᵥ v = v := by
          obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin :=
            hP₁range.symm ▸ (congrArg Subtype.val hfv)
          rw [← hw, mulVecLin_apply, mulVec_mulVec, hP₁idem]
        obtain ⟨u, hu⟩ := hvQ; change v = 0
        rw [← hPv, ← hu, mulVecLin_apply, mulVec_mulVec,
          show P₁ * Q₁ = 0 by simp [Q₁, mul_sub, hP₁idem], zero_mulVec]
    let e₁ := LinearEquiv.ofBijective f₁ ⟨hf₁_inj, LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hf₁_inj).trans
        (by simp only [Matrix.finrank_range_mulVecLin]; omega)))⟩
    have hQ₁dim : 0 < Module.finrank ℂ (LinearMap.range Q₁.mulVecLin) := by
      rw [Matrix.finrank_range_mulVecLin, hQ₁3]
      decide
    have : Nontrivial (LinearMap.range Q₁.mulVecLin) := Module.finrank_pos_iff.mp hQ₁dim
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
    have hv_notin : v ∉ LinearMap.ker C₁.mulVecLin := fun hvK ↦ hveig.2 <| Subtype.ext <| by
      have hPv : P₁ *ᵥ v = v := by
        obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hvK
        rw [← hw, mulVecLin_apply, mulVec_mulVec, hP₁idem]
      obtain ⟨u, hu⟩ := hvQ; change v = 0
      rw [← hPv, ← hu, mulVecLin_apply, mulVec_mulVec,
        show P₁ * Q₁ = 0 by simp [Q₁, mul_sub, hP₁idem], zero_mulVec]
    have hlt_ker : LinearMap.ker C₁.mulVecLin < LinearMap.ker (C₂ - μ • C₁).mulVecLin :=
      lt_of_le_of_ne (fun w hw ↦ by
        change (C₂ - μ • C₁) *ᵥ w = 0
        rw [sub_mulVec, smul_mulVec, show C₂ *ᵥ w = 0 from hker_le hw,
          show C₁ *ᵥ w = 0 from hw, smul_zero, sub_self])
        (fun hEq ↦ hv_notin (hEq ▸ hCcomb_v))
    have hker4 := Submodule.finrank_lt_finrank_of_lt hlt_ker
    have hrn := LinearMap.finrank_range_add_finrank_ker (C₂ - μ • C₁).mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have hge3 := hno2 (C₂ - μ • C₁)
      ((wordSpan K 1).sub_mem hC₂ ((wordSpan K 1).smul_mem μ hC₁)) hcomb_ne
    rw [Matrix.finrank_range_mulVecLin] at hrn; omega
  obtain ⟨Z₁, hZ₁W, hZ₁3, hC₁Z₁⟩ :=
    exists_rank_three_annihilator_of_eq_six_of_thirteen_le_codim K hPI hW13 hC₁ hC₁3
  have hKC₁ne : ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.ker (LinearMap.mulLeft ℂ C₁) : Submodule ℂ Mat6) ≠ ⊥ := fun h0 ↦ by
    have hZ₁ne : Z₁ ≠ 0 := fun h ↦ by rw [h, rank_zero] at hZ₁3; omega
    have hmem : Z₁ ∈ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.ker (LinearMap.mulLeft ℂ C₁) : Submodule ℂ Mat6) := ⟨hZ₁W, hC₁Z₁⟩
    exact hZ₁ne ((Submodule.mem_bot ℂ).mp (h0 ▸ hmem))
  have hge2 := two_le_rank_mulRight_of_eq_six_of_kerMulLeft_ne_bot
    K hPI hP₁idem hP₁3 hP₁range hKC₁ne hC₂ hC₂P₁_ne
  let g := C₂.mulVecLin.domRestrict (LinearMap.ker C₁.mulVecLin)
  have hgran : LinearMap.range g = LinearMap.range (C₂ * P₁).mulVecLin := by
    ext y; constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hv
      exact ⟨w, by change (C₂ * P₁) *ᵥ w = C₂ *ᵥ v
                   rw [← mulVec_mulVec, show P₁ *ᵥ w = v from hw]⟩
    · rintro ⟨w, rfl⟩; exact ⟨⟨P₁ *ᵥ w, hP₁range ▸ ⟨w, rfl⟩⟩, by simp [g, mulVec_mulVec]⟩
  have hker_eq : (LinearMap.ker g).map (LinearMap.ker C₁.mulVecLin).subtype =
      (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin : Submodule ℂ (Fin 6 → ℂ)) := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, Submodule.mem_inf, g]
    exact ⟨by rintro ⟨⟨v, hv1⟩, hv2, rfl⟩; exact ⟨hv1, hv2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨v, h1⟩, h2, rfl⟩⟩
  have hrng := LinearMap.finrank_range_add_finrank_ker g
  rw [hgran, ← Submodule.finrank_map_subtype_eq (LinearMap.ker C₁.mulVecLin), hker_eq] at hrng
  rw [Matrix.finrank_range_mulVecLin] at hrng; omega

/-- **\(S_{11}\)--\(U'\) orthogonality ceiling at \(D = 6\) (without trace preservation).** For
any positivity-improving Kraus family \(K\) on \(M_6(\mathbb{C})\) and rank-\(3\) operator
\(B \in S_1(K)\) with orthogonal projections \(P\) onto \(\ker B\) and \(P'\) onto
\(\operatorname{ran} B\), \(B U' \perp P' S_1(K) P\) inside \(P' M_6(\mathbb{C}) P\), giving
\(\dim_{\mathbb{C}}(P' S_1(K) P) + \dim_{\mathbb{C}} U' \le 9\). -/
theorem finrank_s11_add_uprime_le_nine_of_eq_six {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {B P P' : Mat6} (hB : B ∈ wordSpan K 1) (hB3 : B.rank = 3)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) + Module.finrank ℂ U' ≤ 9 := by
  intro W W₀ U'
  set Q : Mat6 := 1 - P
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  have hP'3 : P'.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin]
    exact hB3
  have hBP : B * P = 0 := Matrix.ext fun i j ↦ by
    have hcol : P.col j ∈ LinearMap.ker B.mulVecLin := hPrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    have h1 : (B * P) i j = (B *ᵥ P.col j) i := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, col_apply]
    rw [h1, show B *ᵥ P.col j = 0 from hcol]; rfl
  have hBQ : B * Q = B := by simp [Q, mul_sub, hBP]
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  obtain ⟨_, hU'_le, _, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  have hMP : ∀ M ∈ U', M * P = M := fun M hM ↦ by
    obtain ⟨C, rfl⟩ := hU'_le hM; change Q * C * P * P = Q * C * P; rw [mul_assoc, hPidem]
  have horth : ∀ A ∈ wordSpan K 1, ∀ M ∈ U', ((P' * A * P)ᴴ * (B * M)).trace = 0 := by
    rintro A hA M hMU'
    have hMP' : M * P = M := hMP M hMU'
    rcases hMU' with ⟨Z, ⟨⟨Z', hZ'W⟩, _, hZZ'⟩, hMZ⟩
    have hBM : B * M = B * Z' := by
      rw [show M = Q * Z' by change Q * Z = M at hMZ; change Z' = Z at hZZ'; rw [← hMZ, hZZ'],
        ← mul_assoc, hBQ]
    calc ((P' * A * P)ᴴ * (B * M)).trace
        = (P * (Aᴴ * (P' * (B * M)))).trace := by
            simp only [conjTranspose_mul, hPh, hP'h, mul_assoc]
      _ = (Aᴴ * (P' * (B * (M * P)))).trace := by rw [trace_mul_comm P]; simp only [mul_assoc]
      _ = ((Aᴴ * B) * Z').trace := by
            rw [hMP', hBM, ← mul_assoc P' B Z', hP'B, ← mul_assoc Aᴴ B Z']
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
  set S₁₁ : Submodule ℂ Mat6 := (wordSpan K 1).map (rectTwoSidedMul P' P)
  set BU' : Submodule ℂ Mat6 := U'.map (LinearMap.mulLeft ℂ B)
  have hBU'_dim : Module.finrank ℂ BU' = Module.finrank ℂ U' := by
    rw [show BU' = LinearMap.range ((LinearMap.mulLeft ℂ B).domRestrict U') by ext X; simp [BU'],
      LinearMap.finrank_range_of_inj hBU'_inj]
  have hdisj : S₁₁ ⊓ BU' = ⊥ := by
    rw [eq_bot_iff]; rintro X ⟨⟨A, hA, hXA⟩, ⟨M, hMU', hBM⟩⟩; rw [Submodule.mem_bot]
    refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
    have h0 := horth A hA M hMU'
    rwa [show P' * A * P = X from hXA, show B * M = X from hBM] at h0
  have hsup_le : S₁₁ ⊔ BU' ≤ LinearMap.range (rectTwoSidedMul P' P) :=
    sup_le (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
      (by rintro _ ⟨M, hMU', rfl⟩; refine ⟨B * M, ?_⟩
          change P' * (B * M) * P = B * M; rw [← mul_assoc, hP'B, mul_assoc, hMP M hMU'])
  have h9 : Module.finrank ℂ (LinearMap.range (rectTwoSidedMul P' P)) = 9 := by
    have hsum := finrank_map_add_finrank_inf_range_eq (⊥ : Submodule ℂ Mat6) P' P
    dsimp only at hsum
    have horthBot : (Matrix.traceBilinForm (Fin 6)).orthogonal (⊥ : Submodule ℂ Mat6) = ⊤ :=
      eq_top_iff.mpr fun _ _ ↦ (LinearMap.BilinForm.mem_orthogonal_iff).mpr fun X hX ↦ by
        rw [(Submodule.mem_bot ℂ).mp hX, map_zero, LinearMap.zero_apply]
    rw [Submodule.map_bot, finrank_bot, zero_add, horthBot, top_inf_eq, hPh,
      mulLeft_comp_mulRight_eq_rectTwoSidedMul P' P, hP'3, hP3] at hsum; exact hsum
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq S₁₁ BU'
  rw [hdisj, finrank_bot, add_zero, hBU'_dim] at hgr
  have := (Submodule.finrank_mono hsup_le).trans_eq h9; omega

/-! ### Closure of \(d_- \le 2\) at \(D = 6, \dim W \ge 13\) -/

private theorem leftKernel_compression_of_nonzero
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {P' : Mat6} (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'3 : P'.rank = 3)
    (hKP'2 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 2)
    {k : ℕ} (hbit : HasKShotZeroErrorBit k (mapLM K)) (hr11 : krausRank K = 11)
    (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
    let Q' : Mat6 := 1 - P'
    let KQ' : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')
    let KP' : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P')
    ∀ C ∈ KQ', C ≠ 0 →
      C.rank = 3 ∧ LinearMap.range C.mulVecLin = LinearMap.range P'.mulVecLin ∧
      Module.finrank ℂ KP' = 2 ∧
      W.map (LinearMap.mulLeft ℂ C) =
        (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat6) ∧
      ∀ PC : Mat6, PCᴴ = PC → PC * PC = PC →
        LinearMap.range PC.mulVecLin = LinearMap.ker C.mulVecLin →
        Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) = 4 := by
  intro W V Q' KQ' KP' C hC hCne
  have hKP'le2 : Module.finrank ℂ KP' ≤ 2 := hKP'2
  have hWeq13 : Module.finrank ℂ W = 13 :=
    le_antisymm (finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six K hPI) hW13
  have hP'C : P' * C = C := by
    have h1 : (1 - P') * C = 0 := hC.2; rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
  have hC3 : C.rank = 3 := le_antisymm ((hP'C ▸ rank_mul_le_left P' C).trans_eq hP'3)
    (hno2 C hC.1 hCne)
  have hCran : LinearMap.range C.mulVecLin = LinearMap.range P'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨C *ᵥ v, by
            change P' *ᵥ (C *ᵥ v) = C *ᵥ v; rw [mulVec_mulVec, hP'C]⟩)
      (by simp only [Matrix.finrank_range_mulVecLin]; omega)
  obtain ⟨Z₀, hZ₀W, hZ₀3, hCZ₀⟩ :=
    exists_rank_three_annihilator_of_eq_six_of_thirteen_le_codim K hPI hW13 hC.1 hC3
  obtain ⟨PC0, hPC0h, hPC0idem, _, hPC0range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker C.mulVecLin)
  obtain ⟨P₂, hP₂h, hP₂idem, _, hP₂range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range Z₀ᴴ.mulVecLin)
  have hst := exactStruct_of_hasKShot_eq_six_of_thirteen_le_codim K hPI hbit hW13
    hZ₀W hZ₀3 hC.1 hCne hCZ₀ hPC0h hPC0idem hPC0range hP₂h hP₂idem hP₂range
    hP'h hP'idem hCran.symm
  have hKP'eq2 : Module.finrank ℂ KP' = 2 := by
    have h2 := hst.2.2.2.2.2.2.2.2.2.2.2.2.1.1; change 2 ≤ Module.finrank ℂ KP' at h2; omega
  have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem hCran.symm
  rw [hC3, hr11] at hident
  change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat6) +
    11 = 3 * 6 + Module.finrank ℂ KP' at hident
  have hranC_eq : LinearMap.range (LinearMap.mulLeft ℂ C) =
      LinearMap.ker (LinearMap.mulLeft ℂ Q') := by
    have hle : LinearMap.range (LinearMap.mulLeft ℂ C) ≤
        LinearMap.ker (LinearMap.mulLeft ℂ Q') := by
      rintro _ ⟨Z, rfl⟩; change Q' * (C * Z) = 0; rw [← mul_assoc, show Q' * C = 0 from hC.2,
        zero_mul]
    have hker_eq : LinearMap.ker (LinearMap.mulLeft ℂ Q') =
        LinearMap.range (LinearMap.mulLeft ℂ P') := by
      ext X; simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.mulLeft_apply]
      refine ⟨fun h ↦ ⟨X, ?_⟩, fun ⟨Y, hY⟩ ↦ by
        rw [← hY, ← mul_assoc, show Q' * P' = 0 by simp [Q', sub_mul, hP'idem], zero_mul]⟩
      have h1 : (1 - P') * X = 0 := h; rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
    rw [hker_eq]
    refine Submodule.eq_of_le_of_finrank_eq (hker_eq ▸ hle) ?_
    have h1 := finrank_map_add_finrank_inf_range_eq (⊥ : Submodule ℂ Mat6) C (1 : Mat6)
    have h2 := finrank_map_add_finrank_inf_range_eq (⊥ : Submodule ℂ Mat6) P' (1 : Mat6)
    have horthBot : (Matrix.traceBilinForm (Fin 6)).orthogonal (⊥ : Submodule ℂ Mat6) = ⊤ :=
      eq_top_iff.mpr fun _ _ ↦ (LinearMap.BilinForm.mem_orthogonal_iff).mpr fun X hX ↦ by
        rw [(Submodule.mem_bot ℂ).mp hX, map_zero, LinearMap.zero_apply]
    dsimp only at h1 h2
    rw [Submodule.map_bot, finrank_bot, zero_add, horthBot, top_inf_eq, conjTranspose_one,
      show (LinearMap.mulLeft ℂ C).comp (LinearMap.mulRight ℂ (1 : Mat6)) =
        LinearMap.mulLeft ℂ C by ext M i j; simp, hC3, Matrix.rank_one, Fintype.card_fin] at h1
    rw [Submodule.map_bot, finrank_bot, zero_add, horthBot, top_inf_eq, conjTranspose_one,
      show (LinearMap.mulLeft ℂ P').comp (LinearMap.mulRight ℂ (1 : Mat6)) =
        LinearMap.mulLeft ℂ P' by ext M i j; simp, hP'3, Matrix.rank_one, Fintype.card_fin] at h2
    omega
  have hCW_le : W.map (LinearMap.mulLeft ℂ C) ≤
      (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat6) := by
    rintro _ ⟨Z, hZW, rfl⟩
    exact ⟨mul_mem_orth_conjKrausSpan K hC.1 hZW, by
      change Q' * (C * Z) = 0; rw [← mul_assoc, show Q' * C = 0 from hC.2, zero_mul]⟩
  have hCW_ge9 : 9 ≤ Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ C)) :=
    hst.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hCW_eq : W.map (LinearMap.mulLeft ℂ C) =
      (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat6) :=
    Submodule.eq_of_le_of_finrank_eq hCW_le (by
      have hmono := Submodule.finrank_mono hCW_le; rw [← hranC_eq] at hmono ⊢; omega)
  refine ⟨hC3, hCran, hKP'eq2, hCW_eq, fun PC hPCh hPCidem hPCrange ↦ ?_⟩
  have hPC3 : PC.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPCrange]
    omega
  have hstC := exactStruct_of_hasKShot_eq_six_of_thirteen_le_codim K hPI hbit hW13
    hZ₀W hZ₀3 hC.1 hCne hCZ₀ hPCh hPCidem hPCrange hP₂h hP₂idem hP₂range
    hP'h hP'idem hCran.symm
  have hCW9 : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ C)) = 9 := by
    rw [hCW_eq, ← hranC_eq]; omega
  have hrnC := finrank_map_add_inf_ker W (LinearMap.mulLeft ℂ C)
  set U'C := ((LinearMap.ker ((rectTwoSidedMul (1 - PC) (1 - PC)).domRestrict W)).map
    W.subtype).map (LinearMap.mulLeft ℂ (1 - PC))
  have hU'4 : Module.finrank ℂ U'C = 4 := by
    have h1 := hstC.2.2.2.2.2.2.2.2.2.2.1.1
    have h2 := hstC.2.2.2.2.2.2.2.2.2.2.1.2
    change Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat6) ≤
      Module.finrank ℂ U'C at h1
    change Module.finrank ℂ U'C ≤ 4 at h2; omega
  have hle9 := finrank_s11_add_uprime_le_nine_of_eq_six K hPI hC.1 hC3 hPCh hPCidem hPCrange
    hP'h hP'idem hCran.symm
  change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) + Module.finrank ℂ U'C ≤ 9
    at hle9
  have hsum9 := finrank_orth_rect_add_map_eq_nine K hP'h hP'3 hPCh hPC3
  change Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) +
    Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) = 9 at hsum9
  have hle4 : Module.finrank ℂ
      (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P') (B := PC) (t := 1)
      (U := V ⊓ LinearMap.range (rectTwoSidedMul P' PC)) (fun _ hX ↦ hX.2)
      (fun X hX hne ↦ one_lt_rank_of_mem_orth_conjKrausSpan K hPI hX.1 hne)
    rw [hP'3, hPC3] at h; omega
  omega

/-- **\(D = 6, \dim W \ge 13\) closure for \(\dim K_{P'}^{\mathrm{left}} \le 2\) (without trace
preservation).** If \(E_K\) is positivity-improving on \(M_6(\mathbb{C})\) with
\(\dim_{\mathbb{C}} S(K)^\perp \ge 13\) and a rank-\(3\) orthogonal projection \(P'\) satisfies
\(K_{1 - P'}^{\mathrm{left}} \neq \{0\}\) and \(\dim_{\mathbb{C}} K_{P'}^{\mathrm{left}} \le 2\),
then \(E_K\) transmits no \(k\)-shot zero-error bit for any \(k \in \mathbb{N}\). -/
theorem not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {P' : Mat6} (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'3 : P'.rank = 3)
    (hKQ'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) :
      Submodule ℂ Mat6) ≠ ⊥)
    (hKP'2 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 2)
    {k : ℕ} : ¬ HasKShotZeroErrorBit k (mapLM K) := fun hbit ↦ by
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
  set Q' : Mat6 := 1 - P'
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  have h1Q' : 1 - Q' = P' := by simp [Q']
  have hWeq13 : Module.finrank ℂ W = 13 :=
    le_antisymm (finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six K hPI) hW13
  have hr11 : krausRank K = 11 := by
    have hge := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
    have hlt : krausRank K < 12 := by
      by_contra h
      have := finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_twelve_le_krausRank
        K hPI (by omega)
      change Module.finrank ℂ W ≤ 12 at this; omega
    omega
  have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h
    have := finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
      K hPI hA hAne (by omega)
    change Module.finrank ℂ W ≤ 11 at this; omega
  set KQ' : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')
  set KP' : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P')
  have hC_prop :=
    leftKernel_compression_of_nonzero K hPI hW13 hP'h hP'idem hP'3 hKP'2 hbit hr11 hno2
  obtain ⟨B₀, hB₀KQ', hB₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKQ'ne
  have hKP'eq2 : Module.finrank ℂ KP' = 2 := (hC_prop B₀ hB₀KQ' hB₀ne).2.2.1
  have hKP'ne : KP' ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hKP'eq2; omega
  obtain ⟨D₀, hD₀KP', hD₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKP'ne
  have hQ'D₀ : Q' * D₀ = D₀ := by simp [Q', sub_mul, show P' * D₀ = 0 from hD₀KP'.2]
  have hD₀3 : D₀.rank = 3 := le_antisymm ((hQ'D₀ ▸ rank_mul_le_left Q' D₀).trans_eq hQ'3)
    (hno2 D₀ hD₀KP'.1 hD₀ne)
  have hD₀ran : LinearMap.range D₀.mulVecLin = LinearMap.range Q'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨D₀ *ᵥ v, by
            change Q' *ᵥ (D₀ *ᵥ v) = D₀ *ᵥ v; rw [mulVec_mulVec, hQ'D₀]⟩)
      (by simp only [Matrix.finrank_range_mulVecLin]; omega)
  obtain ⟨ZD₀, hZD₀W, hZD₀3, hD₀ZD₀⟩ :=
    exists_rank_three_annihilator_of_eq_six_of_thirteen_le_codim K hPI hW13 hD₀KP'.1 hD₀3
  obtain ⟨PD₀, hPD₀h, hPD₀idem, _, hPD₀range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker D₀.mulVecLin)
  obtain ⟨PD₂, hPD₂h, hPD₂idem, _, hPD₂range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range ZD₀ᴴ.mulVecLin)
  have hKQ'ge2 : 2 ≤ Module.finrank ℂ KQ' :=
    (exactStruct_of_hasKShot_eq_six_of_thirteen_le_codim K hPI hbit hW13
      hZD₀W hZD₀3 hD₀KP'.1 hD₀ne hD₀ZD₀ hPD₀h hPD₀idem hPD₀range hPD₂h hPD₂idem hPD₂range
      hQ'h hQ'idem hD₀ran.symm).2.2.2.2.2.2.2.2.2.2.2.2.1.1
  let bK := Module.finBasis ℂ KQ'
  let i0 : Fin (Module.finrank ℂ KQ') := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℂ KQ') := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let C₁ : Mat6 := (bK i0).val; let C₂ : Mat6 := (bK i1).val
  have hli : LinearIndependent ℂ ![C₁, C₂] := by
    rw [Fintype.linearIndependent_iff]; intro a ha t
    have h0 : a 0 • bK i0 + a 1 • bK i1 = 0 := Subtype.ext <| by
      simpa [Fin.sum_univ_two, C₁, C₂] using ha
    have hr0 := congrArg (fun x ↦ bK.repr x i0) h0
    have hr1 := congrArg (fun x ↦ bK.repr x i1) h0
    simp only [map_add, LinearEquiv.map_smul, map_zero, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, bK.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h01.symm,
      mul_one, mul_zero, add_zero, zero_add] at hr0 hr1
    fin_cases t; exacts [hr0, hr1]
  have hcomb_ne : ∀ α β : ℂ, α ≠ 0 ∨ β ≠ 0 → α • C₁ + β • C₂ ≠ 0 := fun α β hab h0 ↦ by
    have hc := Fintype.linearIndependent_iff.mp hli ![α, β] (by simpa [Fin.sum_univ_two] using h0)
    rcases hab with hα | hβ; exacts [hα (hc 0), hβ (hc 1)]
  have hcomb_mem : ∀ α β : ℂ, α • C₁ + β • C₂ ∈ KQ' := fun α β ↦
    KQ'.add_mem (KQ'.smul_mem α (bK i0).property) (KQ'.smul_mem β (bK i1).property)
  have hVP_fin9 : Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ P') :
      Submodule ℂ Mat6) = 9 := by
    have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem
      (rfl : LinearMap.range P'.mulVecLin = LinearMap.range P'.mulVecLin)
    rw [hP'3, hr11] at hident
    change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) +
      11 = 3 * 6 + Module.finrank ℂ KP' at hident; omega
  have hinter_le1 := finrank_ker_inf_ker_le_one_of_hasKShot_eq_six_of_thirteen_le_codim
    K hPI hW13 hQ'idem hQ'3
      (bK i0).property.1 (bK i0).property.2 (bK i1).property.1 (bK i1).property.2 hli
  by_cases hinter0 : Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
      Submodule ℂ (Fin 6 → ℂ)) = 0
  · obtain ⟨Uout, Sin, hUunit, hSunit, hC₁_nf, hC₂_nf, hUbot⟩ :=
      exists_typeI_adapted_basis hQ'idem hQ'3 (bK i0).property.2 (bK i1).property.2
        (hC_prop C₁ (bK i0).property (hli.ne_zero 0)).1
        (hC_prop C₂ (bK i1).property (hli.ne_zero 1)).1
        (Submodule.finrank_eq_zero.mp hinter0)
    obtain ⟨hVP_dim, hVpair_dim, _, _⟩ :=
      typeIPencil_slice_finrank_and_grassmann K hPI hQ'h hQ'idem hUunit hSunit
        hC₁_nf hC₂_nf hUbot
    set Φ : Mat6 →ₗ[ℂ] Mat36 :=
      topHalf36Lin.comp ((LinearMap.mulLeft ℂ Uoutᴴ).comp (LinearMap.mulRight ℂ (Sin⁻¹)ᴴ))
    set VP : Submodule ℂ Mat36 := (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')).map Φ
    have hVP9 : Module.finrank ℂ VP = 9 := by rw [h1Q'] at hVP_dim; exact hVP_dim.trans hVP_fin9
    have hVP_no1 : ∀ Y ∈ VP, Y ≠ 0 → 2 ≤ Y.rank := by
      rintro Y ⟨X, ⟨hXV, hQ'X⟩, rfl⟩ hne
      have hXne : X ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
      have hge2 := one_lt_rank_of_mem_orth_conjKrausSpan K hPI hXV hXne
      have hUhd : IsUnit Uoutᴴ := hUunit.star
      have hSihd : IsUnit (Sin⁻¹)ᴴ := (Matrix.isUnit_nonsing_inv_iff.mpr hSunit).star
      have hbot : ∀ a : Fin 3, ∀ j : Fin 6, (Uoutᴴ * X * (Sin⁻¹)ᴴ) ⟨a.val + 3, by omega⟩ j = 0 := by
        have hUX : ∀ a : Fin 3, ∀ m : Fin 6, (Uoutᴴ * X) ⟨a.val + 3, by omega⟩ m = 0 := fun a m ↦ by
          have h1 : (Uoutᴴ * X) ⟨a.val + 3, by omega⟩ m =
              dotProduct (star (Uout.col ⟨a.val + 3, by omega⟩)) (X.col m) := by
            simp [Matrix.mul_apply, dotProduct, col_apply]
          rw [h1, ← hUbot a, star_mulVec, hQ'h, ← dotProduct_mulVec,
            show Q' *ᵥ X.col m = 0 by rw [← col_mul_eq_mulVec_col, show Q' * X = 0 from hQ'X]; rfl,
            dotProduct_zero]
        intro a j; rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun m _ ↦ by rw [hUX a m, zero_mul]
      change 2 ≤ (topHalf36 (Uoutᴴ * (X * (Sin⁻¹)ᴴ))).rank
      rw [← Matrix.mul_assoc, rank_topHalf36_of_bot_eq_zero hbot, rank_mul_of_isUnit hUhd hSihd]
      omega
    have hC₁W_eq := (hC_prop C₁ (bK i0).property (hli.ne_zero 0)).2.2.2.1
    have hC₂W_eq := (hC_prop C₂ (bK i1).property (hli.ne_zero 1)).2.2.2.1
    refine not_typeI_nine_dim_slices_eq_four_of_dagClosed hUunit hSunit hC₁_nf hC₂_nf
      (fun Z hZ ↦ conjTranspose_mem_orthogonal_confusabilitySpan K hZ) ?_ ?_ ?_ hVP9 hVP_no1 ?_
    · rintro _ ⟨X, hX, rfl⟩
      have hXmem : X ∈ W.map (LinearMap.mulLeft ℂ C₁) := by rw [hC₁W_eq]; exact hX
      obtain ⟨Z, hZW, hCZ⟩ := hXmem
      exact ⟨Z, hZW, by
        change topHalf36 (Uoutᴴ * (C₁ * Z) * (Sin⁻¹)ᴴ) = topHalf36 (Uoutᴴ * (X * (Sin⁻¹)ᴴ))
        rw [show C₁ * Z = X from hCZ, Matrix.mul_assoc]⟩
    · intro Z hZW
      have hmem : C₁ * Z ∈ (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat6) := by
        rw [← hC₁W_eq]; exact ⟨Z, hZW, rfl⟩
      exact ⟨C₁ * Z, hmem, by
        change topHalf36 (Uoutᴴ * (C₁ * Z * (Sin⁻¹)ᴴ)) = topHalf36 (Uoutᴴ * (C₁ * Z) * (Sin⁻¹)ᴴ)
        simp only [Matrix.mul_assoc]⟩
    · intro Z hZW
      have hmem : C₂ * Z ∈ (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat6) := by
        rw [← hC₂W_eq]; exact ⟨Z, hZW, rfl⟩
      exact ⟨C₂ * Z, hmem, by
        change topHalf36 (Uoutᴴ * (C₂ * Z * (Sin⁻¹)ᴴ)) = topHalf36 (Uoutᴴ * (C₂ * Z) * (Sin⁻¹)ᴴ)
        simp only [Matrix.mul_assoc]⟩
    · intro u v huv
      let C : Mat6 := star v • C₁ - star u • C₂
      have hCKQ' : C ∈ KQ' := by
        simpa [C, sub_eq_add_neg, neg_smul] using hcomb_mem (star v) (-star u)
      have hCne : C ≠ 0 := by
        simpa [C, sub_eq_add_neg, neg_smul] using hcomb_ne (star v) (-star u)
          (by rcases huv with hu | hv
              · exact Or.inr (neg_ne_zero.mpr (star_ne_zero.mpr hu))
              · exact Or.inl (star_ne_zero.mpr hv))
      obtain ⟨PC, hPCh, hPCidem, _, hPCrange⟩ :=
        exists_orthProj_onto_submodule (LinearMap.ker C.mulVecLin)
      have h1 := hVpair_dim u v huv PC hPCh hPCidem hPCrange
      rw [h1Q'] at h1
      exact h1.trans ((hC_prop C hCKQ' hCne).2.2.2.2 PC hPCh hPCidem hPCrange)
  · have hinter1 : Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
        Submodule ℂ (Fin 6 → ℂ)) = 1 := by
      change Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
        Submodule ℂ (Fin 6 → ℂ)) ≤ 1 at hinter_le1
      omega
    obtain ⟨Uout, Sin, hUunit, hSunit, hC₁_nf, hC₂_nf, hUbot⟩ :=
      exists_typeII_adapted_basis hQ'idem hQ'3 (bK i0).property.2 (bK i1).property.2
        (fun α β hab ↦ (hC_prop _ (hcomb_mem α β) (hcomb_ne α β hab)).1) hinter1
    obtain ⟨hVP_dim, hVP_no1, hslice_dim⟩ :=
      typeIIPencil_slice_finrank K hPI hQ'h hQ'idem hUunit hSunit hC₁_nf hC₂_nf hUbot
    set Φ : Mat6 →ₗ[ℂ] Mat36 :=
      topHalf36Lin.comp ((LinearMap.mulLeft ℂ Uoutᴴ).comp (LinearMap.mulRight ℂ (Sin⁻¹)ᴴ))
    set VP : Submodule ℂ Mat36 := (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')).map Φ
    have hVP9 : Module.finrank ℂ VP = 9 := by rw [h1Q'] at hVP_dim; exact hVP_dim.trans hVP_fin9
    have hslice4 : ∀ u v : ℂ, u ≠ 0 ∨ v ≠ 0 →
        Module.finrank ℂ (VP ⊓ LinearMap.range (typeIISliceLin u v) : Submodule ℂ Mat36) = 4 := by
      intro u v huv
      let C : Mat6 := star v • C₁ - star u • C₂
      have hCKQ' : C ∈ KQ' := by
        simpa [C, sub_eq_add_neg, neg_smul] using hcomb_mem (star v) (-star u)
      have hCne : C ≠ 0 := by
        simpa [C, sub_eq_add_neg, neg_smul] using hcomb_ne (star v) (-star u)
          (by rcases huv with hu | hv
              · exact Or.inr (neg_ne_zero.mpr (star_ne_zero.mpr hu))
              · exact Or.inl (star_ne_zero.mpr hv))
      obtain ⟨PC, hPCh, hPCidem, _, hPCrange⟩ :=
        exists_orthProj_onto_submodule (LinearMap.ker C.mulVecLin)
      have h1 := hslice_dim u v huv PC hPCh hPCidem hPCrange
      rw [h1Q'] at h1
      exact h1.trans ((hC_prop C hCKQ' hCne).2.2.2.2 PC hPCh hPCidem hPCrange)
    exact not_typeII_slices_of_finrank_sum_ge hVP_no1 fun s _ ↦ by
      rw [hVP9, hslice4 s 1 (Or.inr one_ne_zero), hslice4 1 0 (Or.inl one_ne_zero),
        hslice4 0 1 (Or.inr one_ne_zero)]; omega

/-- **Regularized zero-error closure of \(\dim W \ge 13\) with \(\dim K_{P'}^{\mathrm{left}} \le 2\)
at \(D = 6\) (without trace preservation).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {P' : Mat6} (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'3 : P'.rank = 3)
    (hKQ'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) :
      Submodule ℂ Mat6) ≠ ⊥)
    (hKP'2 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 2) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := fun ⟨_, _, hbit⟩ ↦
  not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two
    K hPI hW13 hP'h hP'idem hP'3 hKQ'ne hKP'2 hbit

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat6) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan (block K n))))
    {P' : Mat6} (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'3 : P'.rank = 3)
    (hKQ'ne : (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) :
      Submodule ℂ Mat6) ≠ ⊥)
    (hKP'2 : Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 2) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two
    (block K n) hPI hW13 hP'h hP'idem hP'3 hKQ'ne hKP'2

end Kraus

end
