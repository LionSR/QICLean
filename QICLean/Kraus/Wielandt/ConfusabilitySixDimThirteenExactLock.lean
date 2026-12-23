/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilitySixDimThirteenLeftKernel

/-!
# \(D = 6, \dim W = 13\) annihilator closure (\(\dim K_B \ge 4\)) and exact left-kernel lock

Builds on `ConfusabilitySixDimThirteenLeftKernel` (\(d_- \le 2\) closure) to eliminate
\(\dim K_B \ge 4\) and lock every left-kernel invariant on the surviving
\(D = 6, r = 11, \dim_{\mathbb{C}} S(K)^\perp = 13\) frontier (without trace preservation):

1. **\(D = 6, \dim W \ge 13, \dim K_B \ge 4\) closure
   (`Kraus.not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_four_le_kerMulLeft`):**
   forces \(d_+ = d_- = 3\), \(\dim K_B = \dim U' = 4\), \(W_0 = K_B \oplus K_{B^\dagger}\),
   \(\dim \mathcal{A}_{12} \ge 3\), \(\dim \mathcal{B}^\dagger = 4\), and
   \(\dim \mathcal{D}_{11} = 2\), producing a rank-\(2\) element contradicting
   `not_rank_two_bilinear_orth_of_finrank_ge_seven` (\(3 + 4 = 7\)), and yielding
   \(C_0(E_K) = 0\) (and its blocked-power form).
2. **Exact \(D = 6, \dim W = 13\) left-kernel lock and Type II witness
   (`Kraus.exactLeftKernelLock_of_hasKShot_eq_six_of_thirteen_le_codim`):** locks
   \(\dim K_B = 3\), \(\dim(B W) = 10\) (\(B W = V \cap \operatorname{ran}(Z \mapsto B Z)\)),
   symmetric \(d_+ = d_- = 3\) with full inheritance on both left kernels
   (\(K_C \cap K_{C^\dagger} = \{0\}\), \(6 \le \dim(Q_C W Q_C) \le 7\),
   \(3 \le \dim U'_C \le 4\)), and via `not_typeII_slices_of_finrank_sum_ge` extracts a witness
   \(C \in K_{1 - P'}^{\mathrm{left}} \setminus \{0\}\) with \(\dim U'_C = 3\),
   \(\dim(Q_C W Q_C) = 7\), \(\dim S_0(C) = 5\), \(\dim \mathcal{A}_{21}(C) = 3\), and
   \(\dim \mathcal{A}_{12}(C) = 2\).

**Scope restriction (general dimension \(D \ge 6\)):** closes \(\dim K_B \ge 4\) and freezes
the left-kernel structure on the \(D = 6, r = 11, \dim W = 13\) frontier; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_four_le_kerMulLeft`
* `Kraus.not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_codim_of_four_le_kerMulLeft`
  (and blocked-power `_pow` form)
* `Kraus.exactLeftKernelLock_of_hasKShot_eq_six_of_thirteen_le_codim`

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

/-! ### Auxiliary rank-drop and two-sided duality lemmas -/

private lemma finrank_orth_rect_add_map_eq_nine_el {ι : Type*} (K : ι → Mat6)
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

private lemma exists_rank_le_two_in_rect_el {A R : Mat6}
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
    have hAdim : 0 < Module.finrank ℂ (LinearMap.range A.mulVecLin) := by
      rw [Matrix.finrank_range_mulVecLin, hA3]
      decide
    have : Nontrivial (LinearMap.range A.mulVecLin) := Module.finrank_pos_iff.mp hAdim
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
      lt_of_le_of_ne (by rintro _ ⟨w, rfl⟩; simp [mulVec_mulVec, hSA M₀ hM₀_mem])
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

/-! ### Closure of \(\dim K_B \ge 4\) at \(D = 6, \dim W \ge 13\) -/

private theorem finrank_double_projection_kernel_le_one
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {P P' : Mat6} (hQ'idem : (1 - P') * (1 - P') = 1 - P') (hQ'3 : (1 - P').rank = 3)
    (hP3 : P.rank = 3) :
    let KQ' := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P'))
    Module.finrank ℂ (KQ' ⊓ LinearMap.ker (rectTwoSidedMul P' P) : Submodule ℂ Mat6) ≤ 1 := by
  intro KQ'
  set Dker : Submodule ℂ Mat6 := KQ' ⊓ LinearMap.ker (rectTwoSidedMul P' P)
  have hP'D_of_KQ' : ∀ D ∈ KQ', P' * D = D := fun D hD ↦ by
    have h1 : (1 - P') * D = 0 := hD.2
    rw [sub_mul, one_mul, sub_eq_zero] at h1
    exact h1.symm
  by_contra h2
  obtain ⟨C₁, hC₁, hC₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := Dker) (fun hbot ↦ h2 (by rw [hbot, finrank_bot]; decide))
  have hne : (⟨C₁, hC₁⟩ : Dker) ≠ 0 := fun h ↦ hC₁_ne (congrArg Subtype.val h)
  obtain ⟨C₂, hli₂⟩ :=
    exists_linearIndependent_pair_of_one_lt_finrank (R := ℂ) (Nat.lt_of_not_ge h2) hne
  have hli : LinearIndependent ℂ ![C₁, C₂.val] := by
    have hmap := hli₂.map' Dker.subtype (Submodule.ker_subtype Dker)
    have heq : (Dker.subtype ∘ ![(⟨C₁, hC₁⟩ : Dker), C₂]) = ![C₁, C₂.val] := by
      funext i
      fin_cases i <;> rfl
    exact heq ▸ hmap
  have hle1 := finrank_ker_inf_ker_le_one_of_hasKShot_eq_six_of_thirteen_le_codim
    K hPI hW13 hQ'idem hQ'3 hC₁.1.1 hC₁.1.2 C₂.property.1.1 C₂.property.1.2 hli
  have hPle : LinearMap.range P.mulVecLin ≤
      (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.val.mulVecLin : Submodule ℂ (Fin 6 → ℂ)) := by
    rintro _ ⟨v, rfl⟩
    have hDP0 : ∀ D ∈ Dker, D * P = 0 := fun D hD ↦ by
      have h1 : P' * D * P = 0 := hD.2; rwa [hP'D_of_KQ' D hD.1] at h1
    constructor
    · change C₁ *ᵥ (P *ᵥ v) = 0
      rw [mulVec_mulVec, hDP0 C₁ hC₁, zero_mulVec]
    · change C₂.val *ᵥ (P *ᵥ v) = 0
      rw [mulVec_mulVec, hDP0 C₂.val C₂.property, zero_mulVec]
  have hP_le1 := Submodule.finrank_mono hPle
  change Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.val.mulVecLin :
    Submodule ℂ (Fin 6 → ℂ)) ≤ 1 at hle1
  rw [Matrix.finrank_range_mulVecLin] at hP_le1; omega

private theorem finrank_and_rank_adjoint_kernel_compression
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {B P : Mat6} (hB : B ∈ wordSpan K 1) (hPh : Pᴴ = P)
    (hPZ_of_BZ : ∀ Z : Mat6, B * Z = 0 → P * Z = Z)
    (hBP : B * P = 0) (hBQ : B * (1 - P) = B) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let KBadj : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
    Module.finrank ℂ KB = 4 → KB ⊓ KBadj = ⊥ →
    let BblkAdj := KBadj.map (rectTwoSidedMul (1 - P) P)
    Module.finrank ℂ BblkAdj = 4 ∧ (∀ Y ∈ BblkAdj, Y ≠ 0 → 2 ≤ Y.rank) := by
  intro W KB KBadj hKB_eq4 hdisjKB
  set Q : Mat6 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  set Bblk : Submodule ℂ Mat6 := KB.map (rectTwoSidedMul P Q)
  set BblkAdj : Submodule ℂ Mat6 := KBadj.map (rectTwoSidedMul Q P)
  have hBblk_inj : Function.Injective ((rectTwoSidedMul P Q).domRestrict KB) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨Z, hZKB⟩ hPZQ ↦ Subtype.ext <| by
      have hPZ : P * Z = Z := hPZ_of_BZ Z hZKB.2
      have hZP : Z * P = Z := (sub_eq_zero.mp (by
        simpa [Q, mul_sub, hPZ] using (show P * Z * Q = 0 from hPZQ))).symm
      have hZBh : Z * Bᴴ = 0 := by
        rw [← hZP, mul_assoc,
          show P * Bᴴ = 0 by simpa [conjTranspose_mul, hPh] using congrArg conjTranspose hBP,
          mul_zero]
      exact (Submodule.mem_bot ℂ).mp (hdisjKB ▸ ⟨hZKB, hZKB.1, hZBh⟩)
  have hBblk_4 : Module.finrank ℂ Bblk = 4 := by
    rw [show Bblk = KB.map (rectTwoSidedMul P Q) from rfl, ← LinearMap.range_domRestrict,
      LinearMap.finrank_range_of_inj hBblk_inj]
    exact hKB_eq4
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
  have hBblkAdj_iff : ∀ M : Mat6, M ∈ BblkAdj ↔ Mᴴ ∈ Bblk := fun M ↦ by
    constructor
    · rintro ⟨Z', hZ', rfl⟩
      refine ⟨Z'ᴴ, ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZ'.1, ?_⟩, ?_⟩
      · change B * Z'ᴴ = 0
        simpa [conjTranspose_mul] using congrArg conjTranspose (show Z' * Bᴴ = 0 from hZ'.2)
      · change P * Z'ᴴ * Q = (Q * Z' * P)ᴴ; simp [conjTranspose_mul, hPh, hQh, mul_assoc]
    · rintro ⟨Z, hZ, hEq⟩
      refine ⟨Zᴴ, ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZ.1, ?_⟩, ?_⟩
      · change Zᴴ * Bᴴ = 0
        rw [← conjTranspose_mul, show B * Z = 0 from hZ.2, conjTranspose_zero]
      · have h := congrArg conjTranspose hEq
        change Q * Zᴴ * P = M
        simpa [rectTwoSidedMul, conjTranspose_mul, hPh, hQh, mul_assoc] using h
  have hBblkAdj_4 : Module.finrank ℂ BblkAdj = 4 :=
    (finrank_eq_of_conjTranspose_iff (fun M hM ↦ (hBblkAdj_iff Mᴴ).mpr (by simpa using hM))
      (fun M hM ↦ (hBblkAdj_iff M).mp hM)).trans hBblk_4
  have hBblkAdj_no1 : ∀ Y ∈ BblkAdj, Y ≠ 0 → 2 ≤ Y.rank := fun Y hY hYne ↦ by
    rw [← rank_conjTranspose Y]
    exact hBblk_no1 Yᴴ ((hBblkAdj_iff Y).mp hY) (fun h0 ↦ hYne (by
      simpa using congrArg conjTranspose h0))
  exact ⟨hBblkAdj_4, hBblkAdj_no1⟩

/-- **\(D = 6, \dim W \ge 13\) closure for \(\dim K_B \ge 4\) (without trace preservation).** If
\(E_K\) is positivity-improving on \(M_6(\mathbb{C})\) with
\(\dim_{\mathbb{C}} S(K)^\perp \ge 13\) and a rank-\(3\) operator \(B \in S_1(K)\) satisfies
\(\dim_{\mathbb{C}} K_B \ge 4\), then \(E_K\) transmits no \(k\)-shot zero-error bit for any
\(k \in \mathbb{N}\). -/
theorem not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_four_le_kerMulLeft
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {B : Mat6} (hB : B ∈ wordSpan K 1) (hB3 : B.rank = 3)
    (hKB4 : 4 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6))
    {k : ℕ} : ¬ HasKShotZeroErrorBit k (mapLM K) := fun hbit ↦ by
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
  set KBadj : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
  have hBne : B ≠ 0 := fun h0 ↦ by rw [h0, rank_zero] at hB3; omega
  obtain ⟨Z₀, hZ₀W, hZ₀3, hBZ₀⟩ :=
    exists_rank_three_annihilator_of_eq_six_of_thirteen_le_codim K hPI hW13 hB hB3
  obtain ⟨P, hPh, hPidem, _, hPrange⟩ := exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  obtain ⟨P₂, hP₂h, hP₂idem, _, hP₂range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range Z₀ᴴ.mulVecLin)
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  have hP'3 : P'.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin, hB3]
  set Q : Mat6 := 1 - P; set Q' : Mat6 := 1 - P'
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  have h1Q : 1 - Q = P := by simp [Q]
  have h1Q' : 1 - Q' = P' := by simp [Q']
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  have hQ'B : Q' * B = 0 := by simp [Q', sub_mul, hP'B]
  have hBP : B * P = 0 := Matrix.ext fun i j ↦ by
    have hcol : P.col j ∈ LinearMap.ker B.mulVecLin := hPrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    have h1 : (B * P) i j = (B *ᵥ P.col j) i := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, col_apply]
    rw [h1, show B *ᵥ P.col j = 0 from hcol]; rfl
  have hBQ : B * Q = B := by simp [Q, mul_sub, hBP]
  have hst := exactStruct_of_hasKShot_eq_six_of_thirteen_le_codim K hPI hbit hW13
    hZ₀W hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP₂h hP₂idem hP₂range hP'h hP'idem hP'range
  have hr11 : krausRank K = 11 := hst.1
  have hW13eq : Module.finrank ℂ W = 13 := hst.2.2.1
  have hKB_eq4 : Module.finrank ℂ KB = 4 := by
    have h := hst.2.2.2.2.2.2.2.2.2.1.2; change Module.finrank ℂ KB ≤ 4 at h
    change 4 ≤ Module.finrank ℂ KB at hKB4; omega
  set U' := ((LinearMap.ker ((rectTwoSidedMul Q Q).domRestrict W)).map W.subtype).map
    (LinearMap.mulLeft ℂ Q)
  have hU'_eq4 : Module.finrank ℂ U' = 4 := by
    have h1 := hst.2.2.2.2.2.2.2.2.2.2.1.1; have h2 := hst.2.2.2.2.2.2.2.2.2.2.1.2
    change Module.finrank ℂ KB ≤ Module.finrank ℂ U' at h1
    change Module.finrank ℂ U' ≤ 4 at h2; omega
  obtain ⟨hdimW, _, _, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  have hQ5 : Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) = 5 := by
    change Module.finrank ℂ W = Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) +
      Module.finrank ℂ U' + Module.finrank ℂ KB at hdimW; omega
  obtain ⟨_, hdisjKB⟩ := ker_projCompress_eq_sup_kerMulLeft_kerMulRight_of_rank_le_three
    K hPI hPh hPidem (by omega) hPrange (by
      change Module.finrank ℂ W = Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) +
        2 * Module.finrank ℂ KB; omega)
  set KP' : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P')
  set KQ' : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')
  have hKQ'ne : KQ' ≠ ⊥ := fun h0 ↦ hBne ((Submodule.mem_bot ℂ).mp (h0 ▸ ⟨hB, hQ'B⟩))
  have hKP'eq3 : Module.finrank ℂ KP' = 3 := by
    have hle3 : Module.finrank ℂ KP' ≤ 3 := hst.2.2.2.2.2.2.2.2.2.2.2.2.1.2
    have hgt2 : ¬ Module.finrank ℂ KP' ≤ 2 := fun h2 ↦
      not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two
        K hPI hW13 hP'h hP'idem hP'3 hKQ'ne h2 hbit
    omega
  have hKP'ne : KP' ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hKP'eq3; omega
  have hKQ'eq3 : Module.finrank ℂ KQ' = 3 := by
    have hle3 : Module.finrank ℂ KQ' ≤ 3 :=
      finrank_leftKernel_le_three_of_eq_six_of_krausRank_eq_eleven K hPI hr11 hQ'h hQ'3
    have hgt2 : ¬ Module.finrank ℂ KQ' ≤ 2 := fun h2 ↦
      not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two
        K hPI hW13 hQ'h hQ'idem hQ'3 (by rw [h1Q']; exact hKP'ne) h2 hbit
    omega
  have hle9 := finrank_s11_add_uprime_le_nine_of_eq_six K hPI hB hB3 hPh hPidem hPrange
    hP'h hP'idem hP'range
  change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) + Module.finrank ℂ U' ≤ 9
    at hle9
  set S₀ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P)
  have hrnS₀ := finrank_map_add_inf_ker (wordSpan K 1) (rectTwoSidedMul P' P)
  change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) + Module.finrank ℂ S₀ =
    krausRank K at hrnS₀
  set A₁₂ : Submodule ℂ Mat6 := S₀.map (rectTwoSidedMul P' Q)
  have hker₁₂ : (S₀ ⊓ LinearMap.ker (rectTwoSidedMul P' Q) : Submodule ℂ Mat6) = KP' := by
    ext A; simp only [Submodule.mem_inf, LinearMap.mem_ker, rectTwoSidedMul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulLeft_apply, S₀, KP']; constructor
    · rintro ⟨⟨hA, hP'AP⟩, hP'AQ⟩; refine ⟨hA, ?_⟩
      calc P' * A = P' * A * P + P' * A * Q := by simp [Q, mul_sub]
        _ = 0 := by rw [hP'AP, hP'AQ, add_zero]
    · rintro ⟨hA, hP'A⟩; exact ⟨⟨hA, by rw [hP'A, zero_mul]⟩, by rw [hP'A, zero_mul]⟩
  have hrnA₁₂ := finrank_map_add_inf_ker S₀ (rectTwoSidedMul P' Q)
  rw [hker₁₂] at hrnA₁₂
  change Module.finrank ℂ A₁₂ + Module.finrank ℂ KP' = Module.finrank ℂ S₀ at hrnA₁₂
  have hA₁₂_ge3 : 3 ≤ Module.finrank ℂ A₁₂ := by omega
  have hA₁₂_no1 : ∀ X ∈ A₁₂, X ≠ 0 → 2 ≤ X.rank := by
    rintro _ ⟨A, ⟨hA, hP'AP⟩, rfl⟩ hne
    have hEq : P' * A * Q = P' * A := by
      change P' * A * (1 - P) = P' * A
      rw [mul_sub, mul_one, show P' * A * P = 0 from hP'AP, sub_zero]
    change 2 ≤ (P' * A * Q).rank; rw [hEq]
    exact two_le_rank_mul_wordSpan_one_of_hasKShot_eq_six K hPI hbit hP'h hP'idem hP'3 hKQ'ne
      hA (hEq ▸ hne)
  have hPZ_of_BZ : ∀ Z : Mat6, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0; rw [← col_mul_eq_mulVec_col, hBZ]; rfl
  set BblkAdj : Submodule ℂ Mat6 := KBadj.map (rectTwoSidedMul Q P)
  obtain ⟨hBblkAdj_4, hBblkAdj_no1⟩ :=
    finrank_and_rank_adjoint_kernel_compression K hPI hB hPh hPZ_of_BZ hBP hBQ hKB_eq4 hdisjKB
  change Module.finrank ℂ BblkAdj = 4 at hBblkAdj_4
  set D₁₁ : Submodule ℂ Mat6 := KQ'.map (rectTwoSidedMul P' P)
  set Dker : Submodule ℂ Mat6 := KQ' ⊓ LinearMap.ker (rectTwoSidedMul P' P)
  have hP'D_of_KQ' : ∀ D ∈ KQ', P' * D = D := fun D hD ↦ by
    have h1 : (1 - P') * D = 0 := hD.2; rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
  have hDker_le1 : Module.finrank ℂ Dker ≤ 1 :=
    finrank_double_projection_kernel_le_one K hPI hW13 hQ'idem hQ'3 hP3
  have hrnD := finrank_map_add_inf_ker KQ' (rectTwoSidedMul P' P)
  change Module.finrank ℂ D₁₁ + Module.finrank ℂ Dker = Module.finrank ℂ KQ' at hrnD
  have hD₁₁_ge2 : 2 ≤ Module.finrank ℂ D₁₁ := by omega
  have hKBne : KB ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hKB_eq4; omega
  have hD₁₁_no1 : ∀ X ∈ D₁₁, X ≠ 0 → 2 ≤ X.rank := by
    rintro _ ⟨D, hD, rfl⟩ hne
    have hEq : P' * D * P = D * P := by rw [hP'D_of_KQ' D hD]
    change 2 ≤ (P' * D * P).rank; rw [hEq]
    exact two_le_rank_mulRight_of_eq_six_of_kerMulLeft_ne_bot K hPI hPidem hP3 hPrange hKBne
      hD.1 (hEq ▸ hne)
  obtain ⟨M₀, hM₀D₁₁, hM₀ne, hM₀le2⟩ :=
    exists_rank_le_two_in_rect_el (S := D₁₁) hPidem hP3 hP'3 hD₁₁_ge2
      (by rintro _ ⟨D, _, rfl⟩; change P' * D * P * (1 - P) = 0
          rw [mul_assoc (P' * D), show P * (1 - P) = 0 by simp [mul_sub, hPidem], mul_zero])
      (by rintro _ ⟨D, _, rfl⟩ _ ⟨v, rfl⟩
          exact ⟨(D * P) *ᵥ v, by
            change P' *ᵥ ((D * P) *ᵥ v) = (P' * D * P) *ᵥ v; simp [mulVec_mulVec, mul_assoc]⟩)
  have hM₀_rk2 : M₀.rank = 2 := by have := hD₁₁_no1 M₀ hM₀D₁₁ hM₀ne; omega
  obtain ⟨D₀, hD₀KQ', hM₀_eq⟩ := hM₀D₁₁
  refine not_rank_two_bilinear_orth_of_finrank_ge_seven (A₂₁ := A₁₂) (Bblk := BblkAdj)
    hQh hQidem hQ3 hQ'h hQ'idem hQ'3
    (by rw [h1Q']; rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
    (by rw [h1Q]; rintro _ ⟨Z', _, rfl⟩; exact ⟨Z', rfl⟩)
    hA₁₂_no1 hBblkAdj_no1 (by rw [h1Q', h1Q]; exact ⟨D₀, hM₀_eq⟩) hM₀_rk2 ?_ (by omega)
  rintro _ ⟨A, hA, rfl⟩ _ ⟨Z', hZ', rfl⟩
  rw [← hM₀_eq]
  have hDhP' : D₀ᴴ * P' = D₀ᴴ := by
    simpa [conjTranspose_mul, hP'h] using congrArg conjTranspose (hP'D_of_KQ' D₀ hD₀KQ')
  have hP'AQ : P' * A * Q = P' * A := by
    change P' * A * (1 - P) = P' * A; rw [mul_sub, mul_one, show P' * A * P = 0 from hA.2, sub_zero]
  have hZ'P : Z' * P = Z' := by
    have hBZ'h : B * Z'ᴴ = 0 := by
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z' * Bᴴ = 0 from hZ'.2)
    simpa [conjTranspose_mul, hPh] using congrArg conjTranspose (hPZ_of_BZ Z'ᴴ hBZ'h)
  change ((P' * D₀ * P)ᴴ * (P' * A * Q) * (Q * Z' * P)).trace = 0
  calc ((P' * D₀ * P)ᴴ * (P' * A * Q) * (Q * Z' * P)).trace
      = (P * ((D₀ᴴ * P') * (P' * A * Q) * Q) * (Z' * P)).trace := by
          simp only [conjTranspose_mul, hPh, hP'h, mul_assoc]
    _ = (P * (D₀ᴴ * A * Z')).trace := by
          rw [hZ'P, mul_assoc (D₀ᴴ * P') (P' * A * Q) Q, mul_assoc (P' * A) Q Q, hQidem,
            hP'AQ, ← mul_assoc (D₀ᴴ * P') P' A, mul_assoc D₀ᴴ P' P', hP'idem, hDhP',
            mul_assoc P (D₀ᴴ * A) Z']
    _ = ((D₀ᴴ * A * Z') * P).trace := trace_mul_comm P _
    _ = ((D₀ᴴ * A) * Z').trace := by rw [mul_assoc (D₀ᴴ * A), hZ'P]
    _ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ'.1 (D₀ᴴ * A)
          (conjTranspose_mul_mem_confusabilitySpan K hD₀KQ'.1 hA.1)

/-- **Regularized zero-error closure of \(\dim W \ge 13\) with \(\dim K_B \ge 4\) at \(D = 6\)
(without trace preservation).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_codim_of_four_le_kerMulLeft
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {B : Mat6} (hB : B ∈ wordSpan K 1) (hB3 : B.rank = 3)
    (hKB4 : 4 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6)) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := fun ⟨_, _, hbit⟩ ↦
  not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_four_le_kerMulLeft
    K hPI hW13 hB hB3 hKB4 hbit

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_codim_of_four_le_kerMulLeft`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_thirteen_le_codim_of_four_le_kerMulLeft
    {ι : Type*} [Fintype ι] (K : ι → Mat6) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan (block K n))))
    {B : Mat6} (hB : B ∈ wordSpan (block K n) 1) (hB3 : B.rank = 3)
    (hKB4 : 4 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan (block K n)) ⊓
        LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6)) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_codim_of_four_le_kerMulLeft
    (block K n) hPI hW13 hB hB3 hKB4

/-! ### Exact \(D = 6, \dim W = 13\) left-kernel lock and Type II witness -/

private lemma inherit_leftKernel_thirteen {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {k : ℕ} (hbit : HasKShotZeroErrorBit k (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {Q' C PC : Mat6} (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hC : C ∈ wordSpan K 1) (hQ'C : Q' * C = 0) (hCne : C ≠ 0)
    (hPCh : PCᴴ = PC) (hPCidem : PC * PC = PC)
    (hPCrange : LinearMap.range PC.mulVecLin = LinearMap.ker C.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - PC) (1 - PC)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - PC))
    let KC : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C)
    let KCad : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Cᴴ)
    C.rank = 3 ∧ LinearMap.range C.mulVecLin = LinearMap.range (1 - Q').mulVecLin ∧
    Module.finrank ℂ KC = 3 ∧ Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ C)) = 10 ∧
    W.map (LinearMap.mulLeft ℂ C) =
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat6) ∧
    KC ⊓ KCad = ⊥ ∧
    (6 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PC) (1 - PC))) ∧
      Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PC) (1 - PC))) ≤ 7) ∧
    (3 ≤ Module.finrank ℂ U' ∧ Module.finrank ℂ U' ≤ 4) := by
  intro W V W₀ U' KC KCad
  set P' : Mat6 := 1 - Q'
  have hP'h : P'ᴴ = P' := by simp [P', hQ'h]
  have hP'idem : P' * P' = P' := by simp [P', mul_sub, sub_mul, hQ'idem]
  have hP'3 : P'.rank = 3 := by rw [rank_one_sub_idem hQ'idem, hQ'3]
  have hP'C : P' * C = C := by simp [P', sub_mul, hQ'C]
  have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h
    have := finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
      K hPI hA hAne (by omega)
    change Module.finrank ℂ W ≤ 11 at this; change 13 ≤ Module.finrank ℂ W at hW13; omega
  have hC3 : C.rank = 3 := le_antisymm ((hP'C ▸ rank_mul_le_left P' C).trans_eq hP'3)
    (hno2 C hC hCne)
  have hCran : LinearMap.range C.mulVecLin = LinearMap.range P'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨C *ᵥ v, by
            change P' *ᵥ (C *ᵥ v) = C *ᵥ v; rw [mulVec_mulVec, hP'C]⟩)
      (by simp only [Matrix.finrank_range_mulVecLin]; omega)
  obtain ⟨ZC, hZCW, hZC3, hCZC⟩ :=
    exists_rank_three_annihilator_of_eq_six_of_thirteen_le_codim K hPI hW13 hC hC3
  obtain ⟨P₂, hP₂h, hP₂idem, _, hP₂range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range ZCᴴ.mulVecLin)
  have hst := exactStruct_of_hasKShot_eq_six_of_thirteen_le_codim K hPI hbit hW13
    hZCW hZC3 hC hCne hCZC hPCh hPCidem hPCrange hP₂h hP₂idem hP₂range hP'h hP'idem hCran.symm
  have hKC3 : Module.finrank ℂ KC = 3 := by
    have h1 : 3 ≤ Module.finrank ℂ KC := hst.2.2.2.2.2.2.2.2.2.1.1
    have hlt4 : ¬ 4 ≤ Module.finrank ℂ KC := fun h4 ↦
      not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_four_le_kerMulLeft
        K hPI hW13 hC hC3 h4 hbit
    omega
  have hrnC := finrank_map_add_inf_ker W (LinearMap.mulLeft ℂ C)
  change Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ C)) + Module.finrank ℂ KC =
    Module.finrank ℂ W at hrnC
  have hWeq13 : Module.finrank ℂ W = 13 := hst.2.2.1
  have hCW10 : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ C)) = 10 := by omega
  have hKQ'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) :
      Submodule ℂ Mat6) ≠ ⊥ := fun h0 ↦ hCne ((Submodule.mem_bot ℂ).mp (h0 ▸ ⟨hC, by
        simpa [P'] using hQ'C⟩))
  have hKP'3 : Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') :
      Submodule ℂ Mat6) = 3 := by
    have hle3 := hst.2.2.2.2.2.2.2.2.2.2.2.2.1.2
    have hgt2 : ¬ Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') :
        Submodule ℂ Mat6) ≤ 2 := fun h2 ↦
      not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two
        K hPI hW13 hP'h hP'idem hP'3 hKQ'ne h2 hbit
    omega
  have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem hCran.symm
  rw [hC3, hst.1, hKP'3] at hident
  change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat6) +
    11 = 3 * 6 + 3 at hident
  have hCW_le : W.map (LinearMap.mulLeft ℂ C) ≤
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat6) := by
    rintro _ ⟨Z, hZW, rfl⟩; exact ⟨mul_mem_orth_conjKrausSpan K hC hZW, Z, rfl⟩
  have hCW_eq : W.map (LinearMap.mulLeft ℂ C) =
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat6) :=
    Submodule.eq_of_le_of_finrank_eq hCW_le (by omega)
  have hdisj : KC ⊓ KCad = ⊥ := by
    rw [eq_bot_iff]; rintro Z ⟨hZKC, hZKCad⟩; rw [Submodule.mem_bot]
    by_contra hZne
    have hPC3 : PC.rank = 3 := by
      have hr := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hr
      rw [Matrix.finrank_range_mulVecLin] at hr
      rw [← Matrix.finrank_range_mulVecLin, hPCrange]
      omega
    have hPZ : ∀ X : Mat6, C * X = 0 → PC * X = X := fun X hCX ↦
      proj_mul_eq_self_of_col_mem_range hPCidem fun j ↦ by
        rw [hPCrange]; change C *ᵥ X.col j = 0; rw [← col_mul_eq_mulVec_col, hCX]; rfl
    have hCZ0 : C * Z = 0 := hZKC.2
    have hZdag : C * Zᴴ = 0 := by
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Cᴴ = 0 from hZKCad.2)
    have hH_bad : ∀ H : Mat6, H ∈ W → H.IsHermitian → C * H = 0 → H = 0 := fun H hHW hHh hCH ↦ by
      by_contra hHne
      have hge4 :=
        four_le_rank_of_isHermitian_mem_orthogonal_confusabilitySpan_of_isPositivityImproving
          K hPI hHh hHne ((LinearMap.BilinForm.mem_orthogonal_iff).mp hHW)
      have hle3 : H.rank ≤ 3 := (hPZ H hCH ▸ rank_mul_le_left PC H).trans_eq hPC3
      omega
    have h1 : Z + Zᴴ = 0 := hH_bad (Z + Zᴴ)
      (W.add_mem hZKC.1 (conjTranspose_mem_orthogonal_confusabilitySpan K hZKC.1))
      (by simp [Matrix.IsHermitian, add_comm]) (by rw [mul_add, hCZ0, hZdag, add_zero])
    have h2 : Complex.I • (Z - Zᴴ) = 0 := hH_bad (Complex.I • (Z - Zᴴ))
      (W.smul_mem _ (W.sub_mem hZKC.1 (conjTranspose_mem_orthogonal_confusabilitySpan K hZKC.1)))
      (by
        change (Complex.I • (Z - Zᴴ))ᴴ = Complex.I • (Z - Zᴴ)
        simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
          Complex.star_def, Complex.conj_I, neg_smul, smul_sub]
        abel)
      (by rw [mul_smul_comm, mul_sub, hCZ0, hZdag, sub_self, smul_zero])
    have h2' : Z - Zᴴ = 0 := (smul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
    exact hZne <| by
      have hsum : (2 : ℂ) • Z = 0 := by
        calc (2 : ℂ) • Z = (Z + Zᴴ) + (Z - Zᴴ) := by module
          _ = 0 := by rw [h1, h2', add_zero]
      exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero
  obtain ⟨hdimW, _, _, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hC hPCh hPCidem hPCrange
  change Module.finrank ℂ W = Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PC) (1 - PC))) +
    Module.finrank ℂ U' + Module.finrank ℂ KC at hdimW
  have hU'3 : Module.finrank ℂ KC ≤ Module.finrank ℂ U' := hst.2.2.2.2.2.2.2.2.2.2.1.1
  have hU'4 : Module.finrank ℂ U' ≤ 4 := hst.2.2.2.2.2.2.2.2.2.2.1.2
  exact ⟨hC3, hCran, hKC3, hCW10, hCW_eq, hdisj, ⟨by omega, by omega⟩, ⟨by omega, hU'4⟩⟩

private theorem exists_typeII_small_slice_of_three_dim_leftKernel
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {P' : Mat6} (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'3 : P'.rank = 3) :
    let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
    let KP' := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P')
    let KQ' := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P'))
    Module.finrank ℂ KQ' = 3 → Module.finrank ℂ KP' = 3 → krausRank K = 11 →
    (∀ C ∈ KQ', C ≠ 0 → C.rank = 3) →
    ∃ C ∈ KQ', C ≠ 0 ∧ ∃ PC : Mat6, PCᴴ = PC ∧ PC * PC = PC ∧
      LinearMap.range PC.mulVecLin = LinearMap.ker C.mulVecLin ∧
      Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) ≤ 3 := by
  intro V KP' KQ' hKQ'3 hKP'3 hr11 hKQ'rank3
  set Q' : Mat6 := 1 - P'
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  have h1Q' : 1 - Q' = P' := by simp [Q']
  obtain ⟨C₁, hC₁, C₂, hC₂, hli, hinter1⟩ :=
    exists_typeII_pair_of_three_dim_leftKernel hQ'idem hQ'3 (le_of_eq hKQ'3.symm)
      (fun C hC ↦ hC.2) hKQ'rank3
      (fun A hA D hD hli' ↦ finrank_ker_inf_ker_le_one_of_hasKShot_eq_six_of_thirteen_le_codim
        K hPI hW13 hQ'idem hQ'3 hA.1 hA.2 hD.1 hD.2 hli')
  have hcomb_mem : ∀ α β : ℂ, α • C₁ + β • C₂ ∈ KQ' := fun α β ↦
    KQ'.add_mem (KQ'.smul_mem α hC₁) (KQ'.smul_mem β hC₂)
  have hcomb_ne : ∀ α β : ℂ, α ≠ 0 ∨ β ≠ 0 → α • C₁ + β • C₂ ≠ 0 := fun α β hab h0 ↦ by
    have hc := Fintype.linearIndependent_iff.mp hli ![α, β] (by simpa [Fin.sum_univ_two] using h0)
    rcases hab with hα | hβ; exacts [hα (hc 0), hβ (hc 1)]
  obtain ⟨Uout, Sin, hUunit, hSunit, hC₁_nf, hC₂_nf, hUbot⟩ :=
    exists_typeII_adapted_basis hQ'idem hQ'3 hC₁.2 hC₂.2
      (fun α β hab ↦ hKQ'rank3 _ (hcomb_mem α β) (hcomb_ne α β hab)) hinter1
  obtain ⟨hVP_dim, hVP_no1, hslice_dim⟩ :=
    typeIIPencil_slice_finrank K hPI hQ'h hQ'idem hUunit hSunit hC₁_nf hC₂_nf hUbot
  set Φ : Mat6 →ₗ[ℂ] Mat36 :=
    topHalf36Lin.comp ((LinearMap.mulLeft ℂ Uoutᴴ).comp (LinearMap.mulRight ℂ (Sin⁻¹)ᴴ))
  set VP : Submodule ℂ Mat36 := (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')).map Φ
  have hVP10 : Module.finrank ℂ VP = 10 := by
    have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem
      (rfl : LinearMap.range P'.mulVecLin = LinearMap.range P'.mulVecLin)
    rw [hP'3, hr11] at hident; rw [h1Q'] at hVP_dim
    change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) +
      11 = 3 * 6 + Module.finrank ℂ KP' at hident
    change Module.finrank ℂ VP =
      Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) at hVP_dim
    omega
  have hex_lt4 : ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧
      Module.finrank ℂ (VP ⊓ LinearMap.range (typeIISliceLin u v) : Submodule ℂ Mat36) ≤ 3 := by
    by_contra hall; push Not at hall
    exact not_typeII_slices_of_finrank_sum_ge hVP_no1 fun s _ ↦ by
      have h1 := hall s 1 (Or.inr one_ne_zero)
      have h2 := hall 1 0 (Or.inl one_ne_zero)
      have h3 := hall 0 1 (Or.inr one_ne_zero)
      omega
  obtain ⟨u, v, huv, hsl_le3⟩ := hex_lt4
  let C : Mat6 := star v • C₁ - star u • C₂
  have hCKQ' : C ∈ KQ' := by simpa [C, sub_eq_add_neg, neg_smul] using hcomb_mem (star v) (-star u)
  have hCne : C ≠ 0 := by
    simpa [C, sub_eq_add_neg, neg_smul] using hcomb_ne (star v) (-star u)
      (by rcases huv with hu | hv
          · exact Or.inr (neg_ne_zero.mpr (star_ne_zero.mpr hu))
          · exact Or.inl (star_ne_zero.mpr hv))
  obtain ⟨PC, hPCh, hPCidem, _, hPCrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker C.mulVecLin)
  have hdim_sl := hslice_dim u v huv PC hPCh hPCidem hPCrange
  rw [h1Q'] at hdim_sl
  change Module.finrank ℂ (VP ⊓ LinearMap.range (typeIISliceLin u v) : Submodule ℂ Mat36) =
    Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) at hdim_sl
  exact ⟨C, hCKQ', hCne, PC, hPCh, hPCidem, hPCrange, hdim_sl ▸ hsl_le3⟩

/-- **Exact \(D = 6, \dim W = 13\) left-kernel lock and Type II witness (without trace
preservation).** Under any \(k\)-shot zero-error bit at \(D = 6\) with
\(\dim_{\mathbb{C}} S(K)^\perp \ge 13\), for any rank-\(3\) \(B \in S_1(K)\) with orthogonal
projections \(P\) onto \(\ker B\) and \(P'\) onto \(\operatorname{ran} B\):
* \(\dim K_B = 3\), \(\dim(B W) = 10\), \(B W = V \cap \operatorname{ran}(Z \mapsto B Z)\);
* symmetric \(d_+ = d_- = 3\) (\(\dim K_{P'}^{\mathrm{left}} = \dim K_{1 - P'}^{\mathrm{left}}
  = 3\)) with full inheritance on both left kernels (\(K_C \cap K_{C^\dagger} = \{0\}\),
  \(6 \le \dim(Q_C W Q_C) \le 7\), \(3 \le \dim U'_C \le 4\));
* there exists a witness \(C \in K_{1 - P'}^{\mathrm{left}} \setminus \{0\}\) (with kernel
  projection \(P_C\), \(Q_C = 1 - P_C\)) attaining \(\dim U'_C = 3\), \(\dim(Q_C W Q_C) = 7\),
  \(\dim S_0(C) = 5\), \(\dim \mathcal{A}_{21}(C) = 3\), and \(\dim \mathcal{A}_{12}(C) = 2\). -/
theorem exactLeftKernelLock_of_hasKShot_eq_six_of_thirteen_le_codim
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {k : ℕ} (hbit : HasKShotZeroErrorBit k (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {B P P' : Mat6} (hB : B ∈ wordSpan K 1) (hB3 : B.rank = 3)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
    let KP' : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P')
    let KQ' : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P'))
    Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) = 3 ∧
    Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) = 10 ∧
    W.map (LinearMap.mulLeft ℂ B) =
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) ∧
    Module.finrank ℂ KP' = 3 ∧ Module.finrank ℂ KQ' = 3 ∧
    (∀ C ∈ KQ', C ≠ 0 → ∀ PC : Mat6, PCᴴ = PC → PC * PC = PC →
      LinearMap.range PC.mulVecLin = LinearMap.ker C.mulVecLin →
      let W₀C := (LinearMap.ker ((rectTwoSidedMul (1 - PC) (1 - PC)).domRestrict W)).map W.subtype
      let U'C := W₀C.map (LinearMap.mulLeft ℂ (1 - PC))
      let KC : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C)
      let KCad : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Cᴴ)
      C.rank = 3 ∧ LinearMap.range C.mulVecLin = LinearMap.range P'.mulVecLin ∧
      Module.finrank ℂ KC = 3 ∧ Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ C)) = 10 ∧
      W.map (LinearMap.mulLeft ℂ C) =
        (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat6) ∧
      KC ⊓ KCad = ⊥ ∧
      (6 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PC) (1 - PC))) ∧
        Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PC) (1 - PC))) ≤ 7) ∧
      (3 ≤ Module.finrank ℂ U'C ∧ Module.finrank ℂ U'C ≤ 4)) ∧
    (∀ D ∈ KP', D ≠ 0 → ∀ PD : Mat6, PDᴴ = PD → PD * PD = PD →
      LinearMap.range PD.mulVecLin = LinearMap.ker D.mulVecLin →
      let W₀D := (LinearMap.ker ((rectTwoSidedMul (1 - PD) (1 - PD)).domRestrict W)).map W.subtype
      let U'D := W₀D.map (LinearMap.mulLeft ℂ (1 - PD))
      let KD : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ D)
      let KDad : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Dᴴ)
      D.rank = 3 ∧ LinearMap.range D.mulVecLin = LinearMap.range (1 - P').mulVecLin ∧
      Module.finrank ℂ KD = 3 ∧ Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ D)) = 10 ∧
      W.map (LinearMap.mulLeft ℂ D) =
        (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ D) : Submodule ℂ Mat6) ∧
      KD ⊓ KDad = ⊥ ∧
      (6 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PD) (1 - PD))) ∧
        Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PD) (1 - PD))) ≤ 7) ∧
      (3 ≤ Module.finrank ℂ U'D ∧ Module.finrank ℂ U'D ≤ 4)) ∧
    ∃ C ∈ KQ', C ≠ 0 ∧ ∃ PC : Mat6, PCᴴ = PC ∧ PC * PC = PC ∧
      LinearMap.range PC.mulVecLin = LinearMap.ker C.mulVecLin ∧
      let W₀C := (LinearMap.ker ((rectTwoSidedMul (1 - PC) (1 - PC)).domRestrict W)).map W.subtype
      let U'C := W₀C.map (LinearMap.mulLeft ℂ (1 - PC))
      let S₀C : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' PC)
      Module.finrank ℂ U'C = 3 ∧
      Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PC) (1 - PC))) = 7 ∧
      Module.finrank ℂ S₀C = 5 ∧
      Module.finrank ℂ (S₀C.map (rectTwoSidedMul (1 - P') PC)) = 3 ∧
      Module.finrank ℂ (S₀C.map (rectTwoSidedMul P' (1 - PC))) = 2 := by
  intro W V KP' KQ'
  have hBne : B ≠ 0 := fun h0 ↦ by rw [h0, rank_zero] at hB3; omega
  have hP'3 : P'.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin, hB3]
  set Q' : Mat6 := 1 - P'
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  have h1Q' : 1 - Q' = P' := by simp [Q']
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  have hQ'B : Q' * B = 0 := by simp [Q', sub_mul, hP'B]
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
  have hKQ'ne : KQ' ≠ ⊥ := fun h0 ↦ hBne ((Submodule.mem_bot ℂ).mp (h0 ▸ ⟨hB, hQ'B⟩))
  have hKP'3 : Module.finrank ℂ KP' = 3 := by
    have hle3 : Module.finrank ℂ KP' ≤ 3 :=
      finrank_leftKernel_le_three_of_eq_six_of_krausRank_eq_eleven K hPI hr11 hP'h hP'3
    have hgt2 : ¬ Module.finrank ℂ KP' ≤ 2 := fun h2 ↦
      not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two
        K hPI hW13 hP'h hP'idem hP'3 hKQ'ne h2 hbit
    omega
  have hKP'ne : KP' ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hKP'3; omega
  have hKQ'3 : Module.finrank ℂ KQ' = 3 := by
    have hle3 : Module.finrank ℂ KQ' ≤ 3 :=
      finrank_leftKernel_le_three_of_eq_six_of_krausRank_eq_eleven K hPI hr11 hQ'h hQ'3
    have hgt2 : ¬ Module.finrank ℂ KQ' ≤ 2 := fun h2 ↦
      not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_leftKernel_le_two
        K hPI hW13 hQ'h hQ'idem hQ'3 (by rw [h1Q']; exact hKP'ne) h2 hbit
    omega
  have hinhQ' : ∀ C ∈ KQ', C ≠ 0 → ∀ PC : Mat6, PCᴴ = PC → PC * PC = PC →
      LinearMap.range PC.mulVecLin = LinearMap.ker C.mulVecLin →
      let W₀C := (LinearMap.ker ((rectTwoSidedMul (1 - PC) (1 - PC)).domRestrict W)).map W.subtype
      let U'C := W₀C.map (LinearMap.mulLeft ℂ (1 - PC))
      let KC : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C)
      let KCad : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Cᴴ)
      C.rank = 3 ∧ LinearMap.range C.mulVecLin = LinearMap.range P'.mulVecLin ∧
      Module.finrank ℂ KC = 3 ∧ Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ C)) = 10 ∧
      W.map (LinearMap.mulLeft ℂ C) =
        (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat6) ∧
      KC ⊓ KCad = ⊥ ∧
      (6 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PC) (1 - PC))) ∧
        Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PC) (1 - PC))) ≤ 7) ∧
      (3 ≤ Module.finrank ℂ U'C ∧ Module.finrank ℂ U'C ≤ 4) := by
    intro C hC hCne PC hPCh hPCidem hPCrange
    have h := inherit_leftKernel_thirteen K hPI hbit hW13 hQ'h hQ'idem hQ'3
      hC.1 hC.2 hCne hPCh hPCidem hPCrange
    rwa [h1Q'] at h
  have hinhP' := fun D (hD : D ∈ KP') (hDne : D ≠ 0) (PD : Mat6) (hPDh : PDᴴ = PD)
      (hPDidem : PD * PD = PD)
      (hPDrange : LinearMap.range PD.mulVecLin = LinearMap.ker D.mulVecLin) ↦
    inherit_leftKernel_thirteen K hPI hbit hW13 hP'h hP'idem hP'3
      hD.1 hD.2 hDne hPDh hPDidem hPDrange
  obtain ⟨_, _, hKB3, hBW10, hBW_eq, _, _, _⟩ := hinhQ' B ⟨hB, hQ'B⟩ hBne P hPh hPidem hPrange
  refine ⟨hKB3, hBW10, hBW_eq, hKP'3, hKQ'3, hinhQ', hinhP', ?_⟩
  have hKQ'rank3 : ∀ C ∈ KQ', C ≠ 0 → C.rank = 3 := fun C hC hCne ↦ by
    obtain ⟨PC, hPCh, hPCidem, _, hPCrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.ker C.mulVecLin)
    exact (hinhQ' C hC hCne PC hPCh hPCidem hPCrange).1
  obtain ⟨C, hCKQ', hCne, PC, hPCh, hPCidem, hPCrange, hsl_le3⟩ :=
    exists_typeII_small_slice_of_three_dim_leftKernel K hPI hW13 hP'h hP'idem hP'3
      hKQ'3 hKP'3 hr11 hKQ'rank3
  obtain ⟨hC3, hCran, hKC3, _, _, _, _, hU'bounds⟩ := hinhQ' C hCKQ' hCne PC hPCh hPCidem hPCrange
  have hPC3 : PC.rank = 3 := by
    have hr := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hr
    rw [Matrix.finrank_range_mulVecLin] at hr
    rw [← Matrix.finrank_range_mulVecLin, hPCrange]
    omega
  have hsum9 := finrank_orth_rect_add_map_eq_nine_el K hP'h hP'3 hPCh hPC3
  have hle9 := finrank_s11_add_uprime_le_nine_of_eq_six K hPI hCKQ'.1 hC3 hPCh hPCidem hPCrange
    hP'h hP'idem hCran.symm
  set W₀C := (LinearMap.ker ((rectTwoSidedMul (1 - PC) (1 - PC)).domRestrict W)).map W.subtype
  set U'C := W₀C.map (LinearMap.mulLeft ℂ (1 - PC))
  set S₀C : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' PC)
  change Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) +
    Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) = 9 at hsum9
  change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) +
    Module.finrank ℂ U'C ≤ 9 at hle9
  change 3 ≤ Module.finrank ℂ U'C ∧ Module.finrank ℂ U'C ≤ 4 at hU'bounds
  change Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) ≤ 3
    at hsl_le3
  have hU'C_3 : Module.finrank ℂ U'C = 3 := by omega
  have hS₁₁_6 : Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) = 6 := by omega
  obtain ⟨hdimW, _, _, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hCKQ'.1 hPCh hPCidem
      hPCrange
  have hKC3 : Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat6) = 3 :=
    (hinhQ' C hCKQ' hCne PC hPCh hPCidem hPCrange).2.2.1
  have hQC_7 : Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PC) (1 - PC))) = 7 := by
    change Module.finrank ℂ W = Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PC) (1 - PC))) +
      Module.finrank ℂ U'C +
      Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat6) at hdimW
    omega
  have hrnS₀ := finrank_map_add_inf_ker (wordSpan K 1) (rectTwoSidedMul P' PC)
  change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) + Module.finrank ℂ S₀C =
    krausRank K at hrnS₀
  have hS₀C_5 : Module.finrank ℂ S₀C = 5 := by omega
  obtain ⟨ZC, hZCW, hZC3, hCZC⟩ :=
    exists_rank_three_annihilator_of_eq_six_of_thirteen_le_codim K hPI hW13 hCKQ'.1 hC3
  obtain ⟨P₂C, hP₂Ch, hP₂Cidem, _, hP₂Crange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range ZCᴴ.mulVecLin)
  have hKPC_2 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ PC) : Submodule ℂ Mat6) = 2 :=
    (exactStruct_of_hasKShot_eq_six_of_thirteen_le_codim K hPI hbit hW13
      hZCW hZC3 hCKQ'.1 hCne hCZC hPCh hPCidem hPCrange hP₂Ch hP₂Cidem hP₂Crange
      hP'h hP'idem hCran.symm).2.2.2.2.2.1
  have hker₂₁ : (S₀C ⊓ LinearMap.ker (rectTwoSidedMul Q' PC) : Submodule ℂ Mat6) =
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ PC) : Submodule ℂ Mat6) := by
    ext A; simp only [Submodule.mem_inf, LinearMap.mem_ker, rectTwoSidedMul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulRight_apply, S₀C]; constructor
    · rintro ⟨⟨hA, hP'AP⟩, hQ'AP⟩; refine ⟨hA, ?_⟩
      calc A * PC = P' * A * PC + Q' * A * PC := by simp [Q', sub_mul, mul_assoc]
        _ = 0 := by rw [hP'AP, hQ'AP, add_zero]
    · rintro ⟨hA, hAP⟩; exact ⟨⟨hA, by rw [mul_assoc, hAP, mul_zero]⟩,
        by rw [mul_assoc, hAP, mul_zero]⟩
  have hrn₂₁ := finrank_map_add_inf_ker S₀C (rectTwoSidedMul Q' PC)
  rw [hker₂₁] at hrn₂₁
  change Module.finrank ℂ (S₀C.map (rectTwoSidedMul Q' PC)) +
    Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ PC) : Submodule ℂ Mat6) =
    Module.finrank ℂ S₀C at hrn₂₁
  have hker₁₂ : (S₀C ⊓ LinearMap.ker (rectTwoSidedMul P' (1 - PC)) : Submodule ℂ Mat6) = KP' := by
    ext A; simp only [Submodule.mem_inf, LinearMap.mem_ker, rectTwoSidedMul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulLeft_apply, S₀C, KP']; constructor
    · rintro ⟨⟨hA, hP'AP⟩, hP'AQ⟩; refine ⟨hA, ?_⟩
      calc P' * A = P' * A * PC + P' * A * (1 - PC) := by simp [mul_sub]
        _ = 0 := by rw [hP'AP, hP'AQ, add_zero]
    · rintro ⟨hA, hP'A⟩; exact ⟨⟨hA, by rw [hP'A, zero_mul]⟩, by rw [hP'A, zero_mul]⟩
  have hrn₁₂ := finrank_map_add_inf_ker S₀C (rectTwoSidedMul P' (1 - PC))
  rw [hker₁₂] at hrn₁₂
  change Module.finrank ℂ (S₀C.map (rectTwoSidedMul P' (1 - PC))) + Module.finrank ℂ KP' =
    Module.finrank ℂ S₀C at hrn₁₂
  have hA₂₁ : Module.finrank ℂ (S₀C.map (rectTwoSidedMul Q' PC)) = 3 := by omega
  have hA₁₂ : Module.finrank ℂ (S₀C.map (rectTwoSidedMul P' (1 - PC))) = 2 := by omega
  exact ⟨C, hCKQ', hCne, PC, hPCh, hPCidem, hPCrange, hU'C_3, hQC_7, hS₀C_5, hA₂₁, hA₁₂⟩

end Kraus

end
