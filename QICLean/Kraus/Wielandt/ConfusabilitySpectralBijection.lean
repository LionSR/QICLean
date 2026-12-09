/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityHermitianInertia
import QICLean.Kraus.Wielandt.ConfusabilityLeftKernelRigidity

/-!
# Spectral bijection block-kernel bounds and block-copy obstruction at \(D = 6\)

Develops the spectral-bijection consequences of the rank-\(4\) \((2, 2)\)-inertia Hermitian witness
\(H \in S(K)^\perp\) (without trace preservation):
1. **Spectral bijection block-kernel bounds at \(D = 6, r \ge 12\):** any rank-\(4\) Hermitian
   \(H \in S(K)^\perp\) decomposes as \(H = E_+ E_+^\dagger - E_- E_-^\dagger\) with
   \(E_\pm \in M_{6 \times 2}(\mathbb{C})\) and induces a Frobenius-unitary bijection
   \(\Phi : M_{6 \times 2}(\mathbb{C}) \xrightarrow{\sim} M_{6 \times 2}(\mathbb{C})\) sending
   \(A E_+ \mapsto A E_-\) for every \(A \in S_1(K)\). Relative to any rank-\(3\) orthogonal
   projection \(P' \in M_6(\mathbb{C})\) with \(K_{1 - P'}^{\mathrm{left}} \neq \{0\}\), the
   off-diagonal blocks \(\Phi_{21}(X) = (1 - P') \Phi(X)\) on \(V_1 = \{X : (1 - P') X = 0\}\)
   and \(\Phi_{12}(Y) = P' \Phi(Y)\) on \(V_2 = \{Y : P' Y = 0\}\) obey
   \(\dim_{\mathbb{C}} \ker \Phi_{21} = \dim_{\mathbb{C}} \ker \Phi_{12}\),
   \(d_+ \le \dim_{\mathbb{C}} \ker \Phi_{21} \le d_+ + 2\), and
   \(d_- \le \dim_{\mathbb{C}} \ker \Phi_{12} \le d_- + 2\).
2. **Non-containment of the \(4\)-dimensional block-copy subspace at \(D = 6\) (all Kraus ranks):**
   for any unitary \(U \in M_6(\mathbb{C})\), \(S(K)^\perp\) cannot contain
   \(\{U \operatorname{diag}(M, -M, 0) U^\dagger : M \in M_2(\mathbb{C})\}\).
3. **Impossibility of matrix-Gram preservation for spectral bijections at \(D = 6\) (all Kraus
   ranks):** orthogonal nonzero column blocks \(E_+, E_- \in M_{6 \times 2}(\mathbb{C})\) cannot
   satisfy \((A E_-)^\dagger (B E_-) = (A E_+)^\dagger (B E_+)\) for all \(A, B \in S_1(K)\).

**Scope restriction (general dimension \(D \ge 6\)):** establishes the spectral-bijection
block-kernel and block-copy obstructions on the \(D = 6, r = 12\) frontier; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.finrank_ker_spectralBlock_bounds_of_succShot_eq_six_of_twelve_le_krausRank`
* `Kraus.not_blockCopy_le_orthogonal_confusabilitySpan_of_eq_six`
* `Kraus.not_gramPreserving_spectralBijection_of_eq_six`

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ
local notation "Mat62" => Matrix (Fin 6) (Fin 2) ℂ

/-! ### Auxiliary Frobenius-block lemmas -/

private lemma finrank_ker_rectMul_six_two_sb {R : Mat6} (hRidem : R * R = R) (hR3 : R.rank = 3) :
    Module.finrank ℂ (LinearMap.ker (rectTwoSidedMul R (1 : Mat2))) = 6 := by
  set P : Mat6 := 1 - R
  have hP3 : P.rank = 3 := by rw [rank_one_sub_idem hRidem, hR3]
  have hker_eq : LinearMap.ker (rectTwoSidedMul R (1 : Mat2)) =
      LinearMap.range (rectTwoSidedMul P (1 : Mat2)) := by
    ext X; simp only [LinearMap.mem_ker, LinearMap.mem_range, rectTwoSidedMul, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mul_one]
    exact ⟨fun h0 ↦ ⟨X, by rw [show P = 1 - R from rfl, Matrix.sub_mul, Matrix.one_mul, h0,
        sub_zero]⟩,
      by rintro ⟨Y, rfl⟩
         rw [← Matrix.mul_assoc, show R * P = 0 by simp [P, mul_sub, hRidem], Matrix.zero_mul]⟩
  let eKer : LinearMap.ker (rectTwoSidedMul R (1 : Mat2)) ≃ₗ[ℂ]
      (Fin 2 → LinearMap.range P.mulVecLin) :=
    { toFun := fun X j ↦ ⟨X.val.col j, by
        obtain ⟨Y, hY⟩ : X.val ∈ LinearMap.range (rectTwoSidedMul P (1 : Mat2)) :=
          hker_eq ▸ X.property
        refine ⟨Y.col j, ?_⟩
        change P *ᵥ Y.col j = X.val.col j
        rw [← col_mul_eq_mulVec_col, show P * Y = X.val by simpa [rectTwoSidedMul] using hY]⟩
      invFun := fun f ↦ ⟨Matrix.of fun i j ↦ (f j).val i, by
        rw [hker_eq]; refine ⟨Matrix.of fun i j ↦ (f j).val i, ?_⟩
        change P * (Matrix.of fun i j ↦ (f j).val i) * (1 : Mat2) = _
        rw [Matrix.mul_one]; ext i j
        obtain ⟨v, hv⟩ := (f j).property
        have hcol : P *ᵥ (Matrix.of fun a b ↦ (f b).val a).col j = (f j).val := by
          have : (Matrix.of fun a b ↦ (f b).val a).col j = (f j).val := rfl
          rw [this, ← hv, mulVecLin_apply, mulVec_mulVec,
            show P * P = P by simp [P, mul_sub, sub_mul, hRidem]]
        simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun hcol i⟩
      left_inv := fun _ ↦ Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  rw [eKer.finrank_eq, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [Matrix.finrank_range_mulVecLin]; omega

private lemma ker_inf_sup_eq_bot_sb {P' Q' : Mat6} (hP'h : P'ᴴ = P') (hQ' : Q' = 1 - P')
    (Φ : Mat62 ≃ₗ[ℂ] Mat62)
    (hΦ_unit : ∀ X Y : Mat62, ((Φ X)ᴴ * Φ Y).trace = (Xᴴ * Y).trace) :
    let V₁ : Submodule ℂ Mat62 := LinearMap.ker (rectTwoSidedMul Q' (1 : Mat2))
    let V₂ : Submodule ℂ Mat62 := LinearMap.ker (rectTwoSidedMul P' (1 : Mat2))
    ((V₁ ⊓ V₁.comap Φ.toLinearMap) ⊓ (V₂ ⊔ V₂.comap Φ.toLinearMap) :
      Submodule ℂ Mat62) = ⊥ := by
  intro V₁ V₂
  rw [eq_bot_iff]; rintro X ⟨⟨h1, h2⟩, hsup⟩; rw [Submodule.mem_bot]
  refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
  obtain ⟨Y₁, hY₁, Y₂, hY₂, hEq⟩ := Submodule.mem_sup.mp hsup
  rw [show (Xᴴ * X).trace = (Xᴴ * (Y₁ + Y₂)).trace by rw [hEq], Matrix.mul_add, trace_add]
  have hP'X : P' * X = X := by
    have h0 : Q' * X * (1 : Mat2) = 0 := h1
    rw [Matrix.mul_one, hQ', Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0; exact h0.symm
  have hP'ΦX : P' * Φ X = Φ X := by
    have h0 : Q' * Φ X * (1 : Mat2) = 0 := h2
    rw [Matrix.mul_one, hQ', Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0; exact h0.symm
  have hY₁0 : P' * Y₁ = 0 := by simpa [V₂, rectTwoSidedMul] using hY₁
  have hY₂0 : P' * Φ Y₂ = 0 := by simpa [V₂, rectTwoSidedMul] using hY₂
  have ha : (Xᴴ * Y₁).trace = 0 := by
    calc (Xᴴ * Y₁).trace = ((P' * X)ᴴ * Y₁).trace := by rw [hP'X]
      _ = (Xᴴ * (P' * Y₁)).trace := by
          rw [conjTranspose_mul, hP'h, Matrix.mul_assoc]
      _ = 0 := by rw [hY₁0, Matrix.mul_zero, trace_zero]
  have hb : (Xᴴ * Y₂).trace = 0 := by
    rw [← hΦ_unit X Y₂]
    calc ((Φ X)ᴴ * Φ Y₂).trace = ((P' * Φ X)ᴴ * Φ Y₂).trace := by rw [hP'ΦX]
      _ = ((Φ X)ᴴ * (P' * Φ Y₂)).trace := by
          rw [conjTranspose_mul, hP'h, Matrix.mul_assoc]
      _ = 0 := by rw [hY₂0, Matrix.mul_zero, trace_zero]
  rw [ha, hb, add_zero]

/-! ### Spectral bijection block-kernel bounds at \(D = 6, r \ge 12\) -/

/-- The spectral decomposition of a Hermitian matrix with two positive and two negative
eigenvalues as a difference of two Gram products. -/
private lemma eq_sub_of_eigen_split_sb {H : Mat6} (hH : H.IsHermitian) {Spos Sneg : Finset (Fin 6)}
    (hSpos : Spos = Finset.univ.filter fun r : Fin 6 ↦ 0 < hH.eigenvalues r)
    (hSneg : Sneg = Finset.univ.filter fun r : Fin 6 ↦ hH.eigenvalues r < 0)
    (ePosIdx : Fin 2 ≃ ↥Spos) (eNegIdx : Fin 2 ≃ ↥Sneg) :
    let U : Mat6 := hH.eigenvectorUnitary
    let EposMat : Mat62 := Matrix.of fun i a ↦
      (Real.sqrt (hH.eigenvalues (ePosIdx a).val) : ℂ) * U i (ePosIdx a).val
    let EnegMat : Mat62 := Matrix.of fun i a ↦
      (Real.sqrt (-hH.eigenvalues (eNegIdx a).val) : ℂ) * U i (eNegIdx a).val
    H = EposMat * EposMatᴴ - EnegMat * EnegMatᴴ := by
  intro U EposMat EnegMat
  have hSpos' : ∀ r ∈ Spos, 0 < hH.eigenvalues r := fun r hr ↦ by
    rw [hSpos] at hr; exact (Finset.mem_filter.mp hr).2
  have hSneg' : ∀ r ∈ Sneg, hH.eigenvalues r < 0 := fun r hr ↦ by
    rw [hSneg] at hr; exact (Finset.mem_filter.mp hr).2
  have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
  have hUD : ∀ a b : Fin 6,
      (U * diagonal (RCLike.ofReal ∘ hH.eigenvalues : Fin 6 → ℂ)) a b =
        U a b * (hH.eigenvalues b : ℂ) := fun a b ↦ by
    simp [Matrix.mul_diagonal]
  ext i j; rw [hspec, Matrix.mul_apply]
  simp only [hUD, conjTranspose_apply, Matrix.sub_apply, Matrix.mul_apply]
  have hreord : ∑ r : Fin 6, U i r * (hH.eigenvalues r : ℂ) * star (U j r) =
      ∑ r : Fin 6, (hH.eigenvalues r : ℂ) * (U i r * star (U j r)) :=
    Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hreord]
  have hsplit : ∑ r : Fin 6, (hH.eigenvalues r : ℂ) * (U i r * star (U j r)) =
      (∑ r ∈ Spos, (hH.eigenvalues r : ℂ) * (U i r * star (U j r))) +
      ∑ r ∈ Sneg, (hH.eigenvalues r : ℂ) * (U i r * star (U j r)) := by
    rw [hSpos, hSneg,
      ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    have h0 : hH.eigenvalues r = 0 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩))
      · exact hr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hgt⟩))
    simp [h0]
  rw [hsplit, sub_eq_add_neg]; congr 1
  · rw [← Finset.sum_coe_sort Spos, ← Equiv.sum_comp ePosIdx]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hpos : 0 < hH.eigenvalues (ePosIdx a).val :=
      hSpos' _ (ePosIdx a).property
    have hsq : (Real.sqrt (hH.eigenvalues (ePosIdx a).val) : ℂ) *
        (Real.sqrt (hH.eigenvalues (ePosIdx a).val) : ℂ) =
        (hH.eigenvalues (ePosIdx a).val : ℂ) := by exact_mod_cast Real.mul_self_sqrt hpos.le
    simp only [EposMat, of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    linear_combination -(U i (ePosIdx a).val * (starRingEnd ℂ) (U j (ePosIdx a).val)) * hsq
  · rw [← Finset.sum_coe_sort Sneg, ← Equiv.sum_comp eNegIdx, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hneg : hH.eigenvalues (eNegIdx a).val < 0 :=
      hSneg' _ (eNegIdx a).property
    have hsq : (Real.sqrt (-hH.eigenvalues (eNegIdx a).val) : ℂ) *
        (Real.sqrt (-hH.eigenvalues (eNegIdx a).val) : ℂ) =
        -(hH.eigenvalues (eNegIdx a).val : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (neg_nonneg.mpr hneg.le)
    simp only [EnegMat, of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    linear_combination (U i (eNegIdx a).val * (starRingEnd ℂ) (U j (eNegIdx a).val)) * hsq

/-- The kernels of the two off-diagonal blocks of a Frobenius-unitary map have equal dimension.
-/
private lemma finrank_ker_offDiag_eq_sb {P' Q' : Mat6} (hP'h : P'ᴴ = P') (hQ'h : Q'ᴴ = Q')
    (hQ' : Q' = 1 - P') (hP'idem : P' * P' = P') (hP'3 : P'.rank = 3) (hQ'idem : Q' * Q' = Q')
    (hQ'3 : Q'.rank = 3) (Φ : Mat62 ≃ₗ[ℂ] Mat62)
    (hΦ_unit : ∀ X Y : Mat62, ((Φ X)ᴴ * Φ Y).trace = (Xᴴ * Y).trace) :
    Module.finrank ℂ (LinearMap.ker (((rectTwoSidedMul Q'
        (1 : Mat2)).comp Φ.toLinearMap).domRestrict
      (LinearMap.ker (rectTwoSidedMul Q' (1 : Mat2))))) =
    Module.finrank ℂ (LinearMap.ker (((rectTwoSidedMul P'
        (1 : Mat2)).comp Φ.toLinearMap).domRestrict
      (LinearMap.ker (rectTwoSidedMul P' (1 : Mat2))))) := by
  set V₁ : Submodule ℂ Mat62 := LinearMap.ker (rectTwoSidedMul Q' (1 : Mat2))
  set V₂ : Submodule ℂ Mat62 := LinearMap.ker (rectTwoSidedMul P' (1 : Mat2))
  set Φ₂₁ : V₁ →ₗ[ℂ] Mat62 := ((rectTwoSidedMul Q' (1 : Mat2)).comp Φ.toLinearMap).domRestrict V₁
  set Φ₁₂ : V₂ →ₗ[ℂ] Mat62 := ((rectTwoSidedMul P' (1 : Mat2)).comp Φ.toLinearMap).domRestrict V₂
  have hV₁_fin : Module.finrank ℂ V₁ = 6 := finrank_ker_rectMul_six_two_sb hQ'idem hQ'3
  have hV₂_fin : Module.finrank ℂ V₂ = 6 := finrank_ker_rectMul_six_two_sb hP'idem hP'3
  set K₁ : Submodule ℂ Mat62 := V₁ ⊓ V₁.comap Φ.toLinearMap
  set K₂ : Submodule ℂ Mat62 := V₂ ⊓ V₂.comap Φ.toLinearMap
  have hfin1 : Module.finrank ℂ (LinearMap.ker Φ₂₁) = Module.finrank ℂ K₁ := by
    have hset : (LinearMap.ker Φ₂₁).map V₁.subtype = K₁ := by
      ext X
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype, Submodule.mem_inf,
        Submodule.mem_comap, Φ₂₁, K₁, V₁]
      exact ⟨by rintro ⟨⟨X, h1⟩, h2, rfl⟩; exact ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨X, h1⟩, h2, rfl⟩⟩
    rw [← Submodule.finrank_map_subtype_eq V₁ (LinearMap.ker Φ₂₁), hset]
  have hfin2 : Module.finrank ℂ (LinearMap.ker Φ₁₂) = Module.finrank ℂ K₂ := by
    have hset : (LinearMap.ker Φ₁₂).map V₂.subtype = K₂ := by
      ext X
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype, Submodule.mem_inf,
        Submodule.mem_comap, Φ₁₂, K₂, V₂]
      exact ⟨by rintro ⟨⟨X, h1⟩, h2, rfl⟩; exact ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨X, h1⟩, h2, rfl⟩⟩
    rw [← Submodule.finrank_map_subtype_eq V₂ (LinearMap.ker Φ₁₂), hset]
  have hV₁c : Module.finrank ℂ (V₁.comap Φ.toLinearMap) = 6 := by
    rw [show V₁.comap Φ.toLinearMap = V₁.map Φ.symm.toLinearMap by ext X; simp,
      LinearEquiv.finrank_map_eq]
    exact hV₁_fin
  have hV₂c : Module.finrank ℂ (V₂.comap Φ.toLinearMap) = 6 := by
    rw [show V₂.comap Φ.toLinearMap = V₂.map Φ.symm.toLinearMap by ext X; simp,
      LinearEquiv.finrank_map_eq]
    exact hV₂_fin
  have hdisj1 := ker_inf_sup_eq_bot_sb (P' := P') (Q' := Q') hP'h hQ' Φ hΦ_unit
  have hdisj2 := ker_inf_sup_eq_bot_sb (P' := Q') (Q' := P') hQ'h
    (by rw [hQ', sub_sub_cancel]) Φ hΦ_unit
  have hle12 : ∀ S : Submodule ℂ Mat62, Module.finrank ℂ S ≤ 12 := fun S ↦ by
    have := Submodule.finrank_le S; rw [Module.finrank_matrix] at this; simp at this; omega
  have hg1 := Submodule.finrank_sup_add_finrank_inf_eq K₁ (V₂ ⊔ V₂.comap Φ.toLinearMap)
  have hg2 := Submodule.finrank_sup_add_finrank_inf_eq K₂ (V₁ ⊔ V₁.comap Φ.toLinearMap)
  have hsup1 := Submodule.finrank_sup_add_finrank_inf_eq V₁ (V₁.comap Φ.toLinearMap)
  have hsup2 := Submodule.finrank_sup_add_finrank_inf_eq V₂ (V₂.comap Φ.toLinearMap)
  change Module.finrank ℂ _ + Module.finrank ℂ K₁ = _ at hsup1
  change Module.finrank ℂ _ + Module.finrank ℂ K₂ = _ at hsup2
  rw [hdisj1, finrank_bot, add_zero] at hg1
  rw [hdisj2, finrank_bot, add_zero] at hg2
  have := hle12 (K₁ ⊔ (V₂ ⊔ V₂.comap Φ.toLinearMap))
  have := hle12 (K₂ ⊔ (V₁ ⊔ V₁.comap Φ.toLinearMap))
  omega

private lemma mulVec_eq_zero_of_col_eq_smul_sb {M : Mat6} {E : Mat62} {c : ℂ}
    {u : Fin 6 → ℂ} {a : Fin 2} (hcol : E.col a = c • u) (hc : c ≠ 0) (h : M * E = 0) :
    M *ᵥ u = 0 := by
  have h0 : M *ᵥ E.col a = 0 := by rw [← col_mul_eq_mulVec_col, h]; rfl
  rw [hcol, mulVec_smul] at h0
  exact (smul_eq_zero.mp h0).resolve_left hc

/-- A matrix killing every eigenvector of nonzero eigenvalue of a Hermitian `H` is unchanged by
the orthogonal projection onto `ker H`. -/
private lemma mul_proj_ker_eq_self_sb {H : Mat6} (hH : H.IsHermitian) {PE₀ : Mat6}
    (hPE₀h : PE₀ᴴ = PE₀) (hPE₀idem : PE₀ * PE₀ = PE₀)
    (hPE₀range : LinearMap.range PE₀.mulVecLin = LinearMap.ker H.mulVecLin) {M : Mat6}
    (hM : ∀ r : Fin 6, hH.eigenvalues r ≠ 0 →
      M *ᵥ (hH.eigenvectorUnitary : Mat6).col r = 0) : M * PE₀ = M := by
  let U : Mat6 := hH.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
      using hH.spectral_theorem
  have hHcol :
      ∀ r : Fin 6, H *ᵥ U.col r = (hH.eigenvalues r : ℂ) • U.col r := fun r ↦ by
    conv_lhs => rw [hspec]
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      show Uᴴ *ᵥ U.col r = Pi.single r (1 : ℂ) by
        rw [← mulVec_single_one U r, mulVec_mulVec, hUhU, one_mulVec],
      show diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ Pi.single r (1 : ℂ) =
        (hH.eigenvalues r : ℂ) • Pi.single r (1 : ℂ) by
          ext j; by_cases hjr : j = r <;> simp [hjr],
      mulVec_smul, mulVec_single_one]
  have hRA_mulU : (M * PE₀) * U = M * U := Matrix.ext fun i r ↦ by
    have h1 : ((M * PE₀) * U) i r = (M *ᵥ (PE₀ *ᵥ U.col r)) i := by
      rw [← mulVec_single_one U r, mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl
    have h2 : (M * U) i r = (M *ᵥ U.col r) i := by
      rw [← mulVec_single_one U r, mulVec_mulVec, mulVec_single_one]; rfl
    rw [h1, h2]
    by_cases hr0 : hH.eigenvalues r = 0
    · obtain ⟨w, hw⟩ : U.col r ∈ LinearMap.range PE₀.mulVecLin :=
        hPE₀range.symm ▸ by change H *ᵥ U.col r = 0; rw [hHcol r, hr0]; simp
      have hPE₀u : PE₀ *ᵥ U.col r = U.col r := by
        rw [← hw, mulVecLin_apply, mulVec_mulVec, hPE₀idem]
      rw [hPE₀u]
    · have hPE₀_zero : PE₀ *ᵥ U.col r = 0 := eq_zero_of_dotProduct_star_self_zero <| by
        have hmem : PE₀ *ᵥ U.col r ∈ LinearMap.range PE₀.mulVecLin := ⟨U.col r, rfl⟩
        have hwker : H *ᵥ (PE₀ *ᵥ U.col r) = 0 :=
          (hPE₀range ▸ hmem : PE₀ *ᵥ U.col r ∈ LinearMap.ker H.mulVecLin)
        have hdot : dotProduct (star (PE₀ *ᵥ U.col r)) (H *ᵥ U.col r) = 0 := by
          rw [dotProduct_mulVec,
            show star (PE₀ *ᵥ U.col r) ᵥ* H = star (H *ᵥ (PE₀ *ᵥ U.col r)) by
              conv_rhs => rw [star_mulVec, hH.eq], hwker, star_zero, zero_dotProduct]
        rw [hHcol r, dotProduct_smul, smul_eq_mul] at hdot
        have horth := (mul_eq_zero.mp hdot).resolve_left (Complex.ofReal_ne_zero.mpr hr0)
        calc dotProduct (star (PE₀ *ᵥ U.col r)) (PE₀ *ᵥ U.col r)
            = dotProduct (star (PE₀ *ᵥ U.col r)) (U.col r) := by
                rw [dotProduct_mulVec,
                  show star (PE₀ *ᵥ U.col r) ᵥ* PE₀ =
                    star (PE₀ *ᵥ (PE₀ *ᵥ U.col r)) by
                      conv_rhs => rw [star_mulVec, hPE₀h],
                  mulVec_mulVec, hPE₀idem]
          _ = 0 := horth
      rw [hPE₀_zero, mulVec_zero, hM r hr0]
  simpa [mul_assoc, hUUh] using congrArg (· * Uᴴ) hRA_mulU

/-- Block-kernel bounds for a rank-\(3\) orthogonal projection `R`. -/
private lemma finrank_ker_block_bounds_sb {ι : Type*} [Fintype ι] (K : ι → Mat6)
    (hPI : IsPositivityImproving (mapLM K)) {k₀ : ℕ} (hbit₀ : HasKShotZeroErrorBit k₀ (mapLM K))
    {EposMat EnegMat : Mat62} (Φ : Mat62 ≃ₗ[ℂ] Mat62) (ePos : wordSpan K 1 ≃ₗ[ℂ] Mat62)
    (hePos : ∀ A : wordSpan K 1, ePos A = A.val * EposMat)
    (hΦ_apply : ∀ A ∈ wordSpan K 1, Φ (A * EposMat) = A * EnegMat)
    {PE₀ : Mat6} (hPE₀2 : PE₀.rank = 2)
    (hkill : ∀ M : Mat6, M * EposMat = 0 → M * EnegMat = 0 → M * PE₀ = M)
    {R : Mat6} (hRh : Rᴴ = R) (hRidem : R * R = R) (hR3 : R.rank = 3)
    (hRne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - R)) :
      Submodule ℂ Mat6) ≠ ⊥) :
    let V : Submodule ℂ Mat62 := LinearMap.ker (rectTwoSidedMul R (1 : Mat2))
    let Ψ : V →ₗ[ℂ] Mat62 :=
      ((rectTwoSidedMul R (1 : Mat2)).comp Φ.toLinearMap).domRestrict V
    Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ R) : Submodule ℂ Mat6) ≤
      Module.finrank ℂ (LinearMap.ker Ψ) ∧
    Module.finrank ℂ (LinearMap.ker Ψ) ≤
      Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ R) : Submodule ℂ Mat6) + 2 := by
  intro V Ψ
  set W_R : Submodule ℂ Mat6 :=
    ((LinearMap.ker Ψ).map V.subtype).map
      ((Submodule.subtype (wordSpan K 1)).comp ePos.symm.toLinearMap)
  have hWR_fin : Module.finrank ℂ W_R = Module.finrank ℂ (LinearMap.ker Ψ) := by
    have hinj : Function.Injective
        ((Submodule.subtype (wordSpan K 1)).comp ePos.symm.toLinearMap) :=
      Subtype.val_injective.comp ePos.symm.injective
    rw [show W_R = LinearMap.range (((Submodule.subtype (wordSpan K 1)).comp
          ePos.symm.toLinearMap).domRestrict ((LinearMap.ker Ψ).map V.subtype)) by
            ext A; simp [W_R],
      LinearMap.finrank_range_of_inj (fun _ _ h ↦ Subtype.ext (hinj h)),
      Submodule.finrank_map_subtype_eq]
  have hKR_le : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ R) :
      Submodule ℂ Mat6) ≤ W_R := fun A ⟨hA, hRA⟩ ↦ by
    have h1 : R * (A * EposMat) * (1 : Mat2) = 0 := by
      rw [Matrix.mul_one, ← Matrix.mul_assoc, show R * A = 0 from hRA, Matrix.zero_mul]
    have h2 : R * Φ (A * EposMat) * (1 : Mat2) = 0 := by
      rw [Matrix.mul_one, hΦ_apply A hA, ← Matrix.mul_assoc, show R * A = 0 from hRA,
        Matrix.zero_mul]
    refine ⟨A * EposMat, ⟨⟨A * EposMat, h1⟩, h2, rfl⟩, ?_⟩
    change (ePos.symm (A * EposMat)).val = A
    rw [show A * EposMat = ePos ⟨A, hA⟩ from (hePos ⟨A, hA⟩).symm, ePos.symm_apply_apply]
  have hWR_le : W_R ≤ wordSpan K 1 := by rintro _ ⟨_, _, rfl⟩; exact (ePos.symm _).property
  have hWR_ker : (W_R ⊓ LinearMap.ker (LinearMap.mulLeft ℂ R) : Submodule ℂ Mat6) =
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ R) : Submodule ℂ Mat6) :=
    le_antisymm (inf_le_inf_right _ hWR_le) (le_inf hKR_le inf_le_right)
  have hWR_kill : ∀ A ∈ W_R, (R * A) * PE₀ = R * A := by
    rintro _ ⟨X, ⟨⟨X, hRX⟩, hRΦX, rfl⟩, rfl⟩
    change R * (ePos.symm X).val * PE₀ = R * (ePos.symm X).val
    set A := (ePos.symm X).val
    have hX : A * EposMat = X := (hePos (ePos.symm X)).symm.trans (ePos.apply_symm_apply X)
    have hΦX : A * EnegMat = Φ X := by rw [← hΦ_apply A (ePos.symm X).property, hX]
    have hRX' : R * X = 0 := by simpa [V, rectTwoSidedMul] using hRX
    have hRΦX' : R * Φ X = 0 := by simpa [Ψ, rectTwoSidedMul] using hRΦX
    exact hkill _ (by rw [Matrix.mul_assoc, hX, hRX']) (by rw [Matrix.mul_assoc, hΦX, hRΦX'])
  have hmap_le2 : Module.finrank ℂ (W_R.map (LinearMap.mulLeft ℂ R)) ≤ 2 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := R) (B := PE₀) (t := 1)
      (U := W_R.map (LinearMap.mulLeft ℂ R))
      (by rintro _ ⟨A, hA, rfl⟩; exact ⟨A, hWR_kill A hA⟩)
      (by rintro _ ⟨A, hA, rfl⟩ hne
          have hge2 := two_le_rank_mul_wordSpan_one_of_hasKShot_eq_six K hPI hbit₀ hRh
            hRidem hR3 hRne (hWR_le hA) hne
          change 1 < (R * A).rank; omega)
    rw [hR3, hPE₀2] at h; omega
  have hrn := finrank_map_add_inf_ker W_R (LinearMap.mulLeft ℂ R)
  rw [hWR_ker] at hrn
  exact ⟨hWR_fin ▸ Submodule.finrank_mono hKR_le, by omega⟩

/-- **Spectral bijection block-kernel bounds at \(D = 6, r \ge 12\) (without trace preservation).**
Under \(C_0(E_K) > 0\) at \(D = 6, \operatorname{krausRank}(K) \ge 12\), any rank-\(4\) Hermitian
\(H \in S(K)^\perp\) induces a decomposition \(H = E_+ E_+^\dagger - E_- E_-^\dagger\)
(\(E_\pm \in M_{6 \times 2}(\mathbb{C})\)) and a Frobenius-unitary bijection
\(\Phi : M_{6 \times 2}(\mathbb{C}) \xrightarrow{\sim} M_{6 \times 2}(\mathbb{C})\) sending
\(A E_+ \mapsto A E_-\) for every \(A \in S_1(K)\). For any rank-\(3\) orthogonal projection
\(P' \in M_6(\mathbb{C})\) with \(K_{1 - P'}^{\mathrm{left}} \neq \{0\}\), the off-diagonal
blocks \(\Phi_{21}(X) = (1 - P') \Phi(X)\) on \(V_1 = \{X : (1 - P') X = 0\}\) and
\(\Phi_{12}(Y) = P' \Phi(Y)\) on \(V_2 = \{Y : P' Y = 0\}\) satisfy
\(\dim_{\mathbb{C}} \ker \Phi_{21} = \dim_{\mathbb{C}} \ker \Phi_{12}\),
\(d_+ \le \dim_{\mathbb{C}} \ker \Phi_{21} \le d_+ + 2\), and
\(d_- \le \dim_{\mathbb{C}} \ker \Phi_{12} \le d_- + 2\), where
\(d_+ = \dim_{\mathbb{C}} K_{1 - P'}^{\mathrm{left}}\) and
\(d_- = \dim_{\mathbb{C}} K_{P'}^{\mathrm{left}}\). -/
theorem finrank_ker_spectralBlock_bounds_of_succShot_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {H : Mat6} (hH : H.IsHermitian)
    (hHW : H ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hH4 : H.rank = 4)
    {P' : Mat6} (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'3 : P'.rank = 3)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) :
      Submodule ℂ Mat6) ≠ ⊥) :
    ∃ (EposMat EnegMat : Mat62) (Φ : Mat62 ≃ₗ[ℂ] Mat62),
      H = EposMat * EposMatᴴ - EnegMat * EnegMatᴴ ∧
      (∀ A ∈ wordSpan K 1, Φ (A * EposMat) = A * EnegMat) ∧
      (∀ X Y : Mat62, ((Φ X)ᴴ * Φ Y).trace = (Xᴴ * Y).trace) ∧
      let V₁ : Submodule ℂ Mat62 := LinearMap.ker (rectTwoSidedMul (1 - P') (1 : Mat2))
      let V₂ : Submodule ℂ Mat62 := LinearMap.ker (rectTwoSidedMul P' (1 : Mat2))
      let Φ₂₁ : V₁ →ₗ[ℂ] Mat62 :=
        ((rectTwoSidedMul (1 - P') (1 : Mat2)).comp Φ.toLinearMap).domRestrict V₁
      let Φ₁₂ : V₂ →ₗ[ℂ] Mat62 :=
        ((rectTwoSidedMul P' (1 : Mat2)).comp Φ.toLinearMap).domRestrict V₂
      let dPlus := Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) : Submodule ℂ Mat6)
      let dMinus := Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6)
      Module.finrank ℂ (LinearMap.ker Φ₂₁) = Module.finrank ℂ (LinearMap.ker Φ₁₂) ∧
      dPlus ≤ Module.finrank ℂ (LinearMap.ker Φ₂₁) ∧
      Module.finrank ℂ (LinearMap.ker Φ₂₁) ≤ dPlus + 2 ∧
      dMinus ≤ Module.finrank ℂ (LinearMap.ker Φ₁₂) ∧
      Module.finrank ℂ (LinearMap.ker Φ₁₂) ≤ dMinus + 2 := by
  have hr12 : krausRank K = 12 := by
    by_contra h
    exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_krausRank K hPI
      (by omega) hcap
  have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h
    exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_le_two K hPI hA hAne
      (by omega) hcap
  have hHne : H ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hH4; omega
  obtain ⟨hpos_ge2, hneg_ge2⟩ :=
    two_le_pos_neg_eigenvalues_of_isHermitian_mem_orthogonal_confusabilitySpan K hPI hH hHne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hHW)
  set Spos := Finset.univ.filter fun r : Fin 6 ↦ 0 < hH.eigenvalues r
  set Sneg := Finset.univ.filter fun r : Fin 6 ↦ hH.eigenvalues r < 0
  have hrank_sum : H.rank = Spos.card + Sneg.card := by
    rw [rank_eq_card_eigenvalues_ne_zero hH, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    congr 1; ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [or_comm, ← ne_iff_lt_or_gt]
  have hpos2 : Spos.card = 2 := by omega
  have hneg2 : Sneg.card = 2 := by omega
  obtain ⟨_, _, hbijPos, hbijNeg⟩ :=
    bijective_domRestrict_eigenSubspace_of_rank_four_inertia_two_two
      K hr12 hno2 hH hHW hH4 hpos2 hneg2
  let U : Mat6 := hH.eigenvectorUnitary
  let ePosIdx : Fin 2 ≃ ↥Spos := (Fintype.equivFinOfCardEq (by simp [hpos2])).symm
  let eNegIdx : Fin 2 ≃ ↥Sneg := (Fintype.equivFinOfCardEq (by simp [hneg2])).symm
  let EposMat : Mat62 := Matrix.of fun i a ↦
    (Real.sqrt (hH.eigenvalues (ePosIdx a).val) : ℂ) * U i (ePosIdx a).val
  let EnegMat : Mat62 := Matrix.of fun i a ↦
    (Real.sqrt (-hH.eigenvalues (eNegIdx a).val) : ℂ) * U i (eNegIdx a).val
  have hH_decomp : H = EposMat * EposMatᴴ - EnegMat * EnegMatᴴ :=
    eq_sub_of_eigen_split_sb hH rfl rfl ePosIdx eNegIdx
  let rPos : wordSpan K 1 →ₗ[ℂ] Mat62 :=
    { toFun := fun A ↦ A.val * EposMat, map_add' := fun _ _ ↦ Matrix.add_mul _ _ _,
      map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ }
  let rNeg : wordSpan K 1 →ₗ[ℂ] Mat62 :=
    { toFun := fun A ↦ A.val * EnegMat, map_add' := fun _ _ ↦ Matrix.add_mul _ _ _,
      map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ }
  have hcolPos : ∀ a : Fin 2, EposMat.col a =
      (Real.sqrt (hH.eigenvalues (ePosIdx a).val) : ℂ) • U.col (ePosIdx a).val := fun a ↦ by
    ext i; simp [EposMat, col_apply]
  have hcolNeg : ∀ a : Fin 2, EnegMat.col a =
      (Real.sqrt (-hH.eigenvalues (eNegIdx a).val) : ℂ) • U.col (eNegIdx a).val := fun a ↦ by
    ext i; simp [EnegMat, col_apply]
  have hPosKill : ∀ M : Mat6, M * EposMat = 0 → ∀ r, 0 < hH.eigenvalues r → M *ᵥ U.col r = 0 :=
    fun M hM r hr ↦ by
      let a := ePosIdx.symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
      have hra : (ePosIdx a).val = r := congrArg Subtype.val (ePosIdx.apply_symm_apply _)
      have h := mulVec_eq_zero_of_col_eq_smul_sb (hcolPos a) (by
        rw [hra]; exact_mod_cast (Real.sqrt_pos.mpr hr).ne') hM
      rwa [hra] at h
  have hNegKill : ∀ M : Mat6, M * EnegMat = 0 → ∀ r, hH.eigenvalues r < 0 → M *ᵥ U.col r = 0 :=
    fun M hM r hr ↦ by
      let a := eNegIdx.symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
      have hra : (eNegIdx a).val = r := congrArg Subtype.val (eNegIdx.apply_symm_apply _)
      have h := mulVec_eq_zero_of_col_eq_smul_sb (hcolNeg a) (by
        rw [hra]; exact_mod_cast (Real.sqrt_pos.mpr (neg_pos.mpr hr)).ne') hM
      rwa [hra] at h
  have hrPos_inj : Function.Injective rPos := (injective_iff_map_eq_zero _).mpr fun A h0 ↦ by
    apply hbijPos.1; dsimp only
    refine LinearMap.ext fun ⟨v, hv⟩ ↦ ?_
    change A.val *ᵥ v = (0 : Mat6) *ᵥ v; rw [zero_mulVec]
    induction hv using Submodule.span_induction with
    | mem _ hx => obtain ⟨r, hr, rfl⟩ := hx; exact hPosKill A.val h0 r hr
    | zero => simp
    | add _ _ _ _ h1 h2 => exact by simpa [mulVec_add] using congrArg₂ (· + ·) h1 h2
    | smul c _ _ h1 => exact by simpa [mulVec_smul] using congrArg (c • ·) h1
  have hrNeg_inj : Function.Injective rNeg := (injective_iff_map_eq_zero _).mpr fun A h0 ↦ by
    apply hbijNeg.1; dsimp only
    refine LinearMap.ext fun ⟨v, hv⟩ ↦ ?_
    change A.val *ᵥ v = (0 : Mat6) *ᵥ v; rw [zero_mulVec]
    induction hv using Submodule.span_induction with
    | mem _ hx => obtain ⟨r, hr, rfl⟩ := hx; exact hNegKill A.val h0 r hr
    | zero => simp
    | add _ _ _ _ h1 h2 => exact by simpa [mulVec_add] using congrArg₂ (· + ·) h1 h2
    | smul c _ _ h1 => exact by simpa [mulVec_smul] using congrArg (c • ·) h1
  have hfin12 : Module.finrank ℂ (wordSpan K 1) = Module.finrank ℂ Mat62 := by
    change krausRank K = _; rw [hr12, Module.finrank_matrix]; simp
  let ePos : wordSpan K 1 ≃ₗ[ℂ] Mat62 := LinearEquiv.ofBijective rPos
    ⟨hrPos_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin12).mp hrPos_inj⟩
  let eNeg : wordSpan K 1 ≃ₗ[ℂ] Mat62 := LinearEquiv.ofBijective rNeg
    ⟨hrNeg_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin12).mp hrNeg_inj⟩
  let Φ : Mat62 ≃ₗ[ℂ] Mat62 := ePos.symm.trans eNeg
  have hΦ_apply : ∀ A ∈ wordSpan K 1, Φ (A * EposMat) = A * EnegMat := fun A hA ↦ by
    change eNeg (ePos.symm (ePos ⟨A, hA⟩)) = _; rw [ePos.symm_apply_apply]; rfl
  have hΦ_unit : ∀ X Y : Mat62, ((Φ X)ᴴ * Φ Y).trace = (Xᴴ * Y).trace := fun X Y ↦ by
    let A := ePos.symm X; let B := ePos.symm Y
    have hX : X = A.val * EposMat := (ePos.apply_symm_apply X).symm
    have hY : Y = B.val * EposMat := (ePos.apply_symm_apply Y).symm
    have hΦX : Φ X = A.val * EnegMat := by rw [hX, hΦ_apply A.val A.property]
    have hΦY : Φ Y = B.val * EnegMat := by rw [hY, hΦ_apply B.val B.property]
    have htr0 : (A.valᴴ * B.val * H).trace = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff).mp hHW (A.valᴴ * B.val)
        (conjTranspose_mul_mem_confusabilitySpan K A.property B.property)
    rw [hH_decomp, mul_sub, trace_sub, sub_eq_zero] at htr0
    rw [hΦX, hΦY, hX, hY]
    have h1 : ((A.val * EposMat)ᴴ * (B.val * EposMat)).trace =
        (A.valᴴ * B.val * (EposMat * EposMatᴴ)).trace := by
      rw [conjTranspose_mul, Matrix.mul_assoc EposMatᴴ, trace_mul_comm EposMatᴴ]
      simp only [Matrix.mul_assoc]
    have h2 : ((A.val * EnegMat)ᴴ * (B.val * EnegMat)).trace =
        (A.valᴴ * B.val * (EnegMat * EnegMatᴴ)).trace := by
      rw [conjTranspose_mul, Matrix.mul_assoc EnegMatᴴ, trace_mul_comm EnegMatᴴ]
      simp only [Matrix.mul_assoc]
    rw [h1, h2, htr0]
  set Q' : Mat6 := 1 - P'
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  set V₁ : Submodule ℂ Mat62 := LinearMap.ker (rectTwoSidedMul Q' (1 : Mat2))
  set V₂ : Submodule ℂ Mat62 := LinearMap.ker (rectTwoSidedMul P' (1 : Mat2))
  let Φ₂₁ : V₁ →ₗ[ℂ] Mat62 :=
    ((rectTwoSidedMul Q' (1 : Mat2)).comp Φ.toLinearMap).domRestrict V₁
  let Φ₁₂ : V₂ →ₗ[ℂ] Mat62 :=
    ((rectTwoSidedMul P' (1 : Mat2)).comp Φ.toLinearMap).domRestrict V₂
  have hker_eq : Module.finrank ℂ (LinearMap.ker Φ₂₁) =
      Module.finrank ℂ (LinearMap.ker Φ₁₂) :=
    finrank_ker_offDiag_eq_sb hP'h hQ'h rfl hP'idem hP'3 hQ'idem hQ'3 Φ hΦ_unit
  obtain ⟨k₀, _, hbit₀⟩ := hcap
  have hKP'ge2 :=
    sub_ten_le_finrank_leftKernel_of_hasKShot_eq_six K hPI hbit₀ hP'h hP'idem hP'3 hKne
  have hKP'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') :
      Submodule ℂ Mat6) ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hKP'ge2; omega
  obtain ⟨PE₀, hPE₀h, hPE₀idem, hPE₀rank, hPE₀range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker H.mulVecLin)
  have hPE₀2 : PE₀.rank = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn; omega
  have hkill : ∀ M : Mat6, M * EposMat = 0 → M * EnegMat = 0 → M * PE₀ = M :=
    fun M hMpos hMneg ↦ mul_proj_ker_eq_self_sb hH hPE₀h hPE₀idem hPE₀range fun r hrne ↦
      (lt_or_gt_of_ne hrne).elim (hNegKill M hMneg r) (hPosKill M hMpos r)
  have hbound := fun R ↦ finrank_ker_block_bounds_sb K hPI hbit₀ Φ ePos (fun _ ↦ rfl) hΦ_apply
    hPE₀2 hkill (R := R)
  have h1 := hbound Q' hQ'h hQ'idem hQ'3 (by rw [show 1 - Q' = P' by simp [Q']]; exact hKP'ne)
  have h2 := hbound P' hP'h hP'idem hP'3 hKne
  exact ⟨EposMat, EnegMat, Φ, hH_decomp, hΦ_apply, hΦ_unit, hker_eq, h1.1, h1.2, h2.1, h2.2⟩

/-! ### Block-copy non-containment and matrix-Gram impossibility at \(D = 6\) -/

/-- **Non-containment of the \(4\)-dimensional block-copy subspace in \(S(K)^\perp\) at \(D = 6\)
(all Kraus ranks, without trace preservation).** If \(E_K\) is positivity-improving on
\(M_6(\mathbb{C})\), then for any unitary \(U \in M_6(\mathbb{C})\) the trace-orthogonal
complement \(S(K)^\perp\) does not contain \(\{U \operatorname{diag}(M, -M, 0) U^\dagger :
M \in M_2(\mathbb{C})\}\). -/
theorem not_blockCopy_le_orthogonal_confusabilitySpan_of_eq_six {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {U : Mat6} (hU : Uᴴ * U = 1) :
    ¬ ∀ M : Mat2,
      U * (Matrix.of fun i j : Fin 6 ↦
        if hi : i.val < 2 then if hj : j.val < 2 then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else if hi' : i.val < 4 then
          if hj' : 2 ≤ j.val ∧ j.val < 4 then
            -M ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
          else 0
        else 0) * Uᴴ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) := by
  intro hall
  let E00 : Mat2 := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let Z0 : Mat6 := Matrix.of fun i j : Fin 6 ↦
    if hi : i.val < 2 then if hj : j.val < 2 then E00 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if hi' : i.val < 4 then
      if hj' : 2 ≤ j.val ∧ j.val < 4 then
        -E00 ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
      else 0
    else 0
  have hZmem := hall E00
  have hZ0eq : Z0 = vecMulVec (Pi.single (0 : Fin 6) (1 : ℂ)) (Pi.single (0 : Fin 6) (1 : ℂ)) -
      vecMulVec (Pi.single (2 : Fin 6) (1 : ℂ)) (Pi.single (2 : Fin 6) (1 : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z0, E00, vecMulVec_apply]
  have hZne : U * Z0 * Uᴴ ≠ 0 := fun h0 ↦ by
    have hZ00 : Z0 = 0 := by
      have hUUh : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
      have := congrArg (fun X ↦ Uᴴ * X * U) h0
      simpa only [mul_assoc, ← mul_assoc Uᴴ U, hU, one_mul, mul_one, mul_zero,
        zero_mul] using this
    have h00 := congrFun (congrFun hZ00 0) 0
    simp [Z0, E00] at h00
  have hZrk : (U * Z0 * Uᴴ).rank ≤ 2 := by
    have h1 : (U * Z0 * Uᴴ).rank ≤ Z0.rank :=
      (rank_mul_le_left (U * Z0) Uᴴ).trans (rank_mul_le_right U Z0)
    have h2 : Z0.rank ≤ 2 := by
      rw [hZ0eq]
      exact (rank_sub_le_add _ _).trans
        (add_le_add (Matrix.rank_vecMulVec_le _ _) (Matrix.rank_vecMulVec_le _ _))
    omega
  have hge3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
    ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZmem)
  omega

/-- **Impossibility of matrix-Gram preservation for a \(D = 6\) spectral bijection (without trace
preservation).** If \(E_K\) is positivity-improving on \(M_6(\mathbb{C})\) and
\(E_+, E_- \in M_{6 \times 2}(\mathbb{C})\) have orthogonal column ranges with
\(E_+ \cdot e_0 \neq 0\), then \((A E_-)^\dagger (B E_-) = (A E_+)^\dagger (B E_+)\) cannot
hold for all \(A, B \in S_1(K)\). -/
theorem not_gramPreserving_spectralBijection_of_eq_six {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {EposMat EnegMat : Mat62} (hEpos_ne : EposMat.col 0 ≠ 0)
    (horth : EposMatᴴ * EnegMat = 0) :
    ¬ ∀ A ∈ wordSpan K 1, ∀ B ∈ wordSpan K 1,
      (A * EnegMat)ᴴ * (B * EnegMat) = (A * EposMat)ᴴ * (B * EposMat) := by
  intro hgram
  let Z : Mat6 := vecMulVec (EposMat.col 0) (star (EposMat.col 0)) -
    vecMulVec (EnegMat.col 0) (star (EnegMat.col 0))
  have hZW : Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro X hX
    rw [confusabilitySpan] at hX
    induction hX using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨⟨i, j⟩, rfl⟩ := hx
        have hKi : K i ∈ wordSpan K 1 := by
          rw [wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩
        have hKj : K j ∈ wordSpan K 1 := by
          rw [wordSpan_one]; exact Submodule.subset_span ⟨j, rfl⟩
        have h00 := congrFun (congrFun (hgram (K i) hKi (K j) hKj) 0) 0
        have htr : ∀ v : Fin 6 → ℂ, ((K i)ᴴ * K j * vecMulVec v (star v)).trace =
            dotProduct (star (K i *ᵥ v)) (K j *ᵥ v) := fun v ↦ by
          rw [trace_mul_comm, trace_vecMulVec_mul, ← mulVec_mulVec, dotProduct_mulVec,
            ← star_mulVec]
        change ((K i)ᴴ * K j * Z).trace = 0
        rw [show (K i)ᴴ * K j * Z =
            (K i)ᴴ * K j * vecMulVec (EposMat.col 0) (star (EposMat.col 0)) -
            (K i)ᴴ * K j * vecMulVec (EnegMat.col 0) (star (EnegMat.col 0)) from mul_sub _ _ _,
          trace_sub, htr, htr, sub_eq_zero]
        have hdot : ∀ E : Mat62, (((K i) * E)ᴴ * ((K j) * E)) 0 0 =
            dotProduct (star (K i *ᵥ E.col 0)) (K j *ᵥ E.col 0) := fun E ↦ by
          simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, Pi.star_apply, mulVec,
              col_apply]
        rw [← hdot EposMat, ← hdot EnegMat, h00]
    | zero => simp
    | add _ _ _ _ h1 h2 =>
        change ((_ + _) * Z).trace = 0; rw [add_mul, trace_add]
        exact by simpa [Matrix.traceBilinForm_apply] using congrArg₂ (· + ·) h1 h2
    | smul c _ _ h1 =>
        change ((c • _) * Z).trace = 0; rw [Matrix.smul_mul, trace_smul]
        exact by simpa [Matrix.traceBilinForm_apply] using congrArg (c • ·) h1
  have hZne : Z ≠ 0 := fun h0 ↦ by
    have hdot_orth : dotProduct (star (EnegMat.col 0)) (EposMat.col 0) = 0 := by
      have h := congrFun (congrFun horth 0) 0
      simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, col_apply, mul_comm,
        star_eq_zero] using congrArg star h
    have hv : Z *ᵥ EposMat.col 0 =
        dotProduct (star (EposMat.col 0)) (EposMat.col 0) • EposMat.col 0 := by
      simp only [Z, sub_mulVec, vecMulVec_mulVec, hdot_orth, op_smul_eq_smul, zero_smul, sub_zero]
    rw [h0, zero_mulVec] at hv
    rcases smul_eq_zero.mp hv.symm with hd | hc
    · exact hEpos_ne (eq_zero_of_dotProduct_star_self_zero hd)
    · exact hEpos_ne hc
  have hZrk : Z.rank ≤ 2 := (rank_sub_le_add _ _).trans
    (add_le_add (Matrix.rank_vecMulVec_le _ _) (Matrix.rank_vecMulVec_le _ _))
  have hge3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
    ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZW)
  omega

end Kraus

end
