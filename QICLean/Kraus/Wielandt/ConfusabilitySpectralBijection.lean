/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
public import Mathlib.LinearAlgebra.Matrix.Bilinear
import QICLean.Kraus.Wielandt.ConfusabilityHermitianInertia
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityBilinearFlag
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityDualCompression
import QICLean.Kraus.Wielandt.ConfusabilityExactStructure
import QICLean.Kraus.Wielandt.ConfusabilityGramCompression

/-!
# Spectral bijection block-kernel bounds at \(D = 6\) and the block-copy obstruction

Consequences of Hermitian matrices \(H = E_+ E_+^\dagger - E_- E_-^\dagger\) in
\(S(K)^\perp\) (without trace preservation):
1. **Spectral bijection block-kernel bounds at \(D = 6, r \ge 12\):** any rank-\(4\) Hermitian
   \(H \in S(K)^\perp\) decomposes as \(H = E_+ E_+^\dagger - E_- E_-^\dagger\) with
   \(E_\pm \in M_{6 \times 2}(\mathbb{C})\) and induces a Hilbert--Schmidt unitary
   \(\Phi : M_{6 \times 2}(\mathbb{C}) \xrightarrow{\sim} M_{6 \times 2}(\mathbb{C})\) sending
   \(A E_+ \mapsto A E_-\) for every \(A \in S_1(K)\). For a rank-\(3\) orthogonal
   projection \(P' \in M_6(\mathbb{C})\) with \(K_{1 - P'}^{\mathrm{left}} \neq \{0\}\), the
   subspaces \(N_R = \{X : R X = 0, R \Phi(X) = 0\}\) for \(R = 1 - P'\) and \(R = P'\) have
   equal dimension, and
   \(\dim_{\mathbb{C}} K_R^{\mathrm{left}} \le \dim_{\mathbb{C}} N_R \le
   \dim_{\mathbb{C}} K_R^{\mathrm{left}} + 2\).
2. **Block-copy obstruction (every \(D\)):** if \(E_K\) is positivity-improving,
   \(E_+ \ne 0\) and \(E_+^\dagger E_- = 0\), then \(S(K)^\perp\) does not contain
   \(E_+ M E_+^\dagger - E_- M E_-^\dagger\) for every \(M\); hence
   \((A E_-)^\dagger (B E_-) = (A E_+)^\dagger (B E_+)\) fails for some \(A, B \in S_1(K)\).

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main definitions and results

* `Kraus.blockKernel`: the subspace \(N_R\).
* `Kraus.finrank_spectralBlock_kernel_bounds_of_succShot_eq_six_of_twelve_le_krausRank`
* `Kraus.not_blockCopy_le_orthogonal_confusabilitySpan`
* `Kraus.not_gramPreserving_spectralBijection`

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

namespace Kraus

variable {D k : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ
local notation "Mat62" => Matrix (Fin 6) (Fin 2) ℂ

/-! ### Kernels of the diagonal blocks of a Hilbert--Schmidt unitary -/

/-- The matrices \(X \in M_{D \times k}(\mathbb{C})\) with \(R X = 0\) and
\(R \Phi(X) = 0\). -/
abbrev blockKernel (Φ : Matrix (Fin D) (Fin k) ℂ ≃ₗ[ℂ] Matrix (Fin D) (Fin k) ℂ) (R : Mat) :
    Submodule ℂ (Matrix (Fin D) (Fin k) ℂ) :=
  LinearMap.ker (mulLeftLinearMap (Fin k) ℂ R) ⊓
    (LinearMap.ker (mulLeftLinearMap (Fin k) ℂ R)).comap Φ.toLinearMap

private lemma finrank_ker_mulLeftLinearMap (R : Mat) :
    Module.finrank ℂ (LinearMap.ker (mulLeftLinearMap (Fin k) ℂ R)) + R.rank * k = D * k := by
  have hR : mulLeftLinearMap (Fin k) ℂ R = rectTwoSidedMul R (1 : Matrix (Fin k) (Fin k) ℂ) :=
    LinearMap.ext fun X ↦ (Matrix.mul_one (R * X)).symm
  have h := LinearMap.finrank_range_add_finrank_ker (mulLeftLinearMap (Fin k) ℂ R)
  rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one] at h
  rw [← h, add_comm, hR, finrank_range_rectTwoSidedMul, rank_one_mat]

/-- For a Hilbert--Schmidt unitary \(\Phi\) and an orthogonal projection \(P\) of rank \(D/2\), the
space \(\{X : (1 - P) X = 0, (1 - P) \Phi(X) = 0\}\) is orthogonal to
\(\ker(P \cdot) + \Phi^{-1}(\ker(P \cdot))\). -/
private lemma finrank_blockKernel_one_sub_le {P : Mat} (hPh : Pᴴ = P) (hP : 2 * P.rank = D)
    (Φ : Matrix (Fin D) (Fin k) ℂ ≃ₗ[ℂ] Matrix (Fin D) (Fin k) ℂ)
    (hΦ : ∀ X Y, ((Φ X)ᴴ * Φ Y).trace = (Xᴴ * Y).trace) :
    Module.finrank ℂ (blockKernel Φ (1 - P)) ≤ Module.finrank ℂ (blockKernel Φ P) := by
  set V := LinearMap.ker (mulLeftLinearMap (Fin k) ℂ P)
  have hV : Module.finrank ℂ (V.comap Φ.toLinearMap) = Module.finrank ℂ V := by
    rw [show V.comap Φ.toLinearMap = V.map Φ.symm.toLinearMap by ext X; simp,
      LinearEquiv.finrank_map_eq]
  have hdisj : blockKernel Φ (1 - P) ⊓ (V ⊔ V.comap Φ.toLinearMap) = ⊥ := by
    rw [eq_bot_iff]
    rintro X ⟨⟨h₁, h₂⟩, hsup⟩
    obtain ⟨Y₁, hY₁, Y₂, hY₂, hEq⟩ := Submodule.mem_sup.mp hsup
    have horth {A B : Matrix (Fin D) (Fin k) ℂ} (hA : (1 - P) * A = 0) (hB : P * B = 0) :
        (Aᴴ * B).trace = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hA
      rw [hA, conjTranspose_mul, hPh, Matrix.mul_assoc, hB, Matrix.mul_zero, trace_zero]
    refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
    nth_rw 2 [← hEq]
    rw [Matrix.mul_add, trace_add, horth h₁ hY₁, ← hΦ X Y₂, zero_add]
    exact horth h₂ hY₂
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (blockKernel Φ (1 - P))
    (V ⊔ V.comap Φ.toLinearMap)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq V (V.comap Φ.toLinearMap)
  have h₃ := Submodule.finrank_le (blockKernel Φ (1 - P) ⊔ (V ⊔ V.comap Φ.toLinearMap))
  have h₄ := finrank_ker_mulLeftLinearMap (k := k) P
  rw [hdisj, finrank_bot] at h₁
  rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self,
    mul_one] at h₃
  change _ + Module.finrank ℂ (blockKernel Φ P) = _ at h₂
  have h₅ : 2 * (P.rank * k) = D * k := by rw [← mul_assoc, hP]
  change Module.finrank ℂ V + _ = _ at h₄
  omega

/-! ### Spectral bijection block-kernel bounds at \(D = 6, r \ge 12\) -/

/-- Let \(P' \in M_6(\mathbb{C})\) be a rank-\(3\) orthogonal projection with
\(K_{1 - P'}^{\mathrm{left}} \ne \{0\}\) and \(H\) a matrix of rank \(4\). Then
\(\{A \in S_1(K) : P' A H = 0\}\) contains \(K_{P'}^{\mathrm{left}}\) with codimension at most
\(2\): the matrices \(P' A\) avoid rank \(1\) and factor through the projection onto
\(\ker H\). -/
private lemma finrank_inf_ker_mul_mul_le {ι : Type*} [Fintype ι] (K : ι → Mat6)
    (hPI : IsPositivityImproving (mapLM K)) {k₀ : ℕ} (hbit : HasKShotZeroErrorBit k₀ (mapLM K))
    {H : Mat6} (hH : H.IsHermitian) (hH4 : H.rank = 4)
    {P' : Mat6} (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'3 : P'.rank = 3)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) :
      Submodule ℂ Mat6) ≠ ⊥) :
    Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' H) : Submodule ℂ Mat6) ≤
      Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') :
        Submodule ℂ Mat6) + 2 := by
  obtain ⟨E, hEh, hEidem, hE, hErange⟩ := exists_orthProj_onto_submodule (LinearMap.ker H.mulVecLin)
  have hE2 : E.rank = 2 := by have := Matrix.rank_add_finrank_ker H; omega
  set V := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' H)
  have hle : Module.finrank ℂ (V.map (LinearMap.mulLeft ℂ P')) ≤ 2 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P') (B := E) (t := 1)
      (U := V.map (LinearMap.mulLeft ℂ P')) (by
        rintro _ ⟨A, hA, rfl⟩
        exact ⟨A, mul_proj_eq_self_of_range_eq_ker hEh hEidem hErange (by rw [hH.eq]; exact hA.2)⟩)
      (by
        rintro _ ⟨A, hA, rfl⟩ hne
        exact two_le_rank_mul_wordSpan_one_of_hasKShot_eq_six K hPI hbit hP'h hP'idem hP'3 hKne
          hA.1 hne)
    rw [hP'3, hE2] at h
    omega
  have hrn := finrank_map_add_inf_ker V (LinearMap.mulLeft ℂ P')
  have hmono : Module.finrank ℂ (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') :
      Submodule ℂ Mat6) ≤ _ := Submodule.finrank_mono (inf_le_inf_right _ inf_le_left)
  omega

/-- **Spectral bijection block-kernel bounds at \(D = 6, r \ge 12\) (without trace preservation).**
Under \(C_0(E_K) > 0\) at \(D = 6, \operatorname{krausRank}(K) \ge 12\), any rank-\(4\) Hermitian
\(H \in S(K)^\perp\) induces a decomposition \(H = E_+ E_+^\dagger - E_- E_-^\dagger\)
(\(E_\pm \in M_{6 \times 2}(\mathbb{C})\)) and a Hilbert--Schmidt unitary
\(\Phi : M_{6 \times 2}(\mathbb{C}) \xrightarrow{\sim} M_{6 \times 2}(\mathbb{C})\) sending
\(A E_+ \mapsto A E_-\) for every \(A \in S_1(K)\). For any rank-\(3\) orthogonal projection
\(P' \in M_6(\mathbb{C})\) with \(K_{1 - P'}^{\mathrm{left}} \neq \{0\}\), the subspaces
\(N_R = \{X \in M_{6 \times 2}(\mathbb{C}) : R X = 0, R \Phi(X) = 0\}\) satisfy
\(\dim_{\mathbb{C}} N_{1 - P'} = \dim_{\mathbb{C}} N_{P'}\) and
\(d_R \le \dim_{\mathbb{C}} N_R \le d_R + 2\) for \(R \in \{1 - P', P'\}\), where
\(d_R = \dim_{\mathbb{C}} K_R^{\mathrm{left}}\). -/
theorem finrank_spectralBlock_kernel_bounds_of_succShot_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {H : Mat6} (hH : H.IsHermitian)
    (hHW : H ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hH4 : H.rank = 4)
    {P' : Mat6} (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'3 : P'.rank = 3)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) :
      Submodule ℂ Mat6) ≠ ⊥) :
    ∃ (Epos Eneg : Mat62) (Φ : Mat62 ≃ₗ[ℂ] Mat62),
      H = Epos * Eposᴴ - Eneg * Enegᴴ ∧
      (∀ A ∈ wordSpan K 1, Φ (A * Epos) = A * Eneg) ∧
      (∀ X Y : Mat62, ((Φ X)ᴴ * Φ Y).trace = (Xᴴ * Y).trace) ∧
      Module.finrank ℂ (blockKernel Φ (1 - P')) = Module.finrank ℂ (blockKernel Φ P') ∧
      ∀ R ∈ ({1 - P', P'} : Set Mat6),
        Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ R) :
          Submodule ℂ Mat6) ≤ Module.finrank ℂ (blockKernel Φ R) ∧
        Module.finrank ℂ (blockKernel Φ R) ≤
          Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ R) :
            Submodule ℂ Mat6) + 2 := by
  have hr12 : krausRank K = 12 := by
    by_contra h
    exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_krausRank K hPI
      (by omega) hcap
  have hrk : ∀ A ∈ wordSpan K 1, A ≠ 0 → 6 < A.rank + H.rank := fun A hA hAne ↦ by
    by_contra h
    exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_le_two K hPI hA hAne
      (by omega) hcap
  have hHne : H ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hH4; omega
  obtain ⟨hpos_ge2, hneg_ge2⟩ := two_le_rank_posPart_negPart K hPI hH hHne
    ((LinearMap.BilinForm.mem_orthogonal_iff).mp hHW)
  have hrank_sum := hH.rank_posPart_add_rank_negPart
  obtain ⟨Epos, hEpos⟩ := PosSemidef.exists_eq_mul_conjTranspose_of_rank_eq
    (nonneg_iff_posSemidef.mp (CFC.posPart_nonneg H)) (show H⁺.rank = 2 by omega)
  obtain ⟨Eneg, hEneg⟩ := PosSemidef.exists_eq_mul_conjTranspose_of_rank_eq
    (nonneg_iff_posSemidef.mp (CFC.negPart_nonneg H)) (show H⁻.rank = 2 by omega)
  have hdecomp : H = Epos * Eposᴴ - Eneg * Enegᴴ := by
    rw [← hEpos, ← hEneg, CFC.posPart_sub_negPart H hH]
  have hmulpos (A : Mat6) : A * Epos = 0 ↔ A * H⁺ = 0 := by
    rw [hEpos, mul_self_mul_conjTranspose_eq_zero]
  have hmulneg (A : Mat6) : A * Eneg = 0 ↔ A * H⁻ = 0 := by
    rw [hEneg, mul_self_mul_conjTranspose_eq_zero]
  have hposinj : ∀ A ∈ wordSpan K 1, A * Epos = 0 → A = 0 := fun A hA h ↦
    eq_zero_of_mul_posPart_or_negPart K hH hHW hrk hA (.inl ((hmulpos A).1 h))
  have hneginj : ∀ A ∈ wordSpan K 1, A * Eneg = 0 → A = 0 := fun A hA h ↦
    eq_zero_of_mul_posPart_or_negPart K hH hHW hrk hA (.inr ((hmulneg A).1 h))
  have hequiv (E : Mat62) (hE : ∀ A ∈ wordSpan K 1, A * E = 0 → A = 0) :
      ∃ e : wordSpan K 1 ≃ₗ[ℂ] Mat62, ∀ A, e A = A.val * E := by
    let f := (mulRightLinearMap (Fin 6) ℂ E).domRestrict (wordSpan K 1)
    have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun A h ↦
      Subtype.ext (hE A.val A.property h)
    have hfin : Module.finrank ℂ (wordSpan K 1) = Module.finrank ℂ Mat62 := by
      change krausRank K = _; rw [hr12, Module.finrank_matrix]; simp
    exact ⟨LinearEquiv.ofBijective f
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩,
      fun _ ↦ rfl⟩
  obtain ⟨ePos, hePos⟩ := hequiv Epos hposinj
  obtain ⟨eNeg, heNeg⟩ := hequiv Eneg hneginj
  set Φ : Mat62 ≃ₗ[ℂ] Mat62 := ePos.symm.trans eNeg
  have hΦ_apply : ∀ A ∈ wordSpan K 1, Φ (A * Epos) = A * Eneg := fun A hA ↦ by
    rw [← hePos ⟨A, hA⟩, ← heNeg ⟨A, hA⟩]
    simp [Φ]
  have hsurj (X : Mat62) : ∃ A ∈ wordSpan K 1, A * Epos = X :=
    ⟨(ePos.symm X).val, (ePos.symm X).property, by rw [← hePos, ePos.apply_symm_apply]⟩
  have hΦ_unit : ∀ X Y : Mat62, ((Φ X)ᴴ * Φ Y).trace = (Xᴴ * Y).trace := fun X Y ↦ by
    obtain ⟨A, hA, rfl⟩ := hsurj X
    obtain ⟨B, hB, rfl⟩ := hsurj Y
    have htr (E : Mat62) : ((A * E)ᴴ * (B * E)).trace = (Aᴴ * B * (E * Eᴴ)).trace := by
      rw [conjTranspose_mul, Matrix.mul_assoc Eᴴ, trace_mul_comm Eᴴ]
      simp only [Matrix.mul_assoc]
    have h0 := (mem_orthogonal_confusabilitySpan_iff K).mp hHW A hA B hB
    rw [hdecomp, Matrix.mul_sub, trace_sub, sub_eq_zero] at h0
    rw [hΦ_apply A hA, hΦ_apply B hB, htr, htr, h0]
  refine ⟨Epos, Eneg, Φ, hdecomp, hΦ_apply, hΦ_unit, ?_, ?_⟩
  · have hQ := finrank_blockKernel_one_sub_le (P := 1 - P') (isHermitian_one.sub hP'h)
      (by rw [rank_one_sub_idem hP'idem, hP'3]) Φ hΦ_unit
    rw [sub_sub_cancel] at hQ
    exact le_antisymm (finrank_blockKernel_one_sub_le hP'h (by omega) Φ hΦ_unit) hQ
  have hblock (R : Mat6) : blockKernel Φ R = (wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul R H) :
      Submodule ℂ Mat6).map (mulRightLinearMap (Fin 6) ℂ Epos) := by
    have hiff (A : Mat6) : R * A * H = 0 ↔ R * (A * Epos) = 0 ∧ R * (A * Eneg) = 0 := by
      rw [hH.mul_eq_zero_iff_posPart_negPart, ← hmulpos, ← hmulneg, Matrix.mul_assoc,
        Matrix.mul_assoc]
    ext X
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨A, hA, rfl⟩ := hsurj X
      exact ⟨A, ⟨hA, (hiff A).2 ⟨h₁, by rw [← hΦ_apply A hA]; exact h₂⟩⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hRA⟩, rfl⟩
      obtain ⟨h₁, h₂⟩ := (hiff A).1 hRA.out
      exact ⟨h₁, by rw [← hΦ_apply A hA] at h₂; exact h₂⟩
  obtain ⟨k₀, _, hbit⟩ := hcap
  have hKne' : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≠ ⊥ :=
    fun h0 ↦ by
      have := sub_ten_le_finrank_leftKernel_of_hasKShot_eq_six K hPI hbit hP'h hP'idem hP'3 hKne
      rw [h0, finrank_bot] at this
      omega
  intro R hR
  rw [hblock, finrank_map_of_forall_eq_zero _ _ fun A hA h ↦
    hposinj A (Submodule.mem_inf.mp hA).1 h]
  refine ⟨Submodule.finrank_mono (inf_le_inf_left _ fun A hA ↦ ?_), ?_⟩
  · change R * A * H = 0
    rw [show R * A = 0 from hA, Matrix.zero_mul]
  · rcases hR with rfl | rfl
    · exact finrank_inf_ker_mul_mul_le K hPI hbit hH hH4
        (isHermitian_one.sub hP'h) (IsIdempotentElem.one_sub hP'idem)
        (by rw [rank_one_sub_idem hP'idem, hP'3]) (by rwa [sub_sub_cancel])
    · exact finrank_inf_ker_mul_mul_le K hPI hbit hH hH4 hP'h hP'idem hP'3 hKne

/-! ### Block copies and matrix-Gram identities -/

/-- **Block-copy obstruction (without trace preservation).** Let \(E_K\) be positivity-improving on
\(M_D(\mathbb{C})\), and let \(E_+, E_- \in M_{D \times k}(\mathbb{C})\) satisfy
\(E_+ \ne 0\) and \(E_+^\dagger E_- = 0\). Then \(S(K)^\perp\) does not contain all the matrices
\(E_+ M E_+^\dagger - E_- M E_-^\dagger\) with \(M \in M_k(\mathbb{C})\). For a unitary \(U\) and
the first and second blocks of \(k\) columns of \(U\), these are the block copies
\(U \operatorname{diag}(M, -M, 0) U^\dagger\). -/
theorem not_blockCopy_le_orthogonal_confusabilitySpan {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {Epos Eneg : Matrix (Fin D) (Fin k) ℂ} (hEpos : Epos ≠ 0) (horth : Eposᴴ * Eneg = 0) :
    ¬ ∀ M : Matrix (Fin k) (Fin k) ℂ, Epos * M * Eposᴴ - Eneg * M * Enegᴴ ∈
      (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
  intro hall
  obtain ⟨v, hv⟩ : ∃ v, Epos *ᵥ v ≠ 0 := by
    by_contra! h
    exact hEpos (mulVecLin_injective (LinearMap.ext fun v ↦ by simpa using h v))
  have hE (E : Matrix (Fin D) (Fin k) ℂ) :
      E * vecMulVec v (star v) * Eᴴ = vecMulVec (E *ᵥ v) (star (E *ᵥ v)) := by
    rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]
  have hZ := hall (vecMulVec v (star v))
  rw [hE, hE] at hZ
  have hZne : vecMulVec (Epos *ᵥ v) (star (Epos *ᵥ v)) -
      vecMulVec (Eneg *ᵥ v) (star (Eneg *ᵥ v)) ≠ 0 := fun h0 ↦ hv <| by
    have h := congrArg (star (Epos *ᵥ v) ⬝ᵥ · *ᵥ (Epos *ᵥ v)) h0
    have h₁ : star (Epos *ᵥ v) ⬝ᵥ (Eneg *ᵥ v) = 0 := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, horth, zero_mulVec, dotProduct_zero]
    simp only [sub_mulVec, dotProduct_sub, vecMulVec_mulVec, dotProduct_smul, h₁, zero_mulVec,
      dotProduct_zero, smul_zero, sub_zero] at h
    simpa using h
  have h₃ := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
    ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
  have h₄ := (rank_sub_le _ _).trans (add_le_add
    (rank_vecMulVec_le (Epos *ᵥ v) (star (Epos *ᵥ v)))
    (rank_vecMulVec_le (Eneg *ᵥ v) (star (Eneg *ᵥ v))))
  exact absurd (h₃.trans h₄) (by norm_num)

/-- **Impossibility of matrix-Gram preservation (without trace preservation).** If \(E_K\) is
positivity-improving on \(M_D(\mathbb{C})\) and \(E_+, E_- \in M_{D \times k}(\mathbb{C})\)
satisfy \(E_+ \ne 0\) and \(E_+^\dagger E_- = 0\), then
\((A E_-)^\dagger (B E_-) = (A E_+)^\dagger (B E_+)\) fails for some \(A, B \in S_1(K)\). -/
theorem not_gramPreserving_spectralBijection {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {Epos Eneg : Matrix (Fin D) (Fin k) ℂ} (hEpos : Epos ≠ 0) (horth : Eposᴴ * Eneg = 0) :
    ¬ ∀ A ∈ wordSpan K 1, ∀ B ∈ wordSpan K 1,
      (A * Eneg)ᴴ * (B * Eneg) = (A * Epos)ᴴ * (B * Epos) := by
  refine fun hgram ↦ not_blockCopy_le_orthogonal_confusabilitySpan K hPI hEpos horth fun M ↦
    (mem_orthogonal_confusabilitySpan_iff K).mpr fun A hA B hB ↦ ?_
  have htr (E : Matrix (Fin D) (Fin k) ℂ) :
      (Aᴴ * B * (E * M * Eᴴ)).trace = ((A * E)ᴴ * (B * E) * M).trace := by
    rw [conjTranspose_mul, trace_mul_comm, Matrix.mul_assoc (E * M), Matrix.mul_assoc E,
      trace_mul_comm E, Matrix.mul_assoc M, trace_mul_comm M]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, trace_sub, htr, htr, hgram A hA B hB, sub_self]

end Kraus

end
