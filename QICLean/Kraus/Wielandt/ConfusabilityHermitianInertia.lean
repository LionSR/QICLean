/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilitySpan
import QICLean.Kraus.Wielandt.ConfusabilityExactStructure
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Channel.Positive.NPositivityChainStrict
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityGramCompression
import QICLean.Kraus.Wielandt.ConfusabilityGrassmannSlice
import QICLean.Kraus.Wielandt.ConfusabilityKernelCompression
import QICLean.Kraus.Wielandt.ConfusabilitySharpBounds

/-!
# Rank-\(4\) Hermitian witnesses of inertia \((2, 2)\) at \(D = 6\)

By `Kraus.two_le_rank_posPart_negPart`, every nonzero Hermitian matrix in \(S(K)^\perp\) has at
least two positive and at least two negative eigenvalues when \(E_K\) is positivity-improving
(without trace preservation). This file studies the extremal case at \(D = 6\):
1. **Kraus spectral bijections from a rank-\(4\) \((2, 2)\) Hermitian witness:** at
   \(D = 6, \operatorname{krausRank}(K) = 12\) with \(S_1(K)\) avoiding rank \(\le 2\), any
   rank-\(4\) Hermitian \(H \in S(K)^\perp\) of inertia \((2, 2)\) yields bijections
   \(A \mapsto A|_{E_\pm} : S_1(K) \xrightarrow{\sim} \operatorname{Hom}_{\mathbb{C}}(E_\pm,
   \mathbb{C}^6)\) on its \(2\)-dimensional positive and negative spectral subspaces
   \(E_\pm = \operatorname{ran} H^\pm\).
2. **Existence of a rank-\(4\) \((2, 2)\) Hermitian witness at \(D = 6, r \ge 12\):** under
   \(C_0(E_K) > 0\), the exact structural lock produces an explicit rank-\(4\) Hermitian
   \(H \in S(K)^\perp\) of exact inertia \((2, 2)\) together with its spectral bijections.

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Kraus spectral bijections from a rank-\(4\) \((2, 2)\) Hermitian witness -/

/-- Let \(H \in S(K)^\perp\) be Hermitian, and suppose that every nonzero \(A \in S_1(K)\)
satisfies \(\operatorname{rank}(A) + \operatorname{rank}(H) > D\). Then \(A \in S_1(K)\) is
determined by its restriction to the positive, and by its restriction to the negative, spectral
subspace of \(H\). -/
lemma eq_zero_of_mul_posPart_or_negPart {ι : Type*} (K : ι → Mat) {H : Mat} (hH : H.IsHermitian)
    (hHW : H ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K))
    (hrk : ∀ A ∈ wordSpan K 1, A ≠ 0 → D < A.rank + H.rank)
    {A : Mat} (hA : A ∈ wordSpan K 1) (h : A * H⁺ = 0 ∨ A * H⁻ = 0) : A = 0 := by
  by_contra hAne
  have hle := rank_mul_add_rank_le_of_mul_eq_zero (Matrix.one_mul H)
    (mul_eq_zero_of_mul_posPart_or_negPart K hH
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hHW) hA h)
  rw [Matrix.mul_one, rank_one_mat] at hle
  exact (hrk A hA hAne).not_ge hle

/-- **Kraus spectral bijections on the positive and negative spectral subspaces of a rank-\(4\)
\((2, 2)\) Hermitian element of \(S(K)^\perp\) (without trace preservation).** At
\(D = 6, \operatorname{krausRank}(K) = 12\) with \(S_1(K)\) avoiding rank \(\le 2\), any
Hermitian \(H \in S(K)^\perp\) with exactly two positive and two negative eigenvalues yields
bijections \(A \mapsto A|_{E_\pm} : S_1(K) \xrightarrow{\sim}
\operatorname{Hom}_{\mathbb{C}}(E_\pm, \mathbb{C}^6)\), where
\(E_\pm = \operatorname{ran} H^\pm\). -/
theorem bijective_domRestrict_range_posPart_negPart {ι : Type*}
    (K : ι → Mat6) (hr12 : krausRank K = 12)
    (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank)
    {H : Mat6} (hH : H.IsHermitian)
    (hHW : H ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hpos2 : H⁺.rank = 2) (hneg2 : H⁻.rank = 2) :
    Function.Bijective (fun A : wordSpan K 1 ↦
        A.val.mulVecLin.domRestrict (LinearMap.range H⁺.mulVecLin)) ∧
      Function.Bijective (fun A : wordSpan K 1 ↦
        A.val.mulVecLin.domRestrict (LinearMap.range H⁻.mulVecLin)) := by
  have key (T : Mat6) (hT : T.rank = 2)
      (h : ∀ A ∈ wordSpan K 1, A * T = 0 → A = 0) :
      Function.Bijective (fun A : wordSpan K 1 ↦
        A.val.mulVecLin.domRestrict (LinearMap.range T.mulVecLin)) := by
    let res : wordSpan K 1 →ₗ[ℂ] (LinearMap.range T.mulVecLin →ₗ[ℂ] (Fin 6 → ℂ)) :=
      { toFun := fun A ↦ A.val.mulVecLin.domRestrict (LinearMap.range T.mulVecLin)
        map_add' := fun _ _ ↦ LinearMap.ext fun v ↦ by simp
        map_smul' := fun _ _ ↦ LinearMap.ext fun v ↦ by simp }
    have hinj : Function.Injective res := (injective_iff_map_eq_zero _).mpr fun ⟨A, hA⟩ h0 ↦
      Subtype.ext <| h A hA <| mulVecLin_injective <| LinearMap.ext fun v ↦ by
        rw [mulVecLin_mul, mulVecLin_zero]
        exact LinearMap.congr_fun h0 ⟨T *ᵥ v, v, rfl⟩
    have hfin : Module.finrank ℂ (wordSpan K 1) =
        Module.finrank ℂ (LinearMap.range T.mulVecLin →ₗ[ℂ] (Fin 6 → ℂ)) := by
      rw [Module.finrank_linearMap, finrank_range_mulVecLin, hT, Module.finrank_pi,
        Fintype.card_fin]
      exact hr12
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  have hrk : ∀ A ∈ wordSpan K 1, A ≠ 0 → 6 < A.rank + H.rank := fun A hA hAne ↦ by
    have := hno2 A hA hAne
    have := hH.rank_posPart_add_rank_negPart
    omega
  exact ⟨key _ hpos2 fun A hA h ↦ eq_zero_of_mul_posPart_or_negPart K hH hHW hrk hA (.inl h),
    key _ hneg2 fun A hA h ↦ eq_zero_of_mul_posPart_or_negPart K hH hHW hrk hA (.inr h)⟩

/-! ### Existence of a rank-\(4\) \((2, 2)\) Hermitian witness at \(D = 6, r \ge 12\) -/

/-- Let \(P\) be an orthogonal projection and \(P Z = Z\), and suppose that the off-diagonal block
\(C = P Z (1 - P)\) has rank \(\operatorname{rank}(P) - 1\). Then some
\(\lambda Z + \bar\lambda Z^\dagger\) with \(\lambda \ne 0\) has rank at most
\(2 \operatorname{rank}(C)\). Indeed, let \(P_2\) be the projection onto \(\operatorname{ran} C\);
the rank-one projection \(R = P - P_2\) satisfies \(R Z = R Z P\) and \(R Z R = c R\), and for
\(\operatorname{Re}(\lambda c) = 0\) the matrix \(\lambda Z + \bar\lambda Z^\dagger\) is
\(P_2 X + X^\dagger P_2\) with \(X = \lambda Z + \bar\lambda Z^\dagger R\). -/
private lemma exists_hermitian_part_rank_le_of_offDiag_rank {P Z : Mat}
    (hPh : Pᴴ = P) (hPidem : P * P = P) (hPZ : P * Z = Z)
    (hC : (P * Z * (1 - P)).rank + 1 = P.rank) :
    ∃ lam : ℂ, lam ≠ 0 ∧
      (lam • Z + star lam • Zᴴ).rank ≤ 2 * (P * Z * (1 - P)).rank := by
  obtain ⟨P₂, hP₂h, hP₂idem, hP₂rank, hP₂range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range (P * Z * (1 - P)).mulVecLin)
  rw [finrank_range_mulVecLin] at hP₂rank
  have hPP₂ : P * P₂ = P₂ := (mul_eq_self_iff_of_range_eq hP₂range P).2 <| by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPidem]
  have hP₂P : P₂ * P = P₂ := by
    simpa [conjTranspose_mul, hPh, hP₂h] using congrArg conjTranspose hPP₂
  set R : Mat := P - P₂ with hR
  have hRh : Rᴴ = R := by rw [hR, conjTranspose_sub, hPh, hP₂h]
  have hRP : R * P = R := by rw [hR, Matrix.sub_mul, hPidem, hP₂P]
  have hRidem : R * R = R := by
    nth_rw 2 [hR]
    rw [Matrix.mul_sub, hRP, hR, Matrix.sub_mul, hPP₂, hP₂idem, sub_self, sub_zero]
  have hR1 : R.rank = 1 := by
    have h₁ := IsHermitian.rank_eq_trace_re_of_idem (A := R) hRh hRidem
    have h₂ := IsHermitian.rank_eq_trace_re_of_idem (A := P) hPh hPidem
    have h₃ := IsHermitian.rank_eq_trace_re_of_idem (A := P₂) hP₂h hP₂idem
    rw [hR, trace_sub, Complex.sub_re, ← h₂, ← h₃, ← hC, hP₂rank] at h₁
    push_cast at h₁
    exact_mod_cast (h₁.trans (by ring) : (R.rank : ℝ) = 1)
  have hRZ : R * Z = R * Z * P := by
    have hRC : R * (P * Z * (1 - P)) = 0 := by
      rw [hR, Matrix.sub_mul, proj_mul_eq_self_of_range_eq hP₂idem hP₂range, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hPidem, sub_self]
    rwa [hPZ, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hRC
  obtain ⟨c, hc⟩ : ∃ c : ℂ, R * Z * R = c • R := by
    obtain ⟨u, w, -, -, huw⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one R hR1
    refine ⟨w ⬝ᵥ Z *ᵥ u, ?_⟩
    rw [huw, Matrix.mul_assoc, Matrix.mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have hc' : R * Zᴴ * R = star c • R := by
    simpa [conjTranspose_mul, hRh, Matrix.mul_assoc] using congrArg conjTranspose hc
  obtain ⟨lam, hlam, hlamc⟩ : ∃ lam : ℂ, lam ≠ 0 ∧ lam * c + star lam * star c = 0 := by
    by_cases h : c = 0
    · exact ⟨1, one_ne_zero, by simp [h]⟩
    · refine ⟨Complex.I * star c, mul_ne_zero Complex.I_ne_zero (star_ne_zero.2 h), ?_⟩
      simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_conj]
      ring
  refine ⟨lam, hlam, ?_⟩
  have hsplit : lam • Z + star lam • Zᴴ = P₂ * (lam • Z + star lam • (Zᴴ * R)) +
      (star lam • Zᴴ + lam • (R * Z)) * P₂ := by
    have hZ : Z = P₂ * Z + R * Z := by rw [hR, Matrix.sub_mul, hPZ, add_sub_cancel]
    have hZh : Zᴴ = Zᴴ * P₂ + Zᴴ * R := by
      simpa [conjTranspose_mul, hP₂h, hRh] using congrArg conjTranspose hZ
    have hRZ' : R * Z = R * Z * P₂ + c • R := by
      rw [← hc, ← Matrix.mul_add, hR, add_sub_cancel, ← hR, ← hRZ]
    have hZR : Zᴴ * R = P₂ * (Zᴴ * R) + star c • R := by
      simpa [conjTranspose_mul, hP₂h, hRh, Matrix.mul_assoc] using congrArg conjTranspose hRZ'
    have hcR : (lam * c) • R + (star lam * star c) • R = 0 := by rw [← add_smul, hlamc, zero_smul]
    nth_rw 1 [hZ, hZh, hRZ', hZR]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
      smul_smul]
    rw [← sub_eq_zero, ← hcR]
    module
  rw [hsplit, two_mul, ← hP₂rank]
  exact (rank_add_le _ _).trans (add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _))

/-- **Rank-\(4\) Hermitian witness of exact inertia \((2, 2)\) and Kraus spectral bijections at
\(D = 6, r \ge 12\) (without trace preservation).** Under \(C_0(E_K) > 0\) at
\(D = 6, \operatorname{krausRank}(K) \ge 12\), there exists a Hermitian matrix
\(H \in S(K)^\perp\) of rank \(4\) with exactly two positive and two negative eigenvalues,
whose \(2\)-dimensional positive and negative spectral subspaces
\(E_\pm = \operatorname{ran} H^\pm\) yield bijections
\(A \mapsto A|_{E_\pm} : S_1(K) \xrightarrow{\sim}
\operatorname{Hom}_{\mathbb{C}}(E_\pm, \mathbb{C}^6)\). -/
theorem exists_rank_four_hermitian_inertia_two_two_of_succShot_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K)) :
    ∃ H : Mat6, H.IsHermitian ∧
      H ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) ∧
      H.rank = 4 ∧ H⁺.rank = 2 ∧ H⁻.rank = 2 ∧
      Function.Bijective (fun A : wordSpan K 1 ↦
        A.val.mulVecLin.domRestrict (LinearMap.range H⁺.mulVecLin)) ∧
      Function.Bijective (fun A : wordSpan K 1 ↦
        A.val.mulVecLin.domRestrict (LinearMap.range H⁻.mulVecLin)) := by
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  have hW11 : 11 ≤ Module.finrank ℂ W := by
    by_contra h
    have hadd := finrank_orthogonal_confusabilitySpan_add_finrank K
    exact not_hasRegularizedZeroErrorCapacity_of_le_nine_of_codim_le_ten (by omega) K hPI
      (by change Module.finrank ℂ W + _ = 6 * 6 at hadd; omega) hcap
  have hex3 : ∃ Z₀ ∈ W, Z₀.rank = 3 := by
    by_contra hall; push Not at hall
    have := finrank_le_mul_sub_of_forall_rank_gt (m := 6) (n := 6) (r := 3) W fun Z hZ hne ↦ by
      have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
        ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
      have := hall Z hZ; omega
    omega
  obtain ⟨Z₀, hZ₀, hZ₀3⟩ := hex3
  obtain ⟨B, hB, hBne, hBZ₀, _⟩ :=
    exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀ hZ₀3
  obtain ⟨P, hPh, hPidem, _, hPrange⟩ := exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  obtain ⟨hr12, hno2, _, _, hB3, _, _, hU'3, _, _, hW₀_eq, hdisj, _, _, _, _⟩ :=
    exactStruct_of_succShot_eq_six_of_twelve_le_krausRank K hPI hr hcap
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP'h hP'idem hP'range
  set Q : Mat6 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hP3 : P.rank = 3 := by have := rank_add_rank_of_range_eq_ker hPrange; omega
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
  set W₀ := W ⊓ LinearMap.ker (rectTwoSidedMul Q Q)
  set U' := W₀.map (LinearMap.mulLeft ℂ Q)
  set KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
  set KBadj : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
  obtain ⟨_, hU'_le, hU'_rank, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  have hexM : ∃ M ∈ U', M ≠ 0 ∧ M.rank ≤ 2 := by
    by_contra hall; push Not at hall
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q) (B := P) (t := 2) (U := U')
      hU'_le hall
    rw [hQ3, hP3] at h; omega
  obtain ⟨M, hMU', hMne, hMle2⟩ := hexM
  have hMeq2 : M.rank = 2 := le_antisymm hMle2 (hU'_rank M hMU' hMne)
  obtain ⟨Z₁, hZ₁W₀, hQZ₁⟩ := hMU'
  have hZ₁sup : Z₁ ∈ KB ⊔ KBadj := hW₀_eq ▸ hZ₁W₀
  obtain ⟨Za, hZa, Zb, hZb, hZab⟩ := Submodule.mem_sup.mp hZ₁sup
  have hPZ_of_BZ : ∀ Z : Mat6, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_range_eq_ker hPidem hPrange hBZ
  have hQZa : Q * Za = 0 := by simp [Q, sub_mul, hPZ_of_BZ Za hZa.2]
  have hQZb : Q * Zb = M := by
    rw [← hQZ₁]; change Q * Zb = Q * Z₁; rw [← hZab, mul_add, hQZa, zero_add]
  let Z : Mat6 := Zbᴴ
  have hZKB : Z ∈ KB := ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZb.1, by
    change B * Zbᴴ = 0
    simpa [conjTranspose_mul] using congrArg conjTranspose (show Zb * Bᴴ = 0 from hZb.2)⟩
  have hZne : Z ≠ 0 := fun h0 ↦ hMne (by
    have hZb0 : Zb = 0 := by simpa [Z] using congrArg conjTranspose h0
    rw [← hQZb, hZb0, mul_zero])
  have hPZ : P * Z = Z := hPZ_of_BZ Z hZKB.2
  have hPZQ_eq : P * Z * Q = Mᴴ := by rw [hPZ, ← hQZb, conjTranspose_mul, hQh]
  have hPZQ2 : (P * Z * Q).rank = 2 := by rw [hPZQ_eq, rank_conjTranspose, hMeq2]
  obtain ⟨lam, hlam_ne, hH_le4⟩ :=
    exists_hermitian_part_rank_le_of_offDiag_rank hPh hPidem hPZ
      (by rw [hP3]; exact congrArg _ hPZQ2)
  rw [hPZQ2] at hH_le4
  let H : Mat6 := lam • Z + star lam • Zᴴ
  have hH : H.IsHermitian := by
    simp [H, IsHermitian, conjTranspose_add, conjTranspose_smul, add_comm]
  change H.rank ≤ 4 at hH_le4
  have hHW : H ∈ W := W.add_mem (W.smul_mem lam hZKB.1)
    (W.smul_mem (star lam) (conjTranspose_mem_orthogonal_confusabilitySpan K hZKB.1))
  have hHne : H ≠ 0 := fun h0 ↦ by
    have heq : lam • Z = -(star lam • Zᴴ) := eq_neg_of_add_eq_zero_left h0
    have hmem_inf : lam • Z ∈ KB ⊓ KBadj := ⟨KB.smul_mem lam hZKB, by
      rw [heq]; refine KBadj.neg_mem (KBadj.smul_mem (star lam)
        ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZKB.1, ?_⟩)
      change Zᴴ * Bᴴ = 0; rw [← conjTranspose_mul, show B * Z = 0 from hZKB.2, conjTranspose_zero]⟩
    rw [hdisj, Submodule.mem_bot] at hmem_inf
    exact hZne ((smul_eq_zero.mp hmem_inf).resolve_left hlam_ne)
  obtain ⟨hpos_ge2, hneg_ge2⟩ := two_le_rank_posPart_negPart K hPI hH hHne
    ((LinearMap.BilinForm.mem_orthogonal_iff).mp hHW)
  have hrank_sum := hH.rank_posPart_add_rank_negPart
  have hpos2 : H⁺.rank = 2 := by omega
  have hneg2 : H⁻.rank = 2 := by omega
  exact ⟨H, hH, hHW, by omega, hpos2, hneg2,
    bijective_domRestrict_range_posPart_negPart K hr12 hno2 hH hHW hpos2 hneg2⟩

end Kraus

end
