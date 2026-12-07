/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice

/-!
# Left-projected Kraus complement, slice-refined adjoint kernel, and two-shot closures

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file develops two further
algebraic engines on top of `ConfusabilityAsymmetricSlice.lean` and applies them to \(D = 6\)
codimension bounds and two-shot zero-error capacity in dimensions \(D \le 12\):

1. **Engine 3 (Left-projected Kraus complement):** applying two-sided rank-nullity to the
   conjugate Kraus span \(S_1(K)^\dagger\) gives
   \(\dim_{\mathbb{C}}((S_1(K)^\dagger)^\perp \cap \operatorname{ran}(C \mapsto B C)) \le
   \operatorname{rank}(B) D + (D - \operatorname{rank}(B) - t)(D - t) -
   \operatorname{krausRank}(K)\) whenever every nonzero \(A \in S_1(K)\) has
   \(\operatorname{rank}(A) > t\).
2. **Slice-refined adjoint-kernel bound:** replacing \((D - b - 2)^2\) in the adjoint-kernel
   ceiling by the exact supported slice \(\dim_{\mathbb{C}} W_P\) of the orthogonal projection
   \(P\) onto \(\ker B\) sharpens \(D = 6\) rank-\(4\) slices to \(\dim_{\mathbb{C}} W_P \le 3\),
   yielding \(\dim_{\mathbb{C}} S(K)^\perp \le 11\) when \(S_1(K)\) has a nonzero rank-\(\le 2\)
   element and \(\dim_{\mathbb{C}} S(K)^\perp \le 13\) when \(\operatorname{krausRank}(K) \ge 13\).
3. **Two-shot closures for \(D \le 12\), \(D = 8\), and \(D = 9\):** applying the rectangular
   asymmetric slice bound to both two-shot summands \(W_1, W_2\) closes:
   * two-shot vanishing through codimension \(27\) for all \(D \le 12\);
   * full-rank forcing \(\operatorname{rank}(X) = \operatorname{rank}(Y) = 8\) and
     codimension-\(31\) two-shot vanishing at \(D = 8\);
   * two-shot vanishing for \(D \le 8\) when \(S_1(K)\) has a nonzero matrix of rank at most
     \(3\), at \(D = 8\) when \(S_1(K)\) has a rank-\(5\) matrix or
     \(\operatorname{krausRank}(K) \ge 18\), and for \(D \le 9\) when \(S_1(K)\) has a rank-\(2\)
     matrix.

**Scope restriction (general dimension \(D \ge 6\)):** the remaining open two-shot window at
\(D = 8\) is narrowed to \(15 \le \operatorname{krausRank}(K^{[n]}) \le 17\),
\(32 \le \dim_{\mathbb{C}} S(K^{[n]})^\perp \le 34\), a rank-\(3\) element in
\(S(K^{[n]})^\perp\), and \(S_1(K^{[n]})\) avoiding ranks \(1, 2, 3, 5\); see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.finrank_orth_conjKrausSpan_inf_range_mulLeft_le_of_forall_rank_gt`,
  `Kraus.finrank_orthogonal_confusabilitySpan_le_adjoint_kernel_projSlice`,
  `Kraus.finrank_projSupportedSubmodule_le_three_of_eq_six_of_rank_eq_four`,
  `Kraus.finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two`,
  `Kraus.finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six_of_thirteen_le_krausRank`.
* `Kraus.not_hasKShotZeroErrorBit_two_of_le_twelve_of_codim_le_twentySeven` (and `_pow`),
  `Kraus.rank_eq_eight_of_twoShot_ortho_of_eq_eight`,
  `Kraus.not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne` (and `_pow`),
  `Kraus.not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three` (and `_pow`),
  `Kraus.not_hasKShotZeroErrorBit_two_of_eq_eight_of_exists_rank_five` (and `_pow`),
  `Kraus.not_hasKShotZeroErrorBit_two_of_eq_eight_of_eighteen_le_krausRank` (and `_pow`),
  `Kraus.not_hasKShotZeroErrorBit_two_of_le_nine_of_exists_rank_eq_two` (and `_pow`).

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Local helpers -/

private lemma one_le_rank_of_ne_zero_ts {M : Mat} (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (show M.rank = 0 by omega)
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hz a

private lemma rank_one_mat_ts : (1 : Mat).rank = D := by
  change Module.finrank ℂ (LinearMap.range (1 : Mat).mulVecLin) = D
  have htop : LinearMap.range (1 : Mat).mulVecLin = ⊤ := eq_top_iff.mpr fun v _ ↦ ⟨v, by simp⟩
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

private lemma finrank_orth_add_confSpan_ts {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
  have hfin := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have hle : Module.finrank ℂ (confusabilitySpan K) ≤ D ^ 2 :=
    htot ▸ Submodule.finrank_le (confusabilitySpan K)
  omega

private lemma conjTranspose_mem_orth_confSpan_ts {ι : Type*} (K : ι → Mat)
    {Z : Mat} (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    Zᴴ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hZ ⊢
  intro X hX
  have hXh := hZ Xᴴ (conjTranspose_mem_confusabilitySpan K hX)
  rw [Matrix.traceBilinForm_apply] at hXh ⊢
  have hstar : (X * Zᴴ).trace = star ((Xᴴ * Z).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  rw [hstar, hXh, star_zero]

private lemma finrank_eq_of_conjTranspose_iff_ts {U V : Submodule ℂ Mat}
    (hUV : ∀ M, M ∈ U → Mᴴ ∈ V) (hVU : ∀ M, M ∈ V → Mᴴ ∈ U) :
    Module.finrank ℂ V = Module.finrank ℂ U := by
  let b := Module.finBasis ℂ U
  let f : Fin (Module.finrank ℂ U) → V := fun t ↦ ⟨(b t : Mat)ᴴ, hUV _ (b t).2⟩
  have hf_li : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc t
    have hval : (∑ s, c s • (b s : Mat)ᴴ) = 0 := by
      simpa [f, Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val hc
    have hconj : ∑ s, star (c s) • (b s : Mat) = 0 := by
      simpa [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul] using
        congrArg Matrix.conjTranspose hval
    exact star_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun s ↦ star (c s)) (Subtype.ext (by simpa using hconj)) t)
  have hf_span : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    rintro ⟨M, hM⟩ _
    let w : U := ⟨Mᴴ, hVU M hM⟩
    have hrepr : Mᴴ = ∑ s, b.repr w s • (b s : Mat) := by
      simpa only [w, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        (congrArg Subtype.val (b.sum_repr w)).symm
    have hMeq : (⟨M, hM⟩ : V) = ∑ s, star (b.repr w s) • f s := Subtype.ext <| by
      simpa [f, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul] using
        congrArg Matrix.conjTranspose hrepr
    rw [hMeq]
    exact Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hf_li hf_span), Fintype.card_fin]

private lemma mul_eq_self_of_idem_range_ts {P Z : Mat} (hPidem : P * P = P)
    (hcol : ∀ j, Z.col j ∈ LinearMap.range P.mulVecLin) : P * Z = Z := by
  ext i j
  obtain ⟨v, hv⟩ := hcol j
  have hfix : P *ᵥ Z.col j = Z.col j := by
    rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPidem]
  have h2 : (P * Z) i j = (P *ᵥ Z.col j) i := by
    rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
  rw [h2, congrFun hfix i]; rfl

private lemma rank_add_le_of_mul_eq_zero_ts {A M : Mat} (h : A * M = 0) :
    A.rank + M.rank ≤ D := by
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hM : M.rank ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin) := Submodule.finrank_mono hle
  change Module.finrank ℂ (LinearMap.range A.mulVecLin) + M.rank ≤ D; omega

/-! ### Engine 3 (left-projected Kraus complement) and slice-refined adjoint kernel -/

/-- **Left-projected Kraus complement bound (all dimensions, without trace preservation).**
If every nonzero matrix \(A \in S_1(K)\) satisfies \(\operatorname{rank}(A) > t\), then for every
matrix \(B \in M_D(\mathbb{C})\),
\(\dim_{\mathbb{C}}((S_1(K)^\dagger)^\perp \cap \operatorname{ran}(C \mapsto B C)) \le
\operatorname{rank}(B) D + (D - \operatorname{rank}(B) - t)(D - t) -
\operatorname{krausRank}(K)\). -/
theorem finrank_orth_conjKrausSpan_inf_range_mulLeft_le_of_forall_rank_gt
    {ι : Type*} (K : ι → Mat) {t : ℕ}
    (hgt : ∀ A ∈ wordSpan K 1, A ≠ 0 → t < A.rank) (B : Mat) :
    Module.finrank ℂ
        ((Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K) ⊓
          LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat) ≤
      B.rank * D + (D - B.rank - t) * (D - t) - krausRank K := by
  have hsum := finrank_map_add_finrank_inf_range_eq (conjKrausSpan K) B (1 : Mat)
  dsimp only at hsum
  have hΦ : (LinearMap.mulLeft ℂ (1 : Mat)ᴴ).comp (LinearMap.mulRight ℂ B) =
      LinearMap.mulRight ℂ B := by ext M i j; simp
  have hΨ : (LinearMap.mulLeft ℂ B).comp (LinearMap.mulRight ℂ (1 : Mat)ᴴ) =
      LinearMap.mulLeft ℂ B := by ext M i j; simp
  rw [hΦ, hΨ, rank_one_mat_ts] at hsum
  let g : conjKrausSpan K →ₗ[ℂ] Mat := (LinearMap.mulRight ℂ B).domRestrict (conjKrausSpan K)
  have hgrn := LinearMap.finrank_range_add_finrank_ker g
  have hgran : LinearMap.range g = (conjKrausSpan K).map (LinearMap.mulRight ℂ B) := by
    ext M; simp [g, Submodule.mem_map]
  have hfin_conj : Module.finrank ℂ (conjKrausSpan K) = krausRank K :=
    finrank_eq_of_conjTranspose_iff_ts
      (fun M hM ↦ (mem_conjKrausSpan_iff K Mᴴ).mpr (by simpa using hM))
      (fun M hM ↦ (mem_conjKrausSpan_iff K M).mp hM)
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker Bᴴ.mulVecLin)
  have hPdim : P.rank = D - B.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Bᴴ.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have hBr : Module.finrank ℂ (LinearMap.range Bᴴ.mulVecLin) = B.rank :=
      Matrix.rank_conjTranspose B
    omega
  let Ksub : Submodule ℂ Mat := (LinearMap.ker g).map (conjKrausSpan K).subtype
  have hKfin : Module.finrank ℂ Ksub = Module.finrank ℂ (LinearMap.ker g) :=
    Submodule.finrank_map_subtype_eq (conjKrausSpan K) (LinearMap.ker g)
  have hKle : Ksub ≤ LinearMap.range (rectTwoSidedMul (1 : Mat) P) := by
    rintro _ ⟨⟨M, _⟩, hMB, rfl⟩
    have hBhMh : Bᴴ * Mᴴ = 0 := by
      have h := congrArg Matrix.conjTranspose (show M * B = 0 from hMB)
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] using h
    have hPMh : P * Mᴴ = Mᴴ := mul_eq_self_of_idem_range_ts hPidem fun j ↦ by
      rw [hPrange]; change Bᴴ *ᵥ Mᴴ.col j = 0
      rw [← Matrix.mulVec_single_one Mᴴ j, Matrix.mulVec_mulVec, hBhMh, Matrix.zero_mulVec]
    have hMP : M * P = M := by
      have h := congrArg Matrix.conjTranspose hPMh
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh] using h
    exact ⟨M, by simpa [rectTwoSidedMul] using hMP⟩
  have hKrank : ∀ M ∈ Ksub, M ≠ 0 → t < M.rank := by
    rintro _ ⟨⟨M, hM⟩, _, rfl⟩ hne
    have hMhne : Mᴴ ≠ 0 := fun h0 ↦ hne (by simpa using congrArg Matrix.conjTranspose h0)
    have h := hgt Mᴴ ((mem_conjKrausSpan_iff K M).mp hM) hMhne
    rwa [Matrix.rank_conjTranspose] at h
  have hker_le := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat)) (B := P) (t := t)
    hKle hKrank
  rw [hKfin, rank_one_mat_ts, hPdim, mul_comm] at hker_le
  rw [hgran, hfin_conj] at hgrn; omega

private lemma finrank_orth_le_mulLeft_add_min_ker {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {B P : Mat} (hB : B ∈ wordSpan K 1) (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    let V := (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K)
    Module.finrank ℂ W ≤
      Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat) +
        min ((D - B.rank - 2) * (D - 2))
          ((B.rank - 1) * (D - B.rank - 1) +
            Module.finrank ℂ (projSupportedSubmodule W P)) := by
  intro W V
  have hPrank : P.rank = D - B.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change Module.finrank ℂ (LinearMap.range P.mulVecLin) = _
    rw [hPrange]; change _ = D - Module.finrank ℂ (LinearMap.range B.mulVecLin); omega
  have hPZ : ∀ Z : Mat, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    mul_eq_self_of_idem_range_ts hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0
      rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, hBZ, Matrix.zero_mulVec]
  let f : W →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ B).domRestrict W
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hran_fin : Module.finrank ℂ (LinearMap.range f) ≤
      Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat) :=
    Submodule.finrank_mono fun _ ⟨⟨Z, hZW⟩, hEq⟩ ↦
      hEq ▸ ⟨mul_mem_orth_conjKrausSpan K hB hZW, Z, rfl⟩
  let KB : Submodule ℂ Mat := (LinearMap.ker f).map W.subtype
  have hKB_fin : Module.finrank ℂ KB = Module.finrank ℂ (LinearMap.ker f) :=
    Submodule.finrank_map_subtype_eq W (LinearMap.ker f)
  have hKB_mem : ∀ Z, Z ∈ KB ↔ Z ∈ W ∧ B * Z = 0 := fun Z ↦ by
    simp only [KB, Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, f, LinearMap.mulLeft_apply]
    exact ⟨by rintro ⟨⟨Z, hZW⟩, hBZ, rfl⟩; exact ⟨hZW, hBZ⟩,
      fun ⟨hZW, hBZ⟩ ↦ ⟨⟨Z, hZW⟩, hBZ, rfl⟩⟩
  have hker1 : Module.finrank ℂ (LinearMap.ker f) ≤ (D - B.rank - 2) * (D - 2) := by
    have hKle : KB ≤ LinearMap.range (rectTwoSidedMul P (1 : Mat)) := fun Z hZ ↦
      ⟨Z, by simpa [rectTwoSidedMul] using hPZ Z ((hKB_mem Z).mp hZ).2⟩
    have hKrank : ∀ M ∈ KB, M ≠ 0 → 2 < M.rank := fun M hM hne ↦ by
      have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
        ((LinearMap.BilinForm.mem_orthogonal_iff).mp ((hKB_mem M).mp hM).1)
      omega
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := (1 : Mat)) (t := 2)
      hKle hKrank
    rwa [hKB_fin, hPrank, rank_one_mat_ts] at h
  let KBadj : Submodule ℂ Mat :=
    { carrier := {Z | Z ∈ W ∧ Z * Bᴴ = 0}
      add_mem' := fun h1 h2 ↦ ⟨W.add_mem h1.1 h2.1, by rw [Matrix.add_mul, h1.2, h2.2, add_zero]⟩
      zero_mem' := ⟨W.zero_mem, by simp⟩
      smul_mem' := fun c _ hZ ↦ ⟨W.smul_mem c hZ.1, by rw [Matrix.smul_mul, hZ.2, smul_zero]⟩ }
  have hKBadj_fin : Module.finrank ℂ KBadj = Module.finrank ℂ KB :=
    finrank_eq_of_conjTranspose_iff_ts
      (fun M hM ↦ by
        obtain ⟨hMW, hBM⟩ := (hKB_mem M).mp hM
        exact ⟨conjTranspose_mem_orth_confSpan_ts K hMW, by
          rw [← Matrix.conjTranspose_mul, hBM, Matrix.conjTranspose_zero]⟩)
      (fun M hM ↦ (hKB_mem Mᴴ).mpr ⟨conjTranspose_mem_orth_confSpan_ts K hM.1, by
        simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hM.2⟩)
  have hZP : ∀ Z ∈ KBadj, Z * P = Z := fun Z hZ ↦ by
    have hBZh : B * Zᴴ = 0 := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hZ.2
    have h1 := congrArg Matrix.conjTranspose (hPZ Zᴴ hBZh)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh] using h1
  let f' : KBadj →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ B).domRestrict KBadj
  have hrn' := LinearMap.finrank_range_add_finrank_ker f'
  have hran'_bound : Module.finrank ℂ (LinearMap.range f') ≤ (B.rank - 1) * (D - B.rank - 1) := by
    have hle' : LinearMap.range f' ≤ LinearMap.range (rectTwoSidedMul B P) := by
      rintro _ ⟨⟨Z, hZ⟩, rfl⟩
      exact ⟨Z, by simp [f', rectTwoSidedMul, Matrix.mul_assoc, hZP Z hZ]⟩
    have hrank' : ∀ M ∈ LinearMap.range f', M ≠ 0 → 1 < M.rank := by
      rintro _ ⟨⟨Z, hZ⟩, rfl⟩ hne
      exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI (mul_mem_orth_conjKrausSpan K hB hZ.1) hne
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := B) (B := P) (t := 1) hle' hrank'
    rwa [hPrank] at h
  have hker'_bound :
      Module.finrank ℂ (LinearMap.ker f') ≤ Module.finrank ℂ (projSupportedSubmodule W P) := by
    rw [← Submodule.finrank_map_subtype_eq KBadj (LinearMap.ker f')]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨Z, hZ⟩, hBZ, rfl⟩
    exact ⟨hZ.1, hPZ Z hBZ, hZP Z hZ⟩
  have hker2 : Module.finrank ℂ (LinearMap.ker f) ≤
      (B.rank - 1) * (D - B.rank - 1) + Module.finrank ℂ (projSupportedSubmodule W P) := by omega
  have hmin := le_min hker1 hker2
  omega

/-- **Slice-refined adjoint-kernel bound (all dimensions, without trace preservation).**
Replaces \((D - b - 2)^2\) in `finrank_orthogonal_confusabilitySpan_le_adjoint_kernel` by the
exact supported slice \(\dim_{\mathbb{C}} W_P\) of the orthogonal projection \(P\) onto
\(\ker B\). -/
theorem finrank_orthogonal_confusabilitySpan_le_adjoint_kernel_projSlice {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {B P : Mat} (hB : B ∈ wordSpan K 1) (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      (B.rank - 1) * (D - 1) + (B.rank - 1) * (D - B.rank - 1) +
        Module.finrank ℂ (projSupportedSubmodule
          ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) := by
  have hmain := finrank_orth_le_mulLeft_add_min_ker K hPI hB hPh hPidem hPrange
  dsimp only at hmain
  let U : Submodule ℂ Mat :=
    (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K) ⊓
      LinearMap.range (LinearMap.mulLeft ℂ B)
  have hV : Module.finrank ℂ U ≤ (B.rank - 1) * (D - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := B) (B := (1 : Mat)) (t := 1)
      (U := U) (by rintro _ ⟨_, C, rfl⟩; exact ⟨C, by simp [rectTwoSidedMul]⟩)
      (fun M hM hne ↦ one_lt_rank_of_mem_orth_conjKrausSpan K hPI hM.1 hne)
    rwa [rank_one_mat_ts] at h
  have hmin := min_le_right ((D - B.rank - 2) * (D - 2))
    ((B.rank - 1) * (D - B.rank - 1) + Module.finrank ℂ
      (projSupportedSubmodule
        ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P))
  change Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K) ⊓
    LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat) ≤ _ at hV
  omega

/-- **Rank-four projection slice bound at \(D = 6\) (without trace preservation).**
For any positivity-improving Kraus family \(K\) on \(M_6(\mathbb{C})\) and any matrix
\(P \in M_6(\mathbb{C})\) of rank \(4\), \(\dim_{\mathbb{C}} W_P \le 3\). -/
theorem finrank_projSupportedSubmodule_le_three_of_eq_six_of_rank_eq_four
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    {P : Matrix (Fin 6) (Fin 6) ℂ} (hP4 : P.rank = 4) :
    Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) P) ≤ 3 := by
  obtain ⟨B, hB, hBPne, hBPle⟩ :=
    exists_mem_wordSpan_one_mul_proj_rank_le K hPI (P := P) (r := 2) (by omega) (by rw [hP4]; omega)
  have hBPpos := one_le_rank_of_ne_zero_ts hBPne
  have hle := finrank_projSupportedSubmodule_le_of_mem_wordSpan_one K hPI P hB
  rw [hP4] at hle; omega

/-- **Codimension at most \(11\) at \(D = 6\) from a rank-at-most-two Kraus operator (without trace
preservation).** -/
theorem finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ wordSpan K 1) (hAne : A ≠ 0) (hA2 : A.rank ≤ 2) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 11 := by
  have hApos := one_le_rank_of_ne_zero_ts hAne
  rcases (show A.rank = 1 ∨ A.rank = 2 by omega) with hA1 | hAeq2
  · exact (finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_exists_rank_one
      K hPI hA hA1).trans (by omega)
  · obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.ker A.mulVecLin)
    have hP4 : P.rank = 4 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      change Module.finrank ℂ (LinearMap.range A.mulVecLin) = 2 at hAeq2; omega
    have hslice := finrank_projSupportedSubmodule_le_three_of_eq_six_of_rank_eq_four K hPI hP4
    have hle := finrank_orthogonal_confusabilitySpan_le_adjoint_kernel_projSlice
      K hPI hA hPh hPidem hPrange
    rw [hAeq2] at hle; omega

/-- **Codimension at most \(13\) at \(D = 6\) for \(\operatorname{krausRank}(K) \ge 13\) (without
trace preservation).** -/
theorem finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six_of_thirteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 13 ≤ krausRank K) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 13 := by
  by_cases hex2 : ∃ A ∈ wordSpan K 1, A ≠ 0 ∧ A.rank ≤ 2
  · obtain ⟨A, hA, hAne, hA2⟩ := hex2
    exact (finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
      K hPI hA hAne hA2).trans (by omega)
  · push Not at hex2
    by_cases hex3 :
        ∃ Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K), Z.rank = 3
    · obtain ⟨Z, hZ, hZ3⟩ := hex3
      obtain ⟨B, hB, hBne, _, hBle⟩ :=
        exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ hZ3
      have hB3 : B.rank = 3 := by have := hex2 B hB hBne; omega
      obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
        exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
      have hP3 : P.rank = 3 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin] at hrn
        change Module.finrank ℂ (LinearMap.range B.mulVecLin) = 3 at hB3; omega
      have hWP0 := finrank_projSupportedSubmodule_eq_zero_of_rank_le_three K hPI hPh (by omega)
      have hV := finrank_orth_conjKrausSpan_inf_range_mulLeft_le_of_forall_rank_gt
        K (t := 2) (fun A hA hAne ↦ hex2 A hA hAne) B
      have hmain := finrank_orth_le_mulLeft_add_min_ker K hPI hB hPh hPidem hPrange
      dsimp only at hmain
      have hmin := min_le_right ((6 - B.rank - 2) * (6 - 2))
        ((B.rank - 1) * (6 - B.rank - 1) + Module.finrank ℂ
          (projSupportedSubmodule
            ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) P))
      rw [hB3] at hV hmain hmin; rw [hWP0] at hmain hmin; omega
    · push Not at hex3
      have hle := finrank_le_mul_sub_of_forall_rank_gt (m := 6) (n := 6) (r := 3)
        ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) fun Z hZ hZne ↦ by
          have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
            ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
          have hne := hex3 Z hZ; omega
      omega

/-! ### Two-shot \(D \le 12\), \(D = 8\), and \(D = 9\) closures -/

private lemma exists_reshaped_twoShot_ortho_ts {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    ∃ X Y : Mat, X ≠ 0 ∧ Y ≠ 0 ∧
      ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
        (Yᴴ * A * X * Bᵀ).trace = 0 := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K 2).mp hbit
  let Y : Mat := Matrix.of fun a b ↦ φ ![a, b]
  let X : Mat := Matrix.of fun c d ↦ ψ ![c, d]
  have hne_of : ∀ f : (Fin 2 → Fin D) → ℂ,
      f ≠ 0 → (Matrix.of fun a b ↦ f ![a, b]) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      rw [show x = ![x 0, x 1] by ext j; fin_cases j <;> rfl]
      exact congrFun (congrFun h0 (x 0)) (x 1)
  refine ⟨X, Y, hne_of ψ hψ, hne_of φ hφ, fun A hA B hB ↦ ?_⟩
  exact (twoShot_trace_eq φ ψ A B).trans (horth ![A, B] (fun j ↦ by fin_cases j <;> simpa))

private lemma twoShot_dim_sum_slices {ι : Type*} (K : ι → Mat) {X Y : Mat}
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
      (Yᴴ * A * X * Bᵀ).trace = 0) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    X.rank * Y.rank ≤
      Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ Mat) +
      Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) := by
  intro W
  set S := confusabilitySpan K
  let Φ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ Yᴴ).comp (LinearMap.mulRight ℂ X)
  let Ψ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ X).comp (LinearMap.mulRight ℂ Yᴴ)
  have hsum := finrank_map_add_finrank_inf_range_eq S X Y
  dsimp only at hsum
  let transEquiv := Matrix.transposeLinearEquiv (Fin D) (Fin D) ℂ ℂ
  have hW₁_le : (S.map Φ).map transEquiv.toLinearMap ≤
      (W ⊓ LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ Mat) := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    refine ⟨?_, Aᵀ, ?_⟩
    · change (Φ A)ᵀ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal S
      rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro B hB; rw [Matrix.traceBilinForm_apply]
      have ht : (B * (Φ A)ᵀ).trace = (Φ A * Bᵀ).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [ht]; change (Yᴴ * (A * X) * Bᵀ).trace = 0
      rw [← Matrix.mul_assoc Yᴴ A X]; exact horth A hA B hB
    · change Xᵀ * Aᵀ * (Yᵀ)ᴴ = (Yᴴ * (A * X))ᵀ
      have hYt : (Yᵀ)ᴴ = (Yᴴ)ᵀ := by ext a b; simp
      rw [hYt, ← Matrix.transpose_mul, ← Matrix.transpose_mul]
  have hW₁_fin : Module.finrank ℂ (S.map Φ) ≤
      Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ Mat) := by
    rw [← LinearEquiv.finrank_map_eq transEquiv (S.map Φ)]
    exact Submodule.finrank_mono hW₁_le
  have hΨeq : LinearMap.range Ψ = LinearMap.range (rectTwoSidedMul X Yᴴ) := by
    rw [show Ψ = rectTwoSidedMul X Yᴴ from mulLeft_comp_mulRight_eq_rectTwoSidedMul X Yᴴ]
  rw [hΨeq] at hsum
  change Module.finrank ℂ (S.map Φ) +
    Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) =
    X.rank * Y.rank at hsum
  omega

private lemma slice_swap_finrank {ι : Type*} (K : ι → Mat) (P Q : Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul P Qᴴ) : Submodule ℂ Mat) =
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul Q Pᴴ) : Submodule ℂ Mat) :=
  finrank_eq_of_conjTranspose_iff_ts
    (fun _ ⟨hMW, C, hC⟩ ↦ ⟨conjTranspose_mem_orth_confSpan_ts K hMW, Cᴴ, by
      rw [← hC]; simp [rectTwoSidedMul, Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩)
    (fun _ ⟨hMW, C, hC⟩ ↦ ⟨conjTranspose_mem_orth_confSpan_ts K hMW, Cᴴ, by
      rw [← hC]; simp [rectTwoSidedMul, Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩)

private lemma slice_bound_of_rank_six (hD : D ≤ 12) {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {X Y : Mat} (hX6 : X.rank = 6)
    (hY2 : 2 ≤ Y.rank) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤ 3 * Y.rank - 3 := by
  have h6D : 6 ≤ D := hX6 ▸ Matrix.rank_le_height X
  obtain ⟨B, hB, hBXne, hBXle⟩ :=
    exists_mem_wordSpan_one_mul_rect_rank_le K hPI (s := 4) X (by omega) (by rw [hX6]; omega)
  have hBXpos := one_le_rank_of_ne_zero_ts hBXne
  have hle := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI X Y hB
  rw [hX6, Nat.sub_sub] at hle
  zify [hBXpos, show 1 ≤ Y.rank by omega, hY2, show (B * X).rank + 2 ≤ 6 by omega,
    show 3 ≤ 3 * Y.rank by omega] at hle ⊢
  nlinarith

private lemma slice_bound_of_rank_seven_seven (hD : D ≤ 12) {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {X Y : Mat}
    (hX7 : X.rank = 7) (hY7 : Y.rank = 7) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤ 24 := by
  have h7D : 7 ≤ D := hX7 ▸ Matrix.rank_le_height X
  obtain ⟨B, hB, hBXne, hBXle⟩ :=
    exists_mem_wordSpan_one_mul_rect_rank_le K hPI (s := 5) X (by omega) (by rw [hX7]; omega)
  have hBXpos := one_le_rank_of_ne_zero_ts hBXne
  have hle := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI X Y hB
  rw [hX7, hY7] at hle; omega

private lemma not_twoShot_ortho_of_rank_six_or_seven_seven (hD : D ≤ 12) {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {X Y : Mat}
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
      (Yᴴ * A * X * Bᵀ).trace = 0)
    (hcases : (X.rank = 6 ∧ 2 ≤ Y.rank) ∨ (Y.rank = 6 ∧ 2 ≤ X.rank) ∨
      (X.rank = 7 ∧ Y.rank = 7)) : False := by
  have hsum := twoShot_dim_sum_slices K horth
  dsimp only at hsum
  rcases hcases with ⟨hX6, hY2⟩ | ⟨hY6, hX2⟩ | ⟨hX7, hY7⟩
  · have h1 := slice_bound_of_rank_six hD K hPI (X := Xᵀ) (Y := Yᵀ)
      (by rwa [Matrix.rank_transpose]) (by rwa [Matrix.rank_transpose])
    have h2 := slice_bound_of_rank_six hD K hPI hX6 hY2
    rw [Matrix.rank_transpose] at h1; rw [hX6] at hsum; omega
  · rw [slice_swap_finrank K Xᵀ Yᵀ, slice_swap_finrank K X Y] at hsum
    have h1 := slice_bound_of_rank_six hD K hPI (X := Yᵀ) (Y := Xᵀ)
      (by rwa [Matrix.rank_transpose]) (by rwa [Matrix.rank_transpose])
    have h2 := slice_bound_of_rank_six hD K hPI hY6 hX2
    rw [Matrix.rank_transpose] at h1; rw [hY6] at hsum; omega
  · have h1 := slice_bound_of_rank_seven_seven hD K hPI (X := Xᵀ) (Y := Yᵀ)
      (by rwa [Matrix.rank_transpose]) (by rwa [Matrix.rank_transpose])
    have h2 := slice_bound_of_rank_seven_seven hD K hPI hX7 hY7
    rw [hX7, hY7] at hsum; omega

/-- **Two-shot zero-error vanishing through codimension \(27\) for \(D \le 12\) (without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_le_twelve_of_codim_le_twentySeven (hD : D ≤ 12)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 27) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho_ts K hbit
  obtain ⟨hX5, hY5⟩ := five_le_rank_of_twoShot_ortho K hPI hXne hYne horth
  obtain ⟨hineq, _, _, h48⟩ := rank_bounds_of_twoShot_ortho K hPI hXne hYne horth
  have hsum := twoShot_dim_sum_slices K horth
  dsimp only at hsum
  have hadd := finrank_orth_add_confSpan_ts K
  have hW27 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 27 := by omega
  have h1 : Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ Mat) ≤ 27 :=
    (Submodule.finrank_mono inf_le_left).trans hW27
  have h2 : Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤ 27 :=
    (Submodule.finrank_mono inf_le_left).trans hW27
  have h54 : X.rank * Y.rank ≤ 54 := by omega
  have hnot5X : X.rank ≠ 5 := fun h5 ↦ by rw [h5] at hineq h54; omega
  have hnot5Y : Y.rank ≠ 5 := fun h5 ↦ by rw [h5] at hineq h54; omega
  have hlt8 : X.rank ≤ 7 ∨ Y.rank ≤ 7 := by by_contra h; push Not at h; nlinarith
  have hcases : (X.rank = 6 ∧ 2 ≤ Y.rank) ∨ (Y.rank = 6 ∧ 2 ≤ X.rank) ∨
      (X.rank = 7 ∧ Y.rank = 7) := by
    rcases hlt8 with hx7 | hy7
    · rcases (show X.rank = 6 ∨ X.rank = 7 by omega) with h6 | h7
      · exact Or.inl ⟨h6, by omega⟩
      · rw [h7] at h54; rcases (show Y.rank = 6 ∨ Y.rank = 7 by omega) with hy6 | hy7'
        · exact Or.inr (Or.inl ⟨hy6, by omega⟩)
        · exact Or.inr (Or.inr ⟨h7, hy7'⟩)
    · rcases (show Y.rank = 6 ∨ Y.rank = 7 by omega) with h6 | h7
      · exact Or.inr (Or.inl ⟨h6, by omega⟩)
      · rw [h7] at h54; rcases (show X.rank = 6 ∨ X.rank = 7 by omega) with hx6 | hx7'
        · exact Or.inl ⟨hx6, by omega⟩
        · exact Or.inr (Or.inr ⟨hx7', h7⟩)
  exact not_twoShot_ortho_of_rank_six_or_seven_seven hD K hPI horth hcases

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_le_twelve_of_codim_le_twentySeven`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_le_twelve_of_codim_le_twentySeven (hD : D ≤ 12)
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n)) + 27) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_le_twelve_of_codim_le_twentySeven hD (block K n) hPI hcodim

/-- **Full-rank forcing for two-shot witnesses at \(D = 8\) (without trace preservation).**
Every nonzero two-shot orthogonal pair \(X, Y \in M_8(\mathbb{C})\) for a positivity-improving
Kraus family on \(M_8(\mathbb{C})\) is invertible: \(\operatorname{rank}(X) = 8\) and
\(\operatorname{rank}(Y) = 8\). -/
theorem rank_eq_eight_of_twoShot_ortho_of_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 8) (Fin 8) ℂ) (hPI : IsPositivityImproving (mapLM K))
    {X Y : Matrix (Fin 8) (Fin 8) ℂ} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
      (Yᴴ * A * X * Bᵀ).trace = 0) :
    X.rank = 8 ∧ Y.rank = 8 := by
  obtain ⟨hX5, hY5⟩ := five_le_rank_of_twoShot_ortho K hPI hXne hYne horth
  obtain ⟨hineq, _, _, _⟩ := rank_bounds_of_twoShot_ortho K hPI hXne hYne horth
  have hXle : X.rank ≤ 8 := Matrix.rank_le_height X
  have hYle : Y.rank ≤ 8 := Matrix.rank_le_height Y
  have h78 : ∀ P Q : Matrix (Fin 8) (Fin 8) ℂ, P.rank = 7 → Q.rank = 8 →
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.range (rectTwoSidedMul P Qᴴ) : Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ)) ≤ 27 := by
    intro P Q hP7 hQ8
    obtain ⟨B, hB, hBPne, hBPle⟩ :=
      exists_mem_wordSpan_one_mul_rect_rank_le K hPI (s := 4) P (by omega) (by rw [hP7]; omega)
    have hBPpos := one_le_rank_of_ne_zero_ts hBPne
    have hle := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI P Q hB
    rw [hP7, hQ8] at hle; omega
  by_contra hne
  have hsum := twoShot_dim_sum_slices K horth
  dsimp only at hsum
  have hnot5X : X.rank ≠ 5 := fun h5 ↦ by rw [h5] at hineq; omega
  have hnot5Y : Y.rank ≠ 5 := fun h5 ↦ by rw [h5] at hineq; omega
  rcases (show (X.rank = 6 ∧ 2 ≤ Y.rank) ∨ (Y.rank = 6 ∧ 2 ≤ X.rank) ∨
      (X.rank = 7 ∧ Y.rank = 7) ∨ (X.rank = 7 ∧ Y.rank = 8) ∨
      (X.rank = 8 ∧ Y.rank = 7) by omega) with h67 | h67 | h67 | ⟨hX7, hY8⟩ | ⟨hX8, hY7⟩
  · exact not_twoShot_ortho_of_rank_six_or_seven_seven (by omega) K hPI horth (Or.inl h67)
  · exact not_twoShot_ortho_of_rank_six_or_seven_seven (by omega) K hPI horth (Or.inr (Or.inl h67))
  · exact not_twoShot_ortho_of_rank_six_or_seven_seven (by omega) K hPI horth (Or.inr (Or.inr h67))
  · have h1 := h78 Xᵀ Yᵀ (by rwa [Matrix.rank_transpose]) (by rwa [Matrix.rank_transpose])
    have h2 := h78 X Y hX7 hY8
    rw [hX7, hY8] at hsum; omega
  · rw [slice_swap_finrank K Xᵀ Yᵀ, slice_swap_finrank K X Y] at hsum
    have h1 := h78 Yᵀ Xᵀ (by rwa [Matrix.rank_transpose]) (by rwa [Matrix.rank_transpose])
    have h2 := h78 Y X hY7 hX8
    rw [hX8, hY7] at hsum; omega

/-- **Two-shot zero-error vanishing through codimension \(31\) at \(D = 8\) (without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    (hcodim : 8 ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 31) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho_ts K hbit
  obtain ⟨hX8, hY8⟩ := rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI hXne hYne horth
  have hsum := twoShot_dim_sum_slices K horth
  dsimp only at hsum
  have hadd := finrank_orth_add_confSpan_ts K
  have hW31 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)) ≤ 31 := by omega
  have h1 : Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ _) ≤ 31 :=
    (Submodule.finrank_mono inf_le_left).trans hW31
  have h2 : Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ _) ≤ 31 :=
    (Submodule.finrank_mono inf_le_left).trans hW31
  rw [hX8, hY8] at hsum; omega

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_codim_le_thirtyOne
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : 8 ^ 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n)) + 31) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne (block K n) hPI hcodim

/-- **Two-shot zero-error closure for \(D \le 8\) from a rank-at-most-three Kraus operator
(without trace preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three (hD : D ≤ 8)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {A : Mat} (hA : A ∈ wordSpan K 1) (hAne : A ≠ 0) (hA3 : A.rank ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  by_cases hD7 : D ≤ 7
  · exact not_hasKShotZeroErrorBit_two_of_le_seven hD7 K hPI
  · have hD8 : D = 8 := by omega
    subst hD8
    by_cases hA2 : A.rank ≤ 2
    · exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_two (le_refl 8)
        K hPI hA hAne hA2
    · have hAeq3 : A.rank = 3 := by omega
      obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
        exists_orthProj_onto_submodule (LinearMap.ker A.mulVecLin)
      have hP5 : P.rank = 5 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin] at hrn
        change Module.finrank ℂ (LinearMap.range A.mulVecLin) = 3 at hAeq3; omega
      have hWP8 := finrank_projSupportedSubmodule_le_eight_of_rank_eq_five (by omega) K hPI hP5
      have hW30 := finrank_orthogonal_confusabilitySpan_le_adjoint_kernel_projSlice
        K hPI hA hPh hPidem hPrange
      rw [hAeq3] at hW30
      have hadd := finrank_orth_add_confSpan_ts K
      exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne K hPI (by omega)

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_le_eight_of_exists_rank_le_three (hD : D ≤ 8)
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    {A : Mat} (hA : A ∈ wordSpan (block K n) 1) (hAne : A ≠ 0) (hA3 : A.rank ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three hD
    (block K n) hPI hA hAne hA3

/-- **Two-shot zero-error closure at \(D = 8\) from a rank-five Kraus operator (without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_exists_rank_five
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    {A : Matrix (Fin 8) (Fin 8) ℂ} (hA : A ∈ wordSpan K 1) (hA5 : A.rank = 5) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  by_cases hex3 : ∃ B ∈ wordSpan K 1, B ≠ 0 ∧ B.rank ≤ 3
  · obtain ⟨B, hB, hBne, hB3⟩ := hex3
    exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
      (le_refl 8) K hPI hB hBne hB3
  · push Not at hex3
    have hkr := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
    obtain ⟨P, hPh, hPidem, _, hPrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.ker A.mulVecLin)
    have hmain := finrank_orth_le_mulLeft_add_min_ker K hPI hA hPh hPidem hPrange
    dsimp only at hmain
    have hV := finrank_orth_conjKrausSpan_inf_range_mulLeft_le_of_forall_rank_gt
      K (t := 3) (fun B hB hBne ↦ hex3 B hB hBne) A
    have hmin := min_le_left ((8 - A.rank - 2) * (8 - 2))
      ((A.rank - 1) * (8 - A.rank - 1) + Module.finrank ℂ
        (projSupportedSubmodule
          ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)) P))
    rw [hA5] at hV hmain hmin
    have hadd := finrank_orth_add_confSpan_ts K
    exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne K hPI (by omega)

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_eq_eight_of_exists_rank_five`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_exists_rank_five
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    {A : Matrix (Fin 8) (Fin 8) ℂ} (hA : A ∈ wordSpan (block K n) 1) (hA5 : A.rank = 5) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_exists_rank_five (block K n) hPI hA hA5

/-- **Two-shot zero-error closure at \(D = 8\) for \(\operatorname{krausRank}(K) \ge 18\) (without
trace preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_eighteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 18 ≤ krausRank K) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  by_cases hex3 : ∃ B ∈ wordSpan K 1, B ≠ 0 ∧ B.rank ≤ 3
  · obtain ⟨B, hB, hBne, hB3⟩ := hex3
    exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
      (le_refl 8) K hPI hB hBne hB3
  · push Not at hex3
    have hex4 : ∃ B ∈ wordSpan K 1, B ≠ 0 ∧ B.rank ≤ 4 := by
      by_contra hall; push Not at hall
      have hle := finrank_le_mul_sub_of_forall_rank_gt (m := 8) (n := 8) (r := 4)
        (wordSpan K 1) hall
      change krausRank K ≤ (8 - 4) * (8 - 4) at hle; omega
    obtain ⟨B, hB, hBne, hBle⟩ := hex4
    have hB4 : B.rank = 4 := by have := hex3 B hB hBne; omega
    obtain ⟨P, hPh, hPidem, _, hPrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
    have hmain := finrank_orth_le_mulLeft_add_min_ker K hPI hB hPh hPidem hPrange
    dsimp only at hmain
    have hV := finrank_orth_conjKrausSpan_inf_range_mulLeft_le_of_forall_rank_gt
      K (t := 3) (fun A hA hAne ↦ hex3 A hA hAne) B
    have hmin := min_le_left ((8 - B.rank - 2) * (8 - 2))
      ((B.rank - 1) * (8 - B.rank - 1) + Module.finrank ℂ
        (projSupportedSubmodule
          ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)) P))
    rw [hB4] at hV hmain hmin
    have hadd := finrank_orth_add_confSpan_ts K
    exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne K hPI (by omega)

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_eq_eight_of_eighteen_le_krausRank`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_eighteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) (hr : 18 ≤ krausRank (block K n)) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_eighteen_le_krausRank (block K n) hPI hr

/-- **Two-shot zero-error closure for \(D \le 9\) from a rank-two Kraus operator (without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_le_nine_of_exists_rank_eq_two (hD : D ≤ 9)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {A : Mat} (hA : A ∈ wordSpan K 1) (hA2 : A.rank = 2) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  have hAne : A ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hA2; omega
  by_cases hD8 : D ≤ 8
  · exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_two
      hD8 K hPI hA hAne (by omega)
  · have hD9 : D = 9 := by omega
    subst hD9
    intro hbit
    obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho_ts K hbit
    obtain ⟨hAX, _, hAY, _⟩ :=
      mul_eq_zero_of_twoShot_ortho_of_rank_le_two K hPI hXne hYne horth hA (by omega)
    have hXle7 : X.rank ≤ 7 := by have := rank_add_le_of_mul_eq_zero_ts hAX; omega
    have hYle7 : Y.rank ≤ 7 := by have := rank_add_le_of_mul_eq_zero_ts hAY; omega
    obtain ⟨_, _, hsum14, _⟩ := rank_bounds_of_twoShot_ortho K hPI hXne hYne horth
    exact not_twoShot_ortho_of_rank_six_or_seven_seven (by omega) K hPI horth
      (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_le_nine_of_exists_rank_eq_two`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_le_nine_of_exists_rank_eq_two (hD : D ≤ 9)
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    {A : Mat} (hA : A ∈ wordSpan (block K n) 1) (hA2 : A.rank = 2) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_le_nine_of_exists_rank_eq_two hD (block K n) hPI hA hA2

end Kraus

end
