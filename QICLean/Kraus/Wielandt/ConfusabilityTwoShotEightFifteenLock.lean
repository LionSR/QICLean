/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityLeftKernelRigidity

/-!
# Exact \(D = 8, r = 15, \dim W = 33\) two-shot filtration lock and boundary closures

Locks the filtration, projection-kernel, and compression invariants of the remaining
\(D = 8, \dim_{\mathbb{C}} S(K)^\perp \ge 33\) two-shot zero-error frontier (without trace
preservation):

1. **Exact filtration lock (`Kraus.exactFiltration_of_twoShot_eq_eight_of_thirtyThree_le_codim`):**
   under `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8\) with \(\dim_{\mathbb{C}} W \ge 33\),
   every rank-\(4\) Kraus operator \(B \in S_1(K)\) with orthogonal projections \(P\) onto
   \(\ker B\) and \(P'\) onto \(\operatorname{ran} B\) forces
   \(\dim_{\mathbb{C}} W = 33\), \(\operatorname{krausRank}(K) = 15\),
   \(B W = V \cap \operatorname{ran}(Z \mapsto B Z)\) (dimension \(21\)),
   \(\dim_{\mathbb{C}} K_B = 12\),
   \(\dim_{\mathbb{C}} K_{P'}^{\mathrm{left}} = \dim_{\mathbb{C}} K_{1 - P'}^{\mathrm{left}}
   = 4\), \(3 \le \dim_{\mathbb{C}} W_P \le 4\), \(8 \le \dim_{\mathbb{C}} U' \le 9\),
   \(12 \le \dim_{\mathbb{C}}(Q W Q) \le 13\), \(\operatorname{rank}(A P) \ge 3\) for every
   \(A \in S_1(K)\) with \(A P \neq 0\), and
   \(3 \le \dim_{\mathbb{C}} K_P^{\mathrm{right}} \le 4\).
2. **Pairwise kernel-intersection ceiling
   (`Kraus.finrank_ker_inf_ker_le_one_of_twoShot_eq_eight_of_thirtyThree_le_codim`):**
   any two linearly independent operators \(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) for a
   rank-\(4\) idempotent \(Q'\) satisfy \(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) \le 1\).
3. **Boundary two-shot closure:** closes
   \(\dim_{\mathbb{C}} K_{B^\dagger}^{\mathrm{left}} \le 3\) at
   \(D = 8, \dim_{\mathbb{C}} W \ge 33\).

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `exactFiltration_of_twoShot_eq_eight_of_thirtyThree_le_codim`
* `finrank_ker_inf_ker_le_one_of_twoShot_eq_eight_of_thirtyThree_le_codim`
* `not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_leftKernel_le_three`

## References

* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat8" => Matrix (Fin 8) (Fin 8) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-! ### Auxiliary two-shot orthogonality and left-kernel squeeze lemmas -/

private lemma ker_mulLeft_conjTranspose_eq_proj_fifteen {B P' : Mat8}
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) = LinearMap.ker (LinearMap.mulLeft ℂ P') := by
  ext A; simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply]; constructor
  · intro hBhA; ext i j
    obtain ⟨v, hv⟩ : P'.col i ∈ LinearMap.range B.mulVecLin :=
      hP'range ▸ ⟨Pi.single i 1, by ext a; simp⟩
    have h1 : (P' * A) i j = dotProduct (star (P'.col i)) (A.col j) := by
      simp [Matrix.mul_apply, dotProduct, col_apply,
        fun k ↦ by simpa [conjTranspose_apply] using congrFun (congrFun hP'h.symm i) k]
    rw [h1, ← hv, mulVecLin_apply, star_mulVec, ← dotProduct_mulVec,
      show Bᴴ *ᵥ A.col j = 0 by rw [← col_mul_eq_mulVec_col, hBhA]; rfl, dotProduct_zero]; rfl
  · intro hPA
    have hBhP : Bᴴ * P' = Bᴴ := by
      simpa only [conjTranspose_mul, hP'h] using congrArg conjTranspose
        (proj_mul_eq_self_of_col_mem_range hP'idem fun b ↦
          hP'range.symm ▸ ⟨Pi.single b 1, by ext c; simp⟩)
    rw [← hBhP, mul_assoc, hPA, mul_zero]

private lemma leftKernel_squeeze_of_rank_four_fifteen {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    (hW33 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)) = 33)
    (hr15 : krausRank K = 15)
    {B P P' : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
    let V := (Matrix.traceBilinForm (Fin 8)).orthogonal (conjKrausSpan K)
    W.map (LinearMap.mulLeft ℂ B) =
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) ∧
    Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) = 21 ∧
    Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) = 12 ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) = 4 := by
  intro W V
  change Module.finrank ℂ W = 33 at hW33
  have hP4 : P.rank = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  have hP'4 : P'.rank = 4 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin, hB4]
  have hKP'_le4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) ≤ 4 :=
    finrank_leftKernel_le_four_of_twoShot_eq_eight K hPI hbit hP'h hP'idem hP'4
  have hVB_eq := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem hP'range
  rw [hB4] at hVB_eq
  change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) +
    krausRank K = _ at hVB_eq
  have hBW_le_VB : W.map (LinearMap.mulLeft ℂ B) ≤
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) := by
    rintro _ ⟨Z, hZW, rfl⟩; exact ⟨mul_mem_orth_conjKrausSpan K hB hZW, Z, rfl⟩
  have hBW_le : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) ≤
      Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) :=
    Submodule.finrank_mono hBW_le_VB
  have hPZ_of_BZ : ∀ Z : Mat8, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0
      rw [← mulVec_single_one Z j, mulVec_mulVec, hBZ, zero_mulVec]
  have hKB_le12 : Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) ≤
      12 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := (1 : Mat8)) (t := 2)
      (U := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B))
      (fun Z hZ ↦ ⟨Z, by change P * Z * 1 = Z; rw [mul_one]; exact hPZ_of_BZ Z hZ.2⟩)
      (fun Z hZ hne ↦ by
        have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1); omega)
    rw [hP4, Matrix.rank_one, Fintype.card_fin] at h; omega
  have hrnB := finrank_map_add_inf_ker W (LinearMap.mulLeft ℂ B)
  change Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) + _ = Module.finrank ℂ W at hrnB
  have hBW21 : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) = 21 := by omega
  have hKB12 : Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) =
      12 := by omega
  have hKP'4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) = 4 := by omega
  have hBW_eq_VB : W.map (LinearMap.mulLeft ℂ B) =
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) :=
    Submodule.eq_of_le_of_finrank_eq hBW_le_VB (by omega)
  exact ⟨hBW_eq_VB, hBW21, hKB12, hKP'4⟩

/-! ### Exact \(D = 8, r = 15, \dim W = 33\) filtration lock -/

/-- **Exact \(D = 8, r = 15, \dim W = 33\) two-shot filtration lock (without trace preservation).**
Under `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8\) with \(\dim_{\mathbb{C}} W \ge 33\), any
rank-\(4\) operator \(B \in S_1(K)\) with orthogonal projections \(P\) onto \(\ker B\) and \(P'\)
onto \(\operatorname{ran} B\) forces \(\dim_{\mathbb{C}} W = 33\),
\(\operatorname{krausRank}(K) = 15\), \(B W = V \cap \operatorname{ran}(Z \mapsto B Z)\)
(dim \(21\)), \(\dim_{\mathbb{C}} K_B = 12\),
\(\dim_{\mathbb{C}} K_{P'}^{\mathrm{left}} = \dim_{\mathbb{C}} K_{1 - P'}^{\mathrm{left}} = 4\),
\(3 \le \dim_{\mathbb{C}} W_P \le 4\), \(8 \le \dim_{\mathbb{C}} U' \le 9\),
\(12 \le \dim_{\mathbb{C}}(Q W Q) \le 13\), \(\operatorname{rank}(A P) \ge 3\) for all
\(A \in S_1(K)\) with \(A P \neq 0\), and \(3 \le \dim_{\mathbb{C}} K_P^{\mathrm{right}} \le 4\). -/
theorem exactFiltration_of_twoShot_eq_eight_of_thirtyThree_le_codim {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    (hW33 : 33 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)))
    {B P P' : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
    let V := (Matrix.traceBilinForm (Fin 8)).orthogonal (conjKrausSpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    let KB : Submodule ℂ Mat8 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    Module.finrank ℂ W = 33 ∧ krausRank K = 15 ∧
    W.map (LinearMap.mulLeft ℂ B) =
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) ∧
    Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) = 21 ∧
    Module.finrank ℂ KB = 12 ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) = 4 ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) : Submodule ℂ Mat8) = 4 ∧
    3 ≤ Module.finrank ℂ (projSupportedSubmodule W P) ∧
    Module.finrank ℂ (projSupportedSubmodule W P) ≤ 4 ∧
    8 ≤ Module.finrank ℂ U' ∧ Module.finrank ℂ U' ≤ 9 ∧
    12 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) ∧
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) ≤ 13 ∧
    (∀ A ∈ wordSpan K 1, A * P ≠ 0 → 3 ≤ (A * P).rank) ∧
    3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ≤ 4 := by
  intro W V W₀ U' KB
  change 33 ≤ Module.finrank ℂ W at hW33
  have h48 :=
    finrank_orthogonal_confusabilitySpan_add_krausRank_le_fortyEight_of_twoShot_eq_eight K hPI hbit
  have hkr15 : 15 ≤ krausRank K := by
    have := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI; omega
  have hW_eq33 : Module.finrank ℂ W = 33 := by change Module.finrank ℂ W + _ ≤ 48 at h48; omega
  have hr_eq15 : krausRank K = 15 := by change Module.finrank ℂ W + _ ≤ 48 at h48; omega
  have hP4 : P.rank = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  set Q : Mat8 := 1 - P
  have hQ4 : Q.rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  obtain ⟨hBW_eq_VB, hBW21, hKB12, hKP'4⟩ := leftKernel_squeeze_of_rank_four_fifteen
    K hPI hbit hW_eq33 hr_eq15 hB hB4 hPidem hPrange hP'h hP'idem hP'range
  change Module.finrank ℂ KB = 12 at hKB12
  -- Complementary left-kernel dimension dim K_{1 - P'}^{left} = 4
  have hKQ'4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) : Submodule ℂ Mat8) = 4 := by
    have hKP'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) ≠ ⊥ :=
      fun h0 ↦ by rw [h0, finrank_bot] at hKP'4; omega
    obtain ⟨D, ⟨hD, hP'D⟩, hDne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKP'ne
    set Q' : Mat8 := 1 - P'
    have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
    have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
    have hP'4 : P'.rank = 4 := by
      rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin, hB4]
    have hQ'4 : Q'.rank = 4 := by rw [rank_one_sub_idem hP'idem, hP'4]
    have hQ'D : Q' * D = D := by simp [Q', sub_mul, show P' * D = 0 from hP'D]
    have hD_ge4 : 4 ≤ D.rank :=
      four_le_rank_of_mem_wordSpan_one_of_twoShot (le_refl 8) K hPI hbit _ hD hDne
    have hD4 : D.rank = 4 := le_antisymm ((hQ'D ▸ rank_mul_le_left Q' D).trans_eq hQ'4) hD_ge4
    have hQ'range : LinearMap.range Q'.mulVecLin = LinearMap.range D.mulVecLin :=
      (Submodule.eq_of_le_of_finrank_eq
        (by rintro _ ⟨v, rfl⟩; exact ⟨D *ᵥ v, by
              change Q' *ᵥ (D *ᵥ v) = D *ᵥ v; rw [mulVec_mulVec, hQ'D]⟩)
        (by simp only [Matrix.finrank_range_mulVecLin]; omega)).symm
    obtain ⟨PD, _, hPDidem, _, hPDrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.ker D.mulVecLin)
    exact (leftKernel_squeeze_of_rank_four_fifteen K hPI hbit hW_eq33 hr_eq15 hD hD4
      hPDidem hPDrange hQ'h hQ'idem hQ'range).2.2.2
  -- Filtration bounds on W_P, U', and Q W Q
  have hPZ_of_BZ : ∀ Z : Mat8, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0
      rw [← mulVec_single_one Z j, mulVec_mulVec, hBZ, zero_mulVec]
  have hWP_le4 : Module.finrank ℂ (projSupportedSubmodule W P) ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := P) (t := 2)
      (U := projSupportedSubmodule W P)
      (fun Z hZ ↦ ⟨Z, by change P * Z * P = Z; rw [hZ.2.1, hZ.2.2]⟩)
      (fun Z hZ hne ↦ by
        have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1); omega)
    rw [hP4] at h; omega
  have hS2 := two_lt_rank_of_mem_confusabilitySpan_of_twoShot_eq_eight K hPI hbit
  have hQ_ge12 : 12 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) := by
    have h := finrank_range_projCompress_ge_of_confusabilitySpan_rank_gt K hS2
      (show Qᴴ = Q by simp [Q, hPh])
    change Q.rank ^ 2 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + (Q.rank - 2) ^ 2 at h
    rw [hQ4] at h; omega
  set KBadj : Submodule ℂ Mat8 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
  have hKBadj12 : Module.finrank ℂ KBadj = 12 := hKB12 ▸ finrank_eq_of_conjTranspose_iff
    (fun Z hZ ↦ ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZ.1, by
      change Zᴴ * Bᴴ = 0; rw [← conjTranspose_mul, show B * Z = 0 from hZ.2, conjTranspose_zero]⟩)
    (fun Z hZ ↦ ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZ.1, by
      change B * Zᴴ = 0
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Bᴴ = 0 from hZ.2)⟩)
  have hZP_of_adj : ∀ Z ∈ KBadj, Z * P = Z := fun Z hZ ↦ by
    have hBZh : B * Zᴴ = 0 := by
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Bᴴ = 0 from hZ.2)
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hPh] using
      congrArg conjTranspose (hPZ_of_BZ Zᴴ hBZh)
  have hKBadj_le_W₀ : KBadj ≤ W₀ := fun Z hZ ↦ ⟨⟨Z, hZ.1⟩, by
    change Q * Z * Q = 0; rw [mul_assoc, show Z * Q = 0 by simp [Q, mul_sub, hZP_of_adj Z hZ],
      mul_zero], rfl⟩
  have hU'_WP : 12 ≤ Module.finrank ℂ U' + Module.finrank ℂ (projSupportedSubmodule W P) := by
    have hrn := finrank_map_add_inf_ker KBadj (LinearMap.mulLeft ℂ Q)
    have hran_le : Module.finrank ℂ (KBadj.map (LinearMap.mulLeft ℂ Q)) ≤ Module.finrank ℂ U' :=
      Submodule.finrank_mono fun _ ⟨Z, hZ, hEq⟩ ↦ ⟨Z, hKBadj_le_W₀ hZ, hEq⟩
    have hker_le : Module.finrank ℂ (KBadj ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q) :
        Submodule ℂ Mat8) ≤ Module.finrank ℂ (projSupportedSubmodule W P) :=
      Submodule.finrank_mono fun Z ⟨hZ, hQZ⟩ ↦ ⟨hZ.1, by
        have h1 : (1 - P) * Z = 0 := hQZ; rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm,
        hZP_of_adj Z hZ⟩
    omega
  obtain ⟨hdimW, _, _, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  change Module.finrank ℂ W = Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) +
    Module.finrank ℂ U' + Module.finrank ℂ KB at hdimW
  -- Rank-3 right-projection forcing and right-kernel bounds
  have hAP_ge3 : ∀ A ∈ wordSpan K 1, A * P ≠ 0 → 3 ≤ (A * P).rank := fun A hA hAPne ↦ by
    by_contra hlt
    have hpos := one_le_rank_of_ne_zero hAPne
    have hle := finrank_kerMulLeft_le_of_mulRight_rank K hPI hPidem hPrange hA
    change Module.finrank ℂ KB ≤ _ at hle
    rw [hP4] at hle
    rcases (show (A * P).rank = 1 ∨ (A * P).rank = 2 by omega) with h1 | h2
    · rw [h1] at hle; omega
    · rw [h2] at hle; omega
  have hKP_le4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ≤ 4 :=
    finrank_rightKernel_le_four_of_twoShot_eq_eight K hPI hbit hPh hPidem hP4
  have hKP_ge3 : 3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) := by
    have h := finrank_le_finrank_inf_ker_mulRight_add (P := P) (t := 2) (wordSpan K 1) hAP_ge3
    rw [hP4] at h
    change krausRank K ≤ _ at h
    omega
  exact ⟨hW_eq33, hr_eq15, hBW_eq_VB, hBW21, hKB12, hKP'4, hKQ'4,
    by omega, hWP_le4, by omega, by omega, hQ_ge12, by omega, hAP_ge3, hKP_ge3, hKP_le4⟩

/-! ### Pairwise kernel-intersection ceiling -/

/-- **Pairwise kernel-intersection ceiling at \(D = 8, \dim W \ge 33\) two-shot (without trace
preservation).** Under `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8\) with
\(\dim_{\mathbb{C}} W \ge 33\), any two linearly independent operators
\(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) for a rank-\(4\) idempotent \(Q'\) satisfy
\(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) \le 1\). -/
theorem finrank_ker_inf_ker_le_one_of_twoShot_eq_eight_of_thirtyThree_le_codim {ι : Type*}
    [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    (hW33 : 33 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)))
    {Q' C₁ C₂ : Mat8} (hQ'idem : Q' * Q' = Q') (hQ'4 : Q'.rank = 4)
    (hC₁ : C₁ ∈ wordSpan K 1) (hQ'C₁ : Q' * C₁ = 0)
    (hC₂ : C₂ ∈ wordSpan K 1) (hQ'C₂ : Q' * C₂ = 0)
    (hli : LinearIndependent ℂ ![C₁, C₂]) :
    Module.finrank ℂ
      (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin : Submodule ℂ (Fin 8 → ℂ)) ≤ 1 := by
  have hno3 := four_le_rank_of_mem_wordSpan_one_of_twoShot (le_refl 8) K hPI hbit
  have hC₁4 : C₁.rank = 4 := by
    have h := rank_mul_le_left (1 - Q') C₁
    rw [sub_mul, one_mul, hQ'C₁, sub_zero, rank_one_sub_idem hQ'idem, hQ'4] at h
    exact le_antisymm h (hno3 C₁ hC₁ (hli.ne_zero 0))
  obtain ⟨R₁, hR₁h, hR₁idem, _, hR₁range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range C₁.mulVecLin)
  have h := finrank_ker_inf_ker_add_le_of_linearIndependent (k := 3) hQ'idem
    (fun A hA hAne ↦ by have := hno3 A hA hAne; omega) hC₁ hQ'C₁ hC₂ hQ'C₂ hli
    fun P₁ hP₁h hP₁idem _ hP₁range hne ↦
      (exactFiltration_of_twoShot_eq_eight_of_thirtyThree_le_codim K hPI hbit hW33
        hC₁ hC₁4 hP₁h hP₁idem hP₁range hR₁h hR₁idem hR₁range).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        C₂ hC₂ hne
  omega

/-! ### Boundary two-shot closures at \(D = 8, \dim W \ge 33\) -/

/-- **\(D = 8, \dim W \ge 33\) two-shot closure for \(\dim K_{B^\dagger}^{\mathrm{left}} \le 3\)
(without trace preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_leftKernel_le_three
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : Module.finrank ℂ (confusabilitySpan K) + 33 ≤ 8 ^ 2)
    {B : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hK3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) : Submodule ℂ Mat8) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  have hadd := finrank_orthogonal_confusabilitySpan_add_finrank K
  obtain ⟨P, hPh, hPidem, _, hPrange⟩ := exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hKP'4 := (exactFiltration_of_twoShot_eq_eight_of_thirtyThree_le_codim K hPI hbit (by omega)
    hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range).2.2.2.2.2.1
  rw [← ker_mulLeft_conjTranspose_eq_proj_fifteen hP'h hP'idem hP'range] at hKP'4; omega

end Kraus

end
