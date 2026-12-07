/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityRightProjectionRigidity
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourDimThree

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
3. **Boundary two-shot closures (single-channel and blocked-power forms):** closes
   \(\dim_{\mathbb{C}} K_{B^\dagger}^{\mathrm{left}} \le 3\),
   \(\dim_{\mathbb{C}} W_P \le 2\), and \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \le 2\)
   at \(D = 8, \dim_{\mathbb{C}} W \ge 33\).
4. **Compression-dimension lock at \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} = 4\):**
   when \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} = 4\), the \((8, 4)\) Gram-span lower bound
   `four_le_finrank_gramSpan_of_eq_eight_four` forces \(\dim_{\mathbb{C}}(S(K) \cap Q M_8 Q) \ge 4\)
   and hence freezes \(\dim_{\mathbb{C}}(Q W Q) = 12\) and \(\dim_{\mathbb{C}} U' = 9\).

**Scope restriction (general dimension \(D \ge 6\)):** locks all filtration and boundary
invariants of the \(D = 8, r = 15, \dim W = 33\) two-shot regime; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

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

/-! ### Auxiliary two-shot orthogonality and left-kernel squeeze helpers -/

private lemma two_lt_rank_of_mem_confSpan_twoShot_eight_fifteen {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    ∀ A ∈ confusabilitySpan K, A ≠ 0 → 2 < A.rank := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K 2).mp hbit
  have hne : ∀ f : (Fin 2 → Fin 8) → ℂ, f ≠ 0 → (Matrix.of fun a b ↦ f ![a, b]) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      rw [show x = ![x 0, x 1] by ext j; fin_cases j <;> rfl]; exact congrFun (congrFun h0 _) _
  let X : Mat8 := Matrix.of fun c d ↦ ψ ![c, d]
  let Y : Mat8 := Matrix.of fun a b ↦ φ ![a, b]
  have hXY : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
      (Yᴴ * A * X * Bᵀ).trace = 0 := fun A hA B hB ↦
    (twoShot_trace_eq φ ψ A B).trans (horth ![A, B] fun j ↦ by fin_cases j <;> simpa)
  obtain ⟨hX8, hY8⟩ :=
    rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI (hne ψ hψ) (hne φ hφ) hXY
  exact fun A hA hAne ↦ Nat.lt_of_lt_of_le (by decide)
    (three_le_rank_of_mem_confusabilitySpan_of_fullRank_twoShot K hPI hX8 hY8 hXY hA hAne)

private lemma ker_mulLeft_conjTranspose_eq_proj_fifteen {B P' : Mat8}
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) = LinearMap.ker (LinearMap.mulLeft ℂ P') := by
  ext A; simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply]; constructor
  · intro hBhA; ext i j
    obtain ⟨v, hv⟩ : P'.col i ∈ LinearMap.range B.mulVecLin :=
      hP'range ▸ ⟨Pi.single i 1, by ext a; simp⟩
    have h1 : (P' * A) i j = dotProduct (star (P'.col i)) (A.col j) := by
      simp [mul_apply, dotProduct, col_apply,
        fun k ↦ by simpa [conjTranspose_apply] using congrFun (congrFun hP'h.symm i) k]
    rw [h1, ← hv, mulVecLin_apply, star_mulVec, ← dotProduct_mulVec,
      show Bᴴ *ᵥ A.col j = 0 by rw [← col_mul_eq_mulVec_col, hBhA]; rfl, dotProduct_zero]; rfl
  · intro hPA
    have hBhP : Bᴴ * P' = Bᴴ := by
      simpa only [conjTranspose_mul, hP'h] using congrArg conjTranspose
        (proj_mul_eq_self_of_col_mem_range hP'idem fun b ↦
          hP'range.symm ▸ ⟨Pi.single b 1, by ext c; simp⟩)
    rw [← hBhP, mul_assoc, hPA, mul_zero]

private lemma finrank_orth_conjKrausSpan_inf_range_mulLeft_eight_fifteen {ι : Type*}
    (K : ι → Mat8) {B P' : Mat8} (hB4 : B.rank = 4) (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) + krausRank K =
    32 + Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) := by
  have hsum := finrank_map_add_finrank_inf_range_eq (conjKrausSpan K) B (1 : Mat8)
  dsimp only at hsum
  rw [show (LinearMap.mulLeft ℂ (1 : Mat8)ᴴ).comp (LinearMap.mulRight ℂ B) =
        LinearMap.mulRight ℂ B by ext M i j; simp,
      show (LinearMap.mulLeft ℂ B).comp (LinearMap.mulRight ℂ (1 : Mat8)ᴴ) =
        LinearMap.mulLeft ℂ B by ext M i j; simp, hB4, Matrix.rank_one, Fintype.card_fin] at hsum
  have hrn := finrank_map_add_inf_ker (conjKrausSpan K) (LinearMap.mulRight ℂ B)
  have hfin_conj : Module.finrank ℂ (conjKrausSpan K) = krausRank K :=
    finrank_eq_of_conjTranspose_iff
      (fun M hM ↦ (mem_conjKrausSpan_iff K Mᴴ).mpr (by simpa using hM))
      (fun M hM ↦ (mem_conjKrausSpan_iff K M).mp hM)
  have hKeq : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) : Submodule ℂ Mat8) =
      Module.finrank ℂ
        (conjKrausSpan K ⊓ LinearMap.ker (LinearMap.mulRight ℂ B) : Submodule ℂ Mat8) :=
    finrank_eq_of_conjTranspose_iff
      (fun M hM ↦ ⟨(mem_conjKrausSpan_iff K M).mp hM.1, by
        change Bᴴ * Mᴴ = 0
        simpa [conjTranspose_mul] using congrArg conjTranspose (show M * B = 0 from hM.2)⟩)
      (fun A hA ↦ ⟨(mem_conjKrausSpan_iff K Aᴴ).mpr (by simpa using hA.1), by
        change Aᴴ * B = 0
        simpa [conjTranspose_mul] using congrArg conjTranspose (show Bᴴ * A = 0 from hA.2)⟩)
  rw [ker_mulLeft_conjTranspose_eq_proj_fifteen hP'h hP'idem hP'range] at hKeq
  rw [hfin_conj] at hrn; omega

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
    change B.rank + _ = 8 at hrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 4
    rw [hPrange]; omega
  have hP'4 : P'.rank = 4 := by
    change Module.finrank ℂ (LinearMap.range P'.mulVecLin) = 4; rw [hP'range]; exact hB4
  have hKP'_le4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) ≤ 4 :=
    finrank_leftKernel_le_four_of_twoShot_eq_eight K hPI hbit hP'h hP'idem hP'4
  have hVB_eq :=
    finrank_orth_conjKrausSpan_inf_range_mulLeft_eight_fifteen K hB4 hP'h hP'idem hP'range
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
    change B.rank + _ = 8 at hrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 4
    rw [hPrange]; omega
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
      change Module.finrank ℂ (LinearMap.range P'.mulVecLin) = 4; rw [hP'range]; exact hB4
    have hQ'4 : Q'.rank = 4 := by rw [rank_one_sub_idem hP'idem, hP'4]
    have hQ'D : Q' * D = D := by simp [Q', sub_mul, show P' * D = 0 from hP'D]
    have hD_ge4 : 4 ≤ D.rank := by
      by_contra hlt
      exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
        (le_refl 8) K hPI hD hDne (by omega) hbit
    have hD4 : D.rank = 4 := le_antisymm ((hQ'D ▸ rank_mul_le_left Q' D).trans_eq hQ'4) hD_ge4
    have hQ'range : LinearMap.range Q'.mulVecLin = LinearMap.range D.mulVecLin :=
      (Submodule.eq_of_le_of_finrank_eq
        (by rintro _ ⟨v, rfl⟩; exact ⟨D *ᵥ v, by
              change Q' *ᵥ (D *ᵥ v) = D *ᵥ v; rw [mulVec_mulVec, hQ'D]⟩)
        (by change D.rank = Q'.rank; omega)).symm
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
  have hS2 := two_lt_rank_of_mem_confSpan_twoShot_eight_fifteen K hPI hbit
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
    have hrn := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ P)
    have hran_le : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P)) ≤ 12 := by
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat8)) (B := P) (t := 2)
        (U := (wordSpan K 1).map (LinearMap.mulRight ℂ P))
        (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, by simp [rectTwoSidedMul]⟩)
        (by rintro _ ⟨A, hA, rfl⟩ hne
            change 2 < (A * P).rank; have := hAP_ge3 A hA hne; omega)
      rw [Matrix.rank_one, Fintype.card_fin, hP4] at h; omega
    change Module.finrank ℂ _ + _ = krausRank K at hrn; omega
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
  have hno3 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 4 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h3
    exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
      (le_refl 8) K hPI hA hAne (by omega) hbit
  have hC₁ne : C₁ ≠ 0 := hli.ne_zero 0
  have hC₂ne : C₂ ≠ 0 := hli.ne_zero 1
  set P' : Mat8 := 1 - Q'
  have hP'4 : P'.rank = 4 := by rw [rank_one_sub_idem hQ'idem, hQ'4]
  have hP'C₁ : P' * C₁ = C₁ := by simp [P', sub_mul, hQ'C₁]
  have hP'C₂ : P' * C₂ = C₂ := by simp [P', sub_mul, hQ'C₂]
  have hC₁4 : C₁.rank = 4 := le_antisymm
    ((hP'C₁ ▸ rank_mul_le_left P' C₁).trans_eq hP'4) (hno3 C₁ hC₁ hC₁ne)
  have hC₂4 : C₂.rank = 4 := le_antisymm
    ((hP'C₂ ▸ rank_mul_le_left P' C₂).trans_eq hP'4) (hno3 C₂ hC₂ hC₂ne)
  have hranC₁ : LinearMap.range C₁.mulVecLin = LinearMap.range P'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨C₁ *ᵥ v, by
            change P' *ᵥ (C₁ *ᵥ v) = C₁ *ᵥ v; rw [mulVec_mulVec, hP'C₁]⟩)
      (by change C₁.rank = P'.rank; omega)
  have hranC₂ : LinearMap.range C₂.mulVecLin = LinearMap.range P'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨C₂ *ᵥ v, by
            change P' *ᵥ (C₂ *ᵥ v) = C₂ *ᵥ v; rw [mulVec_mulVec, hP'C₂]⟩)
      (by change C₂.rank = P'.rank; omega)
  obtain ⟨P₁, hP₁h, hP₁idem, hP₁rank, hP₁range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker C₁.mulVecLin)
  obtain ⟨R₁, hR₁h, hR₁idem, _, hR₁range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range C₁.mulVecLin)
  have hkerC₁4 : Module.finrank ℂ (LinearMap.ker C₁.mulVecLin) = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker C₁.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn; change C₁.rank + _ = 8 at hrn; omega
  have hP₁4 : P₁.rank = 4 := hP₁rank.trans hkerC₁4
  have hC₂P₁_ne : C₂ * P₁ ≠ 0 := fun h0 ↦ by
    set Q₁ : Mat8 := 1 - P₁
    have hQ₁4 : Q₁.rank = 4 := by rw [rank_one_sub_idem hP₁idem, hP₁4]
    have hker_le : LinearMap.ker C₁.mulVecLin ≤ LinearMap.ker C₂.mulVecLin := by
      intro v hv
      obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hv
      change C₂ *ᵥ v = 0; rw [← hw, mulVecLin_apply, mulVec_mulVec, h0, zero_mulVec]
    let f₁ : LinearMap.range Q₁.mulVecLin →ₗ[ℂ] LinearMap.range P'.mulVecLin :=
      { toFun := fun v ↦ ⟨C₁ *ᵥ v.1, hranC₁ ▸ ⟨v.1, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [mulVec_add])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [mulVec_smul]) }
    let f₂ : LinearMap.range Q₁.mulVecLin →ₗ[ℂ] LinearMap.range P'.mulVecLin :=
      { toFun := fun v ↦ ⟨C₂ *ᵥ v.1, hranC₂ ▸ ⟨v.1, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [mulVec_add])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [mulVec_smul]) }
    have hf₁_inj : Function.Injective f₁ := (injective_iff_map_eq_zero _).mpr fun ⟨v, hvQ⟩ hfv ↦
      Subtype.ext <| by
        have hCv : C₁ *ᵥ v = 0 := congrArg Subtype.val hfv
        have hPv : P₁ *ᵥ v = v := by
          obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hCv
          rw [← hw, mulVecLin_apply, mulVec_mulVec, hP₁idem]
        obtain ⟨u, hu⟩ := hvQ
        have hP₁Q₁ : P₁ * Q₁ = 0 := by simp [Q₁, mul_sub, hP₁idem]
        change v = 0; rw [← hPv, ← hu, mulVecLin_apply, mulVec_mulVec, hP₁Q₁, zero_mulVec]
    let e₁ : LinearMap.range Q₁.mulVecLin ≃ₗ[ℂ] LinearMap.range P'.mulVecLin :=
      LinearEquiv.ofBijective f₁ ⟨hf₁_inj, LinearMap.range_eq_top.mp
        (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hf₁_inj).trans
          (by change Q₁.rank = P'.rank; omega)))⟩
    have : Nontrivial (LinearMap.range Q₁.mulVecLin) :=
      (Module.finrank_pos_iff (R := ℂ)).mp (by change 0 < Q₁.rank; omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (e₁.symm.toLinearMap.comp f₂)
    obtain ⟨⟨v, hvQ⟩, hveig⟩ := hμ.exists_hasEigenvector
    have hvne : v ≠ 0 := fun h0 ↦ hveig.2 (Subtype.ext h0)
    have hCcomb_v : (C₂ - μ • C₁) *ᵥ v = 0 := by
      have h1 := congrArg (fun x ↦ (e₁ x).1) hveig.apply_eq_smul
      have h2 : (e₁ ((e₁.symm.toLinearMap.comp f₂) ⟨v, hvQ⟩)).1 = C₂ *ᵥ v := by
        simp [LinearMap.comp_apply, e₁.apply_symm_apply, f₂]
      have h3 : (e₁ (μ • ⟨v, hvQ⟩)).1 = μ • (C₁ *ᵥ v) := by rw [e₁.map_smul]; rfl
      rw [h2, h3] at h1; rw [sub_mulVec, smul_mulVec, h1, sub_self]
    have hcomb_ne : C₂ - μ • C₁ ≠ 0 := fun h0 ↦ by
      have hlin := Fintype.linearIndependent_iff.mp hli ![-μ, 1] (by
        simpa [Fin.sum_univ_two, sub_eq_add_neg, add_comm] using h0) 1
      exact one_ne_zero hlin
    have hv_notin : v ∉ LinearMap.ker C₁.mulVecLin := fun hvK ↦ hvne <| by
      have hPv : P₁ *ᵥ v = v := by
        obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hvK
        rw [← hw, mulVecLin_apply, mulVec_mulVec, hP₁idem]
      obtain ⟨u, hu⟩ := hvQ
      have hP₁Q₁ : P₁ * Q₁ = 0 := by simp [Q₁, mul_sub, hP₁idem]
      rw [← hPv, ← hu, mulVecLin_apply, mulVec_mulVec, hP₁Q₁, zero_mulVec]
    have hlt_ker : LinearMap.ker C₁.mulVecLin < LinearMap.ker (C₂ - μ • C₁).mulVecLin :=
      lt_of_le_of_ne
        (fun w hw ↦ by
          change (C₂ - μ • C₁) *ᵥ w = 0
          rw [sub_mulVec, smul_mulVec, show C₂ *ᵥ w = 0 from hker_le hw,
            show C₁ *ᵥ w = 0 from hw, smul_zero, sub_self])
        (fun hEq ↦ hv_notin (hEq ▸ hCcomb_v))
    have hker5 : 5 ≤ Module.finrank ℂ (LinearMap.ker (C₂ - μ • C₁).mulVecLin) := by
      have := Submodule.finrank_lt_finrank_of_lt hlt_ker; omega
    have hrn := LinearMap.finrank_range_add_finrank_ker (C₂ - μ • C₁).mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have hge4 := hno3 (C₂ - μ • C₁) ((wordSpan K 1).sub_mem hC₂ ((wordSpan K 1).smul_mem μ hC₁))
      hcomb_ne
    change (C₂ - μ • C₁).rank + _ = 8 at hrn; omega
  have hge3 := (exactFiltration_of_twoShot_eq_eight_of_thirtyThree_le_codim K hPI hbit hW33
    hC₁ hC₁4 hP₁h hP₁idem hP₁range hR₁h hR₁idem hR₁range).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    C₂ hC₂ hC₂P₁_ne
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
      (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin : Submodule ℂ (Fin 8 → ℂ)) := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, Submodule.mem_inf, g]
    exact ⟨by rintro ⟨⟨v, hv1⟩, hv2, rfl⟩; exact ⟨hv1, hv2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨v, h1⟩, h2, rfl⟩⟩
  have hrng := LinearMap.finrank_range_add_finrank_ker g
  rw [hgran, ← Submodule.finrank_map_subtype_eq (LinearMap.ker C₁.mulVecLin), hker_eq] at hrng
  change (C₂ * P₁).rank + _ = _ at hrng; omega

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

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_leftKernel_le_three`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_thirtyThree_le_codim_of_leftKernel_le_three
    {ι : Type*} [Fintype ι] (K : ι → Mat8) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : Module.finrank ℂ (confusabilitySpan (block K n)) + 33 ≤ 8 ^ 2)
    {B : Mat8} (hB : B ∈ wordSpan (block K n) 1) (hB4 : B.rank = 4)
    (hK3 : Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) : Submodule ℂ Mat8) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_leftKernel_le_three
    (block K n) hPI hcodim hB hB4 hK3

/-- **\(D = 8, \dim W \ge 33\) two-shot closure for \(\dim W_P \le 2\) (without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_projSupported_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : Module.finrank ℂ (confusabilitySpan K) + 33 ≤ 8 ^ 2)
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hWP2 : Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)) P) ≤ 2) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  have hadd := finrank_orthogonal_confusabilitySpan_add_finrank K
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hWP3 := (exactFiltration_of_twoShot_eq_eight_of_thirtyThree_le_codim K hPI hbit (by omega)
    hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range).2.2.2.2.2.2.2.1
  omega

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_projSupported_le_two`. -/
theorem
    not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_thirtyThree_le_codim_of_projSupported_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat8) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : Module.finrank ℂ (confusabilitySpan (block K n)) + 33 ≤ 8 ^ 2)
    {B P : Mat8} (hB : B ∈ wordSpan (block K n) 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hWP2 : Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan (block K n))) P) ≤ 2) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_projSupported_le_two
    (block K n) hPI hcodim hB hB4 hPh hPidem hPrange hWP2

/-- **\(D = 8, \dim W \ge 33\) two-shot closure for \(\dim K_P^{\mathrm{right}} \le 2\) (without
trace preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_rightKernel_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : Module.finrank ℂ (confusabilitySpan K) + 33 ≤ 8 ^ 2)
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hKP2 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ≤ 2) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  have hadd := finrank_orthogonal_confusabilitySpan_add_finrank K
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hKP3 := (exactFiltration_of_twoShot_eq_eight_of_thirtyThree_le_codim K hPI hbit (by omega)
    hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_rightKernel_le_two`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_thirtyThree_le_codim_of_rightKernel_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat8) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : Module.finrank ℂ (confusabilitySpan (block K n)) + 33 ≤ 8 ^ 2)
    {B P : Mat8} (hB : B ∈ wordSpan (block K n) 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hKP2 : Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ≤ 2) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyThree_le_codim_of_rightKernel_le_two
    (block K n) hPI hcodim hB hB4 hPh hPidem hPrange hKP2

/-! ### Compression-dimension lock at \(\dim K_P^{\mathrm{right}} = 4\) -/

/-- **Compression-dimension lock at \(D = 8, \dim W \ge 33, \dim K_P^{\mathrm{right}} = 4\)
(without trace preservation).** When a rank-\(4\) Kraus operator \(B \in S_1(K)\) has
\(\dim_{\mathbb{C}} K_P^{\mathrm{right}} = 4\) at \(D = 8, \dim W \ge 33\) under a two-shot
zero-error bit, the \((8, 4)\) Gram-span lower bound
`four_le_finrank_gramSpan_of_eq_eight_four` forces \(\dim_{\mathbb{C}}(S(K) \cap Q M_8 Q) \ge 4\)
and hence locks \(\dim_{\mathbb{C}}(Q W Q) = 12\) and \(\dim_{\mathbb{C}} U' = 9\). -/
theorem
  finrank_projCompress_eq_twelve_of_twoShot_eq_eight_of_thirtyThree_le_codim_of_rightKernel_eq_four
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    (hW33 : 33 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)))
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hKP4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) = 4) :
    let W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) = 12 ∧
      Module.finrank ℂ U' = 9 := by
  intro W W₀ U'
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hfilt := exactFiltration_of_twoShot_eq_eight_of_thirtyThree_le_codim K hPI hbit hW33
    hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range
  have hW_eq33 : Module.finrank ℂ W = 33 := hfilt.1
  have hKB12 : Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) =
      12 := hfilt.2.2.2.2.1
  have hQ_ge12 : 12 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) :=
    hfilt.2.2.2.2.2.2.2.2.2.2.2.1
  have hP4 : P.rank = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change B.rank + _ = 8 at hrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 4
    rw [hPrange]; omega
  set Q : Mat8 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQ4 : Q.rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  set KP : Submodule ℂ Mat8 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  have hKPrank : ∀ A ∈ KP, A ≠ 0 → A.rank = Q.rank := fun A hA hAne ↦ by
    have hAQ : A * Q = A := by simp [Q, mul_sub, show A * P = 0 from hA.2]
    have hge4 : 4 ≤ A.rank := by
      by_contra h3
      exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
        (le_refl 8) K hPI hA.1 hAne (by omega) hbit
    have hle4 : A.rank ≤ 4 := (hAQ ▸ rank_mul_le_right A Q).trans_eq hQ4
    omega
  let bQ := Module.finBasisOfFinrankEq ℂ (LinearMap.range Q.mulVecLin) hQ4
  let VQ : Mat84 := basisColMatrix bQ
  have hVQ_ran := (basisColMatrix_spec bQ).2.2
  let rVQ : Mat8 →ₗ[ℂ] Mat84 :=
    { toFun := fun A ↦ A * VQ, map_add' := fun _ _ ↦ Matrix.add_mul _ _ _,
      map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ }
  have hrVQ_inj : Function.Injective (rVQ.domRestrict KP) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨A, hA⟩ h0 ↦ Subtype.ext <|
      eq_zero_of_mul_basisColMatrix_eq_zero
        (by simp [Q, mul_sub, show A * P = 0 from hA.2]) bQ h0
  set Krect : Submodule ℂ Mat84 := KP.map rVQ
  have hKrect_dim : Module.finrank ℂ Krect = 4 := by
    rw [show Krect = LinearMap.range (rVQ.domRestrict KP) by ext M; simp [Krect],
      LinearMap.finrank_range_of_inj hrVQ_inj]; exact hKP4
  have hKrect_rank : ∀ A ∈ Krect, A ≠ 0 → A.rank = 4 := by
    rintro _ ⟨A, hA, rfl⟩ hne
    have hAne : A ≠ 0 := fun h0 ↦ hne (by simp [rVQ, h0])
    exact rank_mul_basisColMatrix_of_mul_proj_zero hA.2 (hKPrank A hA hAne) bQ
  set S_Q : Submodule ℂ Mat8 := confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q)
  set T : Submodule ℂ Mat4 := Submodule.span ℂ {X : Mat4 | ∃ A ∈ Krect, ∃ C ∈ Krect, X = Aᴴ * C}
  have hT_le : T ≤ S_Q.map (rectTwoSidedMul VQᴴ VQ) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨C, hC, rfl⟩, rfl⟩
    have hAQ : A * Q = A := by simp [Q, mul_sub, show A * P = 0 from hA.2]
    have hCQ : C * Q = C := by simp [Q, mul_sub, show C * P = 0 from hC.2]
    have hQAh : Q * Aᴴ = Aᴴ := by simpa [conjTranspose_mul, hQh] using congrArg conjTranspose hAQ
    refine ⟨Aᴴ * C, ⟨conjTranspose_mul_mem_confusabilitySpan K hA.1 hC.1, Aᴴ * C, by
      change Q * (Aᴴ * C) * Q = Aᴴ * C; rw [← mul_assoc, hQAh, mul_assoc, hCQ]⟩, ?_⟩
    change VQᴴ * (Aᴴ * C) * VQ = (A * VQ)ᴴ * (C * VQ); simp [conjTranspose_mul, Matrix.mul_assoc]
  have hS2 := two_lt_rank_of_mem_confSpan_twoShot_eight_fifteen K hPI hbit
  have hTno2 : ∀ X ∈ T, X ≠ 0 → 3 ≤ X.rank := fun X hXT hXne ↦ by
    obtain ⟨Y, ⟨hYS, Z, hZY⟩, rfl⟩ := hT_le hXT
    have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
    have hQYQ : Q * Y * Q = Y := by
      have h1 : Q * Z * Q = Y := hZY
      rw [← h1, ← Matrix.mul_assoc Q (Q * Z), ← Matrix.mul_assoc Q Q, hQidem, Matrix.mul_assoc,
        hQidem]
    have hYne : Y ≠ 0 := fun h0 ↦ hXne (by simp [rectTwoSidedMul, h0])
    have hY_ge3 : 3 ≤ Y.rank := hS2 Y hYS hYne
    have hYQ_ran : LinearMap.range (Y * VQ).mulVecLin = LinearMap.range Y.mulVecLin := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨c, rfl⟩; exact ⟨VQ *ᵥ c, by simp [mulVec_mulVec]⟩
      · rintro _ ⟨v, rfl⟩
        obtain ⟨c, hc⟩ : Q *ᵥ v ∈ LinearMap.range VQ.mulVecLin := hVQ_ran.symm ▸ ⟨v, rfl⟩
        refine ⟨c, ?_⟩
        change (Y * VQ) *ᵥ c = Y *ᵥ v
        rw [← mulVec_mulVec, show VQ *ᵥ c = Q *ᵥ v from hc, mulVec_mulVec,
          show Y * Q = Y by rw [← hQYQ, Matrix.mul_assoc, hQidem]]
    have hVQh_inj : ∀ z ∈ LinearMap.range (Y * VQ).mulVecLin, VQᴴ *ᵥ z = 0 → z = 0 := by
      intro z hz h0
      have hzQ : z ∈ LinearMap.range Q.mulVecLin := by
        rw [hYQ_ran] at hz; obtain ⟨v, rfl⟩ := hz
        exact ⟨Y *ᵥ v, by
          change Q *ᵥ (Y *ᵥ v) = Y *ᵥ v
          rw [mulVec_mulVec, show Q * Y = Y by
            rw [← hQYQ, ← Matrix.mul_assoc Q (Q * Y), ← Matrix.mul_assoc Q Q, hQidem]]⟩
      obtain ⟨c, hc⟩ : z ∈ LinearMap.range VQ.mulVecLin := hVQ_ran.symm ▸ hzQ
      refine eq_zero_of_dotProduct_star_self_zero ?_
      rw [← hc, mulVecLin_apply, star_mulVec, ← dotProduct_mulVec,
        show VQᴴ *ᵥ (VQ *ᵥ c) = 0 by rw [show VQ *ᵥ c = z from hc]; exact h0,
        dotProduct_zero]
    have hker_zero :
        LinearMap.ker (VQᴴ.mulVecLin.domRestrict (LinearMap.range (Y * VQ).mulVecLin)) = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨z, hz⟩ h0; rw [Submodule.mem_bot]
      exact Subtype.ext (hVQh_inj z hz h0)
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (VQᴴ.mulVecLin.domRestrict (LinearMap.range (Y * VQ).mulVecLin))
    have hran_eq : LinearMap.range (VQᴴ.mulVecLin.domRestrict
        (LinearMap.range (Y * VQ).mulVecLin)) =
        LinearMap.range (VQᴴ * Y * VQ).mulVecLin := by
      ext u; constructor
      · rintro ⟨⟨_, ⟨c, rfl⟩⟩, rfl⟩; exact ⟨c, by simp [mulVec_mulVec, Matrix.mul_assoc]⟩
      · rintro ⟨c, rfl⟩; exact ⟨⟨(Y * VQ) *ᵥ c, ⟨c, rfl⟩⟩, by
          simp [mulVec_mulVec, Matrix.mul_assoc]⟩
    rw [hran_eq, hker_zero, finrank_bot, add_zero, hYQ_ran] at hrn
    change 3 ≤ (VQᴴ * Y * VQ).rank
    change (VQᴴ * Y * VQ).rank = Y.rank at hrn; omega
  have hT_ge4 : 4 ≤ Module.finrank ℂ T :=
    four_le_finrank_gramSpan_of_eq_eight_four (by omega) hKrect_rank hTno2
  have hSQ_ge4 : 4 ≤ Module.finrank ℂ S_Q :=
    hT_ge4.trans ((Submodule.finrank_mono hT_le).trans (Submodule.finrank_map_le _ _))
  have hsum := finrank_map_add_finrank_inf_range_eq W Q Q; dsimp only at hsum
  have horthW : (Matrix.traceBilinForm (Fin 8)).orthogonal W = confusabilitySpan K :=
    LinearMap.BilinForm.orthogonal_orthogonal Matrix.traceBilinForm_nondegenerate
      (fun _ _ h ↦ by rw [Matrix.traceBilinForm_apply, trace_mul_comm]; exact h)
      (confusabilitySpan K)
  rw [hQh, horthW, mulLeft_comp_mulRight_eq_rectTwoSidedMul Q Q, hQ4] at hsum
  change Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + Module.finrank ℂ S_Q = 4 * 4 at hsum
  have hQ12 : Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) = 12 := by omega
  obtain ⟨hdimW, _, _, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  change Module.finrank ℂ W = Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) +
    Module.finrank ℂ U' + _ at hdimW
  exact ⟨hQ12, by omega⟩

end Kraus

end
