/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityBilinearFlag

/-!
# Sharp rank-5 slice ceiling, unconditional \(D = 6\) full-rank forcing, and \(r = 12\) locks

Develops **Engine G** (without trace preservation) for a positivity-improving Kraus family \(K\):
1. Sharp rank-\(5\) ceiling \(\dim_{\mathbb{C}} W_P \le 6\) and arbitrary-\(D\) codimension-\(10\)
   closure when \(S_1(K)\) avoids rank \(\le D - 5\).
2. Unconditional full-rank \((6, 6)\) forcing at \(D = 6\) and dual positivity improvement of
   \(W = S(K)^\perp\) when \(S(K)\) avoids rank \(1\).
3. Unconditional \(D = 6\) closures for \(\dim K_P \ge 4\) (\(\dim W \le 12\)) and
   \(\dim(B W) \le 7\), plus the \(D = 6, r = 12\) structural lock and \(\dim U' \le 2\),
   \(\dim K_{P'}^{\mathrm{left}} \le 1\) closures.

**Scope restriction (general dimension \(D \ge 6\)):** closes codimension-\(\le 10\) capacity when
\(S_1(K^{[n]})\) avoids rank \(\le D - 5\) and locks \(D = 6, r = 12\); see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators InnerProductSpace
open Matrix

namespace Kraus

variable {D : ℕ}
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Support-projection and rank preliminaries -/

private lemma one_le_rank_of_ne_zero_fr {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0; have hbot := Submodule.finrank_eq_zero.mp (show M.rank = 0 by omega)
  exact hM <| Matrix.ext fun a j ↦ by
    have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
    simpa [mulVec_single_one] using congrFun hz a
private lemma rank_one_mat_fr : (1 : Mat).rank = D := by
  change Module.finrank ℂ (LinearMap.range (1 : Mat).mulVecLin) = D
  rw [show LinearMap.range (1 : Mat).mulVecLin = ⊤ from eq_top_iff.mpr fun v _ ↦ ⟨v, by simp⟩,
    finrank_top, Module.finrank_pi, Fintype.card_fin]
private lemma rank_one_sub_idem_fr {P : Mat} (hPidem : P * P = P) : (1 - P).rank = D - P.rank := by
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v; exact ⟨by rintro ⟨w, rfl⟩; simp [mulVec_sub, mulVec_mulVec, hPidem],
      fun hv ↦ ⟨v, by simp [show P *ᵥ v = 0 from hv]⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  change Module.finrank ℂ (LinearMap.range (1 - P).mulVecLin) =
    D - Module.finrank ℂ (LinearMap.range P.mulVecLin); rw [hrange]; omega
private lemma finrank_orth_add_confSpan_fr {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
  have h1 := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have h2 : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have h3 := Submodule.finrank_le (confusabilitySpan K); omega
private lemma conjTranspose_mem_orth_confSpan_fr {ι : Type*} (K : ι → Mat)
    {Z : Mat} (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    Zᴴ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hZ ⊢; intro X hX
  have h0 : (Xᴴ * Z).trace = 0 := hZ Xᴴ (conjTranspose_mem_confusabilitySpan K hX)
  rw [Matrix.traceBilinForm_apply, show (X * Zᴴ).trace = star ((Xᴴ * Z).trace) by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm],
    h0, star_zero]
private lemma finrank_eq_of_conjTranspose_iff_fr {U V : Submodule ℂ Mat}
    (hUV : ∀ M, M ∈ U → Mᴴ ∈ V) (hVU : ∀ M, M ∈ V → Mᴴ ∈ U) :
    Module.finrank ℂ V = Module.finrank ℂ U := by
  let e : U ≃ₗ[ℝ] V :=
    { toFun := fun x ↦ ⟨x.1ᴴ, hUV x.1 x.2⟩, invFun := fun y ↦ ⟨y.1ᴴ, hVU y.1 y.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (conjTranspose_add _ _)
      map_smul' := fun r x ↦ Subtype.ext (by
        change ((r : ℂ) • x.1)ᴴ = (r : ℂ) • x.1ᴴ; simp [conjTranspose_smul])
      left_inv := fun _ ↦ Subtype.ext (conjTranspose_conjTranspose _)
      right_inv := fun _ ↦ Subtype.ext (conjTranspose_conjTranspose _) }
  have h1 := Module.finrank_mul_finrank ℝ ℂ U; have h2 := Module.finrank_mul_finrank ℝ ℂ V
  have h3 := e.finrank_eq; rw [Complex.finrank_real_complex] at h1 h2; omega
private lemma proj_mul_eq_self_of_col_mem_range_fr {P Z : Mat} (hPidem : P * P = P)
    (hcol : ∀ j, Z.col j ∈ LinearMap.range P.mulVecLin) : P * Z = Z := by
  ext i j; obtain ⟨v, hv⟩ := hcol j
  have hfix : P *ᵥ Z.col j = Z.col j := by rw [← hv, mulVecLin_apply, mulVec_mulVec, hPidem]
  exact (show (P * Z) i j = (P *ᵥ Z.col j) i by
    rw [← mulVec_single_one Z j, mulVec_mulVec, mulVec_single_one]; rfl).trans (congrFun hfix i)
private lemma finrank_map_add_inf_ker_fr (S : Submodule ℂ Mat) (f : Mat →ₗ[ℂ] Mat) :
    Module.finrank ℂ (S.map f) + Module.finrank ℂ (S ⊓ LinearMap.ker f : Submodule ℂ Mat) =
      Module.finrank ℂ S := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rwa [show LinearMap.range (f.domRestrict S) = S.map f by ext M; simp,
    ← Submodule.finrank_map_subtype_eq S (LinearMap.ker (f.domRestrict S)),
    show (LinearMap.ker (f.domRestrict S)).map S.subtype =
      (S ⊓ LinearMap.ker f : Submodule ℂ Mat) by ext M; simp [and_comm]] at hrn
private lemma not_hasKShotZeroErrorBit_zero_fr (E : Mat →ₗ[ℂ] Mat) :
    ¬ HasKShotZeroErrorBit 0 E := by
  rintro ⟨ρ₀, ρ₁, _, h0t, _, h1t, horth⟩
  have hmap : ∀ X : Matrix (Fin 0 → Fin D) (Fin 0 → Fin D) ℂ, tensorPowLinearMap E 0 X = X :=
    fun X ↦ Matrix.ext fun x y ↦ by
      rw [Subsingleton.elim x default, Subsingleton.elim y default]; simp [tensorPowLinearMap]
  rw [hmap, hmap, show (ρ₀ * ρ₁).trace = ρ₀.trace * ρ₁.trace by
    simp [trace, diag, mul_apply], h0t, h1t, mul_one] at horth
  exact one_ne_zero horth

private lemma succShot_slice_rank_stats_fr {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {N : ℕ}
    {X Y : Matrix (Fin D) (Fin N) ℂ} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (hno1 : ∀ A ∈ confusabilitySpan K, Yᴴ * A * X ≠ 0 → 1 < (Yᴴ * A * X).rank) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    let w₂ := Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat)
    4 ≤ X.rank ∧ 4 ≤ Y.rank ∧ 10 ≤ X.rank + Y.rank ∧
      X.rank + Y.rank - 1 ≤ w₂ ∧ w₂ ≤ Module.finrank ℂ W := by
  intro W w₂
  have hXpos := one_le_rank_of_ne_zero_fr hXne; have hYpos := one_le_rank_of_ne_zero_fr hYne
  have hdim_sum := finrank_map_add_finrank_inf_range_rect_eq (confusabilitySpan K) X Y
  have hW₁_le : Module.finrank ℂ ((confusabilitySpan K).map (rectTwoSidedMul Yᴴ X)) ≤
      (X.rank - 1) * (Y.rank - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Yᴴ) (B := X) (t := 1)
      (U := (confusabilitySpan K).map (rectTwoSidedMul Yᴴ X))
      (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩) (by rintro _ ⟨A, hA, rfl⟩ hne; exact hno1 A hA hne)
    rwa [rank_conjTranspose, mul_comm] at h
  have hW₂_det : w₂ ≤ (X.rank - 2) * (Y.rank - 2) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := X) (B := Yᴴ) (t := 2)
      (U := W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ)) inf_le_right fun Z hZ hne ↦ by
        have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1); omega
    rwa [rank_conjTranspose] at h
  change Module.finrank ℂ _ + w₂ = X.rank * Y.rank at hdim_sum
  have hineq : X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + (X.rank - 2) * (Y.rank - 2) := by
    omega
  have hx4 : 4 ≤ X.rank := by
    by_contra h; rcases (by omega : X.rank = 1 ∨ X.rank = 2 ∨ X.rank = 3) with hx | hx | hx <;>
      rw [hx] at hineq <;> omega
  have hy4 : 4 ≤ Y.rank := by
    by_contra h; rcases (by omega : Y.rank = 1 ∨ Y.rank = 2 ∨ Y.rank = 3) with hy | hy | hy <;>
      rw [hy] at hineq <;> omega
  have hsum : 10 ≤ X.rank + Y.rank := by
    by_contra h; rcases (by omega : (X.rank = 4 ∧ Y.rank = 4) ∨ (X.rank = 4 ∧ Y.rank = 5) ∨
      (X.rank = 5 ∧ Y.rank = 4)) with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rw [hx, hy] at hineq <;> omega
  have hmul : (X.rank - 1) * (Y.rank - 1) + (X.rank + Y.rank - 1) = X.rank * Y.rank := by
    cases hx : X.rank with
    | zero => omega
    | succ a => cases hy : Y.rank with | zero => omega | succ b => simp; ring
  exact ⟨hx4, hy4, hsum, by omega, Submodule.finrank_mono inf_le_left⟩

private lemma exists_mul_proj_rank_le_two_of_rank_eq_three {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hno : ∀ A ∈ wordSpan K 1, A ≠ 0 → D - 5 < A.rank)
    {P Z₀ : Mat} (hPidem : P * P = P) (hP5 : P.rank = 5)
    (hZ₀ : Z₀ ∈ projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) (hZ₀3 : Z₀.rank = 3) :
    ∃ B ∈ wordSpan K 1, 1 ≤ (B * P).rank ∧ (B * P).rank ≤ 2 ∧
      Module.finrank ℂ ((LinearMap.ker (B.mulVecLin.domRestrict (LinearMap.range P.mulVecLin))).map
        (LinearMap.range P.mulVecLin).subtype) = 5 - (B * P).rank := by
  obtain ⟨B, hB, hBne, hBZ₀, _⟩ :=
    exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀.1 hZ₀3
  have hBPne : B * P ≠ 0 := fun h0 ↦ by
    have hle : B.rank ≤ D - 5 :=
      (congrArg Matrix.rank (by simp [mul_sub, h0]) : B.rank = (B * (1 - P)).rank).trans_le
        ((rank_mul_le_right B (1 - P)).trans_eq (by rw [rank_one_sub_idem_fr hPidem, hP5]))
    have := hno B hB hBne; omega
  let rB := B.mulVecLin.domRestrict (LinearMap.range P.mulVecLin)
  have hrBrn := LinearMap.finrank_range_add_finrank_ker rB
  have hrBran : LinearMap.range rB = LinearMap.range (B * P).mulVecLin := by
    ext y; exact ⟨by rintro ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩; exact ⟨v, by simp [rB, mulVec_mulVec]⟩,
      by rintro ⟨v, rfl⟩; exact ⟨⟨P *ᵥ v, ⟨v, rfl⟩⟩, by simp [rB, mulVec_mulVec]⟩⟩
  have hE_fin : Module.finrank ℂ ((LinearMap.ker rB).map (LinearMap.range P.mulVecLin).subtype) =
      5 - (B * P).rank := by
    rw [Submodule.finrank_map_subtype_eq]; rw [hrBran] at hrBrn
    change (B * P).rank + Module.finrank ℂ (LinearMap.ker rB) = P.rank at hrBrn; omega
  have hE_ge3 :
      3 ≤ Module.finrank ℂ ((LinearMap.ker rB).map (LinearMap.range P.mulVecLin).subtype) :=
    hZ₀3 ▸ Submodule.finrank_mono fun _ ⟨v, hv⟩ ↦ by
      rw [← hv]; refine ⟨⟨Z₀ *ᵥ v, ⟨Z₀ *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec, hZ₀.2.1]⟩⟩,
        by change B *ᵥ (Z₀ *ᵥ v) = 0; rw [mulVec_mulVec, hBZ₀, zero_mulVec], rfl⟩
  exact ⟨B, hB, one_le_rank_of_ne_zero_fr hBPne, by omega, hE_fin⟩

private lemma finrank_projSupported_le_four_of_no_rank_three {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {P : Mat} (hP5 : P.rank = 5)
    (hno3 : ∀ Z ∈ projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P, Z.rank ≠ 3) :
    Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) ≤ 4 := by
  have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := P) (t := 3)
    (U := projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P)
    (fun Z hZ ↦ ⟨Z, by change P * Z * P = Z; rw [hZ.2.1, hZ.2.2]⟩) fun Z hZ hne ↦ by
      have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
        ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1); have := hno3 Z hZ; omega
  rwa [hP5] at h
private lemma finrank_orth_le_fourteen_eq_six_fr {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 14 := by
  have := finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt (D := 6) (by omega) K hPI
  have : 3 ≤ Nat.sqrt (2 * 6 - 2) := Nat.le_sqrt.mpr (by omega); omega
private lemma rank_eq_sub_of_mul_proj_eq_zero_six {ι : Type*} (K : ι → Mat6)
    (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank) {P : Mat6} (hPidem : P * P = P)
    (hP3 : P.rank = 3) : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank := by
  have hQ3 : (1 - P).rank = 3 := by rw [rank_one_sub_idem_fr hPidem, hP3]
  intro A hA hAP hAne
  have := (show A * (1 - P) = A by simp [mul_sub, hAP]) ▸ rank_mul_le_right A (1 - P)
  have := hno2 A hA hAne; omega

/-! ### Sharp rank-5 slice ceiling and arbitrary-dimension codimension-10 closure -/

/-- **Sharp rank-\(5\) slice ceiling (Engine G1, all dimensions, without trace preservation).** -/
theorem finrank_projSupportedSubmodule_le_six_of_rank_eq_five_of_rank_gt {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hno : ∀ A ∈ wordSpan K 1, A ≠ 0 → D - 5 < A.rank)
    {P : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP5 : P.rank = 5) :
    Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) ≤ 6 := by
  set W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  set WP := projSupportedSubmodule W P
  by_cases hex3 : ∃ Z₀ ∈ WP, Z₀.rank = 3
  · obtain ⟨Z₀, hZ₀WP, hZ₀3⟩ := hex3
    obtain ⟨B, hB, hBPpos, hBPle2, hE_fin⟩ :=
      exists_mul_proj_rank_le_two_of_rank_eq_three K hPI hno hPidem hP5 hZ₀WP hZ₀3
    rcases (show (B * P).rank = 1 ∨ (B * P).rank = 2 by omega) with hb1 | hb2
    · have hle := finrank_projSupportedSubmodule_le_of_mem_wordSpan_one K hPI P hB
      change Module.finrank ℂ WP ≤ _ at hle; rwa [hb1, hP5] at hle
    · obtain ⟨P₀, hP₀h, hP₀idem, hP₀rank, hP₀range⟩ := exists_orthProj_onto_submodule
        ((LinearMap.ker (B.mulVecLin.domRestrict (LinearMap.range P.mulVecLin))).map
          (LinearMap.range P.mulVecLin).subtype)
      have hrnf := finrank_map_add_inf_ker_fr WP (LinearMap.mulLeft ℂ B)
      have hranf : Module.finrank ℂ (WP.map (LinearMap.mulLeft ℂ B)) ≤ 4 := by
        have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := B * P) (B := P) (t := 1)
          (U := WP.map (LinearMap.mulLeft ℂ B))
          (by rintro _ ⟨Z, hZ, rfl⟩; exact ⟨Z, by
                change (B * P) * Z * P = B * Z; rw [mul_assoc B P Z, hZ.2.1, mul_assoc, hZ.2.2]⟩)
          (by rintro _ ⟨Z, hZ, rfl⟩ hne; exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI
                (mul_mem_orth_conjKrausSpan K hB hZ.1) hne)
        rwa [hb2, hP5] at h
      let KBadj : Submodule ℂ Mat := WP ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
      have hWP_adj : ∀ Z, Z ∈ WP → Zᴴ ∈ WP := fun Z hZ ↦
        ⟨conjTranspose_mem_orth_confSpan_fr K hZ.1,
          by simpa [conjTranspose_mul, hPh] using congrArg conjTranspose hZ.2.2,
          by simpa [conjTranspose_mul, hPh] using congrArg conjTranspose hZ.2.1⟩
      have hKBadj_fin : Module.finrank ℂ KBadj =
          Module.finrank ℂ (WP ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat) :=
        finrank_eq_of_conjTranspose_iff_fr
          (fun Z hZ ↦ ⟨hWP_adj Z hZ.1, by
            change Zᴴ * Bᴴ = 0
            rw [← conjTranspose_mul, show B * Z = 0 from hZ.2, conjTranspose_zero]⟩)
          (fun Z hZ ↦ ⟨hWP_adj Z hZ.1, by
            change B * Zᴴ = 0
            simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Bᴴ = 0 from hZ.2)⟩)
      have hP₀_of : ∀ Z ∈ WP, B * Z = 0 → P₀ * Z = Z := fun Z hZ hBZ ↦
        proj_mul_eq_self_of_col_mem_range_fr hP₀idem fun j ↦ by
          rw [hP₀range]; refine ⟨⟨Z.col j, ⟨Z.col j, by
            rw [mulVecLin_apply, ← mulVec_single_one Z j, mulVec_mulVec, hZ.2.1,
              mulVec_single_one]⟩⟩, by
            change B *ᵥ Z.col j = 0
            rw [← mulVec_single_one Z j, mulVec_mulVec, hBZ, zero_mulVec], rfl⟩
      have hZP₀ : ∀ Z ∈ KBadj, Z * P₀ = Z := fun Z hZ ↦ by
        have hBZh : B * Zᴴ = 0 := by
          simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Bᴴ = 0 from hZ.2)
        simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hP₀h] using
          congrArg conjTranspose (hP₀_of Zᴴ (hWP_adj Z hZ.1) hBZh)
      have hrnf' := finrank_map_add_inf_ker_fr KBadj (LinearMap.mulLeft ℂ B)
      have hranf' : Module.finrank ℂ (KBadj.map (LinearMap.mulLeft ℂ B)) ≤ 2 := by
        have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := B * P) (B := P₀) (t := 1)
          (U := KBadj.map (LinearMap.mulLeft ℂ B))
          (by rintro _ ⟨Z, hZ, rfl⟩; exact ⟨Z, by
                change (B * P) * Z * P₀ = B * Z
                rw [mul_assoc B P Z, hZ.1.2.1, mul_assoc, hZP₀ Z hZ]⟩)
          (by rintro _ ⟨Z, hZ, rfl⟩ hne; exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI
                (mul_mem_orth_conjKrausSpan K hB hZ.1.1) hne)
        rwa [hb2, hP₀rank, hE_fin, hb2] at h
      have hkerf' : Module.finrank ℂ (KBadj ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) :
          Submodule ℂ Mat) ≤ Module.finrank ℂ (projSupportedSubmodule W P₀) :=
        Submodule.finrank_mono fun Z ⟨hZ, hBZ⟩ ↦ ⟨hZ.1.1, hP₀_of Z hZ.1 hBZ, hZP₀ Z hZ⟩
      have hWP₀ : Module.finrank ℂ (projSupportedSubmodule W P₀) = 0 :=
        finrank_projSupportedSubmodule_eq_zero_of_rank_le_three K hPI hP₀h
          (show P₀.rank ≤ 3 by rw [hP₀rank, hE_fin, hb2])
      omega
  · push Not at hex3
    exact (finrank_projSupported_le_four_of_no_rank_three K hPI hP5 hex3).trans (by omega)

/-- **Arbitrary-dimension codimension-\(10\) all-shot closure (Engine G2, without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_of_codim_le_ten_of_rank_gt_sub_five {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hno : ∀ A ∈ wordSpan K 1, A ≠ 0 → D - 5 < A.rank)
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 10) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  have hadd := finrank_orth_add_confSpan_fr K
  have hW10 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 10 := by omega
  induction k with
  | zero => exact not_hasKShotZeroErrorBit_zero_fr (mapLM K)
  | succ k ih =>
    intro hbit
    obtain ⟨X, Y, hXne, hYne, hno1⟩ := exists_reshaped_succShot_avoiding_rank_one K ih hbit
    obtain ⟨hX4, hY4, hsum, hlin, hwle⟩ := succShot_slice_rank_stats_fr K hPI hXne hYne hno1
    have h4X : X.rank ≠ 4 := fun h4 ↦ by
      have := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq K hPI X Y
      dsimp only at this; rw [h4] at this; omega
    have h4Y : Y.rank ≠ 4 := fun h4 ↦ by
      have := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq_right K hPI X Y
      dsimp only at this; rw [h4] at this; omega
    have h5X : X.rank ≠ 5 := fun h5 ↦ by
      obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
        exists_orthProj_onto_submodule (LinearMap.range X.mulVecLin)
      have := two_mul_finrank_inf_range_rectTwoSidedMul_le K X Y hPh hPidem hPrange
      have := finrank_projSupportedSubmodule_le_six_of_rank_eq_five_of_rank_gt
        K hPI hno hPh hPidem (hPrank.trans h5); dsimp only at *; omega
    have h5Y : Y.rank ≠ 5 := fun h5 ↦ by
      obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
        exists_orthProj_onto_submodule (LinearMap.range Y.mulVecLin)
      have := two_mul_finrank_inf_range_rectTwoSidedMul_le_right K X Y hPh hPidem hPrange
      have := finrank_projSupportedSubmodule_le_six_of_rank_eq_five_of_rank_gt
        K hPI hno hPh hPidem (hPrank.trans h5); dsimp only at *; omega
    omega

/-- Regularized form of `not_hasKShotZeroErrorBit_of_codim_le_ten_of_rank_gt_sub_five`. -/
theorem not_hasRegularizedZeroErrorCapacity_of_codim_le_ten_of_rank_gt_sub_five
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hno : ∀ A ∈ wordSpan K 1, A ≠ 0 → D - 5 < A.rank)
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 10) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := fun ⟨k, _, hbit⟩ ↦
  not_hasKShotZeroErrorBit_of_codim_le_ten_of_rank_gt_sub_five K hPI hno hcodim k hbit
/-- Blocked-power form of `..._codim_le_ten_of_rank_gt_sub_five`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_codim_le_ten_of_rank_gt_sub_five
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hno : ∀ A ∈ wordSpan (block K n) 1, A ≠ 0 → D - 5 < A.rank)
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n)) + 10) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_codim_le_ten_of_rank_gt_sub_five
    (block K n) hPI hno hcodim

/-! ### Unconditional full-rank \((6, 6)\) forcing at \(D = 6\) -/

private lemma not_slice_five_six_eq_six {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hno1S : ∀ A ∈ wordSpan K 1, A ≠ 0 → 1 < A.rank)
    (hW14 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 14)
    {N : ℕ} {X Y : Matrix (Fin 6) (Fin N) ℂ} (hX5 : X.rank = 5) (hY6 : Y.rank = 6)
    (h10 : 10 ≤ Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
      ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat6)) : False := by
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range X.mulVecLin)
  have hP5 : P.rank = 5 := hPrank.trans hX5
  by_cases hex3 : ∃ Z₀ ∈ projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) P, Z₀.rank = 3
  · obtain ⟨Z₀, hZ₀WP, hZ₀3⟩ := hex3
    obtain ⟨B, hB, hBPpos, hBPle2, _⟩ :=
      exists_mul_proj_rank_le_two_of_rank_eq_three K hPI hno1S hPidem hP5 hZ₀WP hZ₀3
    have hBXeq : (B * X).rank = (B * P).rank :=
      congrArg (fun S : Submodule ℂ (Fin 6 → ℂ) ↦ Module.finrank ℂ S) <| by
        ext y; constructor
        · rintro ⟨v, rfl⟩
          obtain ⟨w, hw⟩ : X *ᵥ v ∈ LinearMap.range P.mulVecLin := hPrange.symm ▸ ⟨v, rfl⟩
          exact ⟨w, by simp [mulVec_mulVec, show P *ᵥ w = X *ᵥ v from hw]⟩
        · rintro ⟨v, rfl⟩
          obtain ⟨w, hw⟩ : P *ᵥ v ∈ LinearMap.range X.mulVecLin := hPrange ▸ ⟨v, rfl⟩
          exact ⟨w, by simp [mulVec_mulVec, show X *ᵥ w = P *ᵥ v from hw]⟩
    have hslice := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI X Y hB
    rw [hX5, hY6, hBXeq] at hslice; omega
  · push Not at hex3
    have hWP4 := finrank_projSupported_le_four_of_no_rank_three K hPI hP5 hex3
    have hg := two_mul_finrank_inf_range_rectTwoSidedMul_le K X Y hPh hPidem hPrange
    dsimp only at hg; omega

/-- **Unconditional full-rank \((6, 6)\) forcing at \(D = 6\) (Engine G3, without trace
preservation).** -/
theorem rank_eq_six_of_succShot_slice_of_eq_six {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {N : ℕ} {X Y : Matrix (Fin 6) (Fin N) ℂ} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (hno1 : ∀ A ∈ confusabilitySpan K, Yᴴ * A * X ≠ 0 → 1 < (Yᴴ * A * X).rank) :
    X.rank = 6 ∧ Y.rank = 6 := by
  obtain ⟨hX4, hY4, hsum, hlin, hwle⟩ := succShot_slice_rank_stats_fr K hPI hXne hYne hno1
  have hXle6 : X.rank ≤ 6 := rank_le_height X; have hYle6 : Y.rank ≤ 6 := rank_le_height Y
  have hno1S : ∀ A ∈ wordSpan K 1, A ≠ 0 → 1 < A.rank := fun A hA hAne ↦ by
    by_contra hle
    have := finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_exists_rank_one
      K hPI hA (le_antisymm (by omega) (one_le_rank_of_ne_zero_fr hAne)); omega
  have hW14 := finrank_orth_le_fourteen_eq_six_fr K hPI
  have hnot4X : X.rank ≠ 4 := fun h4 ↦ by
    obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.range X.mulVecLin)
    have := two_mul_finrank_inf_range_rectTwoSidedMul_le K X Y hPh hPidem hPrange
    have := finrank_projSupportedSubmodule_le_three_of_eq_six_of_rank_eq_four
      K hPI (hPrank.trans h4); dsimp only at *; omega
  have hnot4Y : Y.rank ≠ 4 := fun h4 ↦ by
    obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.range Y.mulVecLin)
    have := two_mul_finrank_inf_range_rectTwoSidedMul_le_right K X Y hPh hPidem hPrange
    have := finrank_projSupportedSubmodule_le_three_of_eq_six_of_rank_eq_four
      K hPI (hPrank.trans h4); dsimp only at *; omega
  have hnot55 : ¬ (X.rank = 5 ∧ Y.rank = 5) := fun ⟨hX5, hY5⟩ ↦ by
    obtain ⟨B, hB, hBXne, hBXle⟩ :=
      exists_mem_wordSpan_one_mul_rect_rank_le K hPI (s := 3) X (by omega) (by rw [hX5]; omega)
    have hBXpos := one_le_rank_of_ne_zero_fr hBXne
    have hle := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI X Y hB
    rw [hX5, hY5] at hle; omega
  have hnot5X : X.rank ≠ 5 := fun hX5 ↦
    not_slice_five_six_eq_six K hPI hno1S hW14 (X := X) (Y := Y) hX5 (by omega) (by omega)
  have hnot5Y : Y.rank ≠ 5 := fun hY5 ↦ by
    have hswap : Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
        ⊓ LinearMap.range (rectTwoSidedMul Y Xᴴ) : Submodule ℂ Mat6) =
        Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) ⊓
          LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat6) :=
      finrank_eq_of_conjTranspose_iff_fr
        (fun _ ⟨hMW, C, hC⟩ ↦ ⟨conjTranspose_mem_orth_confSpan_fr K hMW, Cᴴ, by
          rw [← hC]; simp [rectTwoSidedMul, conjTranspose_mul, Matrix.mul_assoc]⟩)
        (fun _ ⟨hMW, C, hC⟩ ↦ ⟨conjTranspose_mem_orth_confSpan_fr K hMW, Cᴴ, by
          rw [← hC]; simp [rectTwoSidedMul, conjTranspose_mul, Matrix.mul_assoc]⟩)
    exact not_slice_five_six_eq_six K hPI hno1S hW14 (X := Y) (Y := X) hY5 (by omega) (by omega)
  omega

private lemma one_lt_rank_of_mem_confusabilitySpan_of_hasKShot_eq_six {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {k : ℕ} (hbit : HasKShotZeroErrorBit k (mapLM K)) :
    ∀ A ∈ confusabilitySpan K, A ≠ 0 → 1 < A.rank := by
  classical
  have hex : ∃ n : ℕ, HasKShotZeroErrorBit n (mapLM K) := ⟨k, hbit⟩
  cases h : Nat.find hex with
  | zero => exact False.elim (not_hasKShotZeroErrorBit_zero_fr (mapLM K) (h ▸ Nat.find_spec hex))
  | succ m =>
      obtain ⟨X, Y, hXne, hYne, hno1⟩ := exists_reshaped_succShot_avoiding_rank_one
        K (Nat.find_min hex (by omega)) (h ▸ Nat.find_spec hex)
      obtain ⟨hX6, hY6⟩ := rank_eq_six_of_succShot_slice_of_eq_six K hPI hXne hYne hno1
      exact fun A hA hAne ↦
        one_lt_rank_of_mem_confusabilitySpan_of_fullRank_slice K hX6 hY6 hno1 hA hAne

/-! ### Dual positivity improvement of \(W = S(K)^\perp\) -/

/-- **Dual positivity improvement of \(W = S(K)^\perp\) (Engine G4).** -/
theorem isPositivityImproving_of_confusabilitySpan_rank_gt_one {ι κ : Type*} [Fintype κ]
    (K : ι → Mat) (hS : ∀ A ∈ confusabilitySpan K, A ≠ 0 → 1 < A.rank) (L : κ → Mat)
    (hL : wordSpan L 1 = (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    IsPositivityImproving (mapLM L) ∧ ∀ v : Fin D → ℂ, v ≠ 0 → Submodule.span ℂ
      {w : Fin D → ℂ | ∃ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
        w = Z *ᵥ v} = ⊤ := by
  have hspread : ∀ v : Fin D → ℂ, v ≠ 0 → Submodule.span ℂ {w : Fin D → ℂ |
      ∃ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K), w = Z *ᵥ v} = ⊤ :=
    fun v hv ↦ by
      set Sv := Submodule.span ℂ {w : Fin D → ℂ |
        ∃ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K), w = Z *ᵥ v}
      let eLp : EuclideanSpace ℂ (Fin D) ≃ₗ[ℂ] (Fin D → ℂ) := WithLp.linearEquiv 2 ℂ (Fin D → ℂ)
      have horth_bot : (Sv.map eLp.symm.toLinearMap)ᗮ = ⊥ := by
        rw [eq_bot_iff]; intro u hu; rw [Submodule.mem_bot]; apply eLp.injective; rw [map_zero]
        have hmemS : vecMulVec v (star (eLp u)) ∈ confusabilitySpan K := by
          rw [← LinearMap.BilinForm.orthogonal_orthogonal Matrix.traceBilinForm_nondegenerate
            (fun _ _ h ↦ by rw [Matrix.traceBilinForm_apply, trace_mul_comm]; exact h)
            (confusabilitySpan K), LinearMap.BilinForm.mem_orthogonal_iff]; intro Z hZW
          rw [Matrix.traceBilinForm_apply, trace_mul_comm, trace_vecMulVec_mul]
          have h0 := (Submodule.mem_orthogonal _ _).mp hu (eLp.symm (Z *ᵥ v))
            ⟨Z *ᵥ v, Submodule.subset_span ⟨Z, hZW, rfl⟩, rfl⟩
          rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
          simpa [eLp, dotProduct, star_sum, star_mul', mul_comm] using congrArg star h0
        have hzero : vecMulVec v (star (eLp u)) = 0 := by
          by_contra hne; have := hS _ hmemS hne
          have hle : (vecMulVec v (star (eLp u))).rank ≤ 1 :=
            (Submodule.finrank_mono (t := Submodule.span ℂ ({v} : Set (Fin D → ℂ))) <| by
              rintro _ ⟨w, rfl⟩; rw [mulVecLin_apply,
                show vecMulVec v (star (eLp u)) *ᵥ w = dotProduct (star (eLp u)) w • v by
                  funext i; simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum,
                    mul_comm, mul_left_comm]]
              exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)).trans
              (finrank_span_singleton hv).le
          omega
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv; funext j
        exact star_eq_zero.mp ((mul_eq_zero.mp (by
          simpa [vecMulVec_apply] using congrFun (congrFun hzero i₀) j)).resolve_left hi₀)
      have htop_map : Sv.map eLp.symm.toLinearMap = ⊤ := Submodule.eq_top_of_finrank_eq (by
        have := Submodule.finrank_add_finrank_orthogonal (Sv.map eLp.symm.toLinearMap)
        rwa [horth_bot, finrank_bot, add_zero] at this)
      exact eq_top_iff.mpr fun w _ ↦ by
        obtain ⟨w', hw', heq⟩ := show eLp.symm w ∈ Sv.map eLp.symm.toLinearMap from
          htop_map ▸ Submodule.mem_top
        exact (eLp.symm.injective heq) ▸ hw'
  refine ⟨?_, hspread⟩
  rw [← pow_one (mapLM L), isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan]
  intro v hv; rw [eq_top_iff, ← hspread v hv, Submodule.span_le]
  rintro _ ⟨Z, hZW, rfl⟩; rw [← hL, wordSpan_one] at hZW
  induction hZW using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨fun _ ↦ i, by
      simp [evalWord, List.ofFn_succ]⟩
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [add_mulVec]; exact Submodule.add_mem _ h1 h2
  | smul _ _ _ h1 => rw [smul_mulVec]; exact Submodule.smul_mem _ _ h1

/-! ### Complete \(D = 6\) closures for \(\dim K_P \ge 4\) and \(\dim(B W) \le 7\) -/

/-- **Codimension at most \(12\) at \(D = 6\) when a rank-\(3\) right kernel has dimension
\(\ge 4\) (without trace preservation).** -/
theorem finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_four_le_rightKernel
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKP4 : 4 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 12 := by
  by_cases hle2 : ∃ A ∈ wordSpan K 1, A ≠ 0 ∧ A.rank ≤ 2
  · obtain ⟨A, hA, hAne, hA2⟩ := hle2
    exact (finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
      K hPI hA hAne hA2).trans (by omega)
  · push Not at hle2
    have hQ3 : (1 - P).rank = 3 := by rw [rank_one_sub_idem_fr hPidem, hP3]
    have hKPrank := rank_eq_sub_of_mul_proj_eq_zero_six K (fun A hA hne ↦ by
      have := hle2 A hA hne; omega) hPidem hP3
    obtain ⟨B, ⟨hB, hBP⟩, hBne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) ≠ ⊥ from
        fun h0 ↦ by rw [h0, finrank_bot] at hKP4; omega)
    have hB3 : B.rank = 3 := (hKPrank B hB hBP hBne).trans hQ3
    have hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq (by
        rintro _ ⟨v, rfl⟩; simp [mulVec_mulVec, show B * P = 0 from hBP]) (by
        have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin] at hrn
        change P.rank = _; change B.rank + _ = 6 at hrn; omega)
    have hq4 := finrank_range_projCompress_le K hPh hPidem hKPrank (by omega); rw [hQ3] at hq4
    obtain ⟨hdimW, _, _, hU'le, _, hKBle, _⟩ :=
      finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
    rw [hB3, hP3] at hU'le; have := hKBle (by omega); omega

/-- **Complete \(D = 6\) all-shot closure when a rank-\(3\) right kernel has dimension \(\ge 4\)
(Engine G5a, all Kraus ranks, without trace preservation).** -/
theorem not_hasKShotZeroErrorBit_of_eq_six_of_four_le_rightKernel {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKP4 : 4 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  by_cases hle2 : ∃ A ∈ wordSpan K 1, A ≠ 0 ∧ A.rank ≤ 2
  · obtain ⟨A, hA, hAne, hA2⟩ := hle2
    exact not_hasKShotZeroErrorBit_of_eq_six_of_exists_rank_le_two K hPI hA hAne hA2 k
  · push Not at hle2; intro hbit
    have hS := one_lt_rank_of_mem_confusabilitySpan_of_hasKShot_eq_six K hPI hbit
    have hQ3 : (1 - P).rank = 3 := by rw [rank_one_sub_idem_fr hPidem, hP3]
    have hKPrank := rank_eq_sub_of_mul_proj_eq_zero_six K (fun A hA hne ↦ by
      have := hle2 A hA hne; omega) hPidem hP3
    have hq4 := finrank_range_projCompress_le K hPh hPidem hKPrank (by omega)
    have hq5 := finrank_range_projCompress_ge_of_confusabilitySpan_rank_gt K hS
      (show (1 - P)ᴴ = 1 - P by simp [hPh])
    dsimp only at hq5; rw [hQ3] at hq4 hq5; omega

/-- Regularized form of `not_hasKShotZeroErrorBit_of_eq_six_of_four_le_rightKernel`. -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_four_le_rightKernel {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKP4 : 4 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := fun ⟨k, _, hbit⟩ ↦
  not_hasKShotZeroErrorBit_of_eq_six_of_four_le_rightKernel K hPI hPh hPidem hP3 hKP4 k hbit
/-- Blocked-power form of `not_hasRegularizedZeroErrorCapacity_of_eq_six_of_four_le_rightKernel`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_four_le_rightKernel
    {ι : Type*} [Fintype ι] (K : ι → Mat6) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKP4 : 4 ≤ Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_four_le_rightKernel
    (block K n) hPI hPh hPidem hP3 hKP4
/-- **Complete \(D = 6\) all-shot closure for \(\dim(B W) \le 7\) (Engine G5b, no TP).** -/
theorem not_hasKShotZeroErrorBit_of_eq_six_of_mulLeft_le_seven {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K)) {B : Mat6} (hB3 : B.rank = 3)
    (hBW7 : Module.finrank ℂ (((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)).map
      (LinearMap.mulLeft ℂ B)) ≤ 7) (k : ℕ) : ¬ HasKShotZeroErrorBit k (mapLM K) := by
  intro hbit
  have hS := one_lt_rank_of_mem_confusabilitySpan_of_hasKShot_eq_six K hPI hbit
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn; change B.rank + _ = 6 at hrn; omega
  have hWP0 := finrank_projSupportedSubmodule_eq_zero_of_rank_le_three K hPI hPh (by omega)
  have hinv := finrank_orthogonal_confusabilitySpan_le_of_confusabilitySpan_rank_gt
    K hS hPh hPidem hPrange
  dsimp only at hinv; rw [hB3, hWP0] at hinv; have hadd := finrank_orth_add_confSpan_fr K
  exact not_hasKShotZeroErrorBit_of_le_nine_of_codim_le_ten (by omega) K hPI (by omega) k hbit
/-- Regularized form of `not_hasKShotZeroErrorBit_of_eq_six_of_mulLeft_le_seven`. -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_mulLeft_le_seven {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K)) {B : Mat6} (hB3 : B.rank = 3)
    (hBW7 : Module.finrank ℂ (((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)).map
      (LinearMap.mulLeft ℂ B)) ≤ 7) : ¬ HasRegularizedZeroErrorCapacity (mapLM K) :=
  fun ⟨k, _, hbit⟩ ↦ not_hasKShotZeroErrorBit_of_eq_six_of_mulLeft_le_seven K hPI hB3 hBW7 k hbit
/-- Blocked-power form of `not_hasRegularizedZeroErrorCapacity_of_eq_six_of_mulLeft_le_seven`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_mulLeft_le_seven
    {ι : Type*} [Fintype ι] (K : ι → Mat6) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) {B : Mat6} (hB3 : B.rank = 3)
    (hBW7 : Module.finrank ℂ (((Matrix.traceBilinForm (Fin 6)).orthogonal
      (confusabilitySpan (block K n))).map (LinearMap.mulLeft ℂ B)) ≤ 7) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_mulLeft_le_seven (block K n) hPI hB3 hBW7

/-! ### Sharp \(D = 6, r = 12\) structural lock and closures -/

private lemma finrank_orth_conjKrausSpan_inf_range_mulLeft_eq_six {ι : Type*}
    (K : ι → Mat6) {B P' : Mat6} (hB3 : B.rank = 3) (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) + krausRank K =
    18 + Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) := by
  have hsum := finrank_map_add_finrank_inf_range_eq (conjKrausSpan K) B (1 : Mat6)
  dsimp only at hsum
  rw [show (LinearMap.mulLeft ℂ (1 : Mat6)ᴴ).comp (LinearMap.mulRight ℂ B) =
        LinearMap.mulRight ℂ B by ext M i j; simp,
      show (LinearMap.mulLeft ℂ B).comp (LinearMap.mulRight ℂ (1 : Mat6)ᴴ) =
        LinearMap.mulLeft ℂ B by ext M i j; simp, hB3, rank_one_mat_fr] at hsum
  have hrn := finrank_map_add_inf_ker_fr (conjKrausSpan K) (LinearMap.mulRight ℂ B)
  have hfin_conj : Module.finrank ℂ (conjKrausSpan K) = krausRank K :=
    finrank_eq_of_conjTranspose_iff_fr
      (fun M hM ↦ (mem_conjKrausSpan_iff K Mᴴ).mpr (by simpa using hM))
      (fun M hM ↦ (mem_conjKrausSpan_iff K M).mp hM)
  have hker_eq :
      LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) = LinearMap.ker (LinearMap.mulLeft ℂ P') := by
    ext A; simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply]; constructor
    · intro hBhA; ext i j
      obtain ⟨v, hv⟩ : P'.col i ∈ LinearMap.range B.mulVecLin :=
        hP'range ▸ ⟨Pi.single i 1, by ext a; simp⟩
      have h1 : (P' * A) i j = dotProduct (star (P'.col i)) (A.col j) := by
        simp [mul_apply, dotProduct, col_apply,
          fun k ↦ by simpa [conjTranspose_apply] using congrFun (congrFun hP'h.symm i) k]
      rw [h1, ← hv, mulVecLin_apply, star_mulVec, ← dotProduct_mulVec,
        show Bᴴ *ᵥ A.col j = 0 by rw [← mulVec_single_one A j, mulVec_mulVec, hBhA, zero_mulVec],
        dotProduct_zero]; rfl
    · intro hPA
      have hBhP : Bᴴ * P' = Bᴴ := by
        simpa only [conjTranspose_mul, hP'h] using congrArg conjTranspose
          (proj_mul_eq_self_of_col_mem_range_fr hP'idem fun b ↦
            hP'range.symm ▸ ⟨Pi.single b 1, by ext c; simp⟩)
      rw [← hBhP, mul_assoc, hPA, mul_zero]
  have hKeq : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) : Submodule ℂ Mat6) =
      Module.finrank ℂ
        (conjKrausSpan K ⊓ LinearMap.ker (LinearMap.mulRight ℂ B) : Submodule ℂ Mat6) :=
    finrank_eq_of_conjTranspose_iff_fr
      (fun M hM ↦ ⟨(mem_conjKrausSpan_iff K M).mp hM.1, by
        change Bᴴ * Mᴴ = 0
        simpa [conjTranspose_mul] using congrArg conjTranspose (show M * B = 0 from hM.2)⟩)
      (fun A hA ↦ ⟨(mem_conjKrausSpan_iff K Aᴴ).mpr (by simpa using hA.1), by
        change Aᴴ * B = 0
        simpa [conjTranspose_mul] using congrArg conjTranspose (show Bᴴ * A = 0 from hA.2)⟩)
  rw [hker_eq] at hKeq; rw [hfin_conj] at hrn; omega

/-- **Sharp \(D = 6, r = 12\) structural lock (Engine G6, without trace preservation).** -/
theorem struct_of_succShot_eq_six_of_twelve_le_krausRank {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {Z₀ B P P' : Mat6}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) (hB : B ∈ wordSpan K 1) (hBne : B ≠ 0) (hBZ₀ : B * Z₀ = 0)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    krausRank K = 12 ∧ (∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank) ∧
    11 ≤ Module.finrank ℂ W ∧ Module.finrank ℂ W ≤ 14 ∧ B.rank = 3 ∧
    Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)
      = 3 ∧
    5 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) ∧
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) ≤ 6 ∧
    3 ≤ Module.finrank ℂ U' ∧ Module.finrank ℂ U' ≤ 4 ∧
    8 ≤ Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) ∧
    Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) ≤ 10 ∧
    2 ≤ Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6)
      ∧ Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 4 := by
  intro W W₀ U'
  have hr12 : krausRank K = 12 := by
    by_contra h; exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_krausRank
      K hPI (by omega) hcap
  have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h; exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_le_two
      K hPI hA hAne (by omega) hcap
  have hadd := finrank_orth_add_confSpan_fr K
  have hW11 : 11 ≤ Module.finrank ℂ W := by
    by_contra h; exact not_hasRegularizedZeroErrorCapacity_of_le_nine_of_codim_le_ten (by omega)
      K hPI (by change Module.finrank ℂ W + _ = 6 ^ 2 at hadd; omega) hcap
  have hW14 : Module.finrank ℂ W ≤ 14 := finrank_orth_le_fourteen_eq_six_fr K hPI
  have hBrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hBrn
  have hB3 : B.rank = 3 := by
    have : 3 ≤ Module.finrank ℂ (LinearMap.ker B.mulVecLin) := hZ₀3 ▸ Submodule.finrank_mono
      (by rintro _ ⟨v, rfl⟩; simp [mulVec_mulVec, hBZ₀])
    change B.rank + _ = 6 at hBrn; have := hno2 B hB hBne; omega
  have hP3 : P.rank = 3 := by
    change B.rank + _ = 6 at hBrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 3
    rw [hPrange]; omega
  have hQ3 : (1 - P).rank = 3 := by rw [rank_one_sub_idem_fr hPidem, hP3]
  have hKP_le3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) ≤ 3 := by
    by_contra h; exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_four_le_rightKernel
      K hPI hPh hPidem hP3 (by omega) hcap
  have hZ₀hP : Z₀ᴴ * P = Z₀ᴴ := by
    simpa only [conjTranspose_mul, hPh] using congrArg conjTranspose
      (proj_mul_eq_self_of_col_mem_range_fr hPidem fun j ↦ by
        rw [hPrange]; change B *ᵥ Z₀.col j = 0
        rw [← mulVec_single_one Z₀ j, mulVec_mulVec, hBZ₀, zero_mulVec])
  have hgrn := finrank_map_add_inf_ker_fr (wordSpan K 1) (LinearMap.mulRight ℂ Z₀ᴴ)
  have hgran_mono : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ)) ≤
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) :=
    Submodule.finrank_mono fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ ⟨mul_mem_orth_conjKrausSpan K hA
      (conjTranspose_mem_orth_confSpan_fr K hZ₀), A * Z₀ᴴ, by
      change (A * Z₀ᴴ) * P = A * Z₀ᴴ; rw [mul_assoc, hZ₀hP]⟩
  obtain ⟨P₂, hP₂h, hP₂idem, hP₂rank, hP₂range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range Z₀ᴴ.mulVecLin)
  have hP₂3 : P₂.rank = 3 := by rw [hP₂rank]; change Z₀ᴴ.rank = 3; rw [rank_conjTranspose, hZ₀3]
  have hker_le3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ Z₀ᴴ) : Submodule ℂ Mat6) ≤ 3 := by
    have hsub : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ Z₀ᴴ) : Submodule ℂ Mat6) ≤
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P₂) : Submodule ℂ Mat6) :=
      fun A ⟨hA, hAZ⟩ ↦ ⟨hA, by
        change A * P₂ = 0; ext i j
        obtain ⟨v, hv⟩ : P₂.col j ∈ LinearMap.range Z₀ᴴ.mulVecLin :=
          hP₂range ▸ ⟨Pi.single j 1, by ext a; simp⟩
        exact (show (A * P₂) i j = (A *ᵥ P₂.col j) i by
          rw [← mulVec_single_one P₂ j, mulVec_mulVec, mulVec_single_one]; rfl).trans (by
          rw [← hv, mulVecLin_apply, mulVec_mulVec, show A * Z₀ᴴ = 0 from hAZ, zero_mulVec]; rfl)⟩
    refine (Submodule.finrank_mono hsub).trans ?_
    by_contra h; exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_four_le_rightKernel
      K hPI hP₂h hP₂idem hP₂3 (by omega) hcap
  have hident := finrank_orth_conjKrausSpan_inf_range_mulRight_eq K P; rw [hPh, hP3] at hident
  have hrnP := finrank_map_add_inf_ker_fr (wordSpan K 1) (LinearMap.mulRight ℂ P)
  change Module.finrank ℂ _ + Module.finrank ℂ _ = krausRank K at hgrn hrnP
  have hKP3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) = 3 := by omega
  have hq_le6 : Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) ≤ 6 :=
    finrank_range_projCompress_le_six_of_eq_six_of_three_le_rightKernel
      K hPh hPidem hP3 (rank_eq_sub_of_mul_proj_eq_zero_six K hno2 hPidem hP3) (by omega)
  obtain ⟨k₀, hk₀pos, hk₀bit⟩ := hcap
  have hS := one_lt_rank_of_mem_confusabilitySpan_of_hasKShot_eq_six K hPI hk₀bit
  have hq_ge5 : 5 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) := by
    have h := finrank_range_projCompress_ge_of_confusabilitySpan_rank_gt K hS
      (show (1 - P)ᴴ = 1 - P by simp [hPh])
    dsimp only at h; rw [hQ3] at h; exact by change _ ≤ Module.finrank ℂ (W.map _) + _ at h; omega
  obtain ⟨hdimW, _, _, hU'_le4, _, hKB_leU', _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  change Module.finrank ℂ W =
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) + Module.finrank ℂ U' +
      Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) at hdimW
  change Module.finrank ℂ U' ≤ (B.rank - 1) * (P.rank - 1) at hU'_le4
  change P.rank ≤ 3 → Module.finrank ℂ
    (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) ≤ Module.finrank ℂ U' at hKB_leU'
  rw [hB3, hP3] at hU'_le4; have hKB_le := hKB_leU' (by omega)
  have hBW_eq : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) =
      Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) + Module.finrank ℂ U' := by
    have := finrank_map_add_inf_ker_fr W (LinearMap.mulLeft ℂ B); omega
  have hBW_ge8 : 8 ≤ Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) := by
    by_contra h; exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_mulLeft_le_seven
      K hPI hB3 (by omega) ⟨k₀, hk₀pos, hk₀bit⟩
  have hleft_eq := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq_six K hB3 hP'h hP'idem hP'range
  have hBW_leV : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) ≤
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) :=
    Submodule.finrank_mono fun _ ⟨Z, hZW, hEq⟩ ↦ hEq ▸ ⟨mul_mem_orth_conjKrausSpan K hB hZW, Z, rfl⟩
  have hQ'3 : (1 - P').rank = 3 := by
    rw [rank_one_sub_idem_fr hP'idem]
    change 6 - Module.finrank ℂ (LinearMap.range P'.mulVecLin) = 3
    rw [hP'range]; change 6 - B.rank = 3; omega
  have hleft_le4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := 1 - P') (B := (1 : Mat6)) (t := 2)
      (U := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P'))
      (fun A hA ↦ ⟨A, by change (1 - P') * A * 1 = A; simp [sub_mul, show P' * A = 0 from hA.2]⟩)
      (fun A hA hne ↦ by have := hno2 A hA.1 hne; omega)
    rw [hQ'3, rank_one_mat_fr] at h; omega
  exact ⟨hr12, hno2, hW11, hW14, hB3, hKP3, hq_ge5, hq_le6, by omega, hU'_le4,
    hBW_ge8, by omega, by omega, hleft_le4⟩

/-- **\(D = 6, r \ge 12\) regularized closure for \(\dim_{\mathbb{C}} U' \le 2\) (no TP).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_twelve_le_krausRank_of_offDiag_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) {Z₀ B P : Mat6}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) (hB : B ∈ wordSpan K 1) (hBne : B ≠ 0) (hBZ₀ : B * Z₀ = 0)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hU'2 : let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
      let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
      Module.finrank ℂ (W₀.map (LinearMap.mulLeft ℂ (1 - P))) ≤ 2) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := fun hcap ↦ by
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hst := struct_of_succShot_eq_six_of_twelve_le_krausRank K hPI hr hcap
    hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP'h hP'idem hP'range
  dsimp only at hst hU'2; omega
/-- Blocked-power form of `..._twelve_le_krausRank_of_offDiag_le_two`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_twelve_le_krausRank_of_offDiag_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat6) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) (hr : 12 ≤ krausRank (block K n))
    {Z₀ B P : Mat6}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan (block K n)))
    (hZ₀3 : Z₀.rank = 3) (hB : B ∈ wordSpan (block K n) 1) (hBne : B ≠ 0) (hBZ₀ : B * Z₀ = 0)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hU'2 : let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan (block K n))
      let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
      Module.finrank ℂ (W₀.map (LinearMap.mulLeft ℂ (1 - P))) ≤ 2) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_twelve_le_krausRank_of_offDiag_le_two
    (block K n) hPI hr hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hU'2
/-- **\(D = 6, r \ge 12\) regularized closure for \(\dim K_{P'}^{\mathrm{left}} \le 1\).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_twelve_le_krausRank_of_leftKernel_le_one
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) {B P' : Mat6} (hB : B ∈ wordSpan K 1) (hB3 : B.rank = 3)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin)
    (hK1 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 1) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  have hleft := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq_six K hB3 hP'h hP'idem hP'range
  have hBW_leV : Module.finrank ℂ (((Matrix.traceBilinForm (Fin 6)).orthogonal
      (confusabilitySpan K)).map (LinearMap.mulLeft ℂ B)) ≤
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) :=
    Submodule.finrank_mono fun _ ⟨Z, hZW, hEq⟩ ↦ hEq ▸ ⟨mul_mem_orth_conjKrausSpan K hB hZW, Z, rfl⟩
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_mulLeft_le_seven K hPI hB3 (by omega)
/-- Blocked-power form of `..._twelve_le_krausRank_of_leftKernel_le_one`. -/
theorem
    not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_twelve_le_krausRank_of_leftKernel_le_one
    {ι : Type*} [Fintype ι] (K : ι → Mat6) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) (hr : 12 ≤ krausRank (block K n))
    {B P' : Mat6} (hB : B ∈ wordSpan (block K n) 1) (hB3 : B.rank = 3)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin)
    (hK1 : Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 1) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_twelve_le_krausRank_of_leftKernel_le_one
    (block K n) hPI hr hB hB3 hP'h hP'idem hP'range hK1

end Kraus

end
