/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
public import Mathlib.LinearAlgebra.Matrix.Bilinear
import QICLean.Kraus.Wielandt.ConfusabilityDualCompression
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityGrassmannSlice
import QICLean.Kraus.Wielandt.ConfusabilityKernelCompression
import QICLean.Kraus.Wielandt.ConfusabilitySharpBounds
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotSlice

/-!
# Bilinear flag bounds, eigenvector compression, and complete \(D = 6, r \ge 13\) closure

For complex matrix subspaces and positivity-improving finite Kraus families \(K\) on
\(M_D(\mathbb{C})\) (without trace preservation), this file develops **Engine D**:
1. **Bilinear vector-span and flag bounds (Theorems D1, D2):**
   \(\dim_{\mathbb{C}}\operatorname{span}_{\mathbb{C}}\{A v : A \in U, v \in F\}
   \ge \dim_{\mathbb{C}} U + \dim_{\mathbb{C}} F - 1\), and every \(t\)-drop flag on \(L\)
   forces \(\dim_{\mathbb{C}}\operatorname{span}_{\mathbb{C}}\{A M : A \in U, M \in L\}
   \ge t(\dim_{\mathbb{C}} U - 1) + \dim_{\mathbb{C}} L\).
2. **Five-drop flag in \(M_{3 \times 6}(\mathbb{C})\) (Theorem D3):** every rank-\(1\)-avoiding
   subspace \(L \subseteq M_{3 \times 6}(\mathbb{C})\) with \(\dim_{\mathbb{C}} L \ge 9\)
   admits a \(5\)-drop flag.
3. **Eigenvector compression ceiling at \(D = 6\) (Theorem D4):** for a rank-\(3\) orthogonal
   projection \(P\) with \(Q = 1 - P\) and \(\dim_{\mathbb{C}} K_P \ge 3\),
   \(\dim_{\mathbb{C}}\{Q Z Q : Z \in S(K)^\perp\} \le 6\).
4. **Complete \(D = 6, \operatorname{krausRank}(K) \ge 13\) closure (Theorem D5):** proves
   \(\dim_{\mathbb{C}} S(K)^\perp \le 11\), \(\dim_{\mathbb{C}} S(K) \ge 25\), and
   \(C_0(E_K) = 0\) unconditionally at \(D = 6, r \ge 13\).

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators InnerProductSpace
open Matrix

namespace Kraus

/-! ### Theorem D3: Five-drop flag in \(M_{3 \times 6}(\mathbb{C})\) -/

private lemma exists_rank_one_step_three_six
    {L : Submodule ℂ (Matrix (Fin 3) (Fin 6) ℂ)}
    (hL9 : 9 ≤ Module.finrank ℂ L) (hno1 : ∀ M ∈ L, M ≠ 0 → 1 < M.rank)
    {W : Submodule ℂ (Fin 6 → ℂ)}
    (hW1 : 1 ≤ Module.finrank ℂ W) (hW4 : Module.finrank ℂ W ≤ 4) :
    ∃ M ∈ L, ∃ x ∈ W, M *ᵥ x ≠ 0 ∧
      Module.finrank ℂ (W ⊓ LinearMap.ker M.mulVecLin : Submodule ℂ (Fin 6 → ℂ)) =
        Module.finrank ℂ W - 1 := by
  obtain ⟨PW, _, hPWidem, hPWrank, hPWrange⟩ := exists_orthProj_onto_submodule W
  have hsum := finrank_map_add_inf_ker L (mulRightLinearMap (Fin 3) ℂ PW)
  have hker := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
    (A := (1 : Matrix (Fin 3) (Fin 3) ℂ)) (B := 1 - PW) (t := 1)
    (U := L ⊓ LinearMap.ker (mulRightLinearMap (Fin 3) ℂ PW))
    (fun M hM ↦ ⟨M, by
      change (1 : Matrix (Fin 3) (Fin 3) ℂ) * M * (1 - PW) = M
      rw [Matrix.one_mul, Matrix.mul_sub, show M * PW = 0 from hM.2, Matrix.mul_one, sub_zero]⟩)
    (fun M hM ↦ hno1 M hM.1)
  rw [rank_one_mat, rank_one_sub_idem hPWidem, hPWrank] at hker
  obtain ⟨M, hML, hMne, hMle⟩ : ∃ M ∈ L, M * PW ≠ 0 ∧ (M * PW).rank ≤ 1 := by
    by_contra hall
    push Not at hall
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := (1 : Matrix (Fin 3) (Fin 3) ℂ)) (B := PW) (t := 1)
      (U := L.map (mulRightLinearMap (Fin 3) ℂ PW))
      (by rintro _ ⟨M, _, rfl⟩; exact ⟨M, congrArg (· * PW) (Matrix.one_mul M)⟩)
      (by rintro _ ⟨M, hM, rfl⟩ hne; exact hall M hM hne)
    rw [rank_one_mat, hPWrank] at h
    omega
  have hrn := rank_mul_add_finrank_range_inf_ker M PW
  rw [hPWrange, hPWrank] at hrn
  have hpos := one_le_rank_of_ne_zero hMne
  obtain ⟨v, hv⟩ := exists_mulVec_ne_zero hMne
  exact ⟨M, hML, PW *ᵥ v, hPWrange ▸ ⟨v, rfl⟩, by rwa [Matrix.mulVec_mulVec], by omega⟩

/-- **Five-drop flag in \(M_{3 \times 6}(\mathbb{C})\) (Theorem D3).** Every subspace
\(L \subseteq M_{3 \times 6}(\mathbb{C})\) of dimension at least \(9\) avoiding rank \(1\)
admits a \(5\)-drop flag \((x_0, x_1, x_2, x_3, x_4)\) in \(\mathbb{C}^6\). -/
theorem exists_five_drop_flag_of_three_six_ge_nine
    {L : Submodule ℂ (Matrix (Fin 3) (Fin 6) ℂ)}
    (hL9 : 9 ≤ Module.finrank ℂ L) (hno1 : ∀ M ∈ L, M ≠ 0 → 1 < M.rank) :
    ∃ x : Fin 5 → (Fin 6 → ℂ),
      ∀ i : Fin 5, ∃ M ∈ L, (∀ j : Fin 5, j < i → M *ᵥ x j = 0) ∧ M *ᵥ x i ≠ 0 := by
  have hex4 : ∃ M₄ ∈ L, M₄ ≠ 0 ∧ M₄.rank ≤ 2 := by
    by_contra hall; push Not at hall
    have := finrank_le_mul_sub_of_forall_rank_gt (m := 3) (n := 6) (r := 2) L hall; omega
  obtain ⟨M₄, hM₄L, hM₄ne, hM₄le2⟩ := hex4
  have hM₄eq2 : M₄.rank = 2 := by have := hno1 M₄ hM₄L hM₄ne; omega
  let W₄ : Submodule ℂ (Fin 6 → ℂ) := LinearMap.ker M₄.mulVecLin
  have hW₄ : Module.finrank ℂ W₄ = 4 := by
    have hrn := Matrix.rank_add_finrank_ker M₄
    change M₄.rank + Module.finrank ℂ W₄ = 6 at hrn
    omega
  obtain ⟨M₃, hM₃L, x₃, hx₃, hM₃x₃, hW₃⟩ :=
    exists_rank_one_step_three_six hL9 hno1 (W := W₄) (by omega) (by omega)
  let W₃ := (W₄ ⊓ LinearMap.ker M₃.mulVecLin : Submodule ℂ (Fin 6 → ℂ))
  have hW₃' : Module.finrank ℂ W₃ = 3 := by rw [hW₃, hW₄]
  obtain ⟨M₂, hM₂L, x₂, hx₂, hM₂x₂, hW₂⟩ :=
    exists_rank_one_step_three_six hL9 hno1 (W := W₃) (by omega) (by omega)
  let W₂ := (W₃ ⊓ LinearMap.ker M₂.mulVecLin : Submodule ℂ (Fin 6 → ℂ))
  have hW₂' : Module.finrank ℂ W₂ = 2 := by rw [hW₂, hW₃']
  obtain ⟨M₁, hM₁L, x₁, hx₁, hM₁x₁, hW₁⟩ :=
    exists_rank_one_step_three_six hL9 hno1 (W := W₂) (by omega) (by omega)
  let W₁ := (W₂ ⊓ LinearMap.ker M₁.mulVecLin : Submodule ℂ (Fin 6 → ℂ))
  have hW₁' : Module.finrank ℂ W₁ = 1 := by rw [hW₁, hW₂']
  obtain ⟨M₀, hM₀L, x₀, hx₀, hM₀x₀, _⟩ :=
    exists_rank_one_step_three_six hL9 hno1 (W := W₁) (by omega) (by omega)
  obtain ⟨x₄, hM₄x₄⟩ := exists_mulVec_ne_zero hM₄ne
  refine ⟨![x₀, x₁, x₂, x₃, x₄], fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨M₀, hM₀L, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hM₀x₀⟩
  · exact ⟨M₁, hM₁L, fun j hj ↦ by
      fin_cases j <;> first | exact absurd hj (by decide) | exact hx₀.2, hM₁x₁⟩
  · exact ⟨M₂, hM₂L, fun j hj ↦ by
      fin_cases j <;> first | exact absurd hj (by decide) | exact hx₀.1.2 | exact hx₁.2, hM₂x₂⟩
  · refine ⟨M₃, hM₃L, fun j hj ↦ ?_, hM₃x₃⟩
    fin_cases j <;> first
      | exact absurd hj (by decide) | exact hx₀.1.1.2 | exact hx₁.1.2 | exact hx₂.2
  · refine ⟨M₄, hM₄L, fun j hj ↦ ?_, hM₄x₄⟩
    fin_cases j <;> first
      | exact absurd hj (by decide) | exact hx₀.1.1.1 | exact hx₁.1.1 | exact hx₂.1 | exact hx₃

/-! ### Theorem D5: Complete unconditional \(D = 6, r \ge 13\) zero-error closure -/

/-- **Codimension at most \(10\) at \(D = 6\) when \(\operatorname{krausRank}(K) \ge 13\),
\(S_1(K)\) avoids rank \(\le 2\), and \(S(K)^\perp\) contains a rank-three element (without trace
preservation).** -/
theorem
  finrank_orthogonal_confusabilitySpan_le_ten_of_eq_six_of_thirteen_le_krausRank_of_rank_ge_three
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 13 ≤ krausRank K)
    (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank)
    {Z₀ : Matrix (Fin 6) (Fin 6) ℂ}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 10 := by
  obtain ⟨B, hB, hBne, hBZ₀, hBle⟩ :=
    exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀ hZ₀3
  have hB3 : B.rank = 3 := by have := hno2 B hB hBne; omega
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  have hP3 : P.rank = 3 := by
    have hrn := Matrix.rank_add_finrank_ker B
    omega
  set Q : Matrix (Fin 6) (Fin 6) ℂ := 1 - P
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
  have hPZ₀ : P * Z₀ = Z₀ := proj_mul_eq_self_of_range_eq_ker hPidem hPrange hBZ₀
  have hZ₀hP : Z₀ᴴ * P = Z₀ᴴ := by
    simpa only [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hPZ₀
  have hZ₀hW := conjTranspose_mem_orthogonal_confusabilitySpan K hZ₀
  have hgrn := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ Z₀ᴴ)
  have hran_le : (wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ) ≤
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨mul_mem_orth_conjKrausSpan K hA hZ₀hW, A * Z₀ᴴ, by
      change (A * Z₀ᴴ) * P = A * Z₀ᴴ; rw [Matrix.mul_assoc, hZ₀hP]⟩
  have hker_le4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ Z₀ᴴ) :
        Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ)) ≤ 4 := by
    obtain ⟨P₂, _, hP₂idem, hP₂rank, hP₂range⟩ :=
      exists_orthProj_onto_submodule (LinearMap.range Z₀ᴴ.mulVecLin)
    have hQ₂3 : (1 - P₂).rank = 3 := by
      rw [rank_one_sub_idem hP₂idem, hP₂rank, Matrix.finrank_range_mulVecLin,
        Matrix.rank_conjTranspose, hZ₀3]
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (B := 1 - P₂) (t := 2)
      (U := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ Z₀ᴴ))
      (fun A hA ↦ ⟨A, by
        change (1 : Matrix (Fin 6) (Fin 6) ℂ) * A * (1 - P₂) = A
        rw [Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
          (mul_eq_zero_iff_of_range_eq hP₂range A).2 hA.2, sub_zero]⟩)
      (fun A hA hne ↦ by have := hno2 A hA.1 hne; omega)
    rw [rank_one_mat, hQ₂3] at h; omega
  set KP : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ) :=
    wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  have hKP_le4 : Module.finrank ℂ KP ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (B := Q) (t := 2) (U := KP)
      (fun A hA ↦ ⟨A, by
        change 1 * A * (1 - P) = A; simp [Matrix.mul_sub, show A * P = 0 from hA.2]⟩)
      (fun A hA hne ↦ by have := hno2 A hA.1 hne; omega)
    rw [rank_one_mat, hQ3] at h; omega
  have hVeq : Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) + krausRank K =
      18 + Module.finrank ℂ KP := by
    have hident := finrank_orth_conjKrausSpan_inf_range_mulRight_eq K P
    rw [hPh, hP3] at hident
    have hrnP := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ P)
    change Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P)) +
      Module.finrank ℂ KP = krausRank K at hrnP; omega
  have hran_mono := Submodule.finrank_mono hran_le
  change _ + _ = krausRank K at hgrn
  have hKP4 : Module.finrank ℂ KP = 4 := by omega
  have hV9 : Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
      LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) = 9 := by omega
  have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = Q.rank := fun A hA hAP hAne ↦ by
    have := (show A * Q = A by simp [Q, Matrix.mul_sub, hAP]) ▸ Matrix.rank_mul_le_right A Q
    have := hno2 A hA hAne; omega
  have hq4 := finrank_range_projCompress_le K hPh hPidem hKPrank
    (show 6 < 2 * Module.finrank ℂ KP by omega)
  rw [show (1 - P).rank = 3 from hQ3] at hq4
  obtain ⟨hdimW, hU'_le, hU'_rank, _, _, hKB_le, hprod_mem⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set U' := (W ⊓ LinearMap.ker (rectTwoSidedMul Q Q)).map (LinearMap.mulLeft ℂ Q)
  have hU'_le3 : Module.finrank ℂ U' ≤ 3 := by
    by_contra hlt
    have hProd := finrank_mulSpan_ge_of_two_drops hPh hPidem
      (Q := Q) (by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPidem]) (KP := KP) (U := U') (by omega)
      (fun A hA hAne ↦ inj_on_range_of_mul_proj_zero_rank hA.2 (hKPrank A hA.1 hA.2 hAne))
      hU'_le hU'_rank (by omega) (by rw [hP3, hQ3]; omega)
    have hle_V : Submodule.span ℂ {X : Matrix (Fin 6) (Fin 6) ℂ | ∃ A ∈ KP, ∃ M ∈ U', X = A * M} ≤
        ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
          LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) := by
      rw [Submodule.span_le]; rintro _ ⟨A, hA, M, hM, rfl⟩; exact hprod_mem A hA.1 hA.2 M hM
    have hle9 := (Submodule.finrank_mono hle_V).trans_eq hV9; omega
  have hKB3 := hKB_le (by omega); omega

private lemma finrank_orth_le_ten_of_eq_six_r13_no_le2 {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 6) (Fin 6) ℂ) (hPI : IsPositivityImproving (mapLM K))
    (hr : 13 ≤ krausRank K) (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 10 := by
  have h3 : ∀ {Z}, Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) →
      Z.rank = 3 →
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 10 :=
   fun {_} hZ hZ3 ↦
   finrank_orthogonal_confusabilitySpan_le_ten_of_eq_six_of_thirteen_le_krausRank_of_rank_ge_three
    K hPI hr hno2 hZ hZ3
  by_cases hex3 :
      ∃ Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K), Z.rank = 3
  · obtain ⟨Z, hZ, hZ3⟩ := hex3; exact h3 hZ hZ3
  · push Not at hex3
    have := finrank_le_mul_sub_of_forall_rank_gt (m := 6) (n := 6) (r := 3)
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) fun Z hZ hZne ↦ by
        have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
        have := hex3 Z hZ; omega
    omega

/-- **Codimension at most \(11\) at \(D = 6, r \ge 13\) (without trace preservation).** -/
theorem finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_thirteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 13 ≤ krausRank K) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 11 := by
  by_cases hle2 : ∃ A ∈ wordSpan K 1, A ≠ 0 ∧ A.rank ≤ 2
  · obtain ⟨A, hA, hAne, hA2⟩ := hle2
    exact finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
      K hPI hA hAne hA2
  · push Not at hle2
    exact (finrank_orth_le_ten_of_eq_six_r13_no_le2 K hPI hr fun A hA hAne ↦ by
      have := hle2 A hA hAne; omega).trans (by omega)

/-- **Unconditional all-shot zero-error closure at \(D = 6, r \ge 13\) (no TP).** -/
theorem not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 13 ≤ krausRank K) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  by_cases hle2 : ∃ A ∈ wordSpan K 1, A ≠ 0 ∧ A.rank ≤ 2
  · obtain ⟨A, hA, hAne, hA2⟩ := hle2
    exact not_hasKShotZeroErrorBit_of_eq_six_of_exists_rank_le_two K hPI hA hAne hA2 k
  · push Not at hle2
    have h10 := finrank_orth_le_ten_of_eq_six_r13_no_le2 K hPI hr fun A hA hAne ↦ by
      have := hle2 A hA hAne; omega
    have hadd := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
    exact not_hasKShotZeroErrorBit_of_le_nine_of_codim_le_ten (by omega) K hPI (by omega) k

/-- **Unconditional regularized zero-error closure at \(D = 6, r \ge 13\) (no TP).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 13 ≤ krausRank K) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_krausRank K hPI hr k hbit

end Kraus

end
