/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourDimThreeWeighted

/-!
# Strengthened \((8, 4)\) Gram-span lower bound for \(\dim_{\mathbb{C}} K \ge 3\)

Closes the non-scalar \(\dim_{\mathbb{C}} K = 3, \dim_{\mathbb{C}} T \le 3\) branch and
combines it with the scalar closure (`ConfusabilityGramEightFourDimThreeScalar`) to strengthen
the \((8, 4)\) Gram-span lower bound from \(\dim_{\mathbb{C}} K \ge 4\) to
\(\dim_{\mathbb{C}} K \ge 3\):

1. **Non-scalar \(\dim K = 3, \dim T \le 3\) closure
   (`Kraus.not_nonscalar_dim_three_gramSpan_le_three_of_eq_eight_four`):** extracts a Hermitian
   basis \(\{I_4, P^2, M\}\) of \(T\), shifts \([U; V]\) into diagonal-weight form, and
   invokes `not_nonscalar_weighted_master_of_eq_eight_four`.
2. **Simultaneous diagonalization at \(\dim K \ge 3, \dim T \le 3\)
   (`Kraus.exists_simulDiag_dim_three_of_gramSpan_le_three_of_eq_eight_four`):** transports any
   constant-rank-\(4\) subspace of dimension at least \(3\) with \(\dim_{\mathbb{C}} T
   \le 3\) to a \(3\)-dimensional subspace containing \([I_4; 0]\) and \([0; P]\) with
   positive diagonal \(P\) while preserving \(\dim_{\mathbb{C}} T' \le 3\) and rank
   \(\ge 3\).
3. **Strengthened \((8, 4)\) Gram-span lower bound
   (`Kraus.four_le_finrank_gramSpan_of_three_le_finrank_of_eq_eight_four`):** every complex
   subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) of dimension at least \(3\) with
   constant rank \(4\) on \(K \setminus \{0\}\), whose Gram span \(T\) avoids ranks
   \(1\) and \(2\), satisfies \(\dim_{\mathbb{C}} T \ge 4\).

**Scope restriction (general dimension \(D \ge 6\)):** establishes the strengthened
\(\dim_{\mathbb{C}} K \ge 3 \implies \dim_{\mathbb{C}} T \ge 4\) Gram-span lower bound at
\((8, 4)\); see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.not_nonscalar_dim_three_gramSpan_le_three_of_eq_eight_four`
* `Kraus.exists_simulDiag_dim_three_of_gramSpan_le_three_of_eq_eight_four`
* `Kraus.four_le_finrank_gramSpan_of_three_le_finrank_of_eq_eight_four`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-! ### Non-scalar \(\dim K = 3, \dim T \le 3\) closure at \((8, 4)\) -/

private theorem adjoint_mem_gram_span (Ksub : Submodule ℂ Mat84) :
    let T := Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
    ∀ X ∈ T, Xᴴ ∈ T := by
  intro T X hX
  induction hX using Submodule.span_induction with
  | mem _ hx =>
      obtain ⟨A, hA, B, hB, rfl⟩ := hx
      exact Submodule.subset_span ⟨B, hB, A, hA, by simp [conjTranspose_mul]⟩
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [conjTranspose_add]; exact T.add_mem h1 h2
  | smul _ _ _ h1 => rw [conjTranspose_smul]; exact T.smul_mem _ h1

private theorem exists_real_hermitian_coordinates {D M G : Mat4}
    (hDt_h : Dᴴ = D) (hMh : Mᴴ = M) (hli_IDM : LinearIndependent ℂ ![(1 : Mat4), D, M])
    (hGh : Gᴴ = G) (hG : ∃ d₀ d₁ d₂ : ℂ, G = d₀ • (1 : Mat4) + d₁ • D + d₂ • M) :
    ∃ c₀ c₁ c₂ : ℝ, G = (c₀ : ℂ) • (1 : Mat4) + (c₁ : ℂ) • D + (c₂ : ℂ) • M := by
  obtain ⟨d₀, d₁, d₂, hEq⟩ := hG
  have hstar : star d₀ • (1 : Mat4) + star d₁ • D + star d₂ • M =
      d₀ • (1 : Mat4) + d₁ • D + d₂ • M := by
    calc star d₀ • (1 : Mat4) + star d₁ • D + star d₂ • M
        = (d₀ • (1 : Mat4) + d₁ • D + d₂ • M)ᴴ := by
          simp [conjTranspose_add, conjTranspose_smul, hDt_h, hMh]
      _ = G := by rw [← hEq, hGh]
      _ = d₀ • (1 : Mat4) + d₁ • D + d₂ • M := hEq
  have hdiff : (star d₀ - d₀) • (1 : Mat4) + (star d₁ - d₁) • D + (star d₂ - d₂) • M = 0 := by
    have := sub_eq_zero.mpr hstar; rw [← this]; module
  have hc := Fintype.linearIndependent_iff.mp hli_IDM
    ![star d₀ - d₀, star d₁ - d₁, star d₂ - d₂]
    (by simpa [Fin.sum_univ_three, add_assoc] using hdiff)
  have hreal : ∀ z : ℂ, star z - z = 0 → ((z.re : ℝ) : ℂ) = z := fun z hz ↦ by
    have h1 : (starRingEnd ℂ) z = z := sub_eq_zero.mp hz
    exact Complex.ext (by simp) (by
      have h2 := congrArg Complex.im h1; rw [Complex.conj_im] at h2; simp; linarith)
  refine ⟨d₀.re, d₁.re, d₂.re, ?_⟩
  rw [hreal _ (hc 0), hreal _ (hc 1), hreal _ (hc 2), hEq]

private theorem stackMat4_subtract_basis {U V U' V' P : Mat4} {u₀ v₁ : ℂ}
    (hU_eq : U = U' + u₀ • (1 : Mat4)) (hV_eq : V = V' + v₁ • P) :
    stackMat4 U' V' = stackMat4 U V - u₀ • stackMat4 1 0 - v₁ • stackMat4 0 P := by
  ext i j
  by_cases hi : i.val < 4
  · simp only [stackMat4, of_apply, hi, ↓reduceDIte, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul, mul_zero, sub_zero, hU_eq, Matrix.add_apply]
    ring
  · simp only [stackMat4, of_apply, hi, ↓reduceDIte, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul, mul_zero, sub_zero, hV_eq, Matrix.add_apply]
    ring

/-- **Closure of the non-scalar \(\dim_{\mathbb{C}} K = 3, \dim_{\mathbb{C}} T \le 3\) branch at
\((8, 4)\).** No constant-rank-\(4\) subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) containing
linearly independent \([I_4; 0], [0; P], [U; V]\) with non-scalar positive diagonal
\(P = \operatorname{diag}(p)\) can have a Gram span \(T\) of dimension at most \(3\) avoiding
ranks \(1\) and \(2\). -/
theorem not_nonscalar_dim_three_gramSpan_le_three_of_eq_eight_four {Ksub : Submodule ℂ Mat84}
    {p : Fin 4 → ℝ} (hp : ∀ j, 0 < p j) (hnon : ∃ i j : Fin 4, p i ≠ p j)
    {U V : Mat4} (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hA₀ : stackMat4 1 0 ∈ Ksub)
    (hA₁ : stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ Ksub)
    (hA₂ : stackMat4 U V ∈ Ksub)
    (hli : LinearIndependent ℂ
      ![stackMat4 1 0, stackMat4 0 (diagonal fun j ↦ (p j : ℂ)), stackMat4 U V])
    (hT3 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) ≤ 3)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank) : False := by
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat4 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
  let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  let Dtinv : Mat4 := diagonal fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)
  have hP_h : Pᴴ = P := diagonal_conjTranspose_ofReal p
  have hDt_h : Dtᴴ = Dt := diagonal_conjTranspose_ofReal fun j ↦ p j ^ 2
  have hPinvP : Pinv * P = 1 := diagonal_inv_mul_ofReal fun j ↦ (hp j).ne'
  have hPPinv : P * Pinv = 1 := mul_eq_one_comm.mp hPinvP
  have hPP : P * P = Dt := by simp only [P, Dt, diagonal_mul_diagonal, sq, Complex.ofReal_mul]
  have hPinv2 : Pinv * Pinv = Dtinv := by
    simp only [Pinv, Dtinv, diagonal_mul_diagonal, sq, Complex.ofReal_mul, mul_inv]
  set T : Submodule ℂ Mat4 :=
    Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
  have hT_adj := adjoint_mem_gram_span Ksub
  have hgram : ∀ U₁ V₁ U₂ V₂ : Mat4, stackMat4 U₁ V₁ ∈ Ksub →
      stackMat4 U₂ V₂ ∈ Ksub → U₁ᴴ * U₂ + V₁ᴴ * V₂ ∈ T := fun U₁ V₁ U₂ V₂ h1 h2 ↦
    Submodule.subset_span ⟨stackMat4 U₁ V₁, h1, stackMat4 U₂ V₂, h2,
      (stackMat4_conjTranspose_mul U₁ V₁ U₂ V₂).symm⟩
  have hI_T : (1 : Mat4) ∈ T := by simpa using hgram 1 0 1 0 hA₀ hA₀
  have hDt_T : Dt ∈ T := by simpa [hP_h, hPP] using hgram 0 P 0 P hA₁ hA₁
  have hU_T : U ∈ T := by simpa using hgram 1 0 U V hA₀ hA₂
  have hPV_T : P * V ∈ T := by simpa [hP_h] using hgram 0 P U V hA₁ hA₂
  have hp_inj : Function.Injective p :=
    distinct_diag_of_nonscalar_gramSpan_rank_ge_three hTno2 hp hnon hI_T hDt_T
  have hno_common : ∀ v : Fin 4 → ℂ, v ≠ 0 → ∀ μ ν : ℂ,
      ¬ (U *ᵥ v = μ • v ∧ (Pinv * V) *ᵥ v = ν • v) := by
    rintro v hvne μ ν ⟨hUv, hVv⟩
    let C : Mat84 := stackMat4 U V - μ • stackMat4 1 0 - ν • stackMat4 0 P
    have hCK : C ∈ Ksub := Ksub.sub_mem (Ksub.sub_mem hA₂ (Ksub.smul_mem μ hA₀))
      (Ksub.smul_mem ν hA₁)
    have hCne : C ≠ 0 := fun h0 ↦ one_ne_zero <| Fintype.linearIndependent_iff.mp hli ![-μ, -ν, 1]
      (by simpa [Fin.sum_univ_three, C, P, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
          using h0) 2
    have hCeq : C = stackMat4 (U - μ • 1) (V - ν • P) := by
      ext i j; by_cases hi : i.val < 4 <;> simp [C, stackMat4, hi]
    have hVv' : V *ᵥ v = ν • (P *ᵥ v) := by
      have h1 := congrArg (P *ᵥ ·) hVv
      rw [mulVec_mulVec, ← Matrix.mul_assoc, hPPinv, Matrix.one_mul, mulVec_smul] at h1
      exact h1
    have hCv : C *ᵥ v = 0 := by
      rw [hCeq, stackMat4_mulVec_eq_zero_iff]
      exact ⟨by rw [sub_mulVec, hUv, smul_mulVec, one_mulVec, sub_self],
        by rw [sub_mulVec, hVv', smul_mulVec, sub_self]⟩
    have hC4 : C.rank = 4 := hrank C hCK hCne
    have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    have hker0 : LinearMap.ker C.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact hvne ((Submodule.mem_bot ℂ).mp (hker0 ▸ (show v ∈ LinearMap.ker C.mulVecLin from hCv)))
  let D₀ : Submodule ℂ Mat4 := Submodule.span ℂ ({(1 : Mat4), Dt} : Set Mat4)
  have hD₀_diag : ∀ X ∈ D₀, ∀ i j : Fin 4, i ≠ j → X i j = 0 := fun X hX i j hij ↦ by
    induction hX using Submodule.span_induction with
    | mem _ hx => rcases hx with rfl | rfl
                  · exact one_apply_ne hij
                  · exact diagonal_apply_ne _ hij
    | zero => rfl
    | add _ _ _ _ h1 h2 => simp [h1, h2]
    | smul _ _ _ h1 => simp [h1]
  have hnot_both_D₀ : ¬ (U ∈ D₀ ∧ P * V ∈ D₀) := fun ⟨hUD, hPVD⟩ ↦ by
    let e0 : Fin 4 → ℂ := Pi.single 0 (1 : ℂ)
    have he0ne : e0 ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e0] using congrFun h0 0)
    have hUe0 : U *ᵥ e0 = U 0 0 • e0 := by
      ext r; simp only [e0, mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hr : r = 0
      · subst hr; simp
      · simp [hr, hD₀_diag U hUD r 0 hr]
    have hPVe0 : (Pinv * V) *ᵥ e0 = (Dtinv 0 0 * (P * V) 0 0) • e0 := by
      have hEq : Pinv * V = Dtinv * (P * V) := by
        rw [← hPinv2, Matrix.mul_assoc, ← Matrix.mul_assoc Pinv P, hPinvP, Matrix.one_mul]
      rw [hEq]
      ext r; simp only [e0, mulVec_single_one, col_apply, Dtinv, diagonal_mul, Pi.smul_apply,
        smul_eq_mul]
      by_cases hr : r = 0
      · subst hr; simp
      · simp [hr, hD₀_diag (P * V) hPVD r 0 hr]
    exact hno_common e0 he0ne _ _ ⟨hUe0, hPVe0⟩
  -- Extract Hermitian M ∈ T \ D₀
  let gens : Fin 4 → Mat4 := fun k ↦ match k with
    | 0 => U + Uᴴ | 1 => Complex.I • (U - Uᴴ)
    | 2 => P * V + (P * V)ᴴ | 3 => Complex.I • (P * V - (P * V)ᴴ)
  have hgens_T : ∀ k : Fin 4, gens k ∈ T := fun k ↦ by
    fin_cases k
    · exact T.add_mem hU_T (hT_adj U hU_T)
    · exact T.smul_mem _ (T.sub_mem hU_T (hT_adj U hU_T))
    · exact T.add_mem hPV_T (hT_adj (P * V) hPV_T)
    · exact T.smul_mem _ (T.sub_mem hPV_T (hT_adj (P * V) hPV_T))
  have hgens_h : ∀ k : Fin 4, (gens k)ᴴ = gens k := fun k ↦ by
    fin_cases k
    · change (U + Uᴴ)ᴴ = U + Uᴴ; simp [add_comm]
    · change (Complex.I • (U - Uᴴ))ᴴ = Complex.I • (U - Uᴴ)
      simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
        Complex.star_def, Complex.conj_I, neg_smul, smul_sub]; abel
    · change (P * V + (P * V)ᴴ)ᴴ = P * V + (P * V)ᴴ; simp [add_comm]
    · change (Complex.I • (P * V - (P * V)ᴴ))ᴴ = Complex.I • (P * V - (P * V)ᴴ)
      simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
        Complex.star_def, Complex.conj_I, neg_smul, smul_sub]; abel
  have hU_gens : U = (1 / 2 : ℂ) • gens 0 - (Complex.I / 2) • gens 1 := by
    ext i j; simp only [gens, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((U i j - Uᴴ i j) / 2) * Complex.I_mul_I
  have hPV_gens : P * V = (1 / 2 : ℂ) • gens 2 - (Complex.I / 2) • gens 3 := by
    ext i j; simp only [gens, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (((P * V) i j - (P * V)ᴴ i j) / 2) * Complex.I_mul_I
  have hex_M : ∃ k : Fin 4, gens k ∉ D₀ := by
    by_contra hall; push Not at hall
    exact hnot_both_D₀
      ⟨hU_gens ▸ D₀.sub_mem (D₀.smul_mem _ (hall 0)) (D₀.smul_mem _ (hall 1)),
       hPV_gens ▸ D₀.sub_mem (D₀.smul_mem _ (hall 2)) (D₀.smul_mem _ (hall 3))⟩
  obtain ⟨kM, hkM⟩ := hex_M
  let M : Mat4 := gens kM
  have hM_T : M ∈ T := hgens_T kM
  have hMh : Mᴴ = M := hgens_h kM
  have hli_IDM : LinearIndependent ℂ ![(1 : Mat4), Dt, M] := by
    rw [Fintype.linearIndependent_iff]; intro d hd j
    have h0 : d 0 • (1 : Mat4) + d 1 • Dt + d 2 • M = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hd
    have hd2 : d 2 = 0 := by
      by_contra h2
      have hMeq : M = (-(d 0 / d 2)) • (1 : Mat4) + (-(d 1 / d 2)) • Dt := by
        ext r s; have hrs := congrFun (congrFun h0 r) s
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hrs ⊢
        field_simp [h2]; linear_combination hrs
      change M ∉ D₀ at hkM; rw [hMeq] at hkM
      exact hkM (D₀.add_mem (D₀.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
        (D₀.smul_mem _ (Submodule.subset_span (Or.inr rfl))))
    rw [hd2, zero_smul, add_zero] at h0
    obtain ⟨i₁, i₂, hi12⟩ := hnon
    have h1 := congrFun (congrFun h0 i₁) i₁; have h2 := congrFun (congrFun h0 i₂) i₂
    simp only [Dt, Matrix.add_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
      smul_eq_mul, mul_one, Matrix.zero_apply] at h1 h2
    have hdiff : d 1 * (((p i₁ ^ 2 - p i₂ ^ 2 : ℝ) : ℂ)) = 0 := by
      rw [Complex.ofReal_sub]; linear_combination h1 - h2
    have hsq_ne : p i₁ ^ 2 - p i₂ ^ 2 ≠ 0 := by
      intro hs; exact hi12 (by nlinarith [hp i₁, hp i₂])
    have hd1 : d 1 = 0 := (mul_eq_zero.mp hdiff).resolve_right (Complex.ofReal_ne_zero.mpr hsq_ne)
    have hd0 : d 0 = 0 := by rw [hd1, zero_mul, add_zero] at h1; exact h1
    fin_cases j <;> assumption
  have hT_span : Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, M]) = T := by
    have hle : Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, M]) ≤ T := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k; exacts [hI_T, hDt_T, hM_T]
    have h3 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, M])) = 3 := by
      rw [finrank_span_eq_card hli_IDM, Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by have := Submodule.finrank_mono hle; omega)
  have hT_expand : ∀ X ∈ T, ∃ c₀ c₁ c₂ : ℂ, X = c₀ • (1 : Mat4) + c₁ • Dt + c₂ • M := by
    intro X hX
    have hX' : X ∈ Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, M]) := hT_span.symm ▸ hX
    rw [Submodule.mem_span_range_iff_exists_fun] at hX'
    obtain ⟨c, hc⟩ := hX'
    exact ⟨c 0, c 1, c 2, by rw [← hc, Fin.sum_univ_three]; simp [add_assoc]⟩
  obtain ⟨u₀, α, a, hU_eq⟩ := hT_expand U hU_T
  obtain ⟨β, v₁, b, hPV_eq⟩ := hT_expand (P * V) hPV_T
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0; push Not at h0
    apply hnot_both_D₀
    refine ⟨?_, ?_⟩
    · rw [hU_eq, h0.1, zero_smul, add_zero]
      exact D₀.add_mem (D₀.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
        (D₀.smul_mem _ (Submodule.subset_span (Or.inr rfl)))
    · rw [hPV_eq, h0.2, zero_smul, add_zero]
      exact D₀.add_mem (D₀.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
        (D₀.smul_mem _ (Submodule.subset_span (Or.inr rfl)))
  let U' : Mat4 := α • Dt + a • M
  let V' : Mat4 := β • Pinv + b • (Pinv * M)
  have hV_eq : V = V' + v₁ • P := by
    calc V = Pinv * (P * V) := by rw [← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
      _ = Pinv * (β • (1 : Mat4) + v₁ • Dt + b • M) := by rw [hPV_eq]
      _ = V' + v₁ • P := by
          simp only [V', Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← hPP,
            ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]; abel
  have hU_shift : U = U' + u₀ • (1 : Mat4) := by
    rw [hU_eq]; simp only [U']; abel
  have hA₂' : stackMat4 U' V' ∈ Ksub := by
    rw [stackMat4_subtract_basis hU_shift hV_eq]
    exact Ksub.sub_mem (Ksub.sub_mem hA₂ (Ksub.smul_mem u₀ hA₀)) (Ksub.smul_mem v₁ hA₁)
  have hG22_T : U'ᴴ * U' + V'ᴴ * V' ∈ T := hgram U' V' U' V' hA₂' hA₂'
  obtain ⟨c₀, c₁, c₂, hmaster⟩ :=
    exists_real_hermitian_coordinates hDt_h hMh hli_IDM
      (by simp [conjTranspose_add, conjTranspose_mul]) (hT_expand _ hG22_T)
  refine not_nonscalar_weighted_master_of_eq_eight_four hp hp_inj hMh hab hli_IDM
    (fun x y z hne ↦ hTno2 _ (T.add_mem (T.add_mem (T.smul_mem _ hI_T) (T.smul_mem _ hDt_T))
      (T.smul_mem _ hM_T)) hne) ?_ hmaster
  rintro v hvne μ ν ⟨hU'v, hV'v⟩
  have hUv : U *ᵥ v = (μ + u₀) • v := by
    rw [hU_shift, add_mulVec, hU'v, smul_mulVec, one_mulVec, add_smul]
  have hPVv : (Pinv * V) *ᵥ v = (ν + v₁) • v := by
    have h1 : Pinv * V = (β • Dtinv + b • (Dtinv * M)) + v₁ • (1 : Mat4) := by
      rw [hV_eq]
      simp only [V', Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hPinv2, hPinvP]
    rw [h1, add_mulVec, hV'v, smul_mulVec, one_mulVec, add_smul]
  exact hno_common v hvne _ _ ⟨hUv, hPVv⟩

/-! ### Simultaneous diagonalization and strengthened \((8, 4)\) Gram-span bound -/

/-- **Simultaneous diagonalization at \(\dim_{\mathbb{C}} K \ge 3, \dim_{\mathbb{C}} T \le 3\).**
Transports any constant-rank-\(4\) subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) of
dimension at least \(3\) whose Gram span \(T\) has dimension at most \(3\) and avoids ranks
\(1\) and \(2\) to a \(3\)-dimensional constant-rank-\(4\) subspace \(K'\) containing
\([I_4; 0]\) and \([0; \operatorname{diag}(p)]\) (\(p_j > 0\)), preserving
\(\dim_{\mathbb{C}} T' \le 3\) and rank \(\ge 3\) on \(T' \setminus \{0\}\). -/
theorem exists_simulDiag_dim_three_of_gramSpan_le_three_of_eq_eight_four
    {Ksub : Submodule ℂ Mat84} (hdim : 3 ≤ Module.finrank ℂ Ksub)
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hT3 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) ≤ 3)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank) :
    ∃ K' : Submodule ℂ Mat84, ∃ p : Fin 4 → ℝ,
      Module.finrank ℂ K' = 3 ∧
      (∀ A ∈ K', A ≠ 0 → A.rank = 4) ∧
      Module.finrank ℂ
        (Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B}) ≤ 3 ∧
      (∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B},
        X ≠ 0 → 3 ≤ X.rank) ∧
      (∀ j, 0 < p j) ∧
      stackMat4 1 0 ∈ K' ∧
      stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ K' := by
  set T : Submodule ℂ Mat4 :=
    Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
  let bK := Module.finBasis ℂ Ksub
  let emb : Fin 3 → Fin (Module.finrank ℂ Ksub) := fun j ↦ ⟨j.val, by omega⟩
  have hK3_li : LinearIndependent ℂ (fun j : Fin 3 ↦ (bK (emb j)).val) :=
    (bK.linearIndependent.comp emb
      (fun _ _ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h))).map'
      Ksub.subtype (Submodule.ker_subtype Ksub)
  let K3 : Submodule ℂ Mat84 := Submodule.span ℂ (Set.range fun j : Fin 3 ↦ (bK (emb j)).val)
  have hK3_le : K3 ≤ Ksub :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (bK (emb j)).property)
  have hK3_dim : Module.finrank ℂ K3 = 3 := by rw [finrank_span_eq_card hK3_li, Fintype.card_fin]
  have hT3_le : Submodule.span ℂ {X : Mat4 | ∃ A ∈ K3, ∃ B ∈ K3, X = Aᴴ * B} ≤ T :=
    Submodule.span_mono (by rintro _ ⟨A, hA, B, hB, rfl⟩; exact ⟨A, hK3_le hA, B, hK3_le hB, rfl⟩)
  obtain ⟨A₀, hA₀3, A₁, hA₁3, hA₀ne, hA₁ne, hA₀₁⟩ :=
    exists_orthogonal_pair_of_gramSpan_le_finrank (Ksub := K3) (by omega)
      ((Submodule.finrank_mono hT3_le).trans (by omega))
  have hinj_A : ∀ A ∈ Ksub, A ≠ 0 → Function.Injective A.mulVecLin := fun A hA hAne ↦ by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn; rw [hrank A hA hAne] at hrn; omega
  obtain ⟨M, Minv, p, Ublk, hMinvM, hMMinv, hp_pos, hC₀₀, hC₀₁, hC₁₁, _,
    hUblk_Ublkh, _, hUblk_eq⟩ := exists_simulDiag_of_orthogonal_fullRank_pair (n := 4)
      (hinj_A A₀ (hK3_le hA₀3) hA₀ne) (hinj_A A₁ (hK3_le hA₁3) hA₁ne) hA₀₁
  let C₀ := A₀ * M; let C₁ := A₁ * M
  change C₀ᴴ * C₀ = 1 at hC₀₀; change C₀ᴴ * C₁ = 0 at hC₀₁
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat4 := diagonal fun j ↦ ((p j)⁻¹ : ℂ)
  let P2 : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  change C₁ᴴ * C₁ = P2 at hC₁₁
  have hPinv_eq : Pinv = diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [Pinv, hij]
  have hPinvP : Pinv * P = 1 := by
    rw [hPinv_eq]; exact diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hP2_eq : P * P = P2 := by
    rw [diagonal_mul_diagonal_ofReal]; congr 1; funext j; simp [sq]
  have hPinv_h : Pinvᴴ = Pinv := by
    rw [hPinv_eq]; exact diagonal_conjTranspose_ofReal fun j ↦ (p j)⁻¹
  have hUblk_C (X : Mat84) : Ublkᴴ * X = stackMat4 (C₀ᴴ * X) ((C₁ * Pinv)ᴴ * X) :=
    conjTranspose_mul_of_block_columns hUblk_eq X
  have hC₁₀ : C₁ᴴ * C₀ = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero]
      using congrArg conjTranspose hC₀₁
  have hbotC₀ : (C₁ * Pinv)ᴴ * C₀ = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, hC₁₀, Matrix.mul_zero]
  have hbotC₁ : (C₁ * Pinv)ᴴ * C₁ = P := by
    rw [conjTranspose_mul, hPinv_h, Matrix.mul_assoc, hC₁₁, ← hP2_eq,
      ← mul_assoc, hPinvP, one_mul]
  have hUblk_C₀ : Ublkᴴ * C₀ = stackMat4 1 0 := by rw [hUblk_C, hC₀₀, hbotC₀]
  have hUblk_C₁ : Ublkᴴ * C₁ = stackMat4 0 P := by rw [hUblk_C, hC₀₁, hbotC₁]
  let φ : Mat84 →ₗ[ℂ] Mat84 :=
    { toFun := fun A ↦ Ublkᴴ * (A * M)
      map_add' := fun _ _ ↦ by simp [Matrix.add_mul, Matrix.mul_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mul, Matrix.mul_smul] }
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun A hA ↦ by
    have h1 := congrArg (fun X ↦ Ublk * X * Minv) hA
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_zero, Matrix.zero_mul] at h1
    rwa [← Matrix.mul_assoc Ublk Ublkᴴ, hUblk_Ublkh, Matrix.one_mul, Matrix.mul_assoc, hMMinv,
      Matrix.mul_one] at h1
  let K' : Submodule ℂ Mat84 := K3.map φ
  have hK'dim : Module.finrank ℂ K' = 3 := by
    have hinj : Function.Injective (φ.domRestrict K3) := hφ_inj.comp Subtype.val_injective
    rw [show K' = K3.map φ from rfl, ← LinearMap.range_domRestrict,
      LinearMap.finrank_range_of_inj hinj, hK3_dim]
  have hK'rank : ∀ A ∈ K', A ≠ 0 → A.rank = 4 := by
    rintro _ ⟨A, hAK, rfl⟩ hne
    have hAne : A ≠ 0 := fun h0 ↦ hne (by simp [φ, h0])
    have hrk : (Ublkᴴ * (A * M)).rank = A.rank := le_antisymm
      ((rank_mul_le_right Ublkᴴ (A * M)).trans (rank_mul_le_left A M))
      (by conv_lhs => rw [show A = Ublk * (Ublkᴴ * (A * M)) * Minv by
            rw [← Matrix.mul_assoc Ublk Ublkᴴ, hUblk_Ublkh, Matrix.one_mul,
              Matrix.mul_assoc, hMMinv, Matrix.mul_one]]
          exact (rank_mul_le_left _ Minv).trans (rank_mul_le_right Ublk _))
    change (Ublkᴴ * (A * M)).rank = 4; rw [hrk]; exact hrank A (hK3_le hAK) hAne
  have hA₀' : stackMat4 1 0 ∈ K' := ⟨A₀, hA₀3, hUblk_C₀⟩
  have hA₁' : stackMat4 0 P ∈ K' := ⟨A₁, hA₁3, hUblk_C₁⟩
  have hT'_le : Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B} ≤
      T.map (rectTwoSidedMul Mᴴ M) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
    refine ⟨Aᴴ * B, Submodule.subset_span ⟨A, hK3_le hA, B, hK3_le hB, rfl⟩, ?_⟩
    change Mᴴ * (Aᴴ * B) * M = (Ublkᴴ * (A * M))ᴴ * (Ublkᴴ * (B * M))
    calc Mᴴ * (Aᴴ * B) * M = Mᴴ * Aᴴ * (Ublk * Ublkᴴ) * B * M := by
          rw [hUblk_Ublkh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Ublkᴴ * (A * M))ᴴ * (Ublkᴴ * (B * M)) := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hT'3 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B}) ≤ 3 :=
    (Submodule.finrank_mono hT'_le).trans ((Submodule.finrank_map_le _ _).trans hT3)
  have hT'no2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank := fun X hX hXne ↦ by
    obtain ⟨Y, hYT, rfl⟩ := hT'_le hX
    have hYne : Y ≠ 0 := fun h0 ↦ hXne (by change Mᴴ * Y * M = 0; rw [h0, mul_zero, zero_mul])
    have hMinvh' : Minvᴴ * Mᴴ = 1 :=
      mul_eq_one_comm.mp (by simpa [conjTranspose_mul] using congrArg conjTranspose hMinvM)
    have hrk : (Mᴴ * Y * M).rank = Y.rank := le_antisymm
      ((rank_mul_le_left (Mᴴ * Y) M).trans (rank_mul_le_right Mᴴ Y))
      (by conv_lhs => rw [show Y = Minvᴴ * (Mᴴ * Y * M) * Minv from
            calc Y = (Minvᴴ * Mᴴ) * Y * (M * Minv) := by rw [hMinvh', hMMinv, one_mul, mul_one]
              _ = Minvᴴ * (Mᴴ * Y * M) * Minv := by simp only [mul_assoc]]
          exact (rank_mul_le_left _ Minv).trans (rank_mul_le_right Minvᴴ _))
    change 3 ≤ (Mᴴ * Y * M).rank; rw [hrk]; exact hTno2 Y hYT hYne
  exact ⟨K', p, hK'dim, hK'rank, hT'3, hT'no2, hp_pos, hA₀', hA₁'⟩

/-- **Strengthened \((8, 4)\) Gram-span lower bound for \(\dim_{\mathbb{C}} K \ge 3\).** Every
complex subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) of dimension at least \(3\) whose
nonzero elements all have rank \(4\), and whose Gram span
\(T = \operatorname{span}_{\mathbb{C}}\{A^\dagger B : A, B \in K\} \subseteq M_4(\mathbb{C})\)
avoids ranks \(1\) and \(2\), satisfies \(\dim_{\mathbb{C}} T \ge 4\). -/
theorem four_le_finrank_gramSpan_of_three_le_finrank_of_eq_eight_four
    {Ksub : Submodule ℂ Mat84} (hdim : 3 ≤ Module.finrank ℂ Ksub)
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank) :
    4 ≤ Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) := by
  by_contra hlt
  obtain ⟨K', p, hK'dim, hK'rank, hT'3, hT'no2, hp_pos, hA₀', hA₁'⟩ :=
    exists_simulDiag_dim_three_of_gramSpan_le_three_of_eq_eight_four hdim hrank (by omega) hTno2
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  -- Pick a third basis element A₂' = stackMat4 U V ∈ K' outside span{A₀', A₁'}
  let S01 : Submodule ℂ Mat84 := Submodule.span ℂ ({stackMat4 1 0, stackMat4 0 P} : Set Mat84)
  have hS01_le2 : Module.finrank ℂ S01 ≤ 2 := by
    have hcard := finrank_span_le_card (R := ℂ) ({stackMat4 1 0, stackMat4 0 P} : Set Mat84)
    have hle : ({stackMat4 (1 : Mat4) 0, stackMat4 0 P} : Set Mat84).toFinset.card ≤ 2 := by
      simpa using Finset.card_insert_le (stackMat4 (1 : Mat4) 0) {stackMat4 0 P}
    change Module.finrank ℂ S01 ≤ _ at hcard; omega
  obtain ⟨A₂', hA₂'K', hA₂'not⟩ : ∃ A₂' ∈ K', A₂' ∉ S01 := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show K' ≤ S01 from hall); omega
  let U : Mat4 := Matrix.of fun i j ↦ A₂' ⟨i.val, by omega⟩ j
  let V : Mat4 := Matrix.of fun i j ↦ A₂' ⟨i.val + 4, by omega⟩ j
  have hA₂'_eq : A₂' = stackMat4 U V := by
    ext i j; by_cases hi : i.val < 4
    · simp [stackMat4, U, hi]
    · simp only [stackMat4, V, of_apply, hi, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
  have hA₂'mem : stackMat4 U V ∈ K' := hA₂'_eq ▸ hA₂'K'
  have hli012 : LinearIndependent ℂ ![stackMat4 1 0, stackMat4 0 P, stackMat4 U V] := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have h0 : c 0 • stackMat4 1 0 + c 1 • stackMat4 0 P + c 2 • stackMat4 U V = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      have hEq : A₂' = (-(c 0 / c 2)) • stackMat4 1 0 + (-(c 1 / c 2)) • stackMat4 0 P := by
        rw [hA₂'_eq]; ext r s; have hrs := congrFun (congrFun h0 r) s
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hrs ⊢
        field_simp [h2]; linear_combination hrs
      exact hA₂'not (hEq ▸ S01.add_mem (S01.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
        (S01.smul_mem _ (Submodule.subset_span (Or.inr rfl))))
    rw [hc2, zero_smul, add_zero] at h0
    have hc0 : c 0 = 0 := by
      have h := congrFun (congrFun h0 ⟨0, by omega⟩) 0
      simp only [stackMat4, Matrix.add_apply, Matrix.smul_apply, of_apply,
        show (0 : ℕ) < 4 by omega, ↓reduceDIte, Matrix.zero_apply, smul_eq_mul, mul_zero,
        add_zero] at h
      have h10 : (1 : Mat4) ⟨0, by omega⟩ 0 = 1 := one_apply_eq 0
      rw [h10, mul_one] at h; exact h
    have hc1 : c 1 = 0 := by
      have h := congrFun (congrFun h0 ⟨4, by omega⟩) 0
      simp only [stackMat4, P, Matrix.add_apply, Matrix.smul_apply, of_apply,
        show ¬ (4 : ℕ) < 4 by omega, ↓reduceDIte, Matrix.zero_apply, smul_eq_mul, mul_zero,
        zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right (Complex.ofReal_ne_zero.mpr (hp_pos 0).ne')
    fin_cases j <;> assumption
  by_cases hnon : ∃ i j : Fin 4, p i ≠ p j
  · exact not_nonscalar_dim_three_gramSpan_le_three_of_eq_eight_four hp_pos hnon hK'rank
      hA₀' hA₁' hA₂'mem hli012 hT'3 hT'no2
  · push Not at hnon
    have hPeq : ((p 0 : ℂ)⁻¹) • stackMat4 0 P = stackMat4 0 1 := by
      have hp0 : (p 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos 0).ne'
      ext i j; by_cases hi : i.val < 4
      · simp [stackMat4, hi]
      · by_cases hij : (⟨i.val - 4, by omega⟩ : Fin 4) = j
        · subst hij; simp [stackMat4, P, hi, hnon _ 0, inv_mul_cancel₀ hp0]
        · simp [stackMat4, P, hi, diagonal_apply_ne _ hij, one_apply_ne hij]
    have hA₁'' : stackMat4 0 1 ∈ K' := hPeq ▸ K'.smul_mem ((p 0 : ℂ)⁻¹) hA₁'
    have hli_sc : LinearIndependent ℂ ![stackMat4 1 0, stackMat4 0 1, stackMat4 U V] := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      have h0 : c 0 • stackMat4 1 0 + (c 1 * (p 0 : ℂ)⁻¹) • stackMat4 0 P +
          c 2 • stackMat4 U V = 0 := by
        rw [← smul_smul, hPeq]
        simpa [Fin.sum_univ_three, add_assoc] using hc
      have hcoef := Fintype.linearIndependent_iff.mp hli012 ![c 0, c 1 * (p 0 : ℂ)⁻¹, c 2]
        (by simpa [Fin.sum_univ_three, add_assoc] using h0)
      have hc0 : c 0 = 0 := hcoef 0
      have hc1 : c 1 = 0 := (mul_eq_zero.mp (hcoef 1)).resolve_right
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hp_pos 0).ne'))
      have hc2 : c 2 = 0 := hcoef 2
      fin_cases j <;> assumption
    exact not_scalar_dim_three_gramSpan_le_three_of_eq_eight_four hK'rank
      hA₀' hA₁'' hA₂'mem hli_sc hT'3 hT'no2

end Kraus

end
