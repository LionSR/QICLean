/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
public import QICLean.Kraus.Wielandt.ConfusabilityKrausRankBound
import QICLean.Kraus.Wielandt.ConfusabilitySixDimCodimThirteen
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityElevenKrausUnconditional
import QICLean.Kraus.Wielandt.ConfusabilityExactStructure
import QICLean.Kraus.Wielandt.ConfusabilityFlagProduct
import QICLean.Kraus.Wielandt.ConfusabilityFullRankForcing
import QICLean.Kraus.Wielandt.ConfusabilityGramCompression
import QICLean.Kraus.Wielandt.ConfusabilityKernelCompression
import QICLean.Kraus.Wielandt.ConfusabilityRightProjectionRigidity
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotSlice

/-!
# \(D = 6, \dim W = 13\) right-kernel closure and exact structural lock

Closes \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \ge 3\) on the remaining
\(D = 6, \dim_{\mathbb{C}} S(K)^\perp = 13\) multi-shot frontier and freezes the surviving
\(\dim_{\mathbb{C}} W = 13\) filtration invariants without assuming trace preservation:

1. **Rank-\(2\) bilinear orthogonality obstruction
   (`Kraus.not_rank_two_bilinear_orth_of_finrank_ge_seven`):** for rank-\(3\) orthogonal
   projections \(P, P'\) (\(Q = 1 - P, Q' = 1 - P'\)), rank-\(1\)-avoiding subspaces
   \(\mathcal{A}_{21} \le Q' M_6(\mathbb{C}) P\) and \(\mathcal{B} \le P M_6(\mathbb{C}) Q\),
   and a rank-\(2\) matrix \(C_{22} \in Q' M_6(\mathbb{C}) Q\) satisfying
   \(\operatorname{tr}(C_{22}^\dagger X Y) = 0\) for all \(X \in \mathcal{A}_{21}\) and
   \(Y \in \mathcal{B}\), one has \(\dim_{\mathbb{C}} \mathcal{A}_{21} +
   \dim_{\mathbb{C}} \mathcal{B} \le 6\).
2. **\(D = 6, \dim W = 13\) right-kernel closure
   (`Kraus.not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_three_le_rightKernel`):**
   under any \(k\)-shot zero-error bit at \(D = 6\) with \(\dim_{\mathbb{C}} S(K)^\perp \ge 13\),
   no rank-\(3\) orthogonal projection \(P\) can have
   \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \ge 3\), yielding \(C_0(E_K) = 0\) (and its
   blocked-power form).
3. **Exact \(D = 6, \dim W = 13\) structural lock
   (`Kraus.exactStruct_of_hasKShot_eq_six_of_thirteen_le_codim`):** under any \(k\)-shot
   zero-error bit at \(D = 6\) with \(\dim_{\mathbb{C}} S(K)^\perp \ge 13\), every rank-\(3\)
   pair \((Z_0, B)\) with \(B Z_0 = 0\) freezes \(r = 11\), \(\dim_{\mathbb{C}} W = 13\),
   \(\dim_{\mathbb{C}} S(K) = 23\), \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} =
   \dim_{\mathbb{C}} K_{P_2}^{\mathrm{right}} = 2\),
   \(S_1(K) \cdot Z_0^\dagger = V \cap \operatorname{ran}(M \mapsto M P)\) of dimension \(9\),
   \(3 \le \dim_{\mathbb{C}} K_B \le \dim_{\mathbb{C}} U' \le 4\),
   \(9 \le \dim_{\mathbb{C}}(B W) \le 10\), \(2 \le \dim_{\mathbb{C}} K_{P'}^{\mathrm{left}}
   \le 3\), and \(5 \le \dim_{\mathbb{C}}(Q W Q) \le 7\).

**Scope restriction (general dimension \(D \ge 6\)):** closes
\(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \ge 3\) and locks the filtration invariants on the
\(D = 6, r = 11, \dim_{\mathbb{C}} S(K^{[n]})^\perp = 13\) frontier; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `not_rank_two_bilinear_orth_of_finrank_ge_seven`
* `not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_three_le_rightKernel`
* `not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_codim_of_three_le_rightKernel`
  (and blocked-power `_pow` form)
* `exactStruct_of_hasKShot_eq_six_of_thirteen_le_codim`

## References

* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Auxiliary projection-rank lemmas -/

private lemma exists_rank_le_two_of_two_dim_subspace_in_rect {P R : Mat6}
    (hPidem : P * P = P) (hP3 : P.rank = 3) (hR3 : R.rank = 3)
    {S : Submodule ℂ Mat6} (hS2 : 2 ≤ Module.finrank ℂ S)
    (hSP : ∀ M ∈ S, M * P = 0)
    (hSran : ∀ M ∈ S, LinearMap.range M.mulVecLin ≤ LinearMap.range R.mulVecLin) :
    ∃ M ∈ S, M ≠ 0 ∧ M.rank ≤ 2 := by
  set Q : Mat6 := 1 - P
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
  let bM := Module.finBasis ℂ S
  let j0 : Fin (Module.finrank ℂ S) := ⟨0, by omega⟩
  let j1 : Fin (Module.finrank ℂ S) := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  let M₁ : Mat6 := (bM j0).val; let M₂ : Mat6 := (bM j1).val
  have hM₁_ne : M₁ ≠ 0 := fun h0 ↦ bM.linearIndependent.ne_zero j0 (Subtype.ext h0)
  by_cases hM₁_rk3 : M₁.rank = 3
  · let g₁ := (M₁.mulVecLin.domRestrict (LinearMap.range Q.mulVecLin)).codRestrict
      (LinearMap.range R.mulVecLin) fun v ↦ hSran M₁ (bM j0).property ⟨v.val, rfl⟩
    let g₂ := (M₂.mulVecLin.domRestrict (LinearMap.range Q.mulVecLin)).codRestrict
      (LinearMap.range R.mulVecLin) fun v ↦ hSran M₂ (bM j1).property ⟨v.val, rfl⟩
    have hg₁_inj : Function.Injective g₁ := (injective_iff_map_eq_zero _).mpr fun ⟨v, hvQ⟩ hgv ↦
      Subtype.ext <| by
        have hkerM₁ : LinearMap.range P.mulVecLin = LinearMap.ker M₁.mulVecLin :=
          Submodule.eq_of_le_of_finrank_eq
            (by rintro _ ⟨w, rfl⟩; simp [mulVec_mulVec, hSP M₁ (bM j0).property])
            (by have hrn := LinearMap.finrank_range_add_finrank_ker M₁.mulVecLin
                rw [Module.finrank_pi, Fintype.card_fin] at hrn
                rw [Matrix.finrank_range_mulVecLin] at hrn
                rw [Matrix.finrank_range_mulVecLin]
                omega)
        have hPv : P *ᵥ v = v := by
          obtain ⟨w, hw⟩ : v ∈ LinearMap.range P.mulVecLin :=
            hkerM₁.symm ▸ (congrArg Subtype.val hgv)
          rw [← hw, mulVecLin_apply, mulVec_mulVec, hPidem]
        obtain ⟨u, hu⟩ := hvQ; change v = 0
        rw [← hPv, ← hu, mulVecLin_apply, mulVec_mulVec,
          show P * Q = 0 by simp [Q, mul_sub, hPidem], zero_mulVec]
    let eg₁ := LinearEquiv.ofBijective g₁ ⟨hg₁_inj, LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hg₁_inj).trans
        (by simp only [Matrix.finrank_range_mulVecLin]; omega)))⟩
    have : Nontrivial (LinearMap.range Q.mulVecLin) :=
      (Module.finrank_pos_iff (R := ℂ)).mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (eg₁.symm.toLinearMap.comp g₂)
    obtain ⟨⟨v, hvQ⟩, hveig⟩ := hμ.exists_hasEigenvector
    let M₀ : Mat6 := M₂ - μ • M₁
    have hM₀_mem : M₀ ∈ S := S.sub_mem (bM j1).property (S.smul_mem μ (bM j0).property)
    have hM₀_ne : M₀ ≠ 0 := fun h0 ↦ by
      have hsub : bM j1 - μ • bM j0 = 0 := Subtype.ext h0
      have hr1 := congrArg (fun x ↦ bM.repr x j1) hsub
      rw [map_sub, LinearEquiv.map_smul, bM.repr_self, bM.repr_self] at hr1
      simp [hj01.symm] at hr1
    have hM₀_v : M₀ *ᵥ v = 0 := by
      have h1 := congrArg (fun x ↦ (eg₁ x).val) hveig.apply_eq_smul
      have h2 : (eg₁ ((eg₁.symm.toLinearMap.comp g₂) ⟨v, hvQ⟩)).val = M₂ *ᵥ v := by
        simp [LinearMap.comp_apply, eg₁.apply_symm_apply, g₂]
      have h3 : (eg₁ (μ • ⟨v, hvQ⟩)).val = μ • (M₁ *ᵥ v) := by rw [eg₁.map_smul]; rfl
      rw [h2, h3] at h1; rw [sub_mulVec, smul_mulVec, h1, sub_self]
    have hv_notP : v ∉ LinearMap.range P.mulVecLin := fun ⟨w, hw⟩ ↦ hveig.2 <| Subtype.ext <| by
      have hPv : P *ᵥ v = v := by rw [← hw, mulVecLin_apply, mulVec_mulVec, hPidem]
      obtain ⟨u, hu⟩ := hvQ
      change v = 0
      rw [← hPv, ← hu, mulVecLin_apply, mulVec_mulVec,
        show P * Q = 0 by simp [Q, mul_sub, hPidem], zero_mulVec]
    have hlt_ker : LinearMap.range P.mulVecLin < LinearMap.ker M₀.mulVecLin :=
      lt_of_le_of_ne
        (by rintro _ ⟨w, rfl⟩; simp [mulVec_mulVec, hSP M₀ hM₀_mem])
        (fun hEq ↦ hv_notP (hEq ▸ hM₀_v))
    have hker4 := Submodule.finrank_lt_finrank_of_lt hlt_ker
    have hrn := LinearMap.finrank_range_add_finrank_ker M₀.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hker4 hrn
    exact ⟨M₀, hM₀_mem, hM₀_ne, by omega⟩
  · have hle3 : M₁.rank ≤ 3 :=
      (show M₁ * Q = M₁ by simp [Q, mul_sub, hSP M₁ (bM j0).property]) ▸
        (rank_mul_le_right M₁ Q).trans_eq hQ3
    exact ⟨M₁, (bM j0).property, hM₁_ne, by omega⟩

/-! ### Rank-\(2\) bilinear orthogonality obstruction -/

/-- **Rank-\(2\) bilinear orthogonality obstruction.** Let \(P, P' \in M_6(\mathbb{C})\) be
rank-\(3\) orthogonal projections (\(Q = 1 - P\), \(Q' = 1 - P'\)), let
\(\mathcal{A}_{21} \le \operatorname{ran}(Z \mapsto Q' Z P)\) and
\(\mathcal{B} \le \operatorname{ran}(Z \mapsto P Z Q)\) be rank-\(1\)-avoiding subspaces, and let
\(C_{22} \in \operatorname{ran}(Z \mapsto Q' Z Q)\) have rank \(2\) with
\(\operatorname{tr}(C_{22}^\dagger X Y) = 0\) for all \(X \in \mathcal{A}_{21}\) and
\(Y \in \mathcal{B}\). Then \(\dim_{\mathbb{C}} \mathcal{A}_{21} +
\dim_{\mathbb{C}} \mathcal{B} \le 6\); in particular,
\(\dim_{\mathbb{C}} \mathcal{A}_{21} + \dim_{\mathbb{C}} \mathcal{B} \ge 7\) is impossible. -/
theorem not_rank_two_bilinear_orth_of_finrank_ge_seven {P P' C₂₂ : Mat6}
    (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'3 : P'.rank = 3)
    {A₂₁ Bblk : Submodule ℂ Mat6}
    (hA_le : A₂₁ ≤ LinearMap.range (rectTwoSidedMul (1 - P') P))
    (hB_le : Bblk ≤ LinearMap.range (rectTwoSidedMul P (1 - P)))
    (hA_no1 : ∀ X ∈ A₂₁, X ≠ 0 → 2 ≤ X.rank)
    (hB_no1 : ∀ Y ∈ Bblk, Y ≠ 0 → 2 ≤ Y.rank)
    (hC_ran : C₂₂ ∈ LinearMap.range (rectTwoSidedMul (1 - P') (1 - P)))
    (hC_rk2 : C₂₂.rank = 2)
    (hbilin : ∀ X ∈ A₂₁, ∀ Y ∈ Bblk, (C₂₂ᴴ * X * Y).trace = 0)
    (hdim7 : 7 ≤ Module.finrank ℂ A₂₁ + Module.finrank ℂ Bblk) : False := by
  set Q : Mat6 := 1 - P; set Q' : Mat6 := 1 - P'
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  obtain ⟨PE, hPEh, hPEidem, hPErank, hPErange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range C₂₂.mulVecLin)
  obtain ⟨PF, hPFh, hPFidem, hPFrank, hPFrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range C₂₂ᴴ.mulVecLin)
  have hPE2 : PE.rank = 2 := (hPErank.trans (Matrix.finrank_range_mulVecLin _)).trans hC_rk2
  have hPF2 : PF.rank = 2 := (hPFrank.trans (Matrix.finrank_range_mulVecLin _)).trans
      ((rank_conjTranspose C₂₂).trans hC_rk2)
  obtain ⟨C₀, hC₀⟩ := hC_ran
  have hQ'PE : Q' * PE = PE := proj_mul_eq_self_of_col_mem_range hQ'idem fun j ↦ by
    obtain ⟨v, hv⟩ : PE.col j ∈ LinearMap.range C₂₂.mulVecLin :=
      hPErange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    rw [← hv, ← hC₀]; exact ⟨(C₀ * Q) *ᵥ v, by
      change Q' *ᵥ ((C₀ * Q) *ᵥ v) = (Q' * C₀ * Q) *ᵥ v; simp [mulVec_mulVec, mul_assoc]⟩
  have hPEQ' : PE * Q' = PE := by
    simpa [conjTranspose_mul, hPEh, hQ'h] using congrArg conjTranspose hQ'PE
  have hQPF : Q * PF = PF := proj_mul_eq_self_of_col_mem_range hQidem fun j ↦ by
    obtain ⟨v, hv⟩ : PF.col j ∈ LinearMap.range C₂₂ᴴ.mulVecLin :=
      hPFrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    rw [← hv, ← hC₀]; exact ⟨(C₀ᴴ * Q') *ᵥ v, by
      change Q *ᵥ ((C₀ᴴ * Q') *ᵥ v) = (Q' * C₀ * Q)ᴴ *ᵥ v
      simp [conjTranspose_mul, hQh, hQ'h, mulVec_mulVec, mul_assoc]⟩
  have hPFQ : PF * Q = PF := by
    simpa [conjTranspose_mul, hPFh, hQh] using congrArg conjTranspose hQPF
  have hPFC22h : PF * C₂₂ᴴ = C₂₂ᴴ :=
    proj_mul_eq_self_of_col_mem_range hPFidem fun j ↦
      hPFrange.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  set R₁ : Mat6 := Q' - PE; set R₂ : Mat6 := Q - PF
  have hR₁_rk : R₁.rank = 1 := by
    have h := rank_sub_proj_eq hQ'idem hPEidem hQ'PE hPEQ'
    change R₁.rank + PE.rank = Q'.rank at h; omega
  have hR₂_rk : R₂.rank = 1 := by
    have h := rank_sub_proj_eq hQidem hPFidem hQPF hPFQ
    change R₂.rank + PF.rank = Q.rank at h; omega
  let f₁ := LinearMap.mulLeft ℂ C₂₂ᴴ; let f₂ := LinearMap.mulRight ℂ PF
  have hker1_le : (A₂₁ ⊓ LinearMap.ker f₁ : Submodule ℂ Mat6) ≤
      LinearMap.range (rectTwoSidedMul R₁ P) := by
    rintro X ⟨hXA, hC22hX⟩
    obtain ⟨W, rfl⟩ := hA_le hXA
    have hPEX : PE * (Q' * W * P) = 0 := Matrix.ext fun i j ↦ by
      obtain ⟨v, hv⟩ : PE.col i ∈ LinearMap.range C₂₂.mulVecLin :=
        hPErange ▸ ⟨Pi.single i 1, by ext a; simp⟩
      have h1 : (PE * (Q' * W * P)) i j =
          dotProduct (star (PE.col i)) ((Q' * W * P).col j) := by
        simp only [Matrix.mul_apply, dotProduct, Pi.star_apply, col_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show star (PE k i) = PE i k by
            simpa [conjTranspose_apply] using congrFun (congrFun hPEh i) k]
      rw [h1, ← hv, mulVecLin_apply, star_mulVec, ← dotProduct_mulVec,
        show C₂₂ᴴ *ᵥ (Q' * W * P).col j = 0 by
          rw [← col_mul_eq_mulVec_col, show C₂₂ᴴ * (Q' * W * P) = 0 from hC22hX]; rfl,
        dotProduct_zero]; rfl
    refine ⟨Q' * W * P, ?_⟩
    change R₁ * (Q' * W * P) * P = Q' * W * P
    have hR1X : R₁ * (Q' * W * P) = Q' * W * P := by
      calc (Q' - PE) * (Q' * W * P) = Q' * (Q' * W * P) - PE * (Q' * W * P) := sub_mul Q' PE _
        _ = Q' * W * P := by rw [← mul_assoc, ← mul_assoc, hQ'idem, hPEX, sub_zero]
    rw [hR1X, mul_assoc, hPidem]
  have hker1_0 : Module.finrank ℂ (A₂₁ ⊓ LinearMap.ker f₁ : Submodule ℂ Mat6) = 0 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := R₁) (B := P) (t := 1)
      (U := A₂₁ ⊓ LinearMap.ker f₁) hker1_le
      (fun X hX hne ↦ by have := hA_no1 X hX.1 hne; omega)
    rw [hR₁_rk, hP3] at h; omega
  have hker2_le : (Bblk ⊓ LinearMap.ker f₂ : Submodule ℂ Mat6) ≤
      LinearMap.range (rectTwoSidedMul P R₂) := by
    rintro Y ⟨hYB, hYPF⟩
    obtain ⟨W, rfl⟩ := hB_le hYB
    refine ⟨P * W * Q, ?_⟩
    change P * (P * W * Q) * R₂ = P * W * Q
    have hYPF' : P * W * Q * PF = 0 := hYPF
    calc P * (P * W * Q) * (Q - PF) = (P * P) * W * (Q * (Q - PF)) := by simp only [mul_assoc]
      _ = P * W * (Q - PF) := by rw [hPidem, mul_sub, hQidem, hQPF]
      _ = P * W * Q - P * W * PF := by rw [mul_sub]
      _ = P * W * Q := by
            rw [show P * W * PF = P * W * Q * PF by rw [mul_assoc (P * W), hQPF], hYPF', sub_zero]
  have hker2_0 : Module.finrank ℂ (Bblk ⊓ LinearMap.ker f₂ : Submodule ℂ Mat6) = 0 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := R₂) (t := 1)
      (U := Bblk ⊓ LinearMap.ker f₂) hker2_le
      (fun Y hY hne ↦ by have := hB_no1 Y hY.1 hne; omega)
    rw [hP3, hR₂_rk] at h; omega
  have hrn1 := finrank_map_add_inf_ker A₂₁ f₁
  have hrn2 := finrank_map_add_inf_ker Bblk f₂
  let M₁ : Submodule ℂ Mat6 := A₂₁.map f₁
  let M₂ : Submodule ℂ Mat6 :=
    { carrier := {M | Mᴴ ∈ Bblk.map f₂}
      zero_mem' := ⟨0, Bblk.zero_mem, by simp⟩
      add_mem' := fun h1 h2 ↦ by
        change (_ + _)ᴴ ∈ Bblk.map f₂; rw [conjTranspose_add]
        exact (Bblk.map f₂).add_mem h1 h2
      smul_mem' := fun c X h ↦ by
        change (c • X)ᴴ ∈ Bblk.map f₂; rw [conjTranspose_smul]
        exact (Bblk.map f₂).smul_mem (star c) h }
  have hM₂_dim : Module.finrank ℂ M₂ = Module.finrank ℂ (Bblk.map f₂) :=
    finrank_eq_of_conjTranspose_iff
      (fun M h ↦ by change (Mᴴ)ᴴ ∈ Bblk.map f₂; simpa using h) (fun _ h ↦ h)
  have hM₁_le : M₁ ≤ LinearMap.range (rectTwoSidedMul PF P) := by
    rintro _ ⟨X, hXA, rfl⟩
    obtain ⟨W, rfl⟩ := hA_le hXA
    refine ⟨C₂₂ᴴ * (Q' * W * P), ?_⟩
    change PF * (C₂₂ᴴ * (Q' * W * P)) * P = C₂₂ᴴ * (Q' * W * P)
    rw [← mul_assoc PF, hPFC22h, mul_assoc, mul_assoc, hPidem]
  have hM₂_le : M₂ ≤ LinearMap.range (rectTwoSidedMul PF P) := by
    rintro M ⟨Y, hYB, hMeq⟩
    obtain ⟨W, rfl⟩ := hB_le hYB
    have h2 := congrArg conjTranspose (show Mᴴ = (P * W * Q) * PF from hMeq.symm)
    rw [conjTranspose_conjTranspose, conjTranspose_mul, hPFh] at h2
    have h3 : (P * W * Q)ᴴ * P = (P * W * Q)ᴴ := by
      simp only [conjTranspose_mul, hPh, mul_assoc, hPidem]
    refine ⟨(P * W * Q)ᴴ, ?_⟩
    change PF * (P * W * Q)ᴴ * P = M; rw [mul_assoc, h3, ← h2]
  have hM_disj : M₁ ⊓ M₂ = ⊥ := by
    rw [eq_bot_iff]; rintro M ⟨⟨X, hXA, hMX⟩, ⟨Y, hYB, hMY⟩⟩; rw [Submodule.mem_bot]
    refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
    calc (Mᴴ * M).trace = ((Y * PF) * (C₂₂ᴴ * X)).trace := by rw [← hMY, ← hMX]; rfl
      _ = (Y * ((PF * C₂₂ᴴ) * X)).trace := by simp only [mul_assoc]
      _ = (C₂₂ᴴ * X * Y).trace := by rw [hPFC22h, trace_mul_comm Y, mul_assoc]
      _ = 0 := hbilin X hXA Y hYB
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq M₁ M₂
  rw [hM_disj, finrank_bot, add_zero] at hgr
  have hran6 : Module.finrank ℂ (LinearMap.range (rectTwoSidedMul PF P)) = 6 := by
    rw [finrank_range_rectTwoSidedMul_eq PF P hPh, hPF2, hP3]
  have hle6 := (Submodule.finrank_mono (sup_le hM₁_le hM₂_le)).trans_eq hran6
  change Module.finrank ℂ M₁ + _ = Module.finrank ℂ A₂₁ at hrn1
  omega

/-! ### \(D = 6, \dim W = 13\) right-kernel closure -/

private theorem left_kernel_nonzero_of_filtration
    {ι : Type*} [Finite ι] (K : ι → Mat6) {P' B : Mat6}
    (hBmem : B ∈ wordSpan K 1) (hB3 : B.rank = 3) (hP'h : P'ᴴ = P')
    (hP'idem : P' * P' = P') (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin)
    (hr11 : krausRank K = 11) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    Module.finrank ℂ W = 13 → Module.finrank ℂ KB = 4 →
    (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≠ ⊥ := by
  let _ := Fintype.ofFinite ι
  intro W KB hWeq13 hKB4
  let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
  have hBW_le_VB : W.map (LinearMap.mulLeft ℂ B) ≤
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) := by
    rintro _ ⟨Z, hZW, rfl⟩; exact ⟨mul_mem_orth_conjKrausSpan K hBmem hZW, Z, rfl⟩
  have hrnB := finrank_map_add_inf_ker W (LinearMap.mulLeft ℂ B)
  change Module.finrank ℂ _ + Module.finrank ℂ KB = Module.finrank ℂ W at hrnB
  have hidentL := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem hP'range
  change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) +
    krausRank K = B.rank * 6 + Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) at hidentL
  rw [hB3, hr11] at hidentL
  have hBW_mono := Submodule.finrank_mono hBW_le_VB
  have hKP'_ge2 : 2 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) := by omega
  intro h0
  rw [h0, finrank_bot] at hKP'_ge2
  omega

private theorem finrank_lowerOffDiagonalBlock_ge_three_of_rightKernel_filtration
    {ι : Type*} [Finite ι] (K : ι → Mat6) {B P P' : Mat6}
    (hBmem : B ∈ wordSpan K 1) (hPh : Pᴴ = P) (hP'h : P'ᴴ = P')
    (hPidem : P * P = P) (hP3 : P.rank = 3) (hP'3 : P'.rank = 3)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'B : P' * B = B) (hBP : B * P = 0) (hr11 : krausRank K = 11) :
    let Q : Mat6 := 1 - P
    let Q' : Mat6 := 1 - P'
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul Q Q).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ Q)
    let KP : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
    let S₀ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P)
    Module.finrank ℂ U' = 4 → U' ≤ LinearMap.range (rectTwoSidedMul Q P) →
    Module.finrank ℂ KP = 3 → 3 ≤ Module.finrank ℂ (S₀.map (rectTwoSidedMul Q' P)) := by
  let _ := Fintype.ofFinite ι
  intro Q Q' W W₀ U' KP S₀ hU'4 hU'_le hKPeq3
  have hBQ : B * Q = B := by simp [Q, mul_sub, hBP]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  set S₁₁ : Submodule ℂ Mat6 := (wordSpan K 1).map (rectTwoSidedMul P' P)
  set BU' : Submodule ℂ Mat6 := U'.map (LinearMap.mulLeft ℂ B)
  set A₂₁ : Submodule ℂ Mat6 := S₀.map (rectTwoSidedMul Q' P)
  have hMP_of_U' : ∀ M ∈ U', M * P = M := fun M hM ↦ by
    obtain ⟨C, rfl⟩ := hU'_le hM; change Q * C * P * P = Q * C * P; rw [mul_assoc, hPidem]
  have horth : ∀ A ∈ wordSpan K 1, ∀ M ∈ U', ((P' * A * P)ᴴ * (B * M)).trace = 0 := by
    rintro A hA M hM; have hMP := hMP_of_U' M hM
    rcases hM with ⟨Z, ⟨⟨Z', hZ'W⟩, _, hZZ'⟩, hMZ⟩
    have hBM : B * M = B * Z' := by
      rw [show M = Q * Z' by change Q * Z = M at hMZ; change Z' = Z at hZZ'; rw [← hMZ, hZZ'],
        ← mul_assoc, hBQ]
    calc ((P' * A * P)ᴴ * (B * M)).trace
        = (P * (Aᴴ * (P' * (B * M)))).trace := by
            simp only [conjTranspose_mul, hPh, hP'h, mul_assoc]
      _ = (Aᴴ * (P' * (B * (M * P)))).trace := by rw [trace_mul_comm P]; simp only [mul_assoc]
      _ = ((Aᴴ * B) * Z').trace := by
            rw [hMP, hBM, ← mul_assoc P' B Z', hP'B, ← mul_assoc Aᴴ B Z']
      _ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ'W (Aᴴ * B)
            (conjTranspose_mul_mem_confusabilitySpan K hA hBmem)
  have hBU'_inj : Function.Injective ((LinearMap.mulLeft ℂ B).domRestrict U') :=
    (injective_iff_map_eq_zero _).mpr fun ⟨M, hMU'⟩ hBM ↦ Subtype.ext <| by
      obtain ⟨C, hC⟩ := hU'_le hMU'
      have hQM : Q * M = M := by
        rw [← hC]; change Q * (Q * C * P) = Q * C * P; rw [← mul_assoc, ← mul_assoc, hQidem]
      have hPM : P * M = M := proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
        rw [hPrange]; change B *ᵥ M.col j = 0
        rw [← col_mul_eq_mulVec_col, show B * M = 0 from hBM]; rfl
      calc M = (1 - P) * M := hQM.symm
        _ = 0 := by rw [sub_mul, one_mul, hPM, sub_self]
  have hBU'_4 : Module.finrank ℂ BU' = 4 := by
    rw [show BU' = LinearMap.range ((LinearMap.mulLeft ℂ B).domRestrict U') by ext X; simp [BU'],
      LinearMap.finrank_range_of_inj hBU'_inj]; exact hU'4
  have hS₁₁_le5 : Module.finrank ℂ S₁₁ ≤ 5 := by
    have hdisj : S₁₁ ⊓ BU' = ⊥ := by
      rw [eq_bot_iff]; rintro X ⟨⟨A, hA, hXA⟩, ⟨M, hMU', hBM⟩⟩; rw [Submodule.mem_bot]
      refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
      have h0 := horth A hA M hMU'
      rwa [show P' * A * P = X from hXA, show B * M = X from hBM] at h0
    have hsup_le : S₁₁ ⊔ BU' ≤ LinearMap.range (rectTwoSidedMul P' P) :=
      sup_le (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
        (by rintro _ ⟨M, hMU', rfl⟩; refine ⟨B * M, ?_⟩
            change P' * (B * M) * P = B * M; rw [← mul_assoc, hP'B, mul_assoc, hMP_of_U' M hMU'])
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq S₁₁ BU'
    rw [hdisj, finrank_bot, add_zero] at hgr
    have h9 : Module.finrank ℂ (LinearMap.range (rectTwoSidedMul P' P)) = 9 := by
      rw [finrank_range_rectTwoSidedMul_eq P' P hPh, hP'3, hP3]
    have := (Submodule.finrank_mono hsup_le).trans_eq h9; omega
  have hrnS₀ := finrank_map_add_inf_ker (wordSpan K 1) (rectTwoSidedMul P' P)
  change Module.finrank ℂ S₁₁ + Module.finrank ℂ S₀ = krausRank K at hrnS₀
  have hker₂₁ : (S₀ ⊓ LinearMap.ker (rectTwoSidedMul Q' P) : Submodule ℂ Mat6) = KP := by
    ext A; simp only [Submodule.mem_inf, LinearMap.mem_ker, rectTwoSidedMul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulRight_apply, S₀, KP]; constructor
    · rintro ⟨⟨hA, hP'AP⟩, hQ'AP⟩; refine ⟨hA, ?_⟩
      calc A * P = P' * A * P + Q' * A * P := by simp [Q', sub_mul, mul_assoc]
        _ = 0 := by rw [hP'AP, hQ'AP, add_zero]
    · rintro ⟨hA, hAP⟩; exact ⟨⟨hA, by rw [mul_assoc, hAP, mul_zero]⟩,
        by rw [mul_assoc, hAP, mul_zero]⟩
  have hA₂₁_rn := finrank_map_add_inf_ker S₀ (rectTwoSidedMul Q' P)
  rw [hker₂₁] at hA₂₁_rn
  change Module.finrank ℂ A₂₁ + Module.finrank ℂ KP = Module.finrank ℂ S₀ at hA₂₁_rn
  change 3 ≤ Module.finrank ℂ A₂₁
  omega

/-- **\(D = 6, \dim W = 13\) right-kernel closure (without trace preservation).** If \(E_K\) is
positivity-improving on \(M_6(\mathbb{C})\) with \(\dim_{\mathbb{C}} S(K)^\perp \ge 13\) and a
rank-\(3\) orthogonal projection \(P \in M_6(\mathbb{C})\) satisfies
\(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \ge 3\), then \(E_K\) transmits no \(k\)-shot
zero-error bit for any \(k \in \mathbb{N}\). -/
theorem not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_three_le_rightKernel
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6))
    {k : ℕ} : ¬ HasKShotZeroErrorBit k (mapLM K) := fun hbit ↦ by
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set KP : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  have hWle13 := finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six K hPI
  have hWeq13 : Module.finrank ℂ W = 13 := le_antisymm hWle13 hW13
  have hr11 : krausRank K = 11 := by
    have hge := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
    have hlt : krausRank K < 12 := by
      by_contra h
      have := finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_twelve_le_krausRank
        K hPI (by omega)
      change Module.finrank ℂ W ≤ 12 at this; omega
    omega
  have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h
    have := finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
      K hPI hA hAne (by omega)
    change Module.finrank ℂ W ≤ 11 at this; omega
  set Q : Mat6 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
  have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = Q.rank := fun A hA hAP hAne ↦ by
    have hAQ : A * Q = A := by simp [Q, mul_sub, hAP]
    have hle := hAQ ▸ rank_mul_le_right A Q
    have hge := hno2 A hA hAne; omega
  have hKPne : KP ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hKP3; omega
  obtain ⟨B, hBKP, hBne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKPne
  have hB3 : B.rank = 3 := (hKPrank B hBKP.1 hBKP.2 hBne).trans hQ3
  have hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; simp [mulVec_mulVec, show B * P = 0 from hBKP.2])
      (by have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
          rw [Module.finrank_pi, Fintype.card_fin] at hrn
          rw [Matrix.finrank_range_mulVecLin] at hrn
          rw [Matrix.finrank_range_mulVecLin]
          omega)
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hP'3 : P'.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin, hB3]
  set Q' : Mat6 := 1 - P'
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  have hQ'B : Q' * B = 0 := by simp [Q', sub_mul, hP'B]
  have hBQ : B * Q = B := by simp [Q, mul_sub, show B * P = 0 from hBKP.2]
  set W₀ := (LinearMap.ker ((rectTwoSidedMul Q Q).domRestrict W)).map W.subtype
  set U' := W₀.map (LinearMap.mulLeft ℂ Q)
  set KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
  set KBadj : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
  obtain ⟨hdimW, hU'_le, _, hU'le, _, hKBleU', _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hBKP.1 hPh hPidem hPrange
  change Module.finrank ℂ W = Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) +
    Module.finrank ℂ U' + Module.finrank ℂ KB at hdimW
  change Module.finrank ℂ U' ≤ (B.rank - 1) * (P.rank - 1) at hU'le
  change P.rank ≤ 3 → Module.finrank ℂ KB ≤ Module.finrank ℂ U' at hKBleU'
  rw [hB3, hP3] at hU'le; have hKBle := hKBleU' (by omega)
  have hKP_le3 : Module.finrank ℂ KP ≤ 3 := by
    by_contra h4
    have hq4 := finrank_range_projCompress_le K hPh hPidem hKPrank
      (by change 6 < 2 * Module.finrank ℂ KP; omega)
    change Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) ≤ (Q.rank - 1) ^ 2 at hq4
    rw [hQ3] at hq4; omega
  have hKPeq3 : Module.finrank ℂ KP = 3 := le_antisymm hKP_le3 hKP3
  have hq5 := finrank_range_projCompress_le_five_of_eq_six_of_three_le_rightKernel
    K hPh hPidem hP3 hKPrank hKP3
  change Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) ≤ 5 at hq5
  have hU'4 : Module.finrank ℂ U' = 4 := by omega
  have hKB4 : Module.finrank ℂ KB = 4 := by omega
  have hQ5 : Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) = 5 := by omega
  obtain ⟨_, hdisjKB⟩ := ker_projCompress_eq_sup_kerMulLeft_kerMulRight_of_rank_le_three
    K hPI hPh hPidem (by omega) hPrange
    (by change Module.finrank ℂ W =
          Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + 2 * Module.finrank ℂ KB; omega)
  have hKP'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - Q')) :
      Submodule ℂ Mat6) ≠ ⊥ := by
    rw [show 1 - Q' = P' by simp [Q']]
    exact left_kernel_nonzero_of_filtration K hBKP.1 hB3 hP'h hP'idem hP'range hr11 hWeq13 hKB4
  set S₀ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P)
  set A₂₁ : Submodule ℂ Mat6 := S₀.map (rectTwoSidedMul Q' P)
  have hA₂₁_ge3 : 3 ≤ Module.finrank ℂ A₂₁ :=
    finrank_lowerOffDiagonalBlock_ge_three_of_rightKernel_filtration K hBKP.1 hPh hP'h
      hPidem hP3 hP'3 hPrange hP'B hBKP.2 hr11 hU'4 hU'_le hKPeq3
  have hKBne : KB ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hKB4; omega
  have hA₂₁_no1 : ∀ X ∈ A₂₁, X ≠ 0 → 2 ≤ X.rank := by
    rintro _ ⟨A, ⟨hA, hP'AP⟩, rfl⟩ hne
    have hEq : Q' * A * P = A * P := by
      change (1 - P') * A * P = A * P
      rw [sub_mul, one_mul, sub_mul, show P' * A * P = 0 from hP'AP, sub_zero]
    change 2 ≤ (Q' * A * P).rank; rw [hEq]
    exact two_le_rank_mulRight_of_eq_six_of_kerMulLeft_ne_bot K hPI hPidem hP3 hPrange hKBne hA
      (hEq ▸ hne)
  -- Bblk = P * KB * Q has dimension 4 and avoids rank 1
  set Bblk : Submodule ℂ Mat6 := KB.map (rectTwoSidedMul P Q)
  have hPZ_of_BZ : ∀ Z : Mat6, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0; rw [← col_mul_eq_mulVec_col, hBZ]; rfl
  have hBblk_inj : Function.Injective ((rectTwoSidedMul P Q).domRestrict KB) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨Z, hZKB⟩ hPZQ ↦ Subtype.ext <| by
      have hPZ : P * Z = Z := hPZ_of_BZ Z hZKB.2
      have hZQ : Z * Q = 0 := by simpa [hPZ] using (show P * Z * Q = 0 from hPZQ)
      have hZP : Z * P = Z := (sub_eq_zero.mp (by simpa [Q, mul_sub] using hZQ)).symm
      have hZBh : Z * Bᴴ = 0 := by
        rw [← hZP, mul_assoc,
          show P * Bᴴ = 0 by
            simpa [conjTranspose_mul, hPh] using
              congrArg conjTranspose (show B * P = 0 from hBKP.2),
          mul_zero]
      exact (Submodule.mem_bot ℂ).mp (hdisjKB ▸ (⟨hZKB, hZKB.1, hZBh⟩ : Z ∈ KB ⊓ KBadj))
  have hBblk_4 : Module.finrank ℂ Bblk = 4 := by
    rw [show Bblk = LinearMap.range ((rectTwoSidedMul P Q).domRestrict KB) by ext X; simp [Bblk],
      LinearMap.finrank_range_of_inj hBblk_inj]; exact hKB4
  have hBblk_no1 : ∀ Y ∈ Bblk, Y ≠ 0 → 2 ≤ Y.rank := by
    rintro _ ⟨Z, hZKB, rfl⟩ hne
    have hYeq : P * Z * Q = Z * Q := by rw [hPZ_of_BZ Z hZKB.2]
    have hBZh_V := mul_mem_orth_conjKrausSpan K hBKP.1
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
  -- C₂₂ space Q' * KP * Q has dimension 2, avoids rank 1, and hence contains a rank-2 matrix
  set C₂₂sub : Submodule ℂ Mat6 := KP.map (rectTwoSidedMul Q' Q)
  set Kker : Submodule ℂ Mat6 := KP ⊓ LinearMap.ker (rectTwoSidedMul Q' Q)
  have hKker_le1 : Module.finrank ℂ Kker ≤ 1 := by
    by_contra h2
    obtain ⟨M, hM, hMne, hMrk⟩ := exists_rank_le_two_of_two_dim_subspace_in_rect
      hPidem hP3 hP'3 (by omega : 2 ≤ Module.finrank ℂ Kker) (fun C hC ↦ hC.1.2) (fun C hC ↦ by
        have hCQ : C * Q = C := by simp [Q, mul_sub, show C * P = 0 from hC.1.2]
        have hQ'C : Q' * C = 0 := by have h1 : Q' * C * Q = 0 := hC.2; rwa [mul_assoc, hCQ] at h1
        have hP'C : P' * C = C := by
          have : (1 - P') * C = 0 := hQ'C
          rw [sub_mul, one_mul, sub_eq_zero] at this; exact this.symm
        rintro _ ⟨v, rfl⟩
        exact ⟨C *ᵥ v, by change P' *ᵥ (C *ᵥ v) = C *ᵥ v; rw [mulVec_mulVec, hP'C]⟩)
    have := hno2 M hM.1.1 hMne; omega
  have hrnC₂₂ := finrank_map_add_inf_ker KP (rectTwoSidedMul Q' Q)
  change Module.finrank ℂ C₂₂sub + Module.finrank ℂ Kker = Module.finrank ℂ KP at hrnC₂₂
  have hC₂₂_ge2 : 2 ≤ Module.finrank ℂ C₂₂sub := by omega
  have hC₂₂_no1 : ∀ M ∈ C₂₂sub, M ≠ 0 → 2 ≤ M.rank := by
    rintro _ ⟨C, hC, rfl⟩ hne
    have hCQ : C * Q = C := by simp [Q, mul_sub, show C * P = 0 from hC.2]
    have hEq : Q' * C * Q = Q' * C := by rw [mul_assoc, hCQ]
    change 2 ≤ (Q' * C * Q).rank; rw [hEq]
    exact two_le_rank_mul_wordSpan_one_of_hasKShot_eq_six K hPI hbit hQ'h hQ'idem hQ'3 hKP'ne
      hC.1 (hEq ▸ hne)
  have hex_rk2 : ∃ M ∈ C₂₂sub, M.rank = 2 := by
    obtain ⟨M₀, hM₀, hM₀ne, hM₀le2⟩ := exists_rank_le_two_of_two_dim_subspace_in_rect
      hPidem hP3 hQ'3 hC₂₂_ge2
      (by rintro _ ⟨C, _, rfl⟩; change Q' * C * Q * P = 0
          rw [mul_assoc (Q' * C), show Q * P = 0 by simp [Q, sub_mul, hPidem], mul_zero])
      (by rintro _ ⟨C, _, rfl⟩ _ ⟨v, rfl⟩
          exact ⟨(C * Q) *ᵥ v, by
            change Q' *ᵥ ((C * Q) *ᵥ v) = (Q' * C * Q) *ᵥ v; simp [mulVec_mulVec, mul_assoc]⟩)
    have hge2 := hC₂₂_no1 M₀ hM₀ hM₀ne
    exact ⟨M₀, hM₀, by omega⟩
  obtain ⟨M₀, hM₀, hM₀_rk2⟩ := hex_rk2
  obtain ⟨C₀, hC₀KP, hM₀_eq⟩ := hM₀
  have hbilin : ∀ X ∈ A₂₁, ∀ Y ∈ Bblk, (M₀ᴴ * X * Y).trace = 0 := by
    rintro _ ⟨A, hAS₀, rfl⟩ _ ⟨Z, hZKB, rfl⟩
    rw [← hM₀_eq]
    have hC₀Q : C₀ * Q = C₀ := by simp [Q, mul_sub, show C₀ * P = 0 from hC₀KP.2]
    have hQC₀h : Q * C₀ᴴ = C₀ᴴ := by
      simpa [conjTranspose_mul, hQh] using congrArg conjTranspose hC₀Q
    have hQ'AP : Q' * A * P = A * P := by
      change (1 - P') * A * P = A * P
      rw [sub_mul, one_mul, sub_mul, show P' * A * P = 0 from hAS₀.2, sub_zero]
    have hPZ : P * Z = Z := hPZ_of_BZ Z hZKB.2
    have hQ'2AP : Q' * (Q' * A * P) = A * P := by
      rw [← mul_assoc, ← mul_assoc, hQ'idem]; exact hQ'AP
    change ((Q' * C₀ * Q)ᴴ * (Q' * A * P) * (P * Z * Q)).trace = 0
    calc ((Q' * C₀ * Q)ᴴ * (Q' * A * P) * (P * Z * Q)).trace
        = ((Q * C₀ᴴ) * (Q' * (Q' * A * P)) * ((P * Z) * Q)).trace := by
            simp only [conjTranspose_mul, hQh, hQ'h, mul_assoc]
      _ = ((C₀ᴴ * A * Z) * Q).trace := by
            rw [hQC₀h, hQ'2AP, hPZ, ← mul_assoc C₀ᴴ A P, mul_assoc (C₀ᴴ * A) P (Z * Q),
              ← mul_assoc P Z Q, hPZ, ← mul_assoc (C₀ᴴ * A) Z Q]
      _ = (Q * (C₀ᴴ * A * Z)).trace := trace_mul_comm _ Q
      _ = ((C₀ᴴ * A) * Z).trace := by rw [← mul_assoc Q, ← mul_assoc Q, hQC₀h]
      _ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hZKB.1 (C₀ᴴ * A)
            (conjTranspose_mul_mem_confusabilitySpan K hC₀KP.1 hAS₀.1)
  exact not_rank_two_bilinear_orth_of_finrank_ge_seven hPh hPidem hP3 hP'h hP'idem hP'3
    (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
    (by rintro _ ⟨Z, _, rfl⟩; exact ⟨Z, rfl⟩)
    hA₂₁_no1 hBblk_no1 ⟨C₀, hM₀_eq⟩ hM₀_rk2 hbilin (by omega)

/-- **Regularized zero-error closure of \(\dim_{\mathbb{C}} S(K)^\perp \ge 13\) with
\(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \ge 3\) at \(D = 6\) (without trace preservation).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_codim_of_three_le_rightKernel
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := fun ⟨_, _, hbit⟩ ↦
  not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_three_le_rightKernel
    K hPI hW13 hPh hPidem hP3 hKP3 hbit

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_codim_of_three_le_rightKernel`. -/
theorem
    not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_thirteen_le_codim_of_three_le_rightKernel
    {ι : Type*} [Fintype ι] (K : ι → Mat6) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan (block K n))))
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_codim_of_three_le_rightKernel
    (block K n) hPI hW13 hPh hPidem hP3 hKP3

/-! ### Exact structural lock at \(D = 6, \dim W = 13\) -/

/-- **Exact structural lock at \(D = 6, r = 11, \dim_{\mathbb{C}} S(K)^\perp = 13\) (without trace
preservation).** Under any \(k\)-shot zero-error bit at \(D = 6\) with
\(\dim_{\mathbb{C}} S(K)^\perp \ge 13\), for any rank-\(3\) pair \((Z_0, B)\) with
\(Z_0 \in S(K)^\perp\), \(B \in S_1(K) \setminus \{0\}\), \(B Z_0 = 0\), and orthogonal
projections \(P\) onto \(\ker B\), \(P_2\) onto \(\operatorname{ran}(Z_0^\dagger)\), and \(P'\)
onto \(\operatorname{ran}(B)\):
\(r = 11\), \(\dim W = 13\), \(\dim S(K) = 23\), \(S_1(K)\) avoids ranks \(1, 2\),
\(\operatorname{rank}(B) = 3\), \(\dim K_P^{\mathrm{right}} = \dim K_{P_2}^{\mathrm{right}} = 2\),
\(S_1(K) \cdot Z_0^\dagger = V \cap \operatorname{ran}(M \mapsto M P)\) of dimension \(9\),
\(3 \le \dim K_B \le \dim U' \le 4\), \(9 \le \dim(B W) \le 10\),
\(2 \le \dim K_{P'}^{\mathrm{left}} \le 3\), and \(5 \le \dim(Q W Q) \le 7\). -/
theorem exactStruct_of_hasKShot_eq_six_of_thirteen_le_codim
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {k : ℕ} (hbit : HasKShotZeroErrorBit k (mapLM K))
    (hW13 : 13 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {Z₀ B P P₂ P' : Mat6}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) (hB : B ∈ wordSpan K 1) (hBne : B ≠ 0) (hBZ₀ : B * Z₀ = 0)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP₂h : P₂ᴴ = P₂) (hP₂idem : P₂ * P₂ = P₂)
    (hP₂range : LinearMap.range P₂.mulVecLin = LinearMap.range Z₀ᴴ.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    let KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    krausRank K = 11 ∧ (∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank) ∧
    Module.finrank ℂ W = 13 ∧ Module.finrank ℂ (confusabilitySpan K) = 23 ∧
    B.rank = 3 ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) = 2 ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P₂) : Submodule ℂ Mat6) = 2 ∧
    (wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ) =
      (V ⊓ LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) ∧
    Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ)) = 9 ∧
    (3 ≤ Module.finrank ℂ KB ∧ Module.finrank ℂ KB ≤ 4) ∧
    (Module.finrank ℂ KB ≤ Module.finrank ℂ U' ∧ Module.finrank ℂ U' ≤ 4) ∧
    (9 ≤ Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) ∧
      Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) ≤ 10) ∧
    (2 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ∧
      Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 3) ∧
    (5 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) ∧
      Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) ≤ 7) := by
  intro W V W₀ U' KB
  have hWle13 := finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six K hPI
  have hWeq13 : Module.finrank ℂ W = 13 := le_antisymm hWle13 hW13
  have hS23 : Module.finrank ℂ (confusabilitySpan K) = 23 := by
    have := finrank_orthogonal_confusabilitySpan_add_finrank K
    change Module.finrank ℂ W + _ = 6 * 6 at this; omega
  have hr11 : krausRank K = 11 := by
    have hge := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
    have hlt : krausRank K < 12 := by
      by_contra h
      have := finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_twelve_le_krausRank
        K hPI (by omega)
      change Module.finrank ℂ W ≤ 12 at this; omega
    omega
  have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h
    have := finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
      K hPI hA hAne (by omega)
    change Module.finrank ℂ W ≤ 11 at this; omega
  have hBrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hBrn
  have hB3 : B.rank = 3 := by
    have hker3 : 3 ≤ Module.finrank ℂ (LinearMap.ker B.mulVecLin) :=
      by
        rw [← hZ₀3, ← Matrix.finrank_range_mulVecLin]
        exact Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; simp [mulVec_mulVec, hBZ₀])
    have := hno2 B hB hBne; omega
  have hP3 : P.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  have hP₂3 : P₂.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hP₂range, Matrix.finrank_range_mulVecLin,
      rank_conjTranspose, hZ₀3]
  have hP'3 : P'.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin, hB3]
  set KP : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  set KP₂ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P₂)
  have hKP_le2 : Module.finrank ℂ KP ≤ 2 := by
    by_contra h
    exact not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_three_le_rightKernel
      K hPI hW13 hPh hPidem hP3 (by change 3 ≤ Module.finrank ℂ KP; omega) hbit
  have hKP₂_le2 : Module.finrank ℂ KP₂ ≤ 2 := by
    by_contra h
    exact not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_codim_of_three_le_rightKernel
      K hPI hW13 hP₂h hP₂idem hP₂3 (by change 3 ≤ Module.finrank ℂ KP₂; omega) hbit
  have hPZ_of_BZ : ∀ Z : Mat6, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0; rw [← col_mul_eq_mulVec_col, hBZ]; rfl
  have hZ₀hP : Z₀ᴴ * P = Z₀ᴴ := by
    simpa only [conjTranspose_mul, hPh] using congrArg conjTranspose (hPZ_of_BZ Z₀ hBZ₀)
  have hSZ_le_VP : (wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ) ≤
      (V ⊓ LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨mul_mem_orth_conjKrausSpan K hA
        (conjTranspose_mem_orthogonal_confusabilitySpan K hZ₀),
      A * Z₀ᴴ, by change (A * Z₀ᴴ) * P = A * Z₀ᴴ; rw [mul_assoc, hZ₀hP]⟩
  have hkerZ_le : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ Z₀ᴴ) :
      Submodule ℂ Mat6) ≤ KP₂ := fun A ⟨hA, hAZ⟩ ↦ ⟨hA, by
    change A * P₂ = 0; ext i j
    obtain ⟨v, hv⟩ : P₂.col j ∈ LinearMap.range Z₀ᴴ.mulVecLin :=
      hP₂range ▸ ⟨Pi.single j 1, by ext a; simp⟩
    exact congrFun (show A *ᵥ P₂.col j = 0 by
      rw [← hv, mulVecLin_apply, mulVec_mulVec, show A * Z₀ᴴ = 0 from hAZ, zero_mulVec]) i⟩
  have hgrn := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ Z₀ᴴ)
  have hidentR := finrank_orth_conjKrausSpan_inf_range_mulRight_eq K P
  rw [hPh, hP3] at hidentR
  change Module.finrank ℂ
      (V ⊓ LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) +
    Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P)) = 3 * 6 at hidentR
  have hrnP := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ P)
  change Module.finrank ℂ _ + Module.finrank ℂ _ = krausRank K at hgrn
  change Module.finrank ℂ _ + Module.finrank ℂ KP = krausRank K at hrnP
  have hmono1 := Submodule.finrank_mono hSZ_le_VP
  have hmono2 := Submodule.finrank_mono hkerZ_le
  have hKP2 : Module.finrank ℂ KP = 2 := by omega
  have hKP₂2 : Module.finrank ℂ KP₂ = 2 := by omega
  have hSZ9 : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ)) = 9 := by omega
  have hSZ_eq_VP : (wordSpan K 1).map (LinearMap.mulRight ℂ Z₀ᴴ) =
      (V ⊓ LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) :=
    Submodule.eq_of_le_of_finrank_eq hSZ_le_VP (by omega)
  have hKP'le3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 3 :=
    finrank_leftKernel_le_three_of_eq_six_of_krausRank_eq_eleven K hPI hr11 hP'h hP'3
  have hidentL := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem hP'range
  rw [hB3] at hidentL
  change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) +
    krausRank K = 3 * 6 + Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) at hidentL
  have hBW_le_VB : W.map (LinearMap.mulLeft ℂ B) ≤
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) := by
    rintro _ ⟨Z, hZW, rfl⟩; exact ⟨mul_mem_orth_conjKrausSpan K hB hZW, Z, rfl⟩
  have hBW_mono := Submodule.finrank_mono hBW_le_VB
  have hrnB := finrank_map_add_inf_ker W (LinearMap.mulLeft ℂ B)
  change Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) + Module.finrank ℂ KB =
    Module.finrank ℂ W at hrnB
  obtain ⟨hdimW, _, _, hU'le, _, hKBleU', _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  change Module.finrank ℂ W =
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) +
      Module.finrank ℂ U' + Module.finrank ℂ KB at hdimW
  change Module.finrank ℂ U' ≤ (B.rank - 1) * (P.rank - 1) at hU'le
  change P.rank ≤ 3 → Module.finrank ℂ KB ≤ Module.finrank ℂ U' at hKBleU'
  rw [hB3, hP3] at hU'le; have hKBle := hKBleU' (by omega)
  exact ⟨hr11, hno2, hWeq13, hS23, hB3, hKP2, hKP₂2, hSZ_eq_VP, hSZ9,
    ⟨by omega, by omega⟩, ⟨hKBle, hU'le⟩, ⟨by omega, by omega⟩, ⟨by omega, hKP'le3⟩,
    ⟨by omega, by omega⟩⟩

/-- A two-dimensional space of \(6 \times 6\) matrices supported on a rank-three idempotent and
with columns in a three-dimensional space contains a nonzero matrix of rank at most two. -/
lemma exists_rank_le_two_in_rect {A R : Mat6}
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
    have : Nontrivial (LinearMap.range A.mulVecLin) :=
      (Module.finrank_pos_iff (R := ℂ)).mp (by simp only [Matrix.finrank_range_mulVecLin]; omega)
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
      lt_of_le_of_ne
        (by rintro _ ⟨w, rfl⟩; simp [mulVec_mulVec, hSA M₀ hM₀_mem])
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

end Kraus

end
