/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityTypeIPencilCoords
public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
public import QICLean.Kraus.Wielandt.ConfusabilityKrausRankBound
import QICLean.Kraus.Wielandt.ConfusabilityElevenKrausUnconditional
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityBilinearFlag
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityElevenKrausLeftKernel
import QICLean.Kraus.Wielandt.ConfusabilityExactStructure
import QICLean.Kraus.Wielandt.ConfusabilityFullRankForcing
import QICLean.Kraus.Wielandt.ConfusabilityLeftKernelRigidity

/-!
# Type I pencil slice dimension and intersection invariants at \(D = 6\)

Uses the adapted Type I coordinate construction (`ConfusabilityTypeIPencilCoords`) to prove the
Type I pencil slice dimension and intersection invariants on both \(D = 6\) zero-error frontiers
without trace preservation:

1. **Slice identification and Grassmann core (`typeIPencil_slice_finrank_and_grassmann`):** in
   any adapted Type I coordinate system \((U_{\mathrm{out}}, S_{\mathrm{in}})\), each pencil slice
   \(V(u, v) = \{M \in M_3(\mathbb{C}) : (u M \mid v M) \in V_{P'}\}\) has the same dimension as
   the two-sided compression
   \(V \cap \operatorname{ran}(Z \mapsto P' Z P_{\bar v C_1 - \bar u C_2})\),
   avoids rank \(1\), and obeys the Grassmann inequality
   \(\dim V(1, 1) + \dim V_{10} + \dim V_{01} \le \dim V_{P'} + \dim(V_{10} \cap V_{01})\).
2. **Unconditional \(D = 6, r = 11, \dim W \ge 14\) Type I pencil invariant
   (`finrank_typeIPencilSlice_eq_four_of_eq_six_of_fourteen_le_codim`):** without assuming
   \(C_0(E_K) > 0\) or trace preservation, \(\dim_{\mathbb{C}} V_{P'} = 10\), every slice
   \(V(s)\) (and \(V_{10}\)) has exact dimension \(4\) and avoids rank \(1\), and
   \(\dim_{\mathbb{C}}(V_{10} \cap V_{01}) \ge 2\).
3. **\(D = 6, r \ge 12, C_0(E_K) > 0\) Type I pencil invariant
   (`finrank_typeIPencilSlice_ge_three_of_eq_six_of_twelve_krausRank`):** without assuming trace
   preservation, \(\dim_{\mathbb{C}} V_{P'} = 6 + d_-\) (with \(d_- = \dim_{\mathbb{C}}
   K_{1 - Q'}^{\mathrm{left}}\)), every slice \(V(s)\) (and \(V_{10}\)) avoids rank \(1\) and
   satisfies \(3 \le \dim_{\mathbb{C}} V(s) \le 4\), and \(d_- = 2\) forces
   \(\dim_{\mathbb{C}}(V_{10} \cap V_{01}) \ge 1\).

**Scope restriction (general dimension \(D \ge 6\)):** establishes the Type I pencil slice
dimension and intersection invariants on the \(D = 6, r = 11, \dim W = 14\) and \(D = 6, r = 12\)
frontiers; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.typeIPencil_slice_finrank_and_grassmann`
* `Kraus.finrank_typeIPencilSlice_eq_four_of_eq_six_of_fourteen_le_codim`
* `Kraus.finrank_typeIPencilSlice_ge_three_of_eq_six_of_twelve_krausRank`

## References

* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Mat36" => Matrix (Fin 3) (Fin 6) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Invertibility, bottom-row vanishing, and two-sided compression -/

lemma bot_zero_of_typeI_coord {Q' Uout Sin X : Mat6} (hQ'h : Q'ᴴ = Q')
    (hUbot : ∀ a : Fin 3, Q' *ᵥ Uout.col ⟨a.val + 3, by omega⟩ = Uout.col ⟨a.val + 3, by omega⟩)
    (hQ'X : Q' * X = 0) :
    ∀ a : Fin 3, ∀ j : Fin 6, (Uoutᴴ * X * (Sin⁻¹)ᴴ) ⟨a.val + 3, by omega⟩ j = 0 := by
  have hUX : ∀ a : Fin 3, ∀ k : Fin 6, (Uoutᴴ * X) ⟨a.val + 3, by omega⟩ k = 0 := fun a k ↦ by
    have h1 : (Uoutᴴ * X) ⟨a.val + 3, by omega⟩ k =
        dotProduct (star (Uout.col ⟨a.val + 3, by omega⟩)) (X.col k) := by
      simp [Matrix.mul_apply, dotProduct, col_apply]
    rw [h1, ← hUbot a, star_mulVec, hQ'h, ← dotProduct_mulVec,
      show Q' *ᵥ X.col k = 0 by rw [← col_mul_eq_mulVec_col, hQ'X]; rfl, dotProduct_zero]
  intro a j
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [hUX a k, zero_mul]

/-- For rank-three Hermitian \(P'\) and \(P_C\), the slice of \((S_1(K)^\dagger)^\perp\) and the
compressed Kraus span have dimensions adding up to nine. -/
lemma finrank_orth_inf_range_rectTwoSidedMul_eq {ι : Type*} (K : ι → Mat6)
    {P' PC : Mat6} (hP'h : P'ᴴ = P') (hP'3 : P'.rank = 3)
    (hPCh : PCᴴ = PC) (hPC3 : PC.rank = 3) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) +
      Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) = 9 := by
  have hsum := finrank_map_add_finrank_inf_range_eq (conjKrausSpan K) P' PC
  dsimp only at hsum
  rw [hPCh, mulLeft_comp_mulRight_eq_rectTwoSidedMul PC P',
    mulLeft_comp_mulRight_eq_rectTwoSidedMul P' PC, hP'3, hPC3] at hsum
  have hconj : Module.finrank ℂ ((conjKrausSpan K).map (rectTwoSidedMul PC P')) =
      Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) :=
    finrank_eq_of_conjTranspose_iff
      (fun N hN ↦ by
        rcases hN with ⟨A, hA, rfl⟩
        exact ⟨Aᴴ, (mem_conjKrausSpan_iff K Aᴴ).mpr (by simpa using hA), by
          change PC * Aᴴ * P' = (P' * A * PC)ᴴ
          simp [conjTranspose_mul, hP'h, hPCh, mul_assoc]⟩)
      (fun M hM ↦ by
        rcases hM with ⟨B, hB, rfl⟩
        exact ⟨Bᴴ, (mem_conjKrausSpan_iff K B).mp hB, by
          change P' * Bᴴ * PC = (PC * B * P')ᴴ
          simp [conjTranspose_mul, hP'h, hPCh, mul_assoc]⟩)
  omega

/-! ### Type I slice identification and Grassmann core -/

private theorem typeI_coordinate_annihilation_iff {Q' Uout Sin X : Mat6}
    (hQ'h : Q'ᴴ = Q')
    (hUbot : ∀ a : Fin 3,
      Q' *ᵥ Uout.col ⟨a.val + 3, by omega⟩ = Uout.col ⟨a.val + 3, by omega⟩)
    (hQ'X : Q' * X = 0) {u v : ℂ} (huv : u ≠ 0 ∨ v ≠ 0) :
    let E : Mat6 := star v • embedTop36 (horizStack3 1 0) - star u • embedTop36 (horizStack3 0 1)
    let Y : Mat6 := Uoutᴴ * X * (Sin⁻¹)ᴴ
    Y * Eᴴ = 0 ↔ ∃ M : Mat3, topHalf36 Y = horizStack3 (u • M) (v • M) := by
  intro E Y
  have hbot (a : Fin 3) (j : Fin 6) : Y ⟨a.val + 3, by omega⟩ j = 0 :=
    bot_zero_of_typeI_coord (Sin := Sin) hQ'h hUbot hQ'X a j
  have hYE_entry : ∀ i j : Fin 6, (Y * Eᴴ) i j =
      if hj : j.val < 3 then
        v * Y i ⟨j.val, by omega⟩ - u * Y i ⟨j.val + 3, by omega⟩
      else 0 := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hj : j.val < 3
    · simp only [hj, ↓reduceDIte]
      have hEcol : ∀ k : Fin 6, Eᴴ k j =
          if k = ⟨j.val, by omega⟩ then v else if k = ⟨j.val + 3, by omega⟩ then -u else 0 := by
        intro k
        simp only [E, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
          smul_eq_mul, embedTop36, horizStack3, hj, ↓reduceDIte]
        by_cases hk : k.val < 3
        · have hk2 : k ≠ ⟨j.val + 3, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [hk, ↓reduceDIte, Matrix.zero_apply, mul_zero, sub_zero, hk2, ↓reduceIte]
          by_cases hkj : k = ⟨j.val, by omega⟩
          · have heq : (⟨j.val, hj⟩ : Fin 3) = ⟨k.val, hk⟩ :=
              Fin.ext (show j.val = k.val from (congrArg Fin.val hkj).symm)
            simp only [hkj, ↓reduceIte]; rw [heq, one_apply_eq, mul_one, star_star]
          · have hne : (⟨j.val, hj⟩ : Fin 3) ≠ ⟨k.val, hk⟩ := fun h ↦
              hkj (Fin.ext (show k.val = j.val from (congrArg (Fin.val : Fin 3 → ℕ) h).symm))
            simp [one_apply_ne hne, hkj]
        · have hk1 : k ≠ ⟨j.val, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [hk, ↓reduceDIte, Matrix.zero_apply, mul_zero, zero_sub, hk1, ↓reduceIte]
          by_cases hkj : k = ⟨j.val + 3, by omega⟩
          · have heq : (⟨j.val, hj⟩ : Fin 3) = ⟨k.val - 3, by omega⟩ :=
              Fin.ext (show j.val = k.val - 3 by
                have := congrArg Fin.val hkj; dsimp at this; omega)
            simp only [hkj, ↓reduceIte]; rw [heq, one_apply_eq, mul_one, star_neg, star_star]
          · have hne : (⟨j.val, hj⟩ : Fin 3) ≠ ⟨k.val - 3, by omega⟩ := fun h ↦
              hkj (Fin.ext (show k.val = j.val + 3 by
                have := congrArg (Fin.val : Fin 3 → ℕ) h; dsimp at this; omega))
            simp [one_apply_ne hne, hkj]
      simp only [hEcol, Fin.sum_univ_six]
      have hj3 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases hj3 with hj0 | hj0 | hj0 <;> simp [Fin.ext_iff, hj0] <;> ring
    · simp only [hj, ↓reduceDIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have h0 : Eᴴ k j = 0 := by simp [E, Matrix.conjTranspose_apply, embedTop36, hj]
        rw [h0, mul_zero]
  have hΦY (a : Fin 3) (j : Fin 6) :
      topHalf36 Y a j = Y ⟨a.val, by omega⟩ j := rfl
  constructor
  · intro h0
    have hrel : ∀ a b : Fin 3,
        v * Y ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = u * Y ⟨a.val, by omega⟩ ⟨b.val + 3, by omega⟩ :=
      fun a b ↦ sub_eq_zero.mp <| by
        have hij := congrFun (congrFun h0 ⟨a.val, by omega⟩) ⟨b.val, by omega⟩
        simp only [hYE_entry, b.isLt, ↓reduceDIte, Matrix.zero_apply] at hij; exact hij
    rcases huv with hu | hv
    · let M : Mat3 := fun a b ↦ u⁻¹ * Y ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
      refine ⟨M, ?_⟩
      ext a j; rw [hΦY]
      by_cases hj : j.val < 3
      · simp only [horizStack3, hj, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul]
        dsimp only [M]
        have hj' : (⟨j.val, by omega⟩ : Fin 6) = j := Fin.ext rfl
        rw [hj']; field_simp [hu]
      · simp only [horizStack3, hj, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul]
        dsimp only [M]
        have hr := hrel a ⟨j.val - 3, by omega⟩
        have hj' : (⟨j.val - 3 + 3, by omega⟩ : Fin 6) = j :=
          Fin.ext (show j.val - 3 + 3 = j.val by omega)
        rw [hj'] at hr
        field_simp [hu]; linear_combination -hr
    · let M : Mat3 := fun a b ↦ v⁻¹ * Y ⟨a.val, by omega⟩ ⟨b.val + 3, by omega⟩
      refine ⟨M, ?_⟩
      ext a j; rw [hΦY]
      by_cases hj : j.val < 3
      · simp only [horizStack3, hj, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul]
        dsimp only [M]
        have hr := hrel a ⟨j.val, hj⟩
        have hj' : (⟨j.val, by omega⟩ : Fin 6) = j := Fin.ext rfl
        rw [hj'] at hr
        field_simp [hv]; linear_combination hr
      · simp only [horizStack3, hj, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul]
        dsimp only [M]
        have hj' : (⟨j.val - 3 + 3, by omega⟩ : Fin 6) = j :=
          Fin.ext (show j.val - 3 + 3 = j.val by omega)
        rw [hj']; field_simp [hv]
  · rintro ⟨M, hM⟩
    ext i j; rw [hYE_entry]
    by_cases hj : j.val < 3
    · simp only [hj, ↓reduceDIte]
      by_cases hi : i.val < 3
      · have hL := congrFun (congrFun hM ⟨i.val, hi⟩) ⟨j.val, by omega⟩
        have hR := congrFun (congrFun hM ⟨i.val, hi⟩) ⟨j.val + 3, by omega⟩
        rw [hΦY] at hL hR
        simp only [horizStack3, hj, show ¬ (j.val + 3 < 3) by omega, ↓reduceDIte,
          Matrix.smul_apply, smul_eq_mul] at hL hR
        have hi' : (⟨i.val, by omega⟩ : Fin 6) = i := Fin.ext rfl
        have hj' : (⟨j.val + 3 - 3, by omega⟩ : Fin 3) = ⟨j.val, hj⟩ :=
          Fin.ext (show j.val + 3 - 3 = j.val by omega)
        rw [hi'] at hL hR; rw [hj'] at hR
        rw [hL, hR, Matrix.zero_apply]; ring
      · have hi' : i = ⟨(i.val - 3) + 3, by omega⟩ :=
          Fin.ext (show i.val = (i.val - 3) + 3 by omega)
        rw [hi', hbot ⟨i.val - 3, by omega⟩, hbot ⟨i.val - 3, by omega⟩, Matrix.zero_apply]; ring
    · simp [hj]

private theorem typeI_slice_grassmann (VP : Submodule ℂ Mat36) :
    let Vpair : ℂ → ℂ → Submodule ℂ Mat3 := fun u v ↦ VP.comap (horizStack3PairLin u v)
    Module.finrank ℂ (Vpair 1 1) + Module.finrank ℂ (Vpair 1 0) +
      Module.finrank ℂ (Vpair 0 1) ≤
      Module.finrank ℂ VP + Module.finrank ℂ (Vpair 1 0 ⊓ Vpair 0 1 : Submodule ℂ Mat3) := by
  intro Vpair
  let W₁₀ : Submodule ℂ Mat36 := (Vpair 1 0).map (horizStack3PairLin 1 0)
  let W₀₁ : Submodule ℂ Mat36 := (Vpair 0 1).map (horizStack3PairLin 0 1)
  let W₁ : Submodule ℂ Mat36 := (Vpair 1 1).map (horizStack3PairLin 1 1)
  have hW₁₀_dim : Module.finrank ℂ W₁₀ = Module.finrank ℂ (Vpair 1 0) := by
    rw [show W₁₀ = LinearMap.range ((horizStack3PairLin 1 0).domRestrict (Vpair 1 0)) by
      ext Y; simp [W₁₀], LinearMap.finrank_range_of_inj
      (fun a b h ↦ Subtype.ext (horizStack3PairLin_inj (Or.inl one_ne_zero) h))]
  have hW₀₁_dim : Module.finrank ℂ W₀₁ = Module.finrank ℂ (Vpair 0 1) := by
    rw [show W₀₁ = LinearMap.range ((horizStack3PairLin 0 1).domRestrict (Vpair 0 1)) by
      ext Y; simp [W₀₁], LinearMap.finrank_range_of_inj
      (fun a b h ↦ Subtype.ext (horizStack3PairLin_inj (Or.inr one_ne_zero) h))]
  have hW₁_dim : Module.finrank ℂ W₁ = Module.finrank ℂ (Vpair 1 1) := by
    rw [show W₁ = LinearMap.range ((horizStack3PairLin 1 1).domRestrict (Vpair 1 1)) by
      ext Y; simp [W₁], LinearMap.finrank_range_of_inj
      (fun a b h ↦ Subtype.ext (horizStack3PairLin_inj (Or.inl one_ne_zero) h))]
  have hdisj0 : W₁₀ ⊓ W₀₁ = ⊥ := by
    rw [eq_bot_iff]; rintro Y ⟨⟨A, _, rfl⟩, ⟨B, _, hAB⟩⟩; rw [Submodule.mem_bot]
    have hA : A = 0 := Matrix.ext fun i j ↦ by
      have h1 := congrFun (congrFun hAB i) ⟨j.val, by omega⟩
      simpa [horizStack3PairLin, horizStack3, j.isLt] using h1.symm
    rw [hA, map_zero]
  have hleVP : W₁ ⊔ (W₁₀ ⊔ W₀₁) ≤ VP := sup_le
    (by rintro _ ⟨M, hM, rfl⟩; exact hM)
    (sup_le (by rintro _ ⟨M, hM, rfl⟩; exact hM) (by rintro _ ⟨M, hM, rfl⟩; exact hM))
  have hinter_eq : W₁ ⊓ (W₁₀ ⊔ W₀₁) =
      (Vpair 1 0 ⊓ Vpair 0 1 : Submodule ℂ Mat3).map (horizStack3PairLin 1 1) := by
    ext Y; constructor
    · rintro ⟨⟨M, _, rfl⟩, hsup⟩
      rcases Submodule.mem_sup.mp hsup with ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, hEq⟩
      have hMA : M = A := Matrix.ext fun i j ↦ by
        have h1 := congrFun (congrFun hEq i) ⟨j.val, by omega⟩
        simpa [horizStack3PairLin, horizStack3, j.isLt] using h1.symm
      have hMB : M = B := Matrix.ext fun i j ↦ by
        have h1 := congrFun (congrFun hEq i) ⟨j.val + 3, by omega⟩
        simpa [horizStack3PairLin, horizStack3, show ¬ (j.val + 3 < 3) by omega] using h1.symm
      exact ⟨M, ⟨hMA ▸ hA, hMB ▸ hB⟩, rfl⟩
    · rintro ⟨M, ⟨hM10, hM01⟩, rfl⟩
      have hsum : horizStack3PairLin 1 1 M =
          horizStack3PairLin 1 0 M + horizStack3PairLin 0 1 M := by
        ext i j; by_cases h : j.val < 3 <;> simp [horizStack3PairLin, horizStack3, h]
      refine ⟨⟨M, ?_, rfl⟩, Submodule.mem_sup.mpr
        ⟨_, ⟨M, hM10, rfl⟩, _, ⟨M, hM01, rfl⟩, hsum.symm⟩⟩
      change horizStack3PairLin 1 1 M ∈ VP
      rw [hsum]; exact VP.add_mem hM10 hM01
  have hinter_dim : Module.finrank ℂ (W₁ ⊓ (W₁₀ ⊔ W₀₁) : Submodule ℂ Mat36) =
      Module.finrank ℂ (Vpair 1 0 ⊓ Vpair 0 1 : Submodule ℂ Mat3) := by
    rw [hinter_eq,
      show (Vpair 1 0 ⊓ Vpair 0 1 : Submodule ℂ Mat3).map (horizStack3PairLin 1 1) =
        LinearMap.range ((horizStack3PairLin 1 1).domRestrict (Vpair 1 0 ⊓ Vpair 0 1)) by
          ext Y; simp,
      LinearMap.finrank_range_of_inj
        (fun a b h ↦ Subtype.ext (horizStack3PairLin_inj (Or.inl one_ne_zero) h))]
  have hgr1 := Submodule.finrank_sup_add_finrank_inf_eq W₁₀ W₀₁
  rw [hdisj0, finrank_bot, add_zero] at hgr1
  have hgr2 := Submodule.finrank_sup_add_finrank_inf_eq W₁ (W₁₀ ⊔ W₀₁)
  have hle := Submodule.finrank_mono hleVP
  omega

/-- **Type I pencil slice identification, rank-\(1\) avoidance, and Grassmann core.** In any
adapted Type I coordinate system \((U_{\mathrm{out}}, S_{\mathrm{in}})\), the compressed dual
space \(V_{P'} \le M_{3 \times 6}(\mathbb{C})\) has dimension matching
\(V \cap \operatorname{ran}(Z \mapsto (1 - Q') Z)\), every slice
\(V(u, v) = \{M \in M_3(\mathbb{C}) : (u M \mid v M) \in V_{P'}\}\) (\((u, v) \neq (0, 0)\))
avoids rank \(1\) and has dimension matching
\(V \cap \operatorname{ran}(Z \mapsto (1 - Q') Z P_{\bar v C_1 - \bar u C_2})\), and
\(\dim_{\mathbb{C}} V(1, 1) + \dim_{\mathbb{C}} V(1, 0) + \dim_{\mathbb{C}} V(0, 1) \le
\dim_{\mathbb{C}} V_{P'} + \dim_{\mathbb{C}}(V(1, 0) \cap V(0, 1))\). -/
theorem typeIPencil_slice_finrank_and_grassmann {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {Q' C₁ C₂ Uout Sin : Mat6}
    (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q')
    (hUunit : IsUnit Uout) (hSunit : IsUnit Sin)
    (hC₁_nf : Uout⁻¹ * C₁ * Sin = embedTop36 (horizStack3 1 0))
    (hC₂_nf : Uout⁻¹ * C₂ * Sin = embedTop36 (horizStack3 0 1))
    (hUbot : ∀ a : Fin 3, Q' *ᵥ Uout.col ⟨a.val + 3, by omega⟩ = Uout.col ⟨a.val + 3, by omega⟩) :
    let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
    let Φ : Mat6 →ₗ[ℂ] Mat36 :=
      topHalf36Lin.comp ((LinearMap.mulLeft ℂ Uoutᴴ).comp (LinearMap.mulRight ℂ (Sin⁻¹)ᴴ))
    let VP : Submodule ℂ Mat36 := (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')).map Φ
    let Vpair : ℂ → ℂ → Submodule ℂ Mat3 := fun u v ↦ VP.comap (horizStack3PairLin u v)
    Module.finrank ℂ VP =
      Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ (1 - Q')) :
        Submodule ℂ Mat6) ∧
    (∀ u v : ℂ, u ≠ 0 ∨ v ≠ 0 → ∀ PC : Mat6, PCᴴ = PC → PC * PC = PC →
      LinearMap.range PC.mulVecLin = LinearMap.ker (star v • C₁ - star u • C₂).mulVecLin →
      Module.finrank ℂ (Vpair u v) =
        Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul (1 - Q') PC) :
          Submodule ℂ Mat6)) ∧
    (∀ u v : ℂ, u ≠ 0 ∨ v ≠ 0 → ∀ M ∈ Vpair u v, M ≠ 0 → 2 ≤ M.rank) ∧
    Module.finrank ℂ (Vpair 1 1) + Module.finrank ℂ (Vpair 1 0) + Module.finrank ℂ (Vpair 0 1) ≤
      Module.finrank ℂ VP + Module.finrank ℂ (Vpair 1 0 ⊓ Vpair 0 1 : Submodule ℂ Mat3) := by
  intro V Φ VP Vpair
  have hUdet : IsUnit Uout.det := (Matrix.isUnit_iff_isUnit_det Uout).mp hUunit
  have hSdet : IsUnit Sin.det := (Matrix.isUnit_iff_isUnit_det Sin).mp hSunit
  have hUhd : IsUnit Uoutᴴ := hUunit.star
  have hSihd : IsUnit (Sin⁻¹)ᴴ := (Matrix.isUnit_nonsing_inv_iff.mpr hSunit).star
  have hΦ_rank : ∀ X : Mat6, Q' * X = 0 → (Φ X).rank = X.rank := fun X hQ'X ↦ by
    change (topHalf36 (Uoutᴴ * (X * (Sin⁻¹)ᴴ))).rank = X.rank
    rw [← Matrix.mul_assoc,
      rank_topHalf36_of_bot_eq_zero (bot_zero_of_typeI_coord hQ'h hUbot hQ'X),
      rank_mul_of_isUnit hUhd hSihd]
  have hΦ_inj : ∀ X₁ X₂ : Mat6, Q' * X₁ = 0 → Q' * X₂ = 0 → Φ X₁ = Φ X₂ → X₁ = X₂ := by
    intro X₁ X₂ h1 h2 hEq
    have hdiff : Q' * (X₁ - X₂) = 0 := by rw [mul_sub, h1, h2, sub_self]
    have h0 : (X₁ - X₂).rank = 0 := by
      rw [← hΦ_rank (X₁ - X₂) hdiff, map_sub, hEq, sub_self, rank_zero]
    by_contra hne
    have := one_le_rank_of_ne_zero (sub_ne_zero.mpr hne); omega
  have hker_eq_ran : LinearMap.ker (LinearMap.mulLeft ℂ Q') =
      LinearMap.range (LinearMap.mulLeft ℂ (1 - Q')) := by
    ext X; simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.mulLeft_apply]; constructor
    · intro h; exact ⟨X, by simp [sub_mul, h]⟩
    · rintro ⟨Y, rfl⟩
      rw [← Matrix.mul_assoc, mul_sub, mul_one, hQ'idem, sub_self, zero_mul]
  have hVP_dim : Module.finrank ℂ VP =
      Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ (1 - Q')) :
        Submodule ℂ Mat6) := by
    rw [← hker_eq_ran]
    have hinj : Function.Injective (Φ.domRestrict (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q'))) :=
      (injective_iff_map_eq_zero _).mpr fun ⟨X, hX⟩ h0 ↦ Subtype.ext <|
        hΦ_inj X 0 hX.2 (mul_zero Q') (by simpa using h0)
    rw [show VP = LinearMap.range (Φ.domRestrict (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q'))) by
      ext Y; simp [VP], LinearMap.finrank_range_of_inj hinj]
  have hC₁_fac : C₁ = Uout * embedTop36 (horizStack3 1 0) * Sin⁻¹ := by
    calc C₁ = (Uout * Uout⁻¹) * C₁ * (Sin * Sin⁻¹) := by
          rw [Matrix.mul_nonsing_inv Uout hUdet, Matrix.mul_nonsing_inv Sin hSdet,
            Matrix.one_mul, Matrix.mul_one]
      _ = Uout * (Uout⁻¹ * C₁ * Sin) * Sin⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Uout * embedTop36 (horizStack3 1 0) * Sin⁻¹ := by rw [hC₁_nf]
  have hC₂_fac : C₂ = Uout * embedTop36 (horizStack3 0 1) * Sin⁻¹ := by
    calc C₂ = (Uout * Uout⁻¹) * C₂ * (Sin * Sin⁻¹) := by
          rw [Matrix.mul_nonsing_inv Uout hUdet, Matrix.mul_nonsing_inv Sin hSdet,
            Matrix.one_mul, Matrix.mul_one]
      _ = Uout * (Uout⁻¹ * C₂ * Sin) * Sin⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Uout * embedTop36 (horizStack3 0 1) * Sin⁻¹ := by rw [hC₂_nf]
  have hmul_zero_iff : ∀ (X E : Mat6), Q' * X = 0 →
      (X * (Uout * E * Sin⁻¹)ᴴ = 0 ↔ (Uoutᴴ * X * (Sin⁻¹)ᴴ) * Eᴴ = 0) := fun X E _ ↦ by
    have hUhdet : IsUnit (Uoutᴴ).det := (Matrix.isUnit_iff_isUnit_det Uoutᴴ).mp hUhd
    have hEq : Uoutᴴ * (X * (Uout * E * Sin⁻¹)ᴴ) =
        ((Uoutᴴ * X * (Sin⁻¹)ᴴ) * Eᴴ) * Uoutᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    constructor
    · intro h0
      have h1 : ((Uoutᴴ * X * (Sin⁻¹)ᴴ) * Eᴴ) * Uoutᴴ = 0 := by rw [← hEq, h0, mul_zero]
      have h2 := congrArg (· * (Uoutᴴ)⁻¹) h1
      simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv Uoutᴴ hUhdet] using h2
    · intro h0
      have h1 : Uoutᴴ * (X * (Uout * E * Sin⁻¹)ᴴ) = 0 := by rw [hEq, h0, zero_mul]
      have h2 := congrArg ((Uoutᴴ)⁻¹ * ·) h1
      simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Uoutᴴ hUhdet] using h2
  have hXCh_iff : ∀ (C PC : Mat6), PCᴴ = PC → PC * PC = PC →
      LinearMap.range PC.mulVecLin = LinearMap.ker C.mulVecLin →
      ∀ X : Mat6, Q' * X = 0 →
        (X * Cᴴ = 0 ↔ X ∈ LinearMap.range (rectTwoSidedMul (1 - Q') PC)) := by
    intro C PC hPCh hPCidem hPCrange X hQ'X
    have hCPC : C * PC = 0 := Matrix.ext fun i j ↦ by
      have hcol : PC.col j ∈ LinearMap.ker C.mulVecLin :=
        hPCrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
      have h1 : (C * PC) i j = (C *ᵥ PC.col j) i := by
        simp only [Matrix.mul_apply, mulVec, dotProduct, col_apply]
      rw [h1, show C *ᵥ PC.col j = 0 from hcol]; rfl
    have hPCCh : PC * Cᴴ = 0 := by
      simpa [conjTranspose_mul, hPCh] using congrArg conjTranspose hCPC
    constructor
    · intro hXCh
      have hPCXh : PC * Xᴴ = Xᴴ := proj_mul_eq_self_of_col_mem_range hPCidem fun j ↦ by
        rw [hPCrange]; change C *ᵥ (Xᴴ).col j = 0
        rw [← col_mul_eq_mulVec_col,
          show C * Xᴴ = 0 by simpa [conjTranspose_mul] using congrArg conjTranspose hXCh]; rfl
      have hXPC : X * PC = X := by
        simpa [conjTranspose_mul, hPCh] using congrArg conjTranspose hPCXh
      exact ⟨X, by change (1 - Q') * X * PC = X; rw [sub_mul, one_mul, hQ'X, sub_zero, hXPC]⟩
    · rintro ⟨Z, rfl⟩
      change (1 - Q') * Z * PC * Cᴴ = 0; rw [Matrix.mul_assoc, hPCCh, mul_zero]
  have hVpair_dim : ∀ u v : ℂ, u ≠ 0 ∨ v ≠ 0 → ∀ PC : Mat6, PCᴴ = PC → PC * PC = PC →
      LinearMap.range PC.mulVecLin = LinearMap.ker (star v • C₁ - star u • C₂).mulVecLin →
      Module.finrank ℂ (Vpair u v) =
        Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul (1 - Q') PC) :
          Submodule ℂ Mat6) := by
    intro u v huv PC hPCh hPCidem hPCrange
    let E : Mat6 := star v • embedTop36 (horizStack3 1 0) - star u • embedTop36 (horizStack3 0 1)
    have hCuv : star v • C₁ - star u • C₂ = Uout * E * Sin⁻¹ := by
      rw [hC₁_fac, hC₂_fac]; simp only [E, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    have hYE (X : Mat6) (hQ'X : Q' * X = 0) :
        (Uoutᴴ * X * (Sin⁻¹)ᴴ) * Eᴴ = 0 ↔
          ∃ M : Mat3, Φ X = horizStack3 (u • M) (v • M) := by
      simpa only [show Φ X = topHalf36 (Uoutᴴ * X * (Sin⁻¹)ᴴ) by
        change topHalf36 (Uoutᴴ * (X * (Sin⁻¹)ᴴ)) = _; rw [Matrix.mul_assoc]]
        using (typeI_coordinate_annihilation_iff (Sin := Sin) hQ'h hUbot hQ'X huv)
    have hmap_eq : (V ⊓ LinearMap.range (rectTwoSidedMul (1 - Q') PC) : Submodule ℂ Mat6).map Φ =
        (Vpair u v).map (horizStack3PairLin u v) := by
      ext Z; constructor
      · rintro ⟨X, ⟨hXV, hXran⟩, rfl⟩
        have hQ'X : Q' * X = 0 := by
          rcases hXran with ⟨W, rfl⟩
          change Q' * ((1 - Q') * W * PC) = 0
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_sub, mul_one, hQ'idem, sub_self,
            zero_mul, zero_mul]
        have hXCh : X * (star v • C₁ - star u • C₂)ᴴ = 0 :=
          (hXCh_iff _ PC hPCh hPCidem hPCrange X hQ'X).mpr hXran
        rw [hCuv] at hXCh
        obtain ⟨M, hM⟩ := (hYE X hQ'X).mp ((hmul_zero_iff X E hQ'X).mp hXCh)
        exact ⟨M, by change horizStack3 (u • M) (v • M) ∈ VP; exact ⟨X, ⟨hXV, hQ'X⟩, hM⟩, hM.symm⟩
      · rintro ⟨M, hMV, rfl⟩
        rcases hMV with ⟨X, ⟨hXV, hQ'X⟩, hΦX⟩
        have hXCh : X * (star v • C₁ - star u • C₂)ᴴ = 0 := by
          rw [hCuv]; exact (hmul_zero_iff X E hQ'X).mpr ((hYE X hQ'X).mpr ⟨M, hΦX⟩)
        exact ⟨X, ⟨hXV, (hXCh_iff _ PC hPCh hPCidem hPCrange X hQ'X).mp hXCh⟩, hΦX⟩
    have hinj1 : Function.Injective
        (Φ.domRestrict (V ⊓ LinearMap.range (rectTwoSidedMul (1 - Q') PC))) :=
      (injective_iff_map_eq_zero _).mpr fun ⟨X, hX⟩ h0 ↦ Subtype.ext <| by
        have hQ'X : Q' * X = 0 := by
          rcases hX.2 with ⟨W, rfl⟩
          change Q' * ((1 - Q') * W * PC) = 0
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_sub, mul_one, hQ'idem, sub_self,
            zero_mul, zero_mul]
        exact hΦ_inj X 0 hQ'X (mul_zero Q') (by simpa using h0)
    have hinj2 : Function.Injective ((horizStack3PairLin u v).domRestrict (Vpair u v)) :=
      fun a b h ↦ Subtype.ext (horizStack3PairLin_inj huv h)
    have h1 := LinearMap.finrank_range_of_inj hinj1
    have h2 := LinearMap.finrank_range_of_inj hinj2
    rw [show LinearMap.range (Φ.domRestrict (V ⊓ LinearMap.range (rectTwoSidedMul (1 - Q') PC))) =
      (V ⊓ LinearMap.range (rectTwoSidedMul (1 - Q') PC) : Submodule ℂ Mat6).map Φ by
        ext Y; simp] at h1
    rw [show LinearMap.range ((horizStack3PairLin u v).domRestrict (Vpair u v)) =
      (Vpair u v).map (horizStack3PairLin u v) by ext Y; simp] at h2
    rw [hmap_eq] at h1; omega
  have hVP_no1 : ∀ Y ∈ VP, Y ≠ 0 → 2 ≤ Y.rank := by
    rintro Y ⟨X, ⟨hXV, hQ'X⟩, rfl⟩ hne
    have hXne : X ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
    have hge2 := one_lt_rank_of_mem_orth_conjKrausSpan K hPI hXV hXne
    rw [hΦ_rank X hQ'X]; omega
  have hVpair_no1 : ∀ u v : ℂ, u ≠ 0 ∨ v ≠ 0 → ∀ M ∈ Vpair u v, M ≠ 0 → 2 ≤ M.rank := by
    intro u v huv M hM hMne
    have hYne : horizStack3 (u • M) (v • M) ≠ 0 := fun h0 ↦
      hMne (horizStack3PairLin_inj huv (by rw [map_zero]; exact h0))
    have h2 : 2 ≤ (horizStack3 (u • M) (v • M)).rank := hVP_no1 _ hM hYne
    rwa [rank_horizStack3_pair huv] at h2
  exact ⟨hVP_dim, hVpair_dim, hVpair_no1, typeI_slice_grassmann VP⟩

/-! ### Main Type I pencil slice invariants on both \(D = 6\) frontiers -/

/-- **Unconditional Type I pencil slice dimension and intersection invariant at
\(D = 6, r = 11, \dim W \ge 14\).** Without assuming \(C_0(E_K) > 0\) or trace preservation, for
any rank-\(3\) orthogonal projection \(Q'\), linearly independent \(C_1, C_2 \in
K_{Q'}^{\mathrm{left}}\) with \(\ker C_1 \cap \ker C_2 = \{0\}\), and any adapted Type I
coordinates \((U_{\mathrm{out}}, S_{\mathrm{in}})\), the compressed dual space \(V_{P'}\) has
dimension \(10\), every pencil slice \(V(s) = \{M \in M_3(\mathbb{C}) : (s M \mid M) \in V_{P'}\}\)
and \(V_{10} = \{M : (M \mid 0) \in V_{P'}\}\) has exact dimension \(4\) and avoids rank \(1\), and
\(\dim_{\mathbb{C}}(V_{10} \cap V_{01}) \ge 2\). -/
theorem finrank_typeIPencilSlice_eq_four_of_eq_six_of_fourteen_le_codim
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hW14 : 14 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {Q' C₁ C₂ Uout Sin : Mat6}
    (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hC₁ : C₁ ∈ wordSpan K 1) (hQ'C₁ : Q' * C₁ = 0)
    (hC₂ : C₂ ∈ wordSpan K 1) (hQ'C₂ : Q' * C₂ = 0)
    (hli : LinearIndependent ℂ ![C₁, C₂])
    (hUunit : IsUnit Uout) (hSunit : IsUnit Sin)
    (hC₁_nf : Uout⁻¹ * C₁ * Sin = embedTop36 (horizStack3 1 0))
    (hC₂_nf : Uout⁻¹ * C₂ * Sin = embedTop36 (horizStack3 0 1))
    (hUbot : ∀ a : Fin 3, Q' *ᵥ Uout.col ⟨a.val + 3, by omega⟩ = Uout.col ⟨a.val + 3, by omega⟩) :
    let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
    let Φ : Mat6 →ₗ[ℂ] Mat36 :=
      topHalf36Lin.comp ((LinearMap.mulLeft ℂ Uoutᴴ).comp (LinearMap.mulRight ℂ (Sin⁻¹)ᴴ))
    let VP : Submodule ℂ Mat36 := (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')).map Φ
    let Vs : ℂ → Submodule ℂ Mat3 := fun s ↦ VP.comap (horizStack3PairLin s 1)
    let V₁₀ : Submodule ℂ Mat3 := VP.comap (horizStack3PairLin 1 0)
    Module.finrank ℂ VP = 10 ∧
    (∀ s : ℂ, Module.finrank ℂ (Vs s) = 4 ∧ (∀ M ∈ Vs s, M ≠ 0 → 2 ≤ M.rank)) ∧
    (Module.finrank ℂ V₁₀ = 4 ∧ (∀ M ∈ V₁₀, M ≠ 0 → 2 ≤ M.rank)) ∧
    2 ≤ Module.finrank ℂ (V₁₀ ⊓ Vs 0 : Submodule ℂ Mat3) := by
  intro V Φ VP Vs V₁₀
  set P' : Mat6 := 1 - Q'
  have hP'h : P'ᴴ = P' := by simp [P', hQ'h]
  have hP'idem : P' * P' = P' := by simp [P', mul_sub, sub_mul, hQ'idem]
  have hP'3 : P'.rank = 3 := by rw [rank_one_sub_idem hQ'idem, hQ'3]
  have hr11 : krausRank K = 11 := by
    have hge := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
    have hlt : krausRank K < 12 := by
      by_contra h
      have := finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_twelve_le_krausRank
        K hPI (by omega)
      omega
    omega
  obtain ⟨hVP_dim, hVpair_dim, hVpair_no1, hgrass⟩ :=
    typeIPencil_slice_finrank_and_grassmann K hPI hQ'h hQ'idem hUunit hSunit
      hC₁_nf hC₂_nf hUbot
  have hslice_eq4 : ∀ u v : ℂ, u ≠ 0 ∨ v ≠ 0 →
      Module.finrank ℂ (VP.comap (horizStack3PairLin u v)) = 4 ∧
      Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) = 3 := by
    intro u v huv
    let C : Mat6 := star v • C₁ - star u • C₂
    have hC : C ∈ wordSpan K 1 :=
      (wordSpan K 1).sub_mem ((wordSpan K 1).smul_mem _ hC₁) ((wordSpan K 1).smul_mem _ hC₂)
    have hQ'C : Q' * C = 0 := by
      simp only [C, mul_sub, mul_smul_comm, hQ'C₁, hQ'C₂, smul_zero, sub_self]
    have hCne : C ≠ 0 := fun h0 ↦ by
      have hc := Fintype.linearIndependent_iff.mp hli ![star v, -star u]
        (by simpa [C, Fin.sum_univ_two, sub_eq_add_neg] using h0)
      rcases huv with hu | hv
      · exact hu (star_eq_zero.mp (neg_eq_zero.mp (hc 1)))
      · exact hv (star_eq_zero.mp (hc 0))
    obtain ⟨PC, hPCh, hPCidem, _, hPCrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.ker C.mulVecLin)
    obtain ⟨hC3, hCrange, ⟨ZC, hZCW, hZC3, hCZC⟩, _, _, _, _, _, _, hKP'3, _, _⟩ :=
      exactStruct_of_mem_leftKernel_of_eq_six_of_fourteen_le_codim K hPI hW14
        hQ'h hQ'idem hQ'3 hC hQ'C hCne hPCh hPCidem hPCrange
    have hPC3 : PC.rank = 3 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      rw [Matrix.finrank_range_mulVecLin] at hrn
      rw [← Matrix.finrank_range_mulVecLin, hPCrange]
      omega
    obtain ⟨P₂, hP₂h, hP₂idem, _, hP₂range⟩ :=
      exists_orthProj_onto_submodule (LinearMap.range ZCᴴ.mulVecLin)
    obtain ⟨_, hS₁₁5, _, _, _, _, _, _⟩ :=
      s0_block_filtration_exact_of_eq_six_of_fourteen_le_codim K hPI hW14
        hZCW hZC3 hC hCne hCZC hPCh hPCidem hPCrange hP₂h hP₂idem hP₂range
        hP'h hP'idem hCrange.symm
    have hsum9 := finrank_orth_inf_range_rectTwoSidedMul_eq K hP'h hP'3 hPCh hPC3
    have hdim := hVpair_dim u v huv PC hPCh hPCidem hPCrange
    change Module.finrank ℂ (VP.comap (horizStack3PairLin u v)) =
      Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) at hdim
    change Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) +
      Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) = 9 at hsum9
    change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) = 5 at hS₁₁5
    exact ⟨by omega, hKP'3⟩
  have hVP10 : Module.finrank ℂ VP = 10 := by
    have hKP'3 := (hslice_eq4 1 0 (Or.inl one_ne_zero)).2
    have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem
      (rfl : LinearMap.range P'.mulVecLin = LinearMap.range P'.mulVecLin)
    change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) +
      krausRank K = P'.rank * 6 +
      Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') :
        Submodule ℂ Mat6) at hident
    change Module.finrank ℂ VP =
      Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ P') :
        Submodule ℂ Mat6) at hVP_dim
    rw [hP'3, hr11, hKP'3] at hident; omega
  have hVs_4 : ∀ s : ℂ, Module.finrank ℂ (Vs s) = 4 :=
    fun s ↦ (hslice_eq4 s 1 (Or.inr one_ne_zero)).1
  have hV₁₀_4 : Module.finrank ℂ V₁₀ = 4 := (hslice_eq4 1 0 (Or.inl one_ne_zero)).1
  change Module.finrank ℂ (Vs 1) + Module.finrank ℂ V₁₀ + Module.finrank ℂ (Vs 0) ≤
    Module.finrank ℂ VP + Module.finrank ℂ (V₁₀ ⊓ Vs 0 : Submodule ℂ Mat3) at hgrass
  rw [hVs_4 1, hVs_4 0, hV₁₀_4, hVP10] at hgrass
  exact ⟨hVP10, fun s ↦ ⟨hVs_4 s, hVpair_no1 s 1 (Or.inr one_ne_zero)⟩,
    ⟨hV₁₀_4, hVpair_no1 1 0 (Or.inl one_ne_zero)⟩, by omega⟩

/-- **Type I pencil slice dimension and intersection invariant at
\(D = 6, r \ge 12, C_0(E_K) > 0\).** Without assuming trace preservation, for any rank-\(3\)
orthogonal projection \(Q'\), linearly independent \(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) with
\(\ker C_1 \cap \ker C_2 = \{0\}\), and any adapted Type I coordinates
\((U_{\mathrm{out}}, S_{\mathrm{in}})\), the compressed dual space \(V_{P'}\) has dimension
\(6 + d_-\) (with \(d_- = \dim_{\mathbb{C}} K_{1 - Q'}^{\mathrm{left}}\)), every pencil slice
\(V(s)\) and \(V_{10}\) avoids rank \(1\) and obeys \(3 \le \dim_{\mathbb{C}} V(s) \le 4\), and
\(d_- = 2\) forces \(\dim_{\mathbb{C}}(V_{10} \cap V_{01}) \ge 1\). -/
theorem finrank_typeIPencilSlice_ge_three_of_eq_six_of_twelve_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {Q' C₁ C₂ Uout Sin : Mat6}
    (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hC₁ : C₁ ∈ wordSpan K 1) (hQ'C₁ : Q' * C₁ = 0)
    (hC₂ : C₂ ∈ wordSpan K 1) (hQ'C₂ : Q' * C₂ = 0)
    (hli : LinearIndependent ℂ ![C₁, C₂])
    (hUunit : IsUnit Uout) (hSunit : IsUnit Sin)
    (hC₁_nf : Uout⁻¹ * C₁ * Sin = embedTop36 (horizStack3 1 0))
    (hC₂_nf : Uout⁻¹ * C₂ * Sin = embedTop36 (horizStack3 0 1))
    (hUbot : ∀ a : Fin 3, Q' *ᵥ Uout.col ⟨a.val + 3, by omega⟩ = Uout.col ⟨a.val + 3, by omega⟩) :
    let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
    let Φ : Mat6 →ₗ[ℂ] Mat36 :=
      topHalf36Lin.comp ((LinearMap.mulLeft ℂ Uoutᴴ).comp (LinearMap.mulRight ℂ (Sin⁻¹)ᴴ))
    let VP : Submodule ℂ Mat36 := (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')).map Φ
    let Vs : ℂ → Submodule ℂ Mat3 := fun s ↦ VP.comap (horizStack3PairLin s 1)
    let V₁₀ : Submodule ℂ Mat3 := VP.comap (horizStack3PairLin 1 0)
    let dMinus := Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - Q')) : Submodule ℂ Mat6)
    Module.finrank ℂ VP = 6 + dMinus ∧
    (∀ s : ℂ, 3 ≤ Module.finrank ℂ (Vs s) ∧ Module.finrank ℂ (Vs s) ≤ 4 ∧
      (∀ M ∈ Vs s, M ≠ 0 → 2 ≤ M.rank)) ∧
    (3 ≤ Module.finrank ℂ V₁₀ ∧ Module.finrank ℂ V₁₀ ≤ 4 ∧
      (∀ M ∈ V₁₀, M ≠ 0 → 2 ≤ M.rank)) ∧
    (dMinus = 2 → 1 ≤ Module.finrank ℂ (V₁₀ ⊓ Vs 0 : Submodule ℂ Mat3)) := by
  intro V Φ VP Vs V₁₀ dMinus
  set P' : Mat6 := 1 - Q'
  have hP'h : P'ᴴ = P' := by simp [P', hQ'h]
  have hP'idem : P' * P' = P' := by simp [P', mul_sub, sub_mul, hQ'idem]
  have hP'3 : P'.rank = 3 := by rw [rank_one_sub_idem hQ'idem, hQ'3]
  have hr12 : krausRank K = 12 := by
    by_contra h
    exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_krausRank K hPI
      (by omega) hcap
  obtain ⟨hVP_dim, hVpair_dim, hVpair_no1, hgrass⟩ :=
    typeIPencil_slice_finrank_and_grassmann K hPI hQ'h hQ'idem hUunit hSunit
      hC₁_nf hC₂_nf hUbot
  have hVP_eq : Module.finrank ℂ VP = 6 + dMinus := by
    have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem
      (rfl : LinearMap.range P'.mulVecLin = LinearMap.range P'.mulVecLin)
    change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) +
      krausRank K = P'.rank * 6 + dMinus at hident
    change Module.finrank ℂ VP =
      Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ P') :
        Submodule ℂ Mat6) at hVP_dim
    rw [hP'3, hr12] at hident; omega
  have hslice_bounds : ∀ u v : ℂ, u ≠ 0 ∨ v ≠ 0 →
      3 ≤ Module.finrank ℂ (VP.comap (horizStack3PairLin u v)) ∧
      Module.finrank ℂ (VP.comap (horizStack3PairLin u v)) ≤ 4 := by
    intro u v huv
    let C : Mat6 := star v • C₁ - star u • C₂
    have hC : C ∈ wordSpan K 1 :=
      (wordSpan K 1).sub_mem ((wordSpan K 1).smul_mem _ hC₁) ((wordSpan K 1).smul_mem _ hC₂)
    have hQ'C : Q' * C = 0 := by
      simp only [C, mul_sub, mul_smul_comm, hQ'C₁, hQ'C₂, smul_zero, sub_self]
    have hCne : C ≠ 0 := fun h0 ↦ by
      have hc := Fintype.linearIndependent_iff.mp hli ![star v, -star u]
        (by simpa [C, Fin.sum_univ_two, sub_eq_add_neg] using h0)
      rcases huv with hu | hv
      · exact hu (star_eq_zero.mp (neg_eq_zero.mp (hc 1)))
      · exact hv (star_eq_zero.mp (hc 0))
    obtain ⟨PC, hPCh, hPCidem, _, hPCrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.ker C.mulVecLin)
    obtain ⟨hC3, hCrange, ⟨ZC, hZCW, hZC3, hCZC⟩, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      exactStruct_of_mem_leftKernel_of_succShot_eq_six_of_twelve_le_krausRank K hPI hr hcap
        hQ'h hQ'idem hQ'3 hC hQ'C hCne hPCh hPCidem hPCrange
    have hPC3 : PC.rank = 3 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      rw [Matrix.finrank_range_mulVecLin] at hrn
      rw [← Matrix.finrank_range_mulVecLin, hPCrange]
      omega
    obtain ⟨_, hS₁₁le6, _, _, _, _, _, _, _, _, _, _⟩ :=
      finrank_zeroDiagBlock_bounds_of_succShot_eq_six_of_twelve_le_krausRank K hPI hr hcap
        hZCW hZC3 hC hCne hCZC hPCh hPCidem hPCrange hP'h hP'idem hCrange.symm
    have hsum9 := finrank_orth_inf_range_rectTwoSidedMul_eq K hP'h hP'3 hPCh hPC3
    have hle4 : Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) :
        Submodule ℂ Mat6) ≤ 4 := by
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P') (B := PC) (t := 1)
        (U := V ⊓ LinearMap.range (rectTwoSidedMul P' PC)) (fun _ hX ↦ hX.2)
        (fun X hX hne ↦ one_lt_rank_of_mem_orth_conjKrausSpan K hPI hX.1 hne)
      rw [hP'3, hPC3] at h; omega
    have hdim := hVpair_dim u v huv PC hPCh hPCidem hPCrange
    change Module.finrank ℂ (VP.comap (horizStack3PairLin u v)) =
      Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) at hdim
    change Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) +
      Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) = 9 at hsum9
    exact ⟨by omega, by omega⟩
  have hVs_b : ∀ s : ℂ, 3 ≤ Module.finrank ℂ (Vs s) ∧ Module.finrank ℂ (Vs s) ≤ 4 :=
    fun s ↦ hslice_bounds s 1 (Or.inr one_ne_zero)
  have hV₁₀_b : 3 ≤ Module.finrank ℂ V₁₀ ∧ Module.finrank ℂ V₁₀ ≤ 4 :=
    hslice_bounds 1 0 (Or.inl one_ne_zero)
  change Module.finrank ℂ (Vs 1) + Module.finrank ℂ V₁₀ + Module.finrank ℂ (Vs 0) ≤
    Module.finrank ℂ VP + Module.finrank ℂ (V₁₀ ⊓ Vs 0 : Submodule ℂ Mat3) at hgrass
  have h1 := (hVs_b 1).1
  have h0 := (hVs_b 0).1
  exact ⟨hVP_eq, fun s ↦ ⟨(hVs_b s).1, (hVs_b s).2, hVpair_no1 s 1 (Or.inr one_ne_zero)⟩,
    ⟨hV₁₀_b.1, hV₁₀_b.2, hVpair_no1 1 0 (Or.inl one_ne_zero)⟩, fun hd2 ↦ by omega⟩

end Kraus

end
