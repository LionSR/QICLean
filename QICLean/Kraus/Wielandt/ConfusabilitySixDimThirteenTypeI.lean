/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityTypeIPencilCoords
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityGramCompression

/-!
# Pure \(M_{3 \times 6}(\mathbb{C})\) Type I pencil obstructions for \(9\)-dimensional spaces

Closes both subcases of a \(9\)-dimensional rank-\(1\)-avoiding subspace
\(V_{P'} \le M_{3 \times 6}(\mathbb{C})\) whose Type I slices
\(V(u, v) = \{M \in M_3(\mathbb{C}) : (u M \mid v M) \in V_{P'}\}\) all have dimension \(4\)
for \((u, v) \neq (0, 0)\):

1. **Subcase A (\(\dim I = 3\),
   `Kraus.not_typeI_nine_dim_slices_eq_four_of_inter_eq_three`):** when
   \(I = V(1, 0) \cap V(0, 1)\) has dimension \(3\) with \(V(1, 0) = I \oplus \mathbb{C} A\) and
   \(V(0, 1) = I \oplus \mathbb{C} B\), comparing complements of \(I\) in \(V(1, 1)\) and
   \(V(2, 1)\) produces a complement generator \((\alpha B \mid \beta A) \in V_{P'}\)
   (\(\alpha, \beta \neq 0\)). The \(5\)-dimensional subspace
   \(I \oplus \mathbb{C} A \oplus \mathbb{C} B \le M_3(\mathbb{C})\) contains a rank-\(1\)
   matrix \(R = M_I + c_1 A + c_2 B\) (\(c_1, c_2 \neq 0\)), and \(s = \alpha c_1 / (\beta c_2)\)
   places \((s R \mid R) \in V_{P'}\), contradicting rank-\(1\) avoidance.
2. **Subcase B (\(\dim I = 4\),
   `Kraus.not_typeI_nine_dim_slices_eq_four_of_inter_eq_four_dagClosed`):** when \(V_{P'}\) is
   realized by a \(\dagger\)-closed subspace \(W \le M_6(\mathbb{C})\) under adapted Type I
   operators \((C_1, C_2)\), left multiplication by \(G_{11}^{-1}\) (where
   \(G_{11} = \mathrm{topLeft}_{3 \times 3}(U_{\mathrm{out}}^\dagger U_{\mathrm{out}}) > 0\))
   transforms \(V_{P'}\) into \(\widehat{V} = (\widehat{I} \mid 0) \oplus (0 \mid \widehat{I})
   \oplus \mathbb{C}(X \mid Y)\). Adjoint closure of \(\tilde{W} = S_{\mathrm{in}}^{-1} W
   (S_{\mathrm{in}}^{-1})^\dagger\) forces the left projection
   \(L = \widehat{I} \oplus \mathbb{C} X\) to be \(\dagger\)-closed and to contain \(Y^\dagger\),
   hence \(Y \in L\), giving \((X \mid \alpha X) \in \widehat{V}\) (\(\alpha \neq 0\)) and a
   \(5\)-dimensional rank-\(1\)-avoiding slice \(L \le M_3(\mathbb{C})\), contradiction.
3. **Combined Type I nine-dimensional obstruction
   (`Kraus.not_typeI_nine_dim_slices_eq_four_of_dagClosed`):** combines the Grassmann inequality
   \(3 \le \dim I \le 4\) with Subcases A and B.

**Scope restriction (general dimension \(D \ge 6\)):** supplies the pure \(M_{3 \times 6}
(\mathbb{C})\) Type I pencil obstruction closing \(d_- = 2\) on the \(D = 6, \dim W = 13\)
frontier; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.not_typeI_nine_dim_slices_eq_four_of_inter_eq_three`
* `Kraus.not_typeI_nine_dim_slices_eq_four_of_inter_eq_four_dagClosed`
* `Kraus.not_typeI_nine_dim_slices_eq_four_of_dagClosed`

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

/-! ### Auxiliary block-extraction, span-extension, and Gram-invertibility lemmas -/

private def leftBlock3 (Z : Mat36) : Mat3 := fun i j ↦ Z i ⟨j.val, by omega⟩
private def rightBlock3 (Z : Mat36) : Mat3 := fun i j ↦ Z i ⟨j.val + 3, by omega⟩
private def botHalf36 (X : Mat6) : Mat36 := fun i j ↦ X ⟨i.val + 3, by omega⟩ j
private def topLeft3 (X : Mat6) : Mat3 := fun i j ↦ X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

private lemma horizStack3_left_right (Z : Mat36) :
    horizStack3 (leftBlock3 Z) (rightBlock3 Z) = Z := by
  ext i j; by_cases hj : j.val < 3
  · simp [horizStack3, leftBlock3, hj]
  · simp only [horizStack3, rightBlock3, hj, ↓reduceDIte]
    congr 1; exact Fin.ext (show j.val - 3 + 3 = j.val by omega)

private lemma horizStack3_add (A₁ B₁ A₂ B₂ : Mat3) :
    horizStack3 A₁ B₁ + horizStack3 A₂ B₂ = horizStack3 (A₁ + A₂) (B₁ + B₂) := by
  ext i j; by_cases hj : j.val < 3 <;> simp [horizStack3, hj]

private lemma horizStack3_sub (A₁ B₁ A₂ B₂ : Mat3) :
    horizStack3 A₁ B₁ - horizStack3 A₂ B₂ = horizStack3 (A₁ - A₂) (B₁ - B₂) := by
  ext i j; by_cases hj : j.val < 3 <;> simp [horizStack3, hj]

private lemma horizStack3_smul (c : ℂ) (A B : Mat3) :
    c • horizStack3 A B = horizStack3 (c • A) (c • B) := by
  ext i j; by_cases hj : j.val < 3 <;> simp [horizStack3, hj]

private lemma mul_horizStack3 (G A B : Mat3) :
    G * horizStack3 A B = horizStack3 (G * A) (G * B) := by
  ext i j; by_cases hj : j.val < 3 <;> simp [Matrix.mul_apply, horizStack3, hj]

private lemma finrank_sup_span_singleton_of_not_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {S : Submodule ℂ V} {x : V} (hx : x ∉ S) :
    Module.finrank ℂ (S ⊔ Submodule.span ℂ {x} : Submodule ℂ V) = Module.finrank ℂ S + 1 := by
  have hdisj : S ⊓ Submodule.span ℂ {x} = ⊥ := by
    rw [eq_bot_iff]; rintro y ⟨hyS, hyx⟩; rw [Submodule.mem_bot]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [inv_smul_smul₀ hc] using S.smul_mem c⁻¹ hyS) hx
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span ℂ {x})
  have hne : x ≠ 0 := fun h0 ↦ hx (h0 ▸ S.zero_mem)
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hne] at hgr; exact hgr

private lemma sup_span_singleton_eq_of_finrank {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {S T : Submodule ℂ V} (hST : S ≤ T)
    (hdim : Module.finrank ℂ T = Module.finrank ℂ S + 1) {x : V} (hxT : x ∈ T) (hxS : x ∉ S) :
    S ⊔ Submodule.span ℂ {x} = T :=
  Submodule.eq_of_le_of_finrank_eq
    (sup_le hST (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxT)))
    (by rw [finrank_sup_span_singleton_of_not_mem hxS, hdim])

private lemma isUnit_topLeft3_conjTranspose_mul_self {U : Mat6} (hU : IsUnit U) :
    IsUnit (topLeft3 (Uᴴ * U)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w : Fin 6 → ℂ := fun j ↦ if hj : j.val < 3 then v ⟨j.val, hj⟩ else 0
  have hdot : dotProduct (star (U *ᵥ w)) (U *ᵥ w) = 0 := by
    have h1 : dotProduct (star (U *ᵥ w)) (U *ᵥ w) = dotProduct (star w) ((Uᴴ * U) *ᵥ w) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    rw [h1]
    have hsum : dotProduct (star w) ((Uᴴ * U) *ᵥ w) =
        dotProduct (star v) (topLeft3 (Uᴴ * U) *ᵥ v) := by
      simp only [dotProduct, mulVec, topLeft3, w, Fin.sum_univ_six, Fin.sum_univ_three,
        Pi.star_apply]
      norm_num
    rw [hsum, hv0, dotProduct_zero]
  have hUw0 : U *ᵥ w = 0 := eq_zero_of_dotProduct_star_self_zero hdot
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hw0 : w = 0 := by
    have := congrArg (U⁻¹ *ᵥ ·) hUw0
    simpa [mulVec_mulVec, Matrix.nonsing_inv_mul U hUdet] using this
  exact hvne <| funext fun a ↦ by
    have ha := congrFun hw0 ⟨a.val, by omega⟩
    simpa [w, a.isLt] using ha

private lemma topHalf36_mul_embedTop36_left (G Z : Mat6) :
    topHalf36 (G * embedTop36 (horizStack3 1 0) * Z) = topLeft3 G * topHalf36 Z := by
  ext a j
  simp only [topHalf36, topLeft3, Matrix.mul_apply, embedTop36, horizStack3, Fin.sum_univ_six,
    Fin.sum_univ_three]
  norm_num

private lemma topHalf36_mul_embedTop36_right (G Z : Mat6) :
    topHalf36 (G * embedTop36 (horizStack3 0 1) * Z) = topLeft3 G * botHalf36 Z := by
  ext a j
  simp only [topHalf36, botHalf36, topLeft3, Matrix.mul_apply, embedTop36, horizStack3,
    Fin.sum_univ_six, Fin.sum_univ_three]
  norm_num; simp [Matrix.one_apply]

private lemma finrank_horizStack3_sup {A B : Submodule ℂ Mat3} :
    Module.finrank ℂ (A.map (horizStack3PairLin 1 0) ⊔ B.map (horizStack3PairLin 0 1) :
      Submodule ℂ Mat36) = Module.finrank ℂ A + Module.finrank ℂ B := by
  have hdisj : A.map (horizStack3PairLin 1 0) ⊓ B.map (horizStack3PairLin 0 1) = ⊥ := by
    rw [eq_bot_iff]; rintro Y ⟨⟨M₁, _, rfl⟩, ⟨M₂, _, hEq⟩⟩; rw [Submodule.mem_bot]
    have hM₁ : M₁ = 0 := Matrix.ext fun i j ↦ by
      have h1 := congrFun (congrFun hEq i) ⟨j.val, by omega⟩
      simpa [horizStack3PairLin, horizStack3, j.isLt] using h1.symm
    rw [hM₁, map_zero]
  have h1 : Module.finrank ℂ (A.map (horizStack3PairLin 1 0)) = Module.finrank ℂ A := by
    rw [show A.map (horizStack3PairLin 1 0) =
          LinearMap.range ((horizStack3PairLin 1 0).domRestrict A) by ext Y; simp,
      LinearMap.finrank_range_of_inj
        (fun _ _ h ↦ Subtype.ext (horizStack3PairLin_inj (Or.inl one_ne_zero) h))]
  have h2 : Module.finrank ℂ (B.map (horizStack3PairLin 0 1)) = Module.finrank ℂ B := by
    rw [show B.map (horizStack3PairLin 0 1) =
          LinearMap.range ((horizStack3PairLin 0 1).domRestrict B) by ext Y; simp,
      LinearMap.finrank_range_of_inj
        (fun _ _ h ↦ Subtype.ext (horizStack3PairLin_inj (Or.inr one_ne_zero) h))]
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq
    (A.map (horizStack3PairLin 1 0)) (B.map (horizStack3PairLin 0 1))
  rw [hdisj, finrank_bot, add_zero, h1, h2] at hgr; exact hgr

private lemma mem_horizStack3_sup_iff {A B : Submodule ℂ Mat3} (M₁ M₂ : Mat3) :
    horizStack3 M₁ M₂ ∈ A.map (horizStack3PairLin 1 0) ⊔ B.map (horizStack3PairLin 0 1) ↔
      M₁ ∈ A ∧ M₂ ∈ B := by
  constructor
  · intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨X, hX, rfl⟩, _, ⟨Y, hY, rfl⟩, hEq⟩
    have h1 : X = M₁ := Matrix.ext fun i j ↦ by
      have h := congrFun (congrFun hEq i) ⟨j.val, by omega⟩
      simpa [horizStack3PairLin, horizStack3, j.isLt] using h
    have h2 : Y = M₂ := Matrix.ext fun i j ↦ by
      have h := congrFun (congrFun hEq i) ⟨j.val + 3, by omega⟩
      simpa [horizStack3PairLin, horizStack3, show ¬ (j.val + 3 < 3) by omega] using h
    exact ⟨h1 ▸ hX, h2 ▸ hY⟩
  · rintro ⟨h1, h2⟩
    exact Submodule.mem_sup.mpr ⟨horizStack3PairLin 1 0 M₁, ⟨M₁, h1, rfl⟩,
      horizStack3PairLin 0 1 M₂, ⟨M₂, h2, rfl⟩, by
        ext i j; by_cases hj : j.val < 3 <;> simp [horizStack3PairLin, horizStack3, hj]⟩

private lemma finrank_typeI_grassmann_core (VP : Submodule ℂ Mat36) :
    Module.finrank ℂ (VP.comap (horizStack3PairLin 1 1)) +
      Module.finrank ℂ (VP.comap (horizStack3PairLin 1 0)) +
      Module.finrank ℂ (VP.comap (horizStack3PairLin 0 1)) ≤
    Module.finrank ℂ VP +
      Module.finrank ℂ (VP.comap (horizStack3PairLin 1 0) ⊓
        VP.comap (horizStack3PairLin 0 1) : Submodule ℂ Mat3) := by
  let V₁₀ := VP.comap (horizStack3PairLin 1 0)
  let V₀₁ := VP.comap (horizStack3PairLin 0 1)
  let V₁₁ := VP.comap (horizStack3PairLin 1 1)
  let W₁₀ : Submodule ℂ Mat36 := V₁₀.map (horizStack3PairLin 1 0)
  let W₀₁ : Submodule ℂ Mat36 := V₀₁.map (horizStack3PairLin 0 1)
  let W₁₁ : Submodule ℂ Mat36 := V₁₁.map (horizStack3PairLin 1 1)
  have hW₁₁_dim : Module.finrank ℂ W₁₁ = Module.finrank ℂ V₁₁ := by
    rw [show W₁₁ = LinearMap.range ((horizStack3PairLin 1 1).domRestrict V₁₁) by ext Y; simp [W₁₁],
      LinearMap.finrank_range_of_inj
        (fun _ _ h ↦ Subtype.ext (horizStack3PairLin_inj (Or.inl one_ne_zero) h))]
  have hsup_dim : Module.finrank ℂ (W₁₀ ⊔ W₀₁ : Submodule ℂ Mat36) =
      Module.finrank ℂ V₁₀ + Module.finrank ℂ V₀₁ := finrank_horizStack3_sup
  have hleVP : W₁₁ ⊔ (W₁₀ ⊔ W₀₁) ≤ VP := sup_le
    (by rintro _ ⟨M, hM, rfl⟩; exact hM)
    (sup_le (by rintro _ ⟨M, hM, rfl⟩; exact hM) (by rintro _ ⟨M, hM, rfl⟩; exact hM))
  have hinter_eq : W₁₁ ⊓ (W₁₀ ⊔ W₀₁) =
      (V₁₀ ⊓ V₀₁ : Submodule ℂ Mat3).map (horizStack3PairLin 1 1) := by
    ext Y; constructor
    · rintro ⟨⟨M, _, rfl⟩, hsup⟩
      have hM : horizStack3 M M ∈ W₁₀ ⊔ W₀₁ := by simpa [horizStack3PairLin] using hsup
      exact ⟨M, (mem_horizStack3_sup_iff M M).mp hM, rfl⟩
    · rintro ⟨M, ⟨hM10, hM01⟩, rfl⟩
      have hsum : horizStack3PairLin 1 1 M =
          horizStack3PairLin 1 0 M + horizStack3PairLin 0 1 M := by
        ext i j; by_cases h : j.val < 3 <;> simp [horizStack3PairLin, horizStack3, h]
      refine ⟨⟨M, ?_, rfl⟩, Submodule.mem_sup.mpr
        ⟨_, ⟨M, hM10, rfl⟩, _, ⟨M, hM01, rfl⟩, hsum.symm⟩⟩
      change horizStack3PairLin 1 1 M ∈ VP; rw [hsum]; exact VP.add_mem hM10 hM01
  have hinter_dim : Module.finrank ℂ (W₁₁ ⊓ (W₁₀ ⊔ W₀₁) : Submodule ℂ Mat36) =
      Module.finrank ℂ (V₁₀ ⊓ V₀₁ : Submodule ℂ Mat3) := by
    rw [hinter_eq,
      show (V₁₀ ⊓ V₀₁ : Submodule ℂ Mat3).map (horizStack3PairLin 1 1) =
        LinearMap.range ((horizStack3PairLin 1 1).domRestrict (V₁₀ ⊓ V₀₁)) by ext Y; simp,
      LinearMap.finrank_range_of_inj
        (fun _ _ h ↦ Subtype.ext (horizStack3PairLin_inj (Or.inl one_ne_zero) h))]
  have hgr2 := Submodule.finrank_sup_add_finrank_inf_eq W₁₁ (W₁₀ ⊔ W₀₁)
  have hle := Submodule.finrank_mono hleVP
  change Module.finrank ℂ V₁₁ + Module.finrank ℂ V₁₀ + Module.finrank ℂ V₀₁ ≤
    Module.finrank ℂ VP + Module.finrank ℂ (V₁₀ ⊓ V₀₁ : Submodule ℂ Mat3)
  omega

/-! ### Subcase A: \(\dim(V(1, 0) \cap V(0, 1)) = 3\) -/

/-- **Type I nine-dimensional pencil obstruction, Subcase A (\(\dim I = 3\)).** No \(9\)-dimensional
rank-\(1\)-avoiding subspace \(V_{P'} \le M_{3 \times 6}(\mathbb{C})\) can have
\(\dim_{\mathbb{C}} V(u, v) = 4\) for all \((u, v) \neq (0, 0)\) together with
\(\dim_{\mathbb{C}}(V(1, 0) \cap V(0, 1)) = 3\). -/
theorem not_typeI_nine_dim_slices_eq_four_of_inter_eq_three {VP : Submodule ℂ Mat36}
    (hVP_dim : Module.finrank ℂ VP = 9)
    (hVP_no1 : ∀ Y ∈ VP, Y ≠ 0 → 2 ≤ Y.rank)
    (hslice4 : ∀ u v : ℂ, u ≠ 0 ∨ v ≠ 0 →
      Module.finrank ℂ (VP.comap (horizStack3PairLin u v)) = 4)
    (hinter3 : Module.finrank ℂ
      (VP.comap (horizStack3PairLin 1 0) ⊓ VP.comap (horizStack3PairLin 0 1) :
        Submodule ℂ Mat3) = 3) : False := by
  let V₁₀ : Submodule ℂ Mat3 := VP.comap (horizStack3PairLin 1 0)
  let V₀₁ : Submodule ℂ Mat3 := VP.comap (horizStack3PairLin 0 1)
  let V₁₁ : Submodule ℂ Mat3 := VP.comap (horizStack3PairLin 1 1)
  let V₂₁ : Submodule ℂ Mat3 := VP.comap (horizStack3PairLin 2 1)
  let I : Submodule ℂ Mat3 := V₁₀ ⊓ V₀₁
  have hI3 : Module.finrank ℂ I = 3 := hinter3
  have hV₁₀_4 : Module.finrank ℂ V₁₀ = 4 := hslice4 1 0 (Or.inl one_ne_zero)
  have hV₀₁_4 : Module.finrank ℂ V₀₁ = 4 := hslice4 0 1 (Or.inr one_ne_zero)
  have hV₁₁_4 : Module.finrank ℂ V₁₁ = 4 := hslice4 1 1 (Or.inl one_ne_zero)
  have hV₂₁_4 : Module.finrank ℂ V₂₁ = 4 := hslice4 2 1 (Or.inr one_ne_zero)
  have h10_iff : ∀ M : Mat3, M ∈ V₁₀ ↔ horizStack3 M 0 ∈ VP := fun M ↦ by
    change horizStack3 ((1 : ℂ) • M) ((0 : ℂ) • M) ∈ VP ↔ _; simp
  have h01_iff : ∀ M : Mat3, M ∈ V₀₁ ↔ horizStack3 0 M ∈ VP := fun M ↦ by
    change horizStack3 ((0 : ℂ) • M) ((1 : ℂ) • M) ∈ VP ↔ _; simp
  have hno1_slice : ∀ u v : ℂ, u ≠ 0 ∨ v ≠ 0 →
      ∀ M ∈ VP.comap (horizStack3PairLin u v), M ≠ 0 → 2 ≤ M.rank := by
    intro u v huv M hM hMne
    have hYne : horizStack3PairLin u v M ≠ 0 := fun h0 ↦
      hMne (horizStack3PairLin_inj huv (by rw [map_zero]; exact h0))
    have h2 := hVP_no1 _ hM hYne
    rwa [show (horizStack3PairLin u v M).rank = M.rank from rank_horizStack3_pair huv M] at h2
  obtain ⟨A, hAV₁₀, hAnotI⟩ : ∃ A ∈ V₁₀, A ∉ I := by
    by_contra hall; push Not at hall; have := Submodule.finrank_mono (show V₁₀ ≤ I from hall); omega
  obtain ⟨B, hBV₀₁, hBnotI⟩ : ∃ B ∈ V₀₁, B ∉ I := by
    by_contra hall; push Not at hall; have := Submodule.finrank_mono (show V₀₁ ≤ I from hall); omega
  have hV₁₀_eq : I ⊔ Submodule.span ℂ {A} = V₁₀ :=
    sup_span_singleton_eq_of_finrank (show I ≤ V₁₀ from inf_le_left) (by omega) hAV₁₀ hAnotI
  have hV₀₁_eq : I ⊔ Submodule.span ℂ {B} = V₀₁ :=
    sup_span_singleton_eq_of_finrank (show I ≤ V₀₁ from inf_le_right) (by omega) hBV₀₁ hBnotI
  let W₁₀ : Submodule ℂ Mat36 := V₁₀.map (horizStack3PairLin 1 0)
  let W₀₁ : Submodule ℂ Mat36 := V₀₁.map (horizStack3PairLin 0 1)
  have hW_dim : Module.finrank ℂ (W₁₀ ⊔ W₀₁ : Submodule ℂ Mat36) = 8 := by
    rw [finrank_horizStack3_sup, hV₁₀_4, hV₀₁_4]
  obtain ⟨N₁, hN₁V, hN₁notI⟩ : ∃ N₁ ∈ V₁₁, N₁ ∉ I := by
    by_contra hall; push Not at hall; have := Submodule.finrank_mono (show V₁₁ ≤ I from hall); omega
  obtain ⟨N₂, hN₂V, hN₂notI⟩ : ∃ N₂ ∈ V₂₁, N₂ ∉ I := by
    by_contra hall; push Not at hall; have := Submodule.finrank_mono (show V₂₁ ≤ I from hall); omega
  have hZ₁_mem : horizStack3 N₁ N₁ ∈ VP := by
    have h : horizStack3 ((1 : ℂ) • N₁) ((1 : ℂ) • N₁) ∈ VP := hN₁V; simpa using h
  have hZ₁_notW : horizStack3 N₁ N₁ ∉ W₁₀ ⊔ W₀₁ := fun h ↦
    hN₁notI ((mem_horizStack3_sup_iff N₁ N₁).mp h)
  have hZ₂_mem : horizStack3 ((2 : ℂ) • N₂) N₂ ∈ VP := by
    have h : horizStack3 ((2 : ℂ) • N₂) ((1 : ℂ) • N₂) ∈ VP := hN₂V; simpa using h
  have hZ₂_notW : horizStack3 ((2 : ℂ) • N₂) N₂ ∉ W₁₀ ⊔ W₀₁ := fun h ↦ by
    obtain ⟨h2N, hN⟩ := (mem_horizStack3_sup_iff ((2 : ℂ) • N₂) N₂).mp h
    have hN10 : N₂ ∈ V₁₀ := by
      simpa [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using V₁₀.smul_mem (2 : ℂ)⁻¹ h2N
    exact hN₂notI ⟨hN10, hN⟩
  have hVP_eq : (W₁₀ ⊔ W₀₁) ⊔ Submodule.span ℂ {horizStack3 N₁ N₁} = VP :=
    sup_span_singleton_eq_of_finrank
      (sup_le (by rintro _ ⟨M, hM, rfl⟩; exact hM) (by rintro _ ⟨M, hM, rfl⟩; exact hM))
      (by omega) hZ₁_mem hZ₁_notW
  rcases Submodule.mem_sup.mp (hVP_eq.symm ▸ hZ₂_mem) with ⟨W₀, hW₀, _, hspan, hsum_eq⟩
  obtain ⟨γ, rfl⟩ := Submodule.mem_span_singleton.mp hspan
  have hγ_ne : γ ≠ 0 := fun h0 ↦ hZ₂_notW <| by
    rw [← hsum_eq, h0, zero_smul, add_zero]; exact hW₀
  obtain ⟨hM₁V, hM₂V⟩ := (mem_horizStack3_sup_iff (leftBlock3 W₀) (rightBlock3 W₀)).mp
    (by rwa [horizStack3_left_right])
  let M₁ : Mat3 := leftBlock3 W₀; let M₂ : Mat3 := rightBlock3 W₀
  have hW₀_eq : W₀ = horizStack3 M₁ M₂ := (horizStack3_left_right W₀).symm
  have hleft_eq : (2 : ℂ) • N₂ = M₁ + γ • N₁ := Matrix.ext fun i j ↦ by
    have h := congrFun (congrFun hsum_eq i) ⟨j.val, by omega⟩
    simpa [hW₀_eq, horizStack3, j.isLt] using h.symm
  have hright_eq : N₂ = M₂ + γ • N₁ := Matrix.ext fun i j ↦ by
    have h := congrFun (congrFun hsum_eq i) ⟨j.val + 3, by omega⟩
    have hj : (⟨j.val + 3 - 3, by omega⟩ : Fin 3) = j :=
      Fin.ext (show j.val + 3 - 3 = j.val by omega)
    simpa [hW₀_eq, horizStack3, show ¬ (j.val + 3 < 3) by omega, hj] using h.symm
  have hγN₁_eq : γ • N₁ = M₁ - (2 : ℂ) • M₂ := by
    ext i j
    have h1 := congrFun (congrFun hleft_eq i) j
    have h2 := congrFun (congrFun hright_eq i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 - 2 * h2
  rcases Submodule.mem_sup.mp (hV₁₀_eq.symm ▸ hM₁V) with ⟨I₁, hI₁, _, hA₁, hM₁_eq⟩
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hA₁
  rcases Submodule.mem_sup.mp (hV₀₁_eq.symm ▸ hM₂V) with ⟨I₂, hI₂, _, hB₂, hM₂_eq⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hB₂
  let α : ℂ := -((2 : ℂ) * b)
  have hgen_mem : horizStack3 (α • B) (β • A) ∈ VP := by
    have h1 : horizStack3 (-(2 : ℂ) • M₂) M₁ ∈ VP := by
      have hEq : horizStack3 (-(2 : ℂ) • M₂) M₁ =
          γ • horizStack3 N₁ N₁ - horizStack3 M₁ 0 + (2 : ℂ) • horizStack3 0 M₂ := by
        rw [horizStack3_smul, hγN₁_eq, horizStack3_smul, horizStack3_sub, horizStack3_add]
        ext i j; by_cases hj : j.val < 3
        · simp [horizStack3, hj]
        · simp [horizStack3, hj]
      rw [hEq]
      exact VP.add_mem (VP.sub_mem (VP.smul_mem γ hZ₁_mem) ((h10_iff M₁).mp hM₁V))
        (VP.smul_mem 2 ((h01_iff M₂).mp hM₂V))
    have hEq2 : horizStack3 (α • B) (β • A) =
        horizStack3 (-(2 : ℂ) • M₂) M₁ + (2 : ℂ) • horizStack3 I₂ 0 - horizStack3 0 I₁ := by
      change horizStack3 (α • B) (β • A) =
        horizStack3 (-(2 : ℂ) • rightBlock3 W₀) (leftBlock3 W₀) +
          (2 : ℂ) • horizStack3 I₂ 0 - horizStack3 0 I₁
      rw [← hM₁_eq, ← hM₂_eq, horizStack3_smul, horizStack3_add, horizStack3_sub]
      ext i j; by_cases hj : j.val < 3
      · simp [horizStack3, α, hj]; ring
      · simp [horizStack3, hj]
    rw [hEq2]
    exact VP.sub_mem (VP.add_mem h1 (VP.smul_mem 2 ((h10_iff I₂).mp hI₂.1))) ((h01_iff I₁).mp hI₁.2)
  have hgen_notW : horizStack3 (α • B) (β • A) ∉ W₁₀ ⊔ W₀₁ := fun hmem ↦ by
    have hEq : γ • horizStack3 N₁ N₁ = horizStack3 (α • B) (β • A) +
        horizStack3 (M₁ - (2 : ℂ) • I₂) (I₁ - (2 : ℂ) • M₂) := by
      rw [horizStack3_smul, hγN₁_eq]
      change horizStack3 (leftBlock3 W₀ - (2 : ℂ) • rightBlock3 W₀)
          (leftBlock3 W₀ - (2 : ℂ) • rightBlock3 W₀) =
        horizStack3 (α • B) (β • A) +
          horizStack3 (leftBlock3 W₀ - (2 : ℂ) • I₂) (I₁ - (2 : ℂ) • rightBlock3 W₀)
      rw [← hM₁_eq, ← hM₂_eq, horizStack3_add]
      ext i j; by_cases hj : j.val < 3 <;> simp [horizStack3, α, hj] <;> ring
    have hWpart : horizStack3 (M₁ - (2 : ℂ) • I₂) (I₁ - (2 : ℂ) • M₂) ∈ W₁₀ ⊔ W₀₁ :=
      (mem_horizStack3_sup_iff _ _).mpr
        ⟨V₁₀.sub_mem hM₁V (V₁₀.smul_mem 2 hI₂.1), V₀₁.sub_mem hI₁.2 (V₀₁.smul_mem 2 hM₂V)⟩
    have hγW : γ • horizStack3 N₁ N₁ ∈ W₁₀ ⊔ W₀₁ := hEq ▸ (W₁₀ ⊔ W₀₁).add_mem hmem hWpart
    exact hZ₁_notW (by simpa [inv_smul_smul₀ hγ_ne] using (W₁₀ ⊔ W₀₁).smul_mem γ⁻¹ hγW)
  have hα_ne : α ≠ 0 := fun h0 ↦ hgen_notW <| by
    rw [h0, zero_smul]
    exact (mem_horizStack3_sup_iff 0 (β • A)).mpr ⟨V₁₀.zero_mem,
      (h01_iff (β • A)).mpr (by rwa [h0, zero_smul] at hgen_mem)⟩
  have hβ_ne : β ≠ 0 := fun h0 ↦ hgen_notW <| by
    rw [h0, zero_smul]
    exact (mem_horizStack3_sup_iff (α • B) 0).mpr
      ⟨(h10_iff (α • B)).mpr (by rwa [h0, zero_smul] at hgen_mem), V₀₁.zero_mem⟩
  -- 5-dimensional subspace V₁₀ ⊔ span{B} ≤ Mat3 contains a rank-1 matrix R = M_I + c₁ A + c₂ B
  let S₅ : Submodule ℂ Mat3 := V₁₀ ⊔ Submodule.span ℂ {B}
  have hS₅_dim : Module.finrank ℂ S₅ = 5 := by
    rw [finrank_sup_span_singleton_of_not_mem (fun hB10 ↦ hBnotI ⟨hB10, hBV₀₁⟩), hV₁₀_4]
  obtain ⟨R, hRS₅, hRne, hRle1⟩ : ∃ R ∈ S₅, R ≠ 0 ∧ R.rank ≤ 1 := by
    by_contra hall; push Not at hall
    have h4 := finrank_le_mul_sub_of_forall_rank_gt (m := 3) (n := 3) (r := 1) S₅ hall; omega
  rcases Submodule.mem_sup.mp hRS₅ with ⟨R₁₀, hR₁₀, _, hRB, hR_eq⟩
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hRB
  rcases Submodule.mem_sup.mp (hV₁₀_eq.symm ▸ hR₁₀) with ⟨M_I, hM_I, _, hRA, hR₁₀_eq⟩
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hRA
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ by
    have hRV₁₀ : R ∈ V₁₀ := by rw [← hR_eq, h0, zero_smul, add_zero]; exact hR₁₀
    have := hno1_slice 1 0 (Or.inl one_ne_zero) R hRV₁₀ hRne; omega
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ by
    have hRV₀₁ : R ∈ V₀₁ := by
      rw [← hR_eq, ← hR₁₀_eq, h0, zero_smul, add_zero]
      exact V₀₁.add_mem hM_I.2 (V₀₁.smul_mem c₂ hBV₀₁)
    have := hno1_slice 0 1 (Or.inr one_ne_zero) R hRV₀₁ hRne; omega
  let s : ℂ := (α * c₁) / (β * c₂)
  have hsR_mem : horizStack3 (s • R) R ∈ VP := by
    have hEq : horizStack3 (s • R) R =
        horizStack3 (s • R₁₀) 0 + horizStack3 0 (M_I + c₂ • B) +
          (c₁ / β) • horizStack3 (α • B) (β • A) := by
      rw [← hR_eq, ← hR₁₀_eq, horizStack3_smul, horizStack3_add, horizStack3_add]
      ext i j; by_cases hj : j.val < 3
      · simp only [horizStack3, hj, ↓reduceDIte, Matrix.add_apply, Matrix.smul_apply,
          Matrix.zero_apply, smul_eq_mul, s]
        field_simp [hβ_ne, hc₂_ne]; ring
      · simp only [horizStack3, hj, ↓reduceDIte, Matrix.add_apply, Matrix.smul_apply,
          Matrix.zero_apply, smul_eq_mul]
        field_simp [hβ_ne]; ring
    rw [hEq]
    exact VP.add_mem (VP.add_mem ((h10_iff (s • R₁₀)).mp (V₁₀.smul_mem s hR₁₀))
      ((h01_iff (M_I + c₂ • B)).mp (V₀₁.add_mem hM_I.2 (V₀₁.smul_mem c₂ hBV₀₁))))
      (VP.smul_mem (c₁ / β) hgen_mem)
  have hsR_ne : horizStack3 (s • R) R ≠ 0 := fun h0 ↦ hRne <|
    horizStack3PairLin_inj (u := s) (v := 1) (Or.inr one_ne_zero)
      (by rw [map_zero]; simpa [horizStack3PairLin] using h0)
  have hge2 := hVP_no1 _ hsR_mem hsR_ne
  have hrk : (horizStack3 (s • R) R).rank = R.rank := by
    simpa [one_smul] using rank_horizStack3_pair (u := s) (v := 1) (Or.inr one_ne_zero) R
  omega

/-! ### Subcase B: \(\dim(V(1, 0) \cap V(0, 1)) = 4\) under \(\dagger\)-closure -/

private theorem not_typeI_common_slice_in_normalized_coordinates
    {Wtilde : Submodule ℂ Mat6} {Vhat : Submodule ℂ Mat36} {Ihat : Submodule ℂ Mat3}
    (hWtilde_dag : ∀ Z ∈ Wtilde, Zᴴ ∈ Wtilde)
    (hVhat_top : ∀ Y ∈ Vhat, ∃ Z ∈ Wtilde, topHalf36 Z = Y)
    (htop_Vhat : ∀ Z ∈ Wtilde, topHalf36 Z ∈ Vhat)
    (hbot_Vhat : ∀ Z ∈ Wtilde, botHalf36 Z ∈ Vhat)
    (hVhat_dim : Module.finrank ℂ Vhat = 9)
    (hVhat_no1 : ∀ Y ∈ Vhat, Y ≠ 0 → 2 ≤ Y.rank)
    (hIhat_10 : Vhat.comap (horizStack3PairLin 1 0) = Ihat)
    (hIhat_01 : Vhat.comap (horizStack3PairLin 0 1) = Ihat)
    (hIhat_dim : Module.finrank ℂ Ihat = 4) : False := by
  have hIhat_10_iff : ∀ M : Mat3, M ∈ Ihat ↔ horizStack3 M 0 ∈ Vhat := fun M ↦ by
    rw [← hIhat_10]
    change horizStack3 ((1 : ℂ) • M) ((0 : ℂ) • M) ∈ Vhat ↔ _; simp
  have hIhat_01_iff : ∀ M : Mat3, M ∈ Ihat ↔ horizStack3 0 M ∈ Vhat := fun M ↦ by
    rw [← hIhat_01]; change horizStack3 ((0 : ℂ) • M) ((1 : ℂ) • M) ∈ Vhat ↔ _; simp
  let W₁₀ : Submodule ℂ Mat36 := Ihat.map (horizStack3PairLin 1 0)
  let W₀₁ : Submodule ℂ Mat36 := Ihat.map (horizStack3PairLin 0 1)
  have hW_dim : Module.finrank ℂ (W₁₀ ⊔ W₀₁ : Submodule ℂ Mat36) = 8 := by
    rw [finrank_horizStack3_sup, hIhat_dim]
  have hW_le_Vhat : W₁₀ ⊔ W₀₁ ≤ Vhat := sup_le
    (by rintro _ ⟨M, hM, rfl⟩; rw [← hIhat_10] at hM; exact hM)
    (by rintro _ ⟨M, hM, rfl⟩; rw [← hIhat_01] at hM; exact hM)
  obtain ⟨Z₀, hZ₀Vhat, hZ₀notW⟩ : ∃ Z₀ ∈ Vhat, Z₀ ∉ W₁₀ ⊔ W₀₁ := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show Vhat ≤ W₁₀ ⊔ W₀₁ from hall); omega
  let X : Mat3 := leftBlock3 Z₀; let Y : Mat3 := rightBlock3 Z₀
  have hZ₀_eq : Z₀ = horizStack3 X Y := (horizStack3_left_right Z₀).symm
  have hVhat_eq : (W₁₀ ⊔ W₀₁) ⊔ Submodule.span ℂ {Z₀} = Vhat :=
    sup_span_singleton_eq_of_finrank hW_le_Vhat (by omega) hZ₀Vhat hZ₀notW
  have hXnot : X ∉ Ihat := fun hXI ↦ hZ₀notW <| by
    have h0Y : horizStack3 0 Y ∈ Vhat := by
      have hEq : horizStack3 0 Y = Z₀ - horizStack3 X 0 := by rw [hZ₀_eq, horizStack3_sub]; simp
      rw [hEq]; exact Vhat.sub_mem hZ₀Vhat ((hIhat_10_iff X).mp hXI)
    rw [hZ₀_eq]; exact (mem_horizStack3_sup_iff X Y).mpr ⟨hXI, (hIhat_01_iff Y).mpr h0Y⟩
  have hYnot : Y ∉ Ihat := fun hYI ↦ hXnot <| by
    have hX0 : horizStack3 X 0 ∈ Vhat := by
      have hEq : horizStack3 X 0 = Z₀ - horizStack3 0 Y := by rw [hZ₀_eq, horizStack3_sub]; simp
      rw [hEq]; exact Vhat.sub_mem hZ₀Vhat ((hIhat_01_iff Y).mp hYI)
    exact (hIhat_10_iff X).mpr hX0
  let L : Submodule ℂ Mat3 := Ihat ⊔ Submodule.span ℂ {X}
  have hleft_mem_L : ∀ M ∈ Vhat, leftBlock3 M ∈ L := fun M hM ↦ by
    rcases Submodule.mem_sup.mp (hVhat_eq.symm ▸ hM) with ⟨W₀, hW₀, _, hspan, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    rcases Submodule.mem_sup.mp hW₀ with ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, _, rfl⟩, rfl⟩
    have hEq : leftBlock3 (horizStack3PairLin 1 0 A + horizStack3PairLin 0 1 B + c • Z₀) =
        A + c • X := by
      ext i j; simp [leftBlock3, horizStack3PairLin, horizStack3, X, j.isLt]
    rw [hEq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hA)
      (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self X)))
  have hL_dag : ∀ N ∈ L, Nᴴ ∈ L := fun N hN ↦ by
    rcases Submodule.mem_sup.mp hN with ⟨A, hA, _, hspan, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    let M : Mat36 := horizStack3PairLin 1 0 A + c • Z₀
    rw [← hIhat_10] at hA
    have hMVhat : M ∈ Vhat := Vhat.add_mem hA (Vhat.smul_mem c hZ₀Vhat)
    obtain ⟨Zt, hZtW, htopZt⟩ := hVhat_top M hMVhat
    have hZt_tl : topLeft3 Zt = A + c • X := by
      ext i j
      have h := congrFun (congrFun htopZt i) ⟨j.val, by omega⟩
      simpa [topLeft3, topHalf36, M, horizStack3PairLin, horizStack3, X, leftBlock3, j.isLt] using h
    have htop_dag : topHalf36 Ztᴴ ∈ Vhat := htop_Vhat Ztᴴ (hWtilde_dag Zt hZtW)
    have hleft_dag : leftBlock3 (topHalf36 Ztᴴ) = (A + c • X)ᴴ := by
      rw [← hZt_tl]; ext i j; simp [leftBlock3, topHalf36, topLeft3, conjTranspose_apply]
    rw [← hleft_dag]; exact hleft_mem_L _ htop_dag
  obtain ⟨Zt₀, hZt₀W, htopZt₀⟩ := hVhat_top Z₀ hZ₀Vhat
  have hYh_L : Yᴴ ∈ L := by
    have hbot_dag : botHalf36 Zt₀ᴴ ∈ Vhat := hbot_Vhat Zt₀ᴴ (hWtilde_dag Zt₀ hZt₀W)
    have hleft_bot : leftBlock3 (botHalf36 Zt₀ᴴ) = Yᴴ := by
      ext i j
      have h := congrFun (congrFun htopZt₀ j) ⟨i.val + 3, by omega⟩
      have hYji : Zt₀ ⟨j.val, by omega⟩ ⟨i.val + 3, by omega⟩ = Y j i := by
        simpa [topHalf36, Y, rightBlock3] using h
      simp [leftBlock3, botHalf36, conjTranspose_apply, hYji]
    rw [← hleft_bot]; exact hleft_mem_L _ hbot_dag
  have hY_L : Y ∈ L := by simpa using hL_dag Yᴴ hYh_L
  rcases Submodule.mem_sup.mp hY_L with ⟨M_I, hM_I, _, hspanX, hY_eq⟩
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hspanX
  have hα_ne : α ≠ 0 := fun h0 ↦ hYnot (by rw [← hY_eq, h0, zero_smul, add_zero]; exact hM_I)
  have hL_le_slice : L ≤ Vhat.comap (horizStack3PairLin 1 α) := by
    refine sup_le (fun M hM ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · change horizStack3 ((1 : ℂ) • M) (α • M) ∈ Vhat
      have hEq : horizStack3 ((1 : ℂ) • M) (α • M) =
          horizStack3 M 0 + α • horizStack3 0 M := by
        ext i j; by_cases hj : j.val < 3 <;> simp [horizStack3, hj]
      rw [hEq]; exact Vhat.add_mem ((hIhat_10_iff M).mp hM)
        (Vhat.smul_mem α ((hIhat_01_iff M).mp hM))
    · change horizStack3 ((1 : ℂ) • X) (α • X) ∈ Vhat
      have hEq : horizStack3 ((1 : ℂ) • X) (α • X) = Z₀ - horizStack3 0 M_I := by
        rw [hZ₀_eq, ← hY_eq]; ext i j; by_cases hj : j.val < 3 <;> simp [horizStack3, hj]
      rw [hEq]; exact Vhat.sub_mem hZ₀Vhat ((hIhat_01_iff M_I).mp hM_I)
  have hL_dim : Module.finrank ℂ L = 5 := by
    rw [finrank_sup_span_singleton_of_not_mem hXnot, hIhat_dim]
  have hL_no1 : ∀ M ∈ L, M ≠ 0 → 1 < M.rank := fun M hML hMne ↦ by
    have hmem : horizStack3PairLin 1 α M ∈ Vhat := hL_le_slice hML
    have hne : horizStack3PairLin 1 α M ≠ 0 := fun h0 ↦
      hMne (horizStack3PairLin_inj (Or.inr hα_ne) (by rw [map_zero]; exact h0))
    have h2 := hVhat_no1 _ hmem hne
    have hrk : (horizStack3PairLin 1 α M).rank = M.rank :=
      rank_horizStack3_pair (Or.inr hα_ne) M
    omega
  have hle4 := finrank_le_mul_sub_of_forall_rank_gt (m := 3) (n := 3) (r := 1) L hL_no1
  omega

/-- **Type I nine-dimensional pencil obstruction, Subcase B (\(\dim I = 4\)).** If \(V_{P'} \le
M_{3 \times 6}(\mathbb{C})\) is a \(9\)-dimensional rank-\(1\)-avoiding subspace realized as
\(\mathrm{top}_{3 \times 6}(U_{\mathrm{out}}^\dagger C_1 W (S_{\mathrm{in}}^{-1})^\dagger)\)
and containing
\(\mathrm{top}_{3 \times 6}(U_{\mathrm{out}}^\dagger C_2 W (S_{\mathrm{in}}^{-1})^\dagger)\) for
a \(\dagger\)-closed subspace \(W \le M_6(\mathbb{C})\) and Type I normal-form operators
\((C_1, C_2)\) with invertible \((U_{\mathrm{out}}, S_{\mathrm{in}})\), then
\(\dim V(1, 0) = \dim V(0, 1) = \dim(V(1, 0) \cap V(0, 1)) = 4\) is impossible. -/
theorem not_typeI_nine_dim_slices_eq_four_of_inter_eq_four_dagClosed
    {C₁ C₂ Uout Sin : Mat6} {W : Submodule ℂ Mat6} {VP : Submodule ℂ Mat36}
    (hUunit : IsUnit Uout) (hSunit : IsUnit Sin)
    (hC₁_nf : Uout⁻¹ * C₁ * Sin = embedTop36 (horizStack3 1 0))
    (hC₂_nf : Uout⁻¹ * C₂ * Sin = embedTop36 (horizStack3 0 1))
    (hWdag : ∀ Z ∈ W, Zᴴ ∈ W)
    (hVP_C₁ : ∀ Y ∈ VP, ∃ Z ∈ W, topHalf36 (Uoutᴴ * (C₁ * Z) * (Sin⁻¹)ᴴ) = Y)
    (hC₁_VP : ∀ Z ∈ W, topHalf36 (Uoutᴴ * (C₁ * Z) * (Sin⁻¹)ᴴ) ∈ VP)
    (hC₂_VP : ∀ Z ∈ W, topHalf36 (Uoutᴴ * (C₂ * Z) * (Sin⁻¹)ᴴ) ∈ VP)
    (hVP_dim : Module.finrank ℂ VP = 9)
    (hVP_no1 : ∀ Y ∈ VP, Y ≠ 0 → 2 ≤ Y.rank)
    (hV₁₀_dim : Module.finrank ℂ (VP.comap (horizStack3PairLin 1 0)) = 4)
    (hV₀₁_dim : Module.finrank ℂ (VP.comap (horizStack3PairLin 0 1)) = 4)
    (hinter4 : Module.finrank ℂ
      (VP.comap (horizStack3PairLin 1 0) ⊓ VP.comap (horizStack3PairLin 0 1) :
        Submodule ℂ Mat3) = 4) : False := by
  have hUdet : IsUnit Uout.det := (Matrix.isUnit_iff_isUnit_det Uout).mp hUunit
  have hSdet : IsUnit Sin.det := (Matrix.isUnit_iff_isUnit_det Sin).mp hSunit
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
  let G₁₁ : Mat3 := topLeft3 (Uoutᴴ * Uout)
  have hGunit : IsUnit G₁₁ := isUnit_topLeft3_conjTranspose_mul_self hUunit
  have hGdet : IsUnit G₁₁.det := (Matrix.isUnit_iff_isUnit_det G₁₁).mp hGunit
  let mulGinv : Mat36 →ₗ[ℂ] Mat36 :=
    { toFun := fun Y ↦ G₁₁⁻¹ * Y
      map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
      map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ }
  have hmulGinv_inj : Function.Injective mulGinv := fun A B h ↦ by
    change G₁₁⁻¹ * A = G₁₁⁻¹ * B at h
    have hmul := congrArg (fun Y : Mat36 ↦ G₁₁ * Y) h
    simpa only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv G₁₁ hGdet, Matrix.one_mul] using hmul
  let Vhat : Submodule ℂ Mat36 := VP.map mulGinv
  have hVhat_dim : Module.finrank ℂ Vhat = 9 := by
    have hinj : Function.Injective (mulGinv.domRestrict VP) :=
      hmulGinv_inj.comp Subtype.val_injective
    rw [show Vhat = VP.map mulGinv from rfl, ← LinearMap.range_domRestrict,
      LinearMap.finrank_range_of_inj hinj, hVP_dim]
  have hVhat_no1 : ∀ Y ∈ Vhat, Y ≠ 0 → 2 ≤ Y.rank := by
    rintro _ ⟨Y, hYVP, rfl⟩ hne
    have hYne : Y ≠ 0 := fun h0 ↦ hne (by simp [mulGinv, h0])
    have hGinv_det : IsUnit (G₁₁⁻¹).det :=
      (Matrix.isUnit_iff_isUnit_det G₁₁⁻¹).mp (Matrix.isUnit_nonsing_inv_iff.mpr hGunit)
    change 2 ≤ (G₁₁⁻¹ * Y).rank
    rw [Matrix.rank_mul_eq_right_of_isUnit_det G₁₁⁻¹ Y hGinv_det]
    exact hVP_no1 Y hYVP hYne
  let Wtilde : Submodule ℂ Mat6 := W.map (rectTwoSidedMul Sin⁻¹ (Sin⁻¹)ᴴ)
  have hWtilde_dag : ∀ Zt ∈ Wtilde, Ztᴴ ∈ Wtilde := by
    rintro _ ⟨Z, hZW, rfl⟩
    refine ⟨Zᴴ, hWdag Z hZW, ?_⟩
    change Sin⁻¹ * Zᴴ * (Sin⁻¹)ᴴ = (Sin⁻¹ * Z * (Sin⁻¹)ᴴ)ᴴ
    simp [conjTranspose_mul, Matrix.mul_assoc]
  have htop_eq : ∀ Z : Mat6,
      G₁₁⁻¹ * topHalf36 (Uoutᴴ * (C₁ * Z) * (Sin⁻¹)ᴴ) =
        topHalf36 (Sin⁻¹ * Z * (Sin⁻¹)ᴴ) := fun Z ↦ by
    have h1 : Uoutᴴ * (C₁ * Z) * (Sin⁻¹)ᴴ =
        (Uoutᴴ * Uout) * embedTop36 (horizStack3 1 0) * (Sin⁻¹ * Z * (Sin⁻¹)ᴴ) := by
      rw [hC₁_fac]; simp only [Matrix.mul_assoc]
    rw [h1, topHalf36_mul_embedTop36_left, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul G₁₁ hGdet,
      Matrix.one_mul]
  have hbot_eq : ∀ Z : Mat6,
      G₁₁⁻¹ * topHalf36 (Uoutᴴ * (C₂ * Z) * (Sin⁻¹)ᴴ) =
        botHalf36 (Sin⁻¹ * Z * (Sin⁻¹)ᴴ) := fun Z ↦ by
    have h1 : Uoutᴴ * (C₂ * Z) * (Sin⁻¹)ᴴ =
        (Uoutᴴ * Uout) * embedTop36 (horizStack3 0 1) * (Sin⁻¹ * Z * (Sin⁻¹)ᴴ) := by
      rw [hC₂_fac]; simp only [Matrix.mul_assoc]
    rw [h1, topHalf36_mul_embedTop36_right, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul G₁₁ hGdet,
      Matrix.one_mul]
  have hVhat_top : ∀ Y ∈ Vhat, ∃ Zt ∈ Wtilde, topHalf36 Zt = Y := by
    rintro _ ⟨Y, hYVP, rfl⟩
    obtain ⟨Z, hZW, rfl⟩ := hVP_C₁ Y hYVP
    exact ⟨Sin⁻¹ * Z * (Sin⁻¹)ᴴ, ⟨Z, hZW, rfl⟩, (htop_eq Z).symm⟩
  have htop_Vhat : ∀ Zt ∈ Wtilde, topHalf36 Zt ∈ Vhat := by
    rintro _ ⟨Z, hZW, rfl⟩
    exact ⟨topHalf36 (Uoutᴴ * (C₁ * Z) * (Sin⁻¹)ᴴ), hC₁_VP Z hZW, htop_eq Z⟩
  have hbot_Vhat : ∀ Zt ∈ Wtilde, botHalf36 Zt ∈ Vhat := by
    rintro _ ⟨Z, hZW, rfl⟩
    exact ⟨topHalf36 (Uoutᴴ * (C₂ * Z) * (Sin⁻¹)ᴴ), hC₂_VP Z hZW, hbot_eq Z⟩
  have hslice_map : ∀ u v : ℂ,
      Vhat.comap (horizStack3PairLin u v) =
        (VP.comap (horizStack3PairLin u v)).map (LinearMap.mulLeft ℂ G₁₁⁻¹) := fun u v ↦ by
    ext M; constructor
    · rintro ⟨Y, hYVP, hEq⟩
      refine ⟨G₁₁ * M, ?_, ?_⟩
      · change horizStack3 (u • (G₁₁ * M)) (v • (G₁₁ * M)) ∈ VP
        have h1 : G₁₁ * horizStack3 (u • M) (v • M) = Y := by
          have := congrArg (G₁₁ * ·) hEq.symm
          simpa [mulGinv, horizStack3PairLin, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv G₁₁ hGdet] using this
        rw [mul_horizStack3, Matrix.mul_smul, Matrix.mul_smul] at h1
        rwa [h1]
      · change G₁₁⁻¹ * (G₁₁ * M) = M
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G₁₁ hGdet, Matrix.one_mul]
    · rintro ⟨N, hNVP, rfl⟩
      refine ⟨horizStack3PairLin u v N, hNVP, ?_⟩
      change G₁₁⁻¹ * horizStack3 (u • N) (v • N) = horizStack3 (u • (G₁₁⁻¹ * N)) (v • (G₁₁⁻¹ * N))
      rw [mul_horizStack3, Matrix.mul_smul, Matrix.mul_smul]
  have hmul3_inj : Function.Injective (LinearMap.mulLeft ℂ G₁₁⁻¹ : Mat3 →ₗ[ℂ] Mat3) :=
    fun A B h ↦ by
      have := congrArg (G₁₁ * ·) h
      simpa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv G₁₁ hGdet] using this
  let Ihat : Submodule ℂ Mat3 := Vhat.comap (horizStack3PairLin 1 0)
  have hV₁₀_eq_V₀₁ : VP.comap (horizStack3PairLin 1 0) = VP.comap (horizStack3PairLin 0 1) := by
    have h1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left :
      VP.comap (horizStack3PairLin 1 0) ⊓ VP.comap (horizStack3PairLin 0 1) ≤ _) (by omega)
    have h2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right :
      VP.comap (horizStack3PairLin 1 0) ⊓ VP.comap (horizStack3PairLin 0 1) ≤ _) (by omega)
    exact h1.symm.trans h2
  have hIhat_01 : Vhat.comap (horizStack3PairLin 0 1) = Ihat := by
    rw [hslice_map 0 1, ← hV₁₀_eq_V₀₁, ← hslice_map 1 0]
  have hIhat_dim : Module.finrank ℂ Ihat = 4 := by
    have hinj : Function.Injective
        ((LinearMap.mulLeft ℂ G₁₁⁻¹).domRestrict (VP.comap (horizStack3PairLin 1 0))) :=
      hmul3_inj.comp Subtype.val_injective
    rw [show Ihat = Vhat.comap (horizStack3PairLin 1 0) from rfl, hslice_map 1 0,
      ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj, hV₁₀_dim]
  exact not_typeI_common_slice_in_normalized_coordinates hWtilde_dag hVhat_top htop_Vhat
    hbot_Vhat hVhat_dim hVhat_no1 rfl hIhat_01 hIhat_dim

/-! ### Combined nine-dimensional Type I obstruction -/

/-- **Combined nine-dimensional Type I pencil obstruction.** No \(9\)-dimensional
rank-\(1\)-avoiding subspace \(V_{P'} \le M_{3 \times 6}(\mathbb{C})\) realized by a
\(\dagger\)-closed subspace \(W \le M_6(\mathbb{C})\) in adapted Type I coordinates can satisfy
\(\dim_{\mathbb{C}} V(u, v) = 4\) for all \((u, v) \neq (0, 0)\). -/
theorem not_typeI_nine_dim_slices_eq_four_of_dagClosed
    {C₁ C₂ Uout Sin : Mat6} {W : Submodule ℂ Mat6} {VP : Submodule ℂ Mat36}
    (hUunit : IsUnit Uout) (hSunit : IsUnit Sin)
    (hC₁_nf : Uout⁻¹ * C₁ * Sin = embedTop36 (horizStack3 1 0))
    (hC₂_nf : Uout⁻¹ * C₂ * Sin = embedTop36 (horizStack3 0 1))
    (hWdag : ∀ Z ∈ W, Zᴴ ∈ W)
    (hVP_C₁ : ∀ Y ∈ VP, ∃ Z ∈ W, topHalf36 (Uoutᴴ * (C₁ * Z) * (Sin⁻¹)ᴴ) = Y)
    (hC₁_VP : ∀ Z ∈ W, topHalf36 (Uoutᴴ * (C₁ * Z) * (Sin⁻¹)ᴴ) ∈ VP)
    (hC₂_VP : ∀ Z ∈ W, topHalf36 (Uoutᴴ * (C₂ * Z) * (Sin⁻¹)ᴴ) ∈ VP)
    (hVP_dim : Module.finrank ℂ VP = 9)
    (hVP_no1 : ∀ Y ∈ VP, Y ≠ 0 → 2 ≤ Y.rank)
    (hslice4 : ∀ u v : ℂ, u ≠ 0 ∨ v ≠ 0 →
      Module.finrank ℂ (VP.comap (horizStack3PairLin u v)) = 4) : False := by
  have hgrass := finrank_typeI_grassmann_core VP
  have hV₁₀ := hslice4 1 0 (Or.inl one_ne_zero)
  have hV₀₁ := hslice4 0 1 (Or.inr one_ne_zero)
  have hV₁₁ := hslice4 1 1 (Or.inl one_ne_zero)
  have hinter_le4 : Module.finrank ℂ
      (VP.comap (horizStack3PairLin 1 0) ⊓ VP.comap (horizStack3PairLin 0 1) :
        Submodule ℂ Mat3) ≤ 4 :=
    (Submodule.finrank_mono inf_le_left).trans_eq hV₁₀
  rcases (show Module.finrank ℂ (VP.comap (horizStack3PairLin 1 0) ⊓
      VP.comap (horizStack3PairLin 0 1) : Submodule ℂ Mat3) = 3 ∨
    Module.finrank ℂ (VP.comap (horizStack3PairLin 1 0) ⊓
      VP.comap (horizStack3PairLin 0 1) : Submodule ℂ Mat3) = 4 by omega) with h3 | h4
  · exact not_typeI_nine_dim_slices_eq_four_of_inter_eq_three hVP_dim hVP_no1 hslice4 h3
  · exact not_typeI_nine_dim_slices_eq_four_of_inter_eq_four_dagClosed
      hUunit hSunit hC₁_nf hC₂_nf hWdag hVP_C₁ hC₁_VP hC₂_VP hVP_dim hVP_no1 hV₁₀ hV₀₁ h4

end Kraus

end
