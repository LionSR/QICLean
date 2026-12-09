/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityGramCompression

/-!
# Adapted Type I coordinates and \(3 \times 6\) block stacking at \(D = 6\)

Constructs the horizontal \(3 \times 6\) block-stacking maps and the adapted Type I coordinate
basis for a pair of rank-\(3\) operators \(C_1, C_2 \in M_6(\mathbb{C})\) annihilated on the left
by a rank-\(3\) orthogonal projection \(Q'\) with \(\ker C_1 \cap \ker C_2 = \{0\}\):

* `Kraus.horizStack3` and `Kraus.horizStack3PairLin` — horizontal \(3 \times 6\) block
  concatenation \((A \mid B)\) and the linear embedding \(M \mapsto (u M \mid v M)\);
* `Kraus.topHalf36`, `Kraus.embedTop36`, and `Kraus.topHalf36Lin` — extraction of the top
  \(3 \times 6\) block of a \(6 \times 6\) matrix and zero-padded embedding into the top rows;
* `Kraus.exists_typeI_adapted_basis` — invertible matrices \(U_{\mathrm{out}}, S_{\mathrm{in}}
  \in M_6(\mathbb{C})\) placing \(C_1, C_2\) into the Type I normal form
  \(U_{\mathrm{out}}^{-1} C_1 S_{\mathrm{in}} = \begin{pmatrix} I_3 & 0 \\ 0 & 0 \end{pmatrix}\),
  \(U_{\mathrm{out}}^{-1} C_2 S_{\mathrm{in}} = \begin{pmatrix} 0 & I_3 \\ 0 & 0 \end{pmatrix}\)
  with the last three columns of \(U_{\mathrm{out}}\) lying in \(\operatorname{ran}(Q')\).

These coordinate constructions support the \(D = 6\) Type I pencil slice invariants; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.horizStack3`
* `Kraus.topHalf36`
* `Kraus.embedTop36`
* `Kraus.topHalf36Lin`
* `Kraus.horizStack3PairLin`
* `Kraus.horizStack3PairLin_inj`
* `Kraus.rank_horizStack3_pair`
* `Kraus.rank_mul_of_isUnit`
* `Kraus.rank_topHalf36_of_bot_eq_zero`
* `Kraus.exists_typeI_adapted_basis`

## References

* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Mat36" => Matrix (Fin 3) (Fin 6) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Horizontal \(3 \times 6\) block stacking and rank preservation -/

/-- Horizontal block concatenation \((A \mid B) \in M_{3 \times 6}(\mathbb{C})\) of two
\(3 \times 3\) complex matrices. -/
def horizStack3 (A B : Mat3) : Mat36 :=
  fun i j ↦ if h : j.val < 3 then A i ⟨j.val, h⟩ else B i ⟨j.val - 3, by omega⟩

/-- Extraction of the top \(3 \times 6\) block of a \(6 \times 6\) complex matrix. -/
def topHalf36 (X : Mat6) : Mat36 := fun i j ↦ X ⟨i.val, by omega⟩ j

/-- Embedding of a \(3 \times 6\) complex matrix into the top three rows of a \(6 \times 6\)
complex matrix, with zeros in the bottom three rows. -/
def embedTop36 (Y : Mat36) : Mat6 :=
  fun i j ↦ if hi : i.val < 3 then Y ⟨i.val, hi⟩ j else 0

/-- Linear map extracting the top \(3 \times 6\) block of a \(6 \times 6\) complex matrix. -/
def topHalf36Lin : Mat6 →ₗ[ℂ] Mat36 where
  toFun := topHalf36
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear map \(M \mapsto (u M \mid v M)\) embedding \(M_3(\mathbb{C})\) into
\(M_{3 \times 6}(\mathbb{C})\). -/
def horizStack3PairLin (u v : ℂ) : Mat3 →ₗ[ℂ] Mat36 where
  toFun M := horizStack3 (u • M) (v • M)
  map_add' A B := by
    ext i j; by_cases h : j.val < 3 <;> simp [horizStack3, h] <;> ring
  map_smul' c A := by
    ext i j; by_cases h : j.val < 3 <;> simp [horizStack3, h] <;> ring

/-- Injectivity of \(M \mapsto (u M \mid v M)\) whenever \((u, v) \neq (0, 0)\). -/
lemma horizStack3PairLin_inj {u v : ℂ} (huv : u ≠ 0 ∨ v ≠ 0) :
    Function.Injective (horizStack3PairLin u v) := by
  intro A B h
  ext i j
  rcases huv with hu | hv
  · have h1 := congrFun (congrFun h i) ⟨j.val, by omega⟩
    simp only [horizStack3PairLin, LinearMap.coe_mk, AddHom.coe_mk, horizStack3, j.isLt,
        ↓reduceDIte,
      Matrix.smul_apply, smul_eq_mul] at h1
    exact mul_left_cancel₀ hu h1
  · have h1 := congrFun (congrFun h i) ⟨j.val + 3, by omega⟩
    simp only [horizStack3PairLin, LinearMap.coe_mk, AddHom.coe_mk, horizStack3,
      show ¬ (j.val + 3 < 3) by omega, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul] at h1
    have hj : (⟨j.val + 3 - 3, by omega⟩ : Fin 3) = j :=
        Fin.ext (show j.val + 3 - 3 = j.val by omega)
    rw [hj] at h1; exact mul_left_cancel₀ hv h1

/-- Rank preservation \(\operatorname{rank}(u M \mid v M) = \operatorname{rank}(M)\) whenever
\((u, v) \neq (0, 0)\). -/
lemma rank_horizStack3_pair {u v : ℂ} (huv : u ≠ 0 ∨ v ≠ 0) (M : Mat3) :
    (horizStack3 (u • M) (v • M)).rank = M.rank := by
  have hran : LinearMap.range (horizStack3 (u • M) (v • M)).mulVecLin =
      LinearMap.range M.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      refine ⟨fun k ↦ u * w ⟨k.val, by omega⟩ + v * w ⟨k.val + 3, by omega⟩, ?_⟩
      ext i
      simp only [mulVecLin_apply, mulVec, dotProduct, horizStack3, Fin.sum_univ_six,
        Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
      norm_num; ring
    · rintro _ ⟨w, rfl⟩
      rcases huv with hu | hv
      · refine ⟨fun j ↦ if h : j.val < 3 then u⁻¹ * w ⟨j.val, h⟩ else 0, ?_⟩
        ext i
        simp only [mulVecLin_apply, mulVec, dotProduct, horizStack3, Fin.sum_univ_six,
          Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
        norm_num; field_simp [hu]
      · refine ⟨fun j ↦ if j.val < 3 then 0 else v⁻¹ * w ⟨j.val - 3, by omega⟩, ?_⟩
        ext i
        simp only [mulVecLin_apply, mulVec, dotProduct, horizStack3, Fin.sum_univ_six,
          Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
        norm_num; field_simp [hv]
  simp only [← Matrix.finrank_range_mulVecLin]; change Module.finrank ℂ (LinearMap.range
      (horizStack3 (u • M) (v • M)).mulVecLin) =
    Module.finrank ℂ (LinearMap.range M.mulVecLin)
  rw [hran]

private lemma isUnit_of_forall_mulVec_eq_zero {M : Mat6}
    (hinj : ∀ v : Fin 6 → ℂ, M *ᵥ v = 0 → v = 0) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hvne (hinj v hv0)

/-- Two-sided multiplication by invertible \(6 \times 6\) matrices preserves matrix rank. -/
lemma rank_mul_of_isUnit {A B X : Mat6} (hA : IsUnit A) (hB : IsUnit B) :
    (A * X * B).rank = X.rank := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det B (A * X) ((Matrix.isUnit_iff_isUnit_det B).mp hB),
    Matrix.rank_mul_eq_right_of_isUnit_det A X ((Matrix.isUnit_iff_isUnit_det A).mp hA)]

/-- If the bottom three rows of \(Y \in M_6(\mathbb{C})\) vanish, then
\(\operatorname{rank}(\mathrm{top}_{3 \times 6}(Y)) = \operatorname{rank}(Y)\). -/
lemma rank_topHalf36_of_bot_eq_zero {Y : Mat6}
    (hbot : ∀ a : Fin 3, ∀ j : Fin 6, Y ⟨a.val + 3, by omega⟩ j = 0) :
    (topHalf36 Y).rank = Y.rank := by
  have hker : LinearMap.ker (topHalf36 Y).mulVecLin = LinearMap.ker Y.mulVecLin := by
    ext v; simp only [LinearMap.mem_ker, mulVecLin_apply]; constructor
    · intro hv; ext i
      by_cases hi : i.val < 3
      · have h1 := congrFun hv ⟨i.val, hi⟩
        simpa [topHalf36, mulVec, dotProduct] using h1
      · have hi' : i = ⟨(i.val - 3) + 3, by omega⟩ :=
          Fin.ext (show i.val = (i.val - 3) + 3 by omega)
        rw [hi', mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hbot ⟨i.val - 3, by omega⟩ j, zero_mul]
    · intro hv; ext a
      have h1 := congrFun hv ⟨a.val, by omega⟩
      simpa [topHalf36, mulVec, dotProduct] using h1
  have hr1 := LinearMap.finrank_range_add_finrank_ker (topHalf36 Y).mulVecLin
  have hr2 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  rw [hker] at hr1
  simp only [Matrix.finrank_range_mulVecLin] at hr1; change (topHalf36 Y).rank + _ = _ at hr1
  simp only [Matrix.finrank_range_mulVecLin] at hr2; change Y.rank + _ = _ at hr2
  omega

/-! ### Adapted Type I coordinate construction -/

private lemma range_mulVecLin_eq_of_mul_eq_tc {P C : Mat6} (hPC : P * C = C)
    (hr : C.rank = P.rank) : LinearMap.range C.mulVecLin = LinearMap.range P.mulVecLin :=
  Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨v, rfl⟩; exact ⟨C *ᵥ v, by simp only [mulVecLin_apply, mulVec_mulVec, hPC]⟩)
    (by rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, hr])

private lemma finrank_ker_mulVecLin_eq_three_tc {C : Mat6} (hC : C.rank = 3) :
    Module.finrank ℂ (LinearMap.ker C.mulVecLin) = 3 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn; omega

/-- **Adapted Type I basis construction.** Given a rank-\(3\) orthogonal projection
\(Q' \in M_6(\mathbb{C})\) and rank-\(3\) operators \(C_1, C_2 \in M_6(\mathbb{C})\) with
\(Q' C_1 = Q' C_2 = 0\) and \(\ker C_1 \cap \ker C_2 = \{0\}\), there exist invertible
\(U_{\mathrm{out}}, S_{\mathrm{in}} \in M_6(\mathbb{C})\) placing \(C_1, C_2\) into the standard
Type I block form \(U_{\mathrm{out}}^{-1} C_1 S_{\mathrm{in}} = \begin{pmatrix} I_3 & 0 \\
0 & 0 \end{pmatrix}\) and \(U_{\mathrm{out}}^{-1} C_2 S_{\mathrm{in}} = \begin{pmatrix} 0 & I_3 \\
0 & 0 \end{pmatrix}\) while keeping the last three columns of \(U_{\mathrm{out}}\) inside
\(\operatorname{ran}(Q')\). -/
theorem exists_typeI_adapted_basis {Q' C₁ C₂ : Mat6}
    (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hQ'C₁ : Q' * C₁ = 0) (hQ'C₂ : Q' * C₂ = 0)
    (hC₁3 : C₁.rank = 3) (hC₂3 : C₂.rank = 3)
    (hdisj : (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
      Submodule ℂ (Fin 6 → ℂ)) = ⊥) :
    ∃ Uout Sin : Mat6, IsUnit Uout ∧ IsUnit Sin ∧
      Uout⁻¹ * C₁ * Sin = embedTop36 (horizStack3 1 0) ∧
      Uout⁻¹ * C₂ * Sin = embedTop36 (horizStack3 0 1) ∧
      (∀ a : Fin 3, Q' *ᵥ Uout.col ⟨a.val + 3, by omega⟩ = Uout.col ⟨a.val + 3, by omega⟩) := by
  set P' : Mat6 := 1 - Q'
  have hP'3 : P'.rank = 3 := by rw [rank_one_sub_idem hQ'idem, hQ'3]
  have hP'C₁ : P' * C₁ = C₁ := by simp [P', sub_mul, hQ'C₁]
  have hP'C₂ : P' * C₂ = C₂ := by simp [P', sub_mul, hQ'C₂]
  have hranC₁ := range_mulVecLin_eq_of_mul_eq_tc hP'C₁ (hC₁3.trans hP'3.symm)
  have hranC₂ := range_mulVecLin_eq_of_mul_eq_tc hP'C₂ (hC₂3.trans hP'3.symm)
  have hkerC₁3 := finrank_ker_mulVecLin_eq_three_tc hC₁3
  have hkerC₂3 := finrank_ker_mulVecLin_eq_three_tc hC₂3
  let bKer2 : Module.Basis (Fin 3) ℂ (LinearMap.ker C₂.mulVecLin) :=
    Module.finBasisOfFinrankEq ℂ _ hkerC₂3
  let bQ' : Module.Basis (Fin 3) ℂ (LinearMap.range Q'.mulVecLin) :=
    Module.finBasisOfFinrankEq ℂ _ ((Matrix.finrank_range_mulVecLin _).trans hQ'3)
  let e : Fin 3 → (Fin 6 → ℂ) := fun a ↦ (bKer2 a).val
  let u : Fin 3 → (Fin 6 → ℂ) := fun a ↦ C₁ *ᵥ e a
  let z : Fin 3 → (Fin 6 → ℂ) := fun a ↦ (bQ' a).val
  let g₂ : LinearMap.ker C₁.mulVecLin →ₗ[ℂ] LinearMap.range P'.mulVecLin :=
    (C₂.mulVecLin.domRestrict (LinearMap.ker C₁.mulVecLin)).codRestrict
      (LinearMap.range P'.mulVecLin) fun v ↦ hranC₂ ▸ ⟨v.val, rfl⟩
  have hg₂_inj : Function.Injective g₂ := (injective_iff_map_eq_zero _).mpr fun v hv ↦
    Subtype.ext <| (Submodule.mem_bot ℂ).mp <| hdisj ▸ ⟨v.property, congrArg Subtype.val hv⟩
  let e₂ : LinearMap.ker C₁.mulVecLin ≃ₗ[ℂ] LinearMap.range P'.mulVecLin :=
    LinearEquiv.ofBijective g₂ ⟨hg₂_inj, LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hg₂_inj).trans
        (by rw [Matrix.finrank_range_mulVecLin]; omega)))⟩
  let f : Fin 3 → (Fin 6 → ℂ) := fun a ↦ (e₂.symm ⟨u a, hranC₁ ▸ ⟨e a, rfl⟩⟩).val
  have he_ker2 : ∀ a, C₂ *ᵥ e a = 0 := fun a ↦ (bKer2 a).property
  have hf_ker1 : ∀ a, C₁ *ᵥ f a = 0 := fun a ↦ (e₂.symm ⟨u a, hranC₁ ▸ ⟨e a, rfl⟩⟩).property
  have hf_map2 : ∀ a, C₂ *ᵥ f a = u a := fun a ↦
    congrArg Subtype.val (e₂.apply_symm_apply ⟨u a, hranC₁ ▸ ⟨e a, rfl⟩⟩)
  have hz_fix : ∀ a, Q' *ᵥ z a = z a := fun a ↦ by
    obtain ⟨w, hw⟩ := (bQ' a).property
    change Q' *ᵥ (bQ' a).val = (bQ' a).val
    rw [← hw, mulVecLin_apply, mulVec_mulVec, hQ'idem]
  have hu_kill : ∀ a, Q' *ᵥ u a = 0 := fun a ↦ by
    change Q' *ᵥ (C₁ *ᵥ e a) = 0; rw [mulVec_mulVec, hQ'C₁, zero_mulVec]
  let Sin : Mat6 := fun i j ↦
    if hj : j.val < 3 then e ⟨j.val, hj⟩ i else f ⟨j.val - 3, by omega⟩ i
  let Uout : Mat6 := fun i j ↦
    if hj : j.val < 3 then u ⟨j.val, hj⟩ i else z ⟨j.val - 3, by omega⟩ i
  have hSin_mulVec : ∀ v : Fin 6 → ℂ,
      Sin *ᵥ v = (∑ a : Fin 3, v ⟨a.val, by omega⟩ • e a) +
        (∑ a : Fin 3, v ⟨a.val + 3, by omega⟩ • f a) := fun v ↦ by
    ext i
    simp only [mulVec, dotProduct, Sin, Fin.sum_univ_six, Fin.sum_univ_three,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    norm_num; ring
  have hUout_mulVec : ∀ v : Fin 6 → ℂ,
      Uout *ᵥ v = (∑ a : Fin 3, v ⟨a.val, by omega⟩ • u a) +
        (∑ a : Fin 3, v ⟨a.val + 3, by omega⟩ • z a) := fun v ↦ by
    ext i
    simp only [mulVec, dotProduct, Uout, Fin.sum_univ_six, Fin.sum_univ_three,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    norm_num; ring
  have hker_e_eq : ∀ c : Fin 3 → ℂ, (∑ a : Fin 3, c a • e a) = 0 → ∀ a, c a = 0 := fun c hc ↦ by
    have hc' : (∑ a : Fin 3, c a • bKer2 a : LinearMap.ker C₂.mulVecLin) = 0 :=
      Subtype.ext (by simpa [e, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hc)
    exact Fintype.linearIndependent_iff.mp bKer2.linearIndependent c hc'
  have hker_z_eq : ∀ c : Fin 3 → ℂ, (∑ a : Fin 3, c a • z a) = 0 → ∀ a, c a = 0 := fun c hc ↦ by
    have hc' : (∑ a : Fin 3, c a • bQ' a : LinearMap.range Q'.mulVecLin) = 0 :=
      Subtype.ext (by simpa [z, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hc)
    exact Fintype.linearIndependent_iff.mp bQ'.linearIndependent c hc'
  have hker_u_eq : ∀ c : Fin 3 → ℂ, (∑ a : Fin 3, c a • u a) = 0 → ∀ a, c a = 0 := fun c hc ↦ by
    let x : Fin 6 → ℂ := ∑ a : Fin 3, c a • e a
    have hx1 : x ∈ LinearMap.ker C₁.mulVecLin := by
      change C₁ *ᵥ (∑ a : Fin 3, c a • e a) = 0
      rw [mulVec_sum]; simpa [mulVec_smul, u] using hc
    have hx2 : x ∈ LinearMap.ker C₂.mulVecLin := by
      change C₂ *ᵥ (∑ a : Fin 3, c a • e a) = 0
      rw [mulVec_sum]; exact Finset.sum_eq_zero fun a _ ↦ by rw [mulVec_smul, he_ker2, smul_zero]
    exact hker_e_eq c ((Submodule.mem_bot ℂ).mp (hdisj ▸ ⟨hx1, hx2⟩))
  have hSunit : IsUnit Sin := isUnit_of_forall_mulVec_eq_zero fun v hv ↦ by
    rw [hSin_mulVec] at hv
    set x₁ : Fin 6 → ℂ := ∑ a : Fin 3, v ⟨a.val, by omega⟩ • e a
    set x₂ : Fin 6 → ℂ := ∑ a : Fin 3, v ⟨a.val + 3, by omega⟩ • f a
    have hx₁2 : x₁ ∈ LinearMap.ker C₂.mulVecLin := by
      change C₂ *ᵥ x₁ = 0
      rw [mulVec_sum]; exact Finset.sum_eq_zero fun a _ ↦ by rw [mulVec_smul, he_ker2, smul_zero]
    have hx₂1 : x₂ ∈ LinearMap.ker C₁.mulVecLin := by
      change C₁ *ᵥ x₂ = 0
      rw [mulVec_sum]; exact Finset.sum_eq_zero fun a _ ↦ by rw [mulVec_smul, hf_ker1, smul_zero]
    have hx₁_eq : x₁ = -x₂ := eq_neg_of_add_eq_zero_left hv
    have hx₁0 : x₁ = 0 := (Submodule.mem_bot ℂ).mp
      (hdisj ▸ ⟨hx₁_eq ▸ Submodule.neg_mem _ hx₂1, hx₁2⟩)
    have hx₂0 : x₂ = 0 := by rw [hx₁0, zero_add] at hv; exact hv
    have hc1 := hker_e_eq (fun a ↦ v ⟨a.val, by omega⟩) hx₁0
    have hc2 : ∀ a : Fin 3, v ⟨a.val + 3, by omega⟩ = 0 := hker_u_eq _ <| by
      have h0 : C₂ *ᵥ x₂ = 0 := by rw [hx₂0, mulVec_zero]
      rw [mulVec_sum] at h0; simpa [mulVec_smul, hf_map2] using h0
    ext j; by_cases hj : j.val < 3
    · exact hc1 ⟨j.val, hj⟩
    · have hj' : j = ⟨(j.val - 3) + 3, by omega⟩ := Fin.ext (show j.val = (j.val - 3) + 3 by omega)
      rw [hj']; exact hc2 ⟨j.val - 3, by omega⟩
  have hUunit : IsUnit Uout := isUnit_of_forall_mulVec_eq_zero fun v hv ↦ by
    rw [hUout_mulVec] at hv
    set y₁ : Fin 6 → ℂ := ∑ a : Fin 3, v ⟨a.val, by omega⟩ • u a
    set y₂ : Fin 6 → ℂ := ∑ a : Fin 3, v ⟨a.val + 3, by omega⟩ • z a
    have hy₂0 : y₂ = 0 := by
      have h0 : Q' *ᵥ (y₁ + y₂) = 0 := by rw [hv, mulVec_zero]
      rw [mulVec_add, mulVec_sum, mulVec_sum] at h0
      have h1 : ∑ a : Fin 3, Q' *ᵥ (v ⟨a.val, by omega⟩ • u a) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [mulVec_smul, hu_kill, smul_zero]
      have h2 : ∑ a : Fin 3, Q' *ᵥ (v ⟨a.val + 3, by omega⟩ • z a) = y₂ :=
        Finset.sum_congr rfl fun a _ ↦ by rw [mulVec_smul, hz_fix]
      rw [h1, h2, zero_add] at h0; exact h0
    have hy₁0 : y₁ = 0 := by rw [hy₂0, add_zero] at hv; exact hv
    have hc1 := hker_u_eq (fun a ↦ v ⟨a.val, by omega⟩) hy₁0
    have hc2 := hker_z_eq (fun a ↦ v ⟨a.val + 3, by omega⟩) hy₂0
    ext j; by_cases hj : j.val < 3
    · exact hc1 ⟨j.val, hj⟩
    · have hj' : j = ⟨(j.val - 3) + 3, by omega⟩ := Fin.ext (show j.val = (j.val - 3) + 3 by omega)
      rw [hj']; exact hc2 ⟨j.val - 3, by omega⟩
  have hUdet : IsUnit Uout.det := (Matrix.isUnit_iff_isUnit_det Uout).mp hUunit
  have hC₁_eq : C₁ * Sin = Uout * embedTop36 (horizStack3 1 0) := Matrix.ext fun i j ↦ by
    have hL : (C₁ * Sin) i j = (C₁ *ᵥ Sin.col j) i := by simp [Matrix.mul_apply, mulVec, dotProduct]
    have hR : (Uout * embedTop36 (horizStack3 1 0)) i j =
        (Uout *ᵥ (embedTop36 (horizStack3 1 0)).col j) i := by
      simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [hL, hR]
    by_cases hj : j.val < 3
    · have hcolS : Sin.col j = e ⟨j.val, hj⟩ := by
        ext k; rw [Matrix.col_apply]; simp only [Sin, hj, ↓reduceDIte]
      have hcolE : (embedTop36 (horizStack3 1 0)).col j = Pi.single j (1 : ℂ) := by
        ext k; rw [Matrix.col_apply]; by_cases hk : k.val < 3
        · simp only [embedTop36, horizStack3, hk, hj, ↓reduceDIte, Pi.single_apply]
          by_cases hkj : k = j
          · subst hkj; simp
          · have hne : (⟨k.val, hk⟩ : Fin 3) ≠ ⟨j.val, hj⟩ := fun h ↦
              hkj (Fin.ext (show k.val = j.val from congrArg (Fin.val : Fin 3 → ℕ) h))
            simp [one_apply_ne hne, hkj]
        · have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
          simp only [embedTop36, hk, ↓reduceDIte, Pi.single_eq_of_ne hkj]
      rw [hcolS, hcolE, mulVec_single_one, Matrix.col_apply]
      simp only [Uout, hj, ↓reduceDIte, u]
    · have hcolS : Sin.col j = f ⟨j.val - 3, by omega⟩ := by
        ext k; rw [Matrix.col_apply]; simp only [Sin, hj, ↓reduceDIte]
      have hcolE : (embedTop36 (horizStack3 1 0)).col j = 0 := by
        ext k; rw [Matrix.col_apply]; by_cases hk : k.val < 3 <;>
          simp only [embedTop36, horizStack3, hk, hj, ↓reduceDIte,
            Matrix.zero_apply, Pi.zero_apply]
      rw [hcolS, hcolE, hf_ker1, mulVec_zero]
  have hC₂_eq : C₂ * Sin = Uout * embedTop36 (horizStack3 0 1) := Matrix.ext fun i j ↦ by
    have hL : (C₂ * Sin) i j = (C₂ *ᵥ Sin.col j) i := by simp [Matrix.mul_apply, mulVec, dotProduct]
    have hR : (Uout * embedTop36 (horizStack3 0 1)) i j =
        (Uout *ᵥ (embedTop36 (horizStack3 0 1)).col j) i := by
      simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [hL, hR]
    by_cases hj : j.val < 3
    · have hcolS : Sin.col j = e ⟨j.val, hj⟩ := by
        ext k; rw [Matrix.col_apply]; simp only [Sin, hj, ↓reduceDIte]
      have hcolE : (embedTop36 (horizStack3 0 1)).col j = 0 := by
        ext k; rw [Matrix.col_apply]; by_cases hk : k.val < 3 <;>
          simp only [embedTop36, horizStack3, hk, hj, ↓reduceDIte,
            Matrix.zero_apply, Pi.zero_apply]
      rw [hcolS, hcolE, he_ker2, mulVec_zero]
    · have hcolS : Sin.col j = f ⟨j.val - 3, by omega⟩ := by
        ext k; rw [Matrix.col_apply]; simp only [Sin, hj, ↓reduceDIte]
      have hcolE : (embedTop36 (horizStack3 0 1)).col j =
          Pi.single (⟨j.val - 3, by omega⟩ : Fin 6) (1 : ℂ) := by
        ext k; rw [Matrix.col_apply]; by_cases hk : k.val < 3
        · simp only [embedTop36, horizStack3, hk, hj, ↓reduceDIte, Pi.single_apply]
          by_cases hkj : k = (⟨j.val - 3, by omega⟩ : Fin 6)
          · have heq : (⟨k.val, hk⟩ : Fin 3) = ⟨j.val - 3, by omega⟩ :=
              Fin.ext (show k.val = j.val - 3 from congrArg Fin.val hkj)
            simp only [hkj, ↓reduceIte]; rw [heq]; exact one_apply_eq _
          · have hne : (⟨k.val, hk⟩ : Fin 3) ≠ ⟨j.val - 3, by omega⟩ := fun h ↦
              hkj (Fin.ext (show k.val = j.val - 3 from congrArg (Fin.val : Fin 3 → ℕ) h))
            simp [one_apply_ne hne, hkj]
        · have hkj : k ≠ (⟨j.val - 3, by omega⟩ : Fin 6) := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [embedTop36, hk, ↓reduceDIte, Pi.single_eq_of_ne hkj]
      rw [hcolS, hcolE, hf_map2, mulVec_single_one, Matrix.col_apply]
      simp only [Uout, show j.val - 3 < 3 by omega, ↓reduceDIte]
  refine ⟨Uout, Sin, hUunit, hSunit, ?_, ?_, fun a ↦ ?_⟩
  · rw [Matrix.mul_assoc, hC₁_eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Uout hUdet,
      Matrix.one_mul]
  · rw [Matrix.mul_assoc, hC₂_eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Uout hUdet,
      Matrix.one_mul]
  · have hcol : Uout.col ⟨a.val + 3, by omega⟩ = z a := by
      ext k; rw [Matrix.col_apply]
      simp only [Uout, show ¬ (a.val + 3 < 3) by omega, ↓reduceDIte]
      have ha : (⟨a.val + 3 - 3, by omega⟩ : Fin 3) = a :=
          Fin.ext (show a.val + 3 - 3 = a.val by omega)
      rw [ha]
    rw [hcol]; exact hz_fix a

end Kraus

end
