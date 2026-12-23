/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityTypeIPencil
import QICLean.Kraus.Wielandt.ConfusabilityTypeIIPencilObstruction

/-!
# Unconditional \(D = 6\) codimension-\(13\) ceiling via the Type II pencil obstruction

Applies the adapted Type II pencil coordinates (`ConfusabilityTypeIIPencilCoords`) and the
\(M_{3 \times 6}(\mathbb{C})\) Type II slice obstruction
(`ConfusabilityTypeIIPencilObstruction`) to establish the unconditional \(D = 6\) confusability-span
ceiling without assuming \(C_0(E_K) > 0\) or trace preservation:

1. **Type II slice identification (`Kraus.typeIIPencil_slice_finrank`):** in any adapted Type II
   coordinate system \((U_{\mathrm{out}}, S_{\mathrm{in}})\), the compressed dual space
   \(V_{P'} \le M_{3 \times 6}(\mathbb{C})\) avoids rank \(1\), has dimension matching
   \(V \cap \operatorname{ran}(Z \mapsto (1 - Q') Z)\), and for every \((u, v) \neq (0, 0)\) its
   slice \(V_{P'} \cap \operatorname{ran}(\mathrm{typeIISliceLin}\, u\, v)\) has dimension matching
   \(V \cap \operatorname{ran}(Z \mapsto (1 - Q') Z P_{\bar v C_1 - \bar u C_2})\).
2. **Unconditional \(D = 6\) ceiling
   (`Kraus.finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six`):** for every
   positivity-improving finite Kraus family \(K\) on \(M_6(\mathbb{C})\) (with no assumption on
   \(C_0(E_K)\) or trace preservation), \(\dim_{\mathbb{C}} S(K)^\perp \le 13\).
3. **\(D = 6, r = 12\) Type II \(S_0\)-dimension exclusion
   (`Kraus.not_both_s0_eq_seven_of_typeII_pair_of_dMinus_eq_three`):** under \(C_0(E_K) > 0\) at
   \(D = 6, r \ge 12\), when \(d_- = \dim_{\mathbb{C}} K_{1 - Q'}^{\mathrm{left}} = 3\), no
   Type II pair \((C_1, C_2)\) in \(K_{Q'}^{\mathrm{left}}\) can satisfy both
   \(\dim_{\mathbb{C}} S_0(C_1) = 7\) and \(\dim_{\mathbb{C}} S_0(C_2) = 7\).

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.typeIIPencil_slice_finrank`
* `Kraus.finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six`
* `Kraus.not_both_s0_eq_seven_of_typeII_pair_of_dMinus_eq_three`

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

/-! ### Type II pencil slice identification -/

private theorem typeII_coordinate_annihilation_iff {Q' Uout Sin X : Mat6}
    (hQ'h : Q'ᴴ = Q')
    (hUbot : ∀ a : Fin 3,
      Q' *ᵥ Uout.col ⟨a.val + 3, by omega⟩ = Uout.col ⟨a.val + 3, by omega⟩)
    (hQ'X : Q' * X = 0) {u v : ℂ} (huv : u ≠ 0 ∨ v ≠ 0) :
    let E : Mat6 := star v • embedTop36 typeIIBase1 - star u • embedTop36 typeIIBase2
    let Y : Mat6 := Uoutᴴ * X * (Sin⁻¹)ᴴ
    Y * Eᴴ = 0 ↔ topHalf36 Y ∈ LinearMap.range (typeIISliceLin u v) := by
  intro E Y
  have hbot (a : Fin 3) (j : Fin 6) : Y ⟨a.val + 3, by omega⟩ j = 0 :=
    bot_zero_of_typeI_coord (Sin := Sin) hQ'h hUbot hQ'X a j
  have hΦY (a : Fin 3) (j : Fin 6) :
      topHalf36 Y a j = Y ⟨a.val, by omega⟩ j := rfl
  have hYE_entry : ∀ i j : Fin 6, (Y * Eᴴ) i j =
      if j.val = 0 then v * Y i 0 - u * Y i 1
      else if j.val = 1 then v * Y i 2 - u * Y i 3
      else if j.val = 2 then v * Y i 3 - u * Y i 4
      else 0 := fun i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases j <;>
      simp [E, Matrix.conjTranspose_apply, embedTop36, typeIIBase1, typeIIBase2] <;> ring
  constructor
  · intro h0
    have hr0 : ∀ a : Fin 3, v * Y ⟨a.val, by omega⟩ 0 = u * Y ⟨a.val, by omega⟩ 1 := fun a ↦
      sub_eq_zero.mp <| by
        have h := congrFun (congrFun h0 ⟨a.val, by omega⟩) 0
        simpa [hYE_entry] using h
    have hr1 : ∀ a : Fin 3, v * Y ⟨a.val, by omega⟩ 2 = u * Y ⟨a.val, by omega⟩ 3 := fun a ↦
      sub_eq_zero.mp <| by
        have h := congrFun (congrFun h0 ⟨a.val, by omega⟩) 1
        simpa [hYE_entry] using h
    have hr2 : ∀ a : Fin 3, v * Y ⟨a.val, by omega⟩ 3 = u * Y ⟨a.val, by omega⟩ 4 := fun a ↦
      sub_eq_zero.mp <| by
        have h := congrFun (congrFun h0 ⟨a.val, by omega⟩) 2
        simpa [hYE_entry] using h
    rcases huv with hu | hv
    · let M : Mat3 := fun a c ↦
        if c.val = 0 then u⁻¹ * Y ⟨a.val, by omega⟩ 0
        else if c.val = 1 then (u ^ 2)⁻¹ * Y ⟨a.val, by omega⟩ 2
        else Y ⟨a.val, by omega⟩ 5
      refine ⟨M, ?_⟩
      ext a j; rw [hΦY]
      have h0a := hr0 a; have h1a := hr1 a; have h2a := hr2 a
      fin_cases j
      · rw [typeIISliceLin_apply]; simp only [M]; norm_num; field_simp [hu]
      · rw [typeIISliceLin_apply]; simp only [M]; norm_num
        field_simp [hu]; linear_combination h0a
      · rw [typeIISliceLin_apply]; simp only [M]; norm_num; field_simp [hu]
      · rw [typeIISliceLin_apply]; simp only [M]; norm_num
        field_simp [hu]; linear_combination h1a
      · rw [typeIISliceLin_apply]; simp only [M]; norm_num
        field_simp [hu]; linear_combination v * h1a + u * h2a
      · rw [typeIISliceLin_apply]; simp only [M]; norm_num
    · let M : Mat3 := fun a c ↦
        if c.val = 0 then v⁻¹ * Y ⟨a.val, by omega⟩ 1
        else if c.val = 1 then (v ^ 2)⁻¹ * Y ⟨a.val, by omega⟩ 4
        else Y ⟨a.val, by omega⟩ 5
      refine ⟨M, ?_⟩
      ext a j; rw [hΦY]
      have h0a := hr0 a; have h1a := hr1 a; have h2a := hr2 a
      fin_cases j
      · rw [typeIISliceLin_apply]; simp only [M]; norm_num
        field_simp [hv]; linear_combination -h0a
      · rw [typeIISliceLin_apply]; simp only [M]; norm_num; field_simp [hv]
      · rw [typeIISliceLin_apply]; simp only [M]; norm_num
        field_simp [hv]; linear_combination -(v * h1a + u * h2a)
      · rw [typeIISliceLin_apply]; simp only [M]; norm_num
        field_simp [hv]; linear_combination -h2a
      · rw [typeIISliceLin_apply]; simp only [M]; norm_num; field_simp [hv]
      · rw [typeIISliceLin_apply]; simp only [M]; norm_num
  · rintro ⟨M, hM⟩
    ext i j; rw [hYE_entry, Matrix.zero_apply]
    by_cases hi : i.val < 3
    · have hval : ∀ k : Fin 6, Y i k = (typeIISliceLin u v M) ⟨i.val, hi⟩ k := fun k ↦ by
        have hk := congrFun (congrFun hM ⟨i.val, hi⟩) k
        rw [hΦY] at hk; exact hk.symm
      fin_cases j <;> simp [hval, typeIISliceLin_apply] <;> ring
    · have hi' : i = ⟨(i.val - 3) + 3, by omega⟩ := Fin.ext (show i.val = (i.val - 3) + 3 by omega)
      have hzb : ∀ k : Fin 6, Y i k = 0 := fun k ↦ hi' ▸ hbot ⟨i.val - 3, by omega⟩ k
      fin_cases j <;> simp [hzb]

/-- **Type II pencil slice identification and rank-\(1\) avoidance.** In any adapted Type II
coordinate system \((U_{\mathrm{out}}, S_{\mathrm{in}})\), the compressed dual space
\(V_{P'} \le M_{3 \times 6}(\mathbb{C})\) has dimension matching
\(V \cap \operatorname{ran}(Z \mapsto (1 - Q') Z)\), avoids rank \(1\), and for every
\((u, v) \neq (0, 0)\) its Type II slice
\(V_{P'} \cap \operatorname{ran}(\mathrm{typeIISliceLin}\, u\, v)\) has dimension matching
\(V \cap \operatorname{ran}(Z \mapsto (1 - Q') Z P_{\bar v C_1 - \bar u C_2})\). -/
theorem typeIIPencil_slice_finrank {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {Q' C₁ C₂ Uout Sin : Mat6}
    (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q')
    (hUunit : IsUnit Uout) (hSunit : IsUnit Sin)
    (hC₁_nf : Uout⁻¹ * C₁ * Sin = embedTop36 typeIIBase1)
    (hC₂_nf : Uout⁻¹ * C₂ * Sin = embedTop36 typeIIBase2)
    (hUbot : ∀ a : Fin 3, Q' *ᵥ Uout.col ⟨a.val + 3, by omega⟩ = Uout.col ⟨a.val + 3, by omega⟩) :
    let V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
    let Φ : Mat6 →ₗ[ℂ] Mat36 :=
      topHalf36Lin.comp ((LinearMap.mulLeft ℂ Uoutᴴ).comp (LinearMap.mulRight ℂ (Sin⁻¹)ᴴ))
    let VP : Submodule ℂ Mat36 := (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')).map Φ
    Module.finrank ℂ VP =
      Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ (1 - Q')) :
        Submodule ℂ Mat6) ∧
    (∀ Y ∈ VP, Y ≠ 0 → 2 ≤ Y.rank) ∧
    (∀ u v : ℂ, u ≠ 0 ∨ v ≠ 0 → ∀ PC : Mat6, PCᴴ = PC → PC * PC = PC →
      LinearMap.range PC.mulVecLin = LinearMap.ker (star v • C₁ - star u • C₂).mulVecLin →
      Module.finrank ℂ (VP ⊓ LinearMap.range (typeIISliceLin u v) : Submodule ℂ Mat36) =
        Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul (1 - Q') PC) :
          Submodule ℂ Mat6)) := by
  exact pencil_slice_finrank K hPI _ _ (fun u v ↦ LinearMap.range (typeIISliceLin u v)) hQ'h hQ'idem
    hUunit hSunit hC₁_nf hC₂_nf hUbot
    fun _ hX _ _ huv ↦ typeII_coordinate_annihilation_iff hQ'h hUbot hX huv

/-! ### Unconditional \(D = 6\) codimension-\(13\) ceiling -/

/-- **Unconditional \(D = 6\) codimension-\(13\) ceiling (without trace preservation or
\(C_0(E_K) > 0\)).** For every positivity-improving finite Kraus family \(K\) on
\(M_6(\mathbb{C})\), \(\dim_{\mathbb{C}} S(K)^\perp \le 13\). -/
theorem finrank_orthogonal_confusabilitySpan_le_thirteen_of_eq_six
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 13 := by
  by_contra hlt
  have hW14 : 14 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) := by omega
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
  have hex3 : ∃ Z₀ ∈ W, Z₀.rank = 3 := by
    by_contra hall; push Not at hall
    have := finrank_le_mul_sub_of_forall_rank_gt (m := 6) (n := 6) (r := 3) W fun Z hZ hne ↦ by
      have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
        ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
      have := hall Z hZ; omega
    omega
  obtain ⟨Z₀, hZ₀, hZ₀3⟩ := hex3
  obtain ⟨B, hB, hBne, hBZ₀, _⟩ :=
    exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀ hZ₀3
  obtain ⟨P, hPh, hPidem, _, hPrange⟩ := exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  obtain ⟨P₂, hP₂h, hP₂idem, _, hP₂range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range Z₀ᴴ.mulVecLin)
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  obtain ⟨hr11, _, _, _, hB3, _, _, _, _, _, _, _, _, hKP'3, _, _, _⟩ :=
    exactStruct_of_eq_six_of_fourteen_le_codim K hPI hW14
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP₂h hP₂idem hP₂range hP'h hP'idem hP'range
  have hP'3 : P'.rank = 3 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin, hB3]
  set Q' : Mat6 := 1 - P'
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  have h1Q' : 1 - Q' = P' := by simp [Q']
  obtain ⟨_, hKQ'3, _, hKQ'_inh⟩ :=
    finrank_dualLeftKernel_eq_three_and_inherit_of_eq_six_of_fourteen_le_codim K hPI hW14
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP₂h hP₂idem hP₂range hP'h hP'idem hP'range
  set KQ' : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')
  have hKQ'rank3 : ∀ C ∈ KQ', C ≠ 0 → C.rank = 3 := fun C hC hCne ↦ by
    obtain ⟨PC, hPCh, hPCidem, _, hPCrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.ker C.mulVecLin)
    exact (hKQ'_inh C hC hCne PC hPCh hPCidem hPCrange).1
  obtain ⟨C₁, hC₁, C₂, hC₂, hli, hinter1⟩ :=
    exists_typeII_pair_of_three_dim_leftKernel hQ'idem hQ'3 (le_of_eq hKQ'3.symm)
      (fun C hC ↦ hC.2) hKQ'rank3
      (fun A hA D hD hli' ↦
        (pairwise_ker_inter_le_one_and_disjoint_of_eq_six_of_fourteen_le_codim K hPI hW14
          hQ'h hQ'idem hQ'3 hA.1 hA.2 hD.1 hD.2 hli').1)
  have hcomb3 : ∀ α β : ℂ, α ≠ 0 ∨ β ≠ 0 → (α • C₁ + β • C₂).rank = 3 := fun α β hab ↦ by
    have hmem : α • C₁ + β • C₂ ∈ KQ' := KQ'.add_mem (KQ'.smul_mem α hC₁) (KQ'.smul_mem β hC₂)
    have hne : α • C₁ + β • C₂ ≠ 0 := fun h0 ↦ by
      have hc := Fintype.linearIndependent_iff.mp hli ![α, β] (by simpa [Fin.sum_univ_two] using h0)
      rcases hab with hα | hβ; exacts [hα (hc 0), hβ (hc 1)]
    exact hKQ'rank3 _ hmem hne
  obtain ⟨Uout, Sin, hUunit, hSunit, hC₁_nf, hC₂_nf, hUbot⟩ :=
    exists_typeII_adapted_basis hQ'idem hQ'3 hC₁.2 hC₂.2 hcomb3 hinter1
  obtain ⟨hVP_dim, hVP_no1, hslice_dim⟩ :=
    typeIIPencil_slice_finrank K hPI hQ'h hQ'idem hUunit hSunit hC₁_nf hC₂_nf hUbot
  set Φ : Mat6 →ₗ[ℂ] Mat36 :=
    topHalf36Lin.comp ((LinearMap.mulLeft ℂ Uoutᴴ).comp (LinearMap.mulRight ℂ (Sin⁻¹)ᴴ))
  set VP : Submodule ℂ Mat36 := (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')).map Φ
  have hVP10 : Module.finrank ℂ VP = 10 := by
    have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem
      (rfl : LinearMap.range P'.mulVecLin = LinearMap.range P'.mulVecLin)
    change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) +
      krausRank K = P'.rank * 6 + Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) at hident
    rw [h1Q'] at hVP_dim
    change Module.finrank ℂ VP =
      Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) at hVP_dim
    rw [hP'3, hr11, hKP'3] at hident; omega
  have hslice4 : ∀ u v : ℂ, u ≠ 0 ∨ v ≠ 0 →
      Module.finrank ℂ (VP ⊓ LinearMap.range (typeIISliceLin u v) : Submodule ℂ Mat36) = 4 := by
    intro u v huv
    let C : Mat6 := star v • C₁ - star u • C₂
    have hC : C ∈ wordSpan K 1 :=
      (wordSpan K 1).sub_mem ((wordSpan K 1).smul_mem _ hC₁.1) ((wordSpan K 1).smul_mem _ hC₂.1)
    have hQ'C : Q' * C = 0 := by
      simp only [C, mul_sub, mul_smul_comm, show Q' * C₁ = 0 from hC₁.2,
        show Q' * C₂ = 0 from hC₂.2, smul_zero, sub_self]
    have hCne : C ≠ 0 := fun h0 ↦ by
      have hc := Fintype.linearIndependent_iff.mp hli ![star v, -star u]
        (by simpa [C, Fin.sum_univ_two, sub_eq_add_neg] using h0)
      rcases huv with hu | hv
      · exact hu (star_eq_zero.mp (neg_eq_zero.mp (hc 1)))
      · exact hv (star_eq_zero.mp (hc 0))
    obtain ⟨PC, hPCh, hPCidem, _, hPCrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.ker C.mulVecLin)
    obtain ⟨hC3, hCrange, ⟨ZC, hZCW, hZC3, hCZC⟩, _, _, _, _, _, _, _, _, _⟩ :=
      exactStruct_of_mem_leftKernel_of_eq_six_of_fourteen_le_codim K hPI hW14
        hQ'h hQ'idem hQ'3 hC hQ'C hCne hPCh hPCidem hPCrange
    rw [h1Q'] at hCrange
    have hPC3 : PC.rank = 3 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      rw [Matrix.finrank_range_mulVecLin] at hrn
      rw [← Matrix.finrank_range_mulVecLin, hPCrange]
      omega
    obtain ⟨P₂C, hP₂Ch, hP₂Cidem, _, hP₂Crange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.range ZCᴴ.mulVecLin)
    obtain ⟨_, hS₁₁5, _, _, _, _, _, _⟩ :=
      s0_block_filtration_exact_of_eq_six_of_fourteen_le_codim K hPI hW14
        hZCW hZC3 hC hCne hCZC hPCh hPCidem hPCrange hP₂Ch hP₂Cidem hP₂Crange
        hP'h hP'idem hCrange.symm
    have hsum9 := finrank_orth_inf_range_rectTwoSidedMul_eq K hP'h hP'3 hPCh hPC3
    have hdim := hslice_dim u v huv PC hPCh hPCidem hPCrange
    rw [h1Q'] at hdim
    change Module.finrank ℂ (VP ⊓ LinearMap.range (typeIISliceLin u v) : Submodule ℂ Mat36) =
      Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) at hdim
    change Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) +
      Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) = 9 at hsum9
    change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) = 5 at hS₁₁5
    omega
  exact not_typeII_slices_of_finrank_sum_ge hVP_no1 fun s _ ↦ by
    rw [hVP10, hslice4 s 1 (Or.inr one_ne_zero), hslice4 1 0 (Or.inl one_ne_zero),
      hslice4 0 1 (Or.inr one_ne_zero)]

/-! ### \(D = 6, r = 12, d_- = 3\) Type II \(S_0\)-dimension exclusion -/

/-- **Exclusion of simultaneous \(\dim S_0 = 7\) for a Type II pair at \(D = 6, r \ge 12, d_- = 3\)
(without trace preservation).** Under \(C_0(E_K) > 0\) at \(D = 6, r \ge 12\), if a rank-\(3\)
orthogonal projection \(Q'\) has \(d_- = \dim_{\mathbb{C}} K_{1 - Q'}^{\mathrm{left}} = 3\) and
\(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) is a Type II pair
(\(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) = 1\)) with kernel projections \(P_1, P_2\), then
\(\dim_{\mathbb{C}} S_0(C_1) = 7\) and \(\dim_{\mathbb{C}} S_0(C_2) = 7\) cannot hold
simultaneously. -/
theorem not_both_s0_eq_seven_of_typeII_pair_of_dMinus_eq_three
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {Q' C₁ C₂ P₁ P₂ : Mat6}
    (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hdMinus : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - Q')) : Submodule ℂ Mat6) = 3)
    (hC₁ : C₁ ∈ wordSpan K 1) (hQ'C₁ : Q' * C₁ = 0)
    (hC₂ : C₂ ∈ wordSpan K 1) (hQ'C₂ : Q' * C₂ = 0)
    (hli : LinearIndependent ℂ ![C₁, C₂])
    (hinter1 : Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
      Submodule ℂ (Fin 6 → ℂ)) = 1)
    (hP₁h : P₁ᴴ = P₁) (hP₁idem : P₁ * P₁ = P₁)
    (hP₁range : LinearMap.range P₁.mulVecLin = LinearMap.ker C₁.mulVecLin)
    (hP₂h : P₂ᴴ = P₂) (hP₂idem : P₂ * P₂ = P₂)
    (hP₂range : LinearMap.range P₂.mulVecLin = LinearMap.ker C₂.mulVecLin)
    (hS₀1 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul (1 - Q') P₁) : Submodule ℂ Mat6) = 7)
    (hS₀2 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul (1 - Q') P₂) : Submodule ℂ Mat6) = 7) :
    False := by
  set P' : Mat6 := 1 - Q'
  set V := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K)
  have hP'h : P'ᴴ = P' := by simp [P', hQ'h]
  have hP'idem : P' * P' = P' := by simp [P', mul_sub, sub_mul, hQ'idem]
  have hP'3 : P'.rank = 3 := by rw [rank_one_sub_idem hQ'idem, hQ'3]
  have hr12 : krausRank K = 12 := by
    by_contra h
    exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_krausRank K hPI
      (by omega) hcap
  have hcomb3 : ∀ α β : ℂ, α ≠ 0 ∨ β ≠ 0 → (α • C₁ + β • C₂).rank = 3 := fun α β hab ↦ by
    let C := α • C₁ + β • C₂
    have hC : C ∈ wordSpan K 1 :=
      (wordSpan K 1).add_mem ((wordSpan K 1).smul_mem α hC₁) ((wordSpan K 1).smul_mem β hC₂)
    have hQ'C : Q' * C = 0 := by simp [C, mul_add, hQ'C₁, hQ'C₂]
    have hCne : C ≠ 0 := fun h0 ↦ by
      have hc := Fintype.linearIndependent_iff.mp hli ![α, β]
        (by simpa [C, Fin.sum_univ_two] using h0)
      rcases hab with hα | hβ; exacts [hα (hc 0), hβ (hc 1)]
    obtain ⟨PC, hPCh, hPCidem, _, hPCrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.ker C.mulVecLin)
    exact (exactStruct_of_mem_leftKernel_of_succShot_eq_six_of_twelve_le_krausRank K hPI hr hcap
      hQ'h hQ'idem hQ'3 hC hQ'C hCne hPCh hPCidem hPCrange).1
  obtain ⟨Uout, Sin, hUunit, hSunit, hC₁_nf, hC₂_nf, hUbot⟩ :=
    exists_typeII_adapted_basis hQ'idem hQ'3 hQ'C₁ hQ'C₂ hcomb3 hinter1
  obtain ⟨hVP_dim, hVP_no1, hslice_dim⟩ :=
    typeIIPencil_slice_finrank K hPI hQ'h hQ'idem hUunit hSunit hC₁_nf hC₂_nf hUbot
  set Φ : Mat6 →ₗ[ℂ] Mat36 :=
    topHalf36Lin.comp ((LinearMap.mulLeft ℂ Uoutᴴ).comp (LinearMap.mulRight ℂ (Sin⁻¹)ᴴ))
  set VP : Submodule ℂ Mat36 := (V ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q')).map Φ
  have hVP9 : Module.finrank ℂ VP = 9 := by
    have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem
      (rfl : LinearMap.range P'.mulVecLin = LinearMap.range P'.mulVecLin)
    change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) +
      krausRank K = P'.rank * 6 + Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) at hident
    change Module.finrank ℂ VP =
      Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) at hVP_dim
    rw [hP'3, hr12, hdMinus] at hident; omega
  have hW01_4 : Module.finrank ℂ
      (VP ⊓ LinearMap.range (typeIISliceLin 0 1) : Submodule ℂ Mat36) = 4 := by
    have hC₁3 : C₁.rank = 3 := by simpa using hcomb3 1 0 (Or.inl one_ne_zero)
    have hP₁3 : P₁.rank = 3 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker C₁.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      rw [Matrix.finrank_range_mulVecLin] at hrn
      rw [← Matrix.finrank_range_mulVecLin, hP₁range]
      omega
    have hdim := hslice_dim 0 1 (Or.inr one_ne_zero) P₁ hP₁h hP₁idem (by simpa using hP₁range)
    have hsum9 := finrank_orth_inf_range_rectTwoSidedMul_eq K hP'h hP'3 hP₁h hP₁3
    have hrn := finrank_map_add_inf_ker (wordSpan K 1) (rectTwoSidedMul P' P₁)
    change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P₁)) + Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P₁) : Submodule ℂ Mat6) =
      krausRank K at hrn
    change Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P₁) : Submodule ℂ Mat6) = 7 at hS₀1
    change Module.finrank ℂ (VP ⊓ LinearMap.range (typeIISliceLin 0 1) : Submodule ℂ Mat36) =
      Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' P₁) : Submodule ℂ Mat6) at hdim
    change Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' P₁) : Submodule ℂ Mat6) +
      Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P₁)) = 9 at hsum9
    omega
  have hW10_4 : Module.finrank ℂ
      (VP ⊓ LinearMap.range (typeIISliceLin 1 0) : Submodule ℂ Mat36) = 4 := by
    have hC₂3 : C₂.rank = 3 := by simpa using hcomb3 0 1 (Or.inr one_ne_zero)
    have hP₂3 : P₂.rank = 3 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker C₂.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      rw [Matrix.finrank_range_mulVecLin] at hrn
      rw [← Matrix.finrank_range_mulVecLin, hP₂range]
      omega
    have hker_neg : LinearMap.range P₂.mulVecLin =
        LinearMap.ker (star (0 : ℂ) • C₁ - star (1 : ℂ) • C₂).mulVecLin := by
      rw [hP₂range]; ext v; simp [LinearMap.mem_ker]
    have hdim := hslice_dim 1 0 (Or.inl one_ne_zero) P₂ hP₂h hP₂idem hker_neg
    have hsum9 := finrank_orth_inf_range_rectTwoSidedMul_eq K hP'h hP'3 hP₂h hP₂3
    have hrn := finrank_map_add_inf_ker (wordSpan K 1) (rectTwoSidedMul P' P₂)
    change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P₂)) + Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P₂) : Submodule ℂ Mat6) =
      krausRank K at hrn
    change Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P₂) : Submodule ℂ Mat6) = 7 at hS₀2
    change Module.finrank ℂ (VP ⊓ LinearMap.range (typeIISliceLin 1 0) : Submodule ℂ Mat36) =
      Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' P₂) : Submodule ℂ Mat6) at hdim
    change Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' P₂) : Submodule ℂ Mat6) +
      Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P₂)) = 9 at hsum9
    omega
  have hWs_ge3 : ∀ s : ℂ,
      3 ≤ Module.finrank ℂ (VP ⊓ LinearMap.range (typeIISliceLin s 1) : Submodule ℂ Mat36) := by
    intro s
    let C : Mat6 := star (1 : ℂ) • C₁ - star s • C₂
    have hC : C ∈ wordSpan K 1 :=
      (wordSpan K 1).sub_mem ((wordSpan K 1).smul_mem _ hC₁) ((wordSpan K 1).smul_mem _ hC₂)
    have hQ'C : Q' * C = 0 := by simp [C, mul_sub, hQ'C₁, hQ'C₂]
    have hCne : C ≠ 0 := fun h0 ↦ one_ne_zero <| by
      have hc := Fintype.linearIndependent_iff.mp hli ![1, -star s]
        (by simpa [C, Fin.sum_univ_two, sub_eq_add_neg] using h0) 0
      exact hc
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
    have hdim := hslice_dim s 1 (Or.inr one_ne_zero) PC hPCh hPCidem hPCrange
    change Module.finrank ℂ (VP ⊓ LinearMap.range (typeIISliceLin s 1) : Submodule ℂ Mat36) =
      Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) at hdim
    change Module.finrank ℂ (V ⊓ LinearMap.range (rectTwoSidedMul P' PC) : Submodule ℂ Mat6) +
      Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) = 9 at hsum9
    change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' PC)) ≤ 6 at hS₁₁le6
    omega
  exact not_typeII_slices_of_finrank_sum_ge hVP_no1 fun s _ ↦ by
    have h3 := hWs_ge3 s; omega

end Kraus

end
