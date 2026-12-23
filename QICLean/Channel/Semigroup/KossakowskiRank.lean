/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.Semigroup.KossakowskiForm

/-!
# Rank of the Kossakowski matrix

This file relates the minimum number of Lindblad operators representing a
GKSL generator to the rank of its Kossakowski matrix in Wolf's traceless
basis. The underlying rank definition is totalized for arbitrary linear maps.

## Main definitions

* `lindbladSpan` is the linear span of a displayed Lindblad family.
* `kossakowskiRank` is the infimum of the sizes of Lindblad representations,
  totalized to zero when there is no such representation.

## Main results

* `LindbladForm.exists_equivalent_rank_le_finrank` compresses a Lindblad
  family to the dimension of a subspace containing its operators.
* `TracelessBasisKossakowskiForm.kossakowskiRank_toLinearMap_eq_rank` proves
  that this minimum equals the rank of Wolf's Kossakowski matrix `C`.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 7.1.2,
  Theorem 7.1 and Corollary 7.2]
-/

open scoped Matrix ComplexOrder BigOperators NNReal MatrixOrder TNOperatorSpace
open Matrix Finset Module

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The `ℂ`-linear span of the operators in a Lindblad family. -/
def lindbladSpan (F : LindbladForm D) : Submodule ℂ Mat :=
  Submodule.span ℂ (Set.range F.L)

/-- The infimum of the numbers of Lindblad operators in representations of a
linear map. For a map admitting a Lindblad representation, this is the
minimum such number. The definition is totalized to `0` when no representation
exists. -/
def kossakowskiRank (L : Mat →ₗ[ℂ] Mat) : ℕ :=
  sInf {n : ℕ | ∃ F : LindbladForm D, F.toLinearMap = L ∧ F.r = n}

namespace LindbladForm

/-- If every operator in a Lindblad family lies in a subspace `V`, the same
generator admits a Lindblad representation with at most `finrank ℂ V`
operators. -/
theorem exists_equivalent_rank_le_finrank
    (G : LindbladForm D) (V : Submodule ℂ Mat)
    (hV : ∀ j : Fin G.r, G.L j ∈ V) :
    ∃ G' : LindbladForm D,
      G'.toLinearMap = G.toLinearMap ∧ G'.r ≤ Module.finrank ℂ V := by
  set m := Module.finrank ℂ V
  let e := Module.finBasis ℂ V
  let α : Matrix (Fin G.r) (Fin m) ℂ := fun j k => (e.repr ⟨G.L j, hV j⟩) k
  have hL_expand : ∀ j, G.L j = ∑ k : Fin m, α j k • (e k : Mat) := by
    intro j
    have hrepr : (⟨G.L j, hV j⟩ : V) =
        ∑ k, (e.repr ⟨G.L j, hV j⟩) k • e k := by
      rw [← e.sum_equivFun ⟨G.L j, hV j⟩]
      simp [Basis.equivFun_apply]
    have hval := congrArg Subtype.val hrepr
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
    exact hval
  let K : KossakowskiForm D := ⟨m, G.H, fun k ↦ (e k : Mat), αᴴ * α, G.H_hermitian,
    Matrix.posSemidef_conjTranspose_mul_self α⟩
  have hC : K.C = (CFC.sqrt K.C)ᴴ * CFC.sqrt K.C := by
    rw [Matrix.conjTranspose_cfc_sqrt, CFC.sqrt_mul_sqrt_self K.C K.C_posSemidef.nonneg]
  refine ⟨_, (K.toLinearMap_eq_lindblad_of_factor _ hC).symm.trans
    ((K.toLinearMap_eq_lindblad_of_factor α rfl).trans ?_), le_refl m⟩
  exact congrArg (fun L' ↦ (LindbladForm.mk G.r G.H L' G.H_hermitian).toLinearMap)
    (funext hL_expand).symm

/-- The span of a family of `F.r` Lindblad operators has dimension at most
`F.r`. -/
theorem finrank_lindbladSpan_le_rank (F : LindbladForm D) :
    Module.finrank ℂ (lindbladSpan F) ≤ F.r :=
  (finrank_range_le_card F.L).trans_eq (Fintype.card_fin F.r)

/-- Every member of a zero-padded Lindblad family belongs to the span of the
original family. -/
private theorem zeroPad_mem_lindbladSpan (F : LindbladForm D) {n : ℕ}
    (i : Fin n) : Kraus.zeroPad F.L i ∈ lindbladSpan F := by
  simp only [Kraus.zeroPad]
  split_ifs with hi
  · exact Submodule.subset_span
      (Set.mem_range_self (⟨i, hi⟩ : Fin F.r))
  · exact Submodule.zero_mem _

/-- A zero-padded linear mixing of one Lindblad family by another gives the
corresponding inclusion of their spans. -/
private theorem lindbladSpan_le_of_zeroPad_relation
    (F G : LindbladForm D)
    (hU : ∃ U : Matrix.unitaryGroup (Fin (max F.r G.r)) ℂ,
      ∀ i, Kraus.zeroPad G.L i =
        ∑ j, (U : Matrix (Fin (max F.r G.r)) (Fin (max F.r G.r)) ℂ) i j •
          Kraus.zeroPad F.L j) :
    lindbladSpan G ≤ lindbladSpan F := by
  obtain ⟨U, hU⟩ := hU
  rw [lindbladSpan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hi := hU (Fin.castLE (Nat.le_max_right F.r G.r) i)
  rw [Kraus.zeroPad_castLE (Nat.le_max_right F.r G.r) G.L i] at hi
  rw [hi]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (zeroPad_mem_lindbladSpan F j)

/-- Traceless Lindblad representations of the same generator have the same
linear span. This is the span consequence of Wolf, Proposition 7.4(2). -/
theorem lindbladSpan_eq_of_toLinearMap_eq_of_hasTracelessKraus
    (F G : LindbladForm D)
    (hFG : F.toLinearMap = G.toLinearMap)
    (hF : F.HasTracelessKraus) (hG : G.HasTracelessKraus) :
    lindbladSpan F = lindbladSpan G := by
  have hle : ∀ (A B : LindbladForm D),
      A.toLinearMap = B.toLinearMap →
      A.HasTracelessKraus → B.HasTracelessKraus →
      lindbladSpan B ≤ lindbladSpan A := by
    intro A B hAB hAtr hBtr
    apply lindbladSpan_le_of_zeroPad_relation A B
    exact (generatorDecomp_traceless_representation_freedom
      A.toGeneratorDecomp B.toGeneratorDecomp A.L B.L
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (by
        rw [← A.toLinearMap_eq_generatorDecomp,
          ← B.toLinearMap_eq_generatorDecomp, hAB])
      hAtr hBtr).2.2
  exact le_antisymm (hle G F hFG.symm hG hF) (hle F G hFG hF hG)

end LindbladForm

/-- The span of the square-root Lindblad operators has dimension equal to the
rank of Wolf's Kossakowski matrix `C`. -/
theorem TracelessBasisKossakowskiForm.finrank_lindbladSpan_sqrtLindbladForm
    (K : TracelessBasisKossakowskiForm D) :
    Module.finrank ℂ (lindbladSpan K.sqrtLindbladForm) = K.C.rank := by
  let B : Matrix (Fin (D ^ 2 - 1)) (Fin (D ^ 2 - 1)) ℂ := CFC.sqrt K.C
  let E : (Fin (D ^ 2 - 1) → ℂ) ≃ₗ[ℂ] tracelessMatrixSubspace D :=
    K.F.equivFun.symm
  let ι : tracelessMatrixSubspace D →ₗ[ℂ] Mat :=
    (tracelessMatrixSubspace D).subtype
  let S : Submodule ℂ (Fin (D ^ 2 - 1) → ℂ) :=
    Submodule.span ℂ (Set.range B.row)
  have hL : K.sqrtLindbladForm.L = fun j ↦ ι (E (B.row j)) := by
    funext j
    simp [TracelessBasisKossakowskiForm.sqrtLindbladForm, B, E, ι,
      TracelessBasisKossakowskiForm.toKossakowskiForm,
      Basis.equivFun_symm_apply]
    rfl
  have hspan :
      lindbladSpan K.sqrtLindbladForm =
        Submodule.map ι (Submodule.map (E : _ →ₗ[ℂ] _) S) := by
    rw [lindbladSpan, hL, ← Submodule.map_comp, Submodule.map_span]
    congr 1
    rw [← Set.range_comp]
    rfl
  have hfinrank :
      Module.finrank ℂ (lindbladSpan K.sqrtLindbladForm) =
        Module.finrank ℂ S := by
    rw [hspan, Submodule.finrank_map_subtype_eq,
      LinearEquiv.finrank_map_eq]
  have hC_factor : K.C = Bᴴ * B := by
    exact K.C_eq_conjTranspose_sqrt_mul_sqrt
  calc
    Module.finrank ℂ (lindbladSpan K.sqrtLindbladForm) =
        Module.finrank ℂ S := hfinrank
    _ = B.rank := Matrix.finrank_span_range_row B
    _ = K.C.rank := by
      rw [hC_factor, Matrix.rank_conjTranspose_mul_self]

/-- For Wolf's basis-level representation, the minimum number of Lindblad
operators is exactly the rank of the Kossakowski matrix `C`. -/
theorem TracelessBasisKossakowskiForm.kossakowskiRank_toLinearMap_eq_rank
    (K : TracelessBasisKossakowskiForm D) :
    kossakowskiRank K.toLinearMap = K.C.rank := by
  apply le_antisymm
  · have hsqrt_mem : ∀ j : Fin K.sqrtLindbladForm.r,
        K.sqrtLindbladForm.L j ∈ lindbladSpan K.sqrtLindbladForm := fun j ↦
      Submodule.subset_span (Set.mem_range_self j)
    obtain ⟨F, hF, hFr⟩ :=
      K.sqrtLindbladForm.exists_equivalent_rank_le_finrank
        (lindbladSpan K.sqrtLindbladForm) hsqrt_mem
    calc
      kossakowskiRank K.toLinearMap ≤ F.r := by
        apply Nat.sInf_le
        exact ⟨F, hF.trans K.toLinearMap_eq_sqrtLindbladForm.symm, rfl⟩
      _ ≤ Module.finrank ℂ (lindbladSpan K.sqrtLindbladForm) := hFr
      _ = K.C.rank := K.finrank_lindbladSpan_sqrtLindbladForm
  · by_cases hD : D = 0
    · subst D
      have hCrank : K.C.rank = 0 := by
        have hle := Matrix.rank_le_card_width K.C
        simpa using Nat.eq_zero_of_le_zero hle
      rw [hCrank]
      exact Nat.zero_le _
    · let _ : NeZero D := ⟨hD⟩
      have hrepresentations :
          {n : ℕ | ∃ F : LindbladForm D,
            F.toLinearMap = K.toLinearMap ∧ F.r = n}.Nonempty := by
        refine ⟨K.sqrtLindbladForm.r, K.sqrtLindbladForm, ?_, rfl⟩
        exact K.toLinearMap_eq_sqrtLindbladForm.symm
      have hminimum :
          kossakowskiRank K.toLinearMap ∈
            {n : ℕ | ∃ F : LindbladForm D,
              F.toLinearMap = K.toLinearMap ∧ F.r = n} := by
        exact Nat.sInf_mem hrepresentations
      obtain ⟨F, hF, hFr⟩ := hminimum
      obtain ⟨Ftr, hFtr, htr, -, hFtr_r⟩ :=
        F.exists_traceless_in_submodule_same_rank ⊤ (by simp) (fun _ ↦ by simp)
      have hFtr_sqrt : Ftr.toLinearMap = K.sqrtLindbladForm.toLinearMap :=
        hFtr.trans (hF.trans K.toLinearMap_eq_sqrtLindbladForm)
      have hspan : lindbladSpan Ftr = lindbladSpan K.sqrtLindbladForm :=
        Ftr.lindbladSpan_eq_of_toLinearMap_eq_of_hasTracelessKraus
          K.sqrtLindbladForm hFtr_sqrt htr
          K.sqrtLindbladForm_hasTracelessKraus
      calc
        K.C.rank = Module.finrank ℂ (lindbladSpan K.sqrtLindbladForm) :=
          K.finrank_lindbladSpan_sqrtLindbladForm.symm
        _ = Module.finrank ℂ (lindbladSpan Ftr) := by rw [hspan]
        _ ≤ Ftr.r := Ftr.finrank_lindbladSpan_le_rank
        _ = F.r := hFtr_r
        _ = kossakowskiRank K.toLinearMap := hFr

end -- noncomputable section
