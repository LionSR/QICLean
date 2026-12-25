/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Semigroup.KossakowskiForm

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

@[expose] public section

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
  have hL_expand (j : Fin G.r) : G.L j = ∑ k : Fin m, α j k • (e k : Mat) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (e.sum_repr ⟨G.L j, hV j⟩).symm
  let K : KossakowskiForm D := ⟨m, G.H, fun k ↦ (e k : Mat), αᴴ * α, G.H_hermitian,
    Matrix.posSemidef_conjTranspose_mul_self α⟩
  refine ⟨_, (K.toLinearMap_eq_lindblad_of_factor _
    K.C_eq_conjTranspose_sqrt_mul_sqrt).symm.trans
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
  let f : (Fin (D ^ 2 - 1) → ℂ) →ₗ[ℂ] Mat :=
    (tracelessMatrixSubspace D).subtype ∘ₗ (K.F.equivFun.symm : _ →ₗ[ℂ] _)
  have hf : Function.Injective f :=
    (tracelessMatrixSubspace D).injective_subtype.comp K.F.equivFun.symm.injective
  have hf_apply (v : Fin (D ^ 2 - 1) → ℂ) : ∑ k, v k • (K.F k : Mat) = f v := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Basis.equivFun_symm_apply, map_sum]
    rfl
  have hL : Set.range K.sqrtLindbladForm.L = f '' Set.range (CFC.sqrt K.C).row := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun j ↦ hf_apply _)
  have hC := K.toKossakowskiForm.C_eq_conjTranspose_sqrt_mul_sqrt
  rw [lindbladSpan, hL, ← Submodule.map_span,
    (Submodule.equivMapOfInjective f hf _).symm.finrank_eq, Matrix.finrank_span_range_row,
    ← Matrix.rank_conjTranspose_mul_self]
  exact congrArg Matrix.rank hC.symm

/-- For Wolf's basis-level representation, the minimum number of Lindblad
operators is exactly the rank of the Kossakowski matrix `C`. -/
theorem TracelessBasisKossakowskiForm.kossakowskiRank_toLinearMap_eq_rank
    (K : TracelessBasisKossakowskiForm D) :
    kossakowskiRank K.toLinearMap = K.C.rank := by
  have hsqrt := K.toLinearMap_eq_sqrtLindbladForm
  rw [← K.finrank_lindbladSpan_sqrtLindbladForm]
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hFr⟩ := K.sqrtLindbladForm.exists_equivalent_rank_le_finrank
      (lindbladSpan K.sqrtLindbladForm) fun j ↦ Submodule.subset_span (Set.mem_range_self j)
    exact le_trans (show kossakowskiRank K.toLinearMap ≤ F.r from
      Nat.sInf_le ⟨F, hF.trans hsqrt.symm, rfl⟩) hFr
  · obtain ⟨F, hF, hFr⟩ := Nat.sInf_mem (s := {n : ℕ | ∃ F : LindbladForm D,
      F.toLinearMap = K.toLinearMap ∧ F.r = n}) ⟨_, K.sqrtLindbladForm, hsqrt.symm, rfl⟩
    obtain ⟨G, hG, htr, -, hr⟩ := F.exists_traceless_in_submodule ⊤ trivial fun _ ↦ trivial
    rw [← G.lindbladSpan_eq_of_toLinearMap_eq_of_hasTracelessKraus K.sqrtLindbladForm
      (hG.trans (hF.trans hsqrt)) htr K.sqrtLindbladForm_hasTracelessKraus, kossakowskiRank,
      ← hFr, ← hr]
    exact G.finrank_lindbladSpan_le_rank

end -- noncomputable section
