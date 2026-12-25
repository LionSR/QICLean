/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Semigroup.KossakowskiRank
public import QICLean.Channel.Semigroup.ReducibleQDS.Defs
import QICLean.Channel.Irreducible.Basic
import QICLean.Channel.Semigroup.ReducibleQDS.GeneratorCompression

/-!
# Wolf Corollary 7.2 — Sufficient conditions for non-reducibility

This module states three standard sufficient-condition patterns from
Wolf Corollary 7.2, each using the already formalized implication

`¬ HasBlockUpperTriangularLindblad L → ¬ HasInvariantCompression L`.

The conversion from each algebraic hypothesis to
`¬ HasBlockUpperTriangularLindblad` is stated as auxiliary lemmas
(`*_implies_no_blockUpperTriangular`) so later files can use uniform
non-reducibility consequences.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators NNReal MatrixOrder TNOperatorSpace
open Matrix Finset Module

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The Lindblad span is closed under Hermitian conjugation, i.e. the `ℂ`-span
of the Lindblad operators `{Lⱼ}` forms a `*`-subspace of `Mₐ(ℂ)`:
for every `X = ∑ xⱼ Lⱼ` there exist `yⱼ` such that `X† = ∑ yⱼ Lⱼ`.
This is the Hermiticity condition appearing in Wolf Corollary 7.2(2). -/
def IsLindbladSpanHermitianClosed (F : LindbladForm D) : Prop :=
  ∀ A : Mat, A ∈ lindbladSpan F → Aᴴ ∈ lindbladSpan F

/-- The commutant of the Lindblad family contains only scalar multiples of the
identity: `{Lⱼ}' = ℂ · 𝟙`.  If the Lindblad span is also closed under Hermitian conjugation, this
says that the Lindblad operators have no nontrivial common invariant subspace.
This is the trivial-commutant condition appearing in Wolf Corollary 7.2(2). -/
def HasLindbladSpanTrivialCommutant (F : LindbladForm D) : Prop :=
  ∀ A : Mat,
    (∀ j : Fin F.r, A * F.L j = F.L j * A) →
      ∃ c : ℂ, A = c • (1 : Mat)

/-- The matrices `A` with `(1 - P) A P = 0`: those leaving the range of `P` invariant. -/
private def blockUpperTriangularSubspace (P : Mat) : Submodule ℂ Mat :=
  LinearMap.ker ((LinearMap.mulLeft ℂ (1 - P)).comp (LinearMap.mulRight ℂ P))

private theorem mem_blockUpperTriangularSubspace_iff {P A : Mat} :
    A ∈ blockUpperTriangularSubspace P ↔ (1 - P) * A * P = 0 := by
  rw [Matrix.mul_assoc]
  rfl

private theorem mul_eq_mul_mul_of_block_eq_zero {P A : Mat} (h : (1 - P) * A * P = 0) :
    A * P = P * A * P := by
  rwa [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero] at h

private theorem not_isNontrivialProjection_of_eq_smul_one
    {P : Mat} (hP_nt : IsNontrivialProjection P) {c : ℂ}
    (hP : P = c • (1 : Mat)) : False := by
  have h : (c - 1) • P = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    nth_rw 1 [← Matrix.one_mul P]
    rw [← smul_mul_assoc, ← hP, hP_nt.1.2]
  rcases smul_eq_zero.1 h with hc | h0
  · exact hP_nt.2.2 (by rw [hP, sub_eq_zero.1 hc, one_smul])
  · exact hP_nt.2.1 h0

/-- If an orthogonal projection has vanishing lower-left block on a set of
matrices, then that block vanishes on the entire unital algebra they generate. -/
theorem lower_left_block_vanishes_on_adjoin
    {P : Mat} (hP : IsOrthogonalProjection P) (S : Set Mat)
    (hS : ∀ A : Mat, A ∈ S → (1 - P) * A * P = 0) :
    ∀ A : Mat, A ∈ Algebra.adjoin ℂ S → (1 - P) * A * P = 0 := by
  intro A hA
  induction hA using Algebra.adjoin_induction with
  | mem A hA => exact hS A hA
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, Matrix.mul_one, smul_mul_assoc,
      IsIdempotentElem.one_sub_mul_self hP.2, smul_zero]
  | add A B _ _ hA hB => rw [Matrix.mul_add, Matrix.add_mul, hA, hB, add_zero]
  | mul A B _ _ hA hB =>
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ B, mul_eq_mul_mul_of_block_eq_zero hB,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.zero_mul, Matrix.zero_mul]

/--
Condition (1): full algebra generation by the Lindblad operators together with
`κ = F.toGeneratorDecomp.κ` forbids block-upper-triangular Lindblad
decompositions.
-/
theorem full_algebra_generation_implies_no_blockUpperTriangular
    (F : LindbladForm D)
    (hGen : Algebra.adjoin ℂ
      (Set.range F.L ∪ ({F.toGeneratorDecomp.κ} : Set Mat)) = ⊤) :
    ¬ HasBlockUpperTriangularLindblad F.toLinearMap := by
  intro hBlock
  obtain ⟨P, hP_nt, hT⟩ :=
    hasInvariantCompression_of_hasBlockUpperTriangularLindblad hBlock
  have hgen : GeneratorPreservesCompression F.toLinearMap P :=
    generatorPreservesCompression_of_semigroupPreservesCompression hT
  have hblock : ∀ j : Fin F.r, (1 - P) * F.L j * P = 0 :=
    lindblad_block_of_generatorPreservesCompression hP_nt.1 F hgen
  have hκ_block : (1 - P) * F.toGeneratorDecomp.κ * P = 0 :=
    kappa_block_of_generatorPreservesCompression hP_nt.1 F hgen
  have hall (A : Mat) : (1 - P) * A * P = 0 := by
    refine lower_left_block_vanishes_on_adjoin hP_nt.1 _ ?_ A (hGen ▸ Algebra.mem_top)
    rintro _ (⟨j, rfl⟩ | rfl)
    exacts [hblock j, hκ_block]
  exact (proj_zero_or_one_of_sandwich P hall).elim hP_nt.2.1 hP_nt.2.2

/--
Condition (2): Hermitian closure of the Lindblad span together with trivial
commutant forbids block-upper-triangular Lindblad decompositions.
-/
theorem hermitian_span_trivial_commutant_implies_no_blockUpperTriangular
    (F : LindbladForm D)
    (hHerm : IsLindbladSpanHermitianClosed F)
    (hComm : HasLindbladSpanTrivialCommutant F) :
    ¬ HasBlockUpperTriangularLindblad F.toLinearMap := by
  intro hBlock
  obtain ⟨P, hP_nt, hT⟩ :=
    hasInvariantCompression_of_hasBlockUpperTriangularLindblad hBlock
  have hgen : GeneratorPreservesCompression F.toLinearMap P :=
    generatorPreservesCompression_of_semigroupPreservesCompression hT
  have hblock : ∀ j : Fin F.r, (1 - P) * F.L j * P = 0 :=
    lindblad_block_of_generatorPreservesCompression hP_nt.1 F hgen
  have hblock_span : lindbladSpan F ≤ blockUpperTriangularSubspace P :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun j ↦
      mem_blockUpperTriangularSubspace_iff.2 (hblock j))
  have hcommP (j : Fin F.r) : P * F.L j = F.L j * P := by
    have hstar := mul_eq_mul_mul_of_block_eq_zero (mem_blockUpperTriangularSubspace_iff.1
      (hblock_span (hHerm _ (Submodule.subset_span ⟨j, rfl⟩))))
    have hstar' := congrArg Matrix.conjTranspose hstar
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hP_nt.1.1, ← Matrix.mul_assoc] at hstar'
    rw [hstar', mul_eq_mul_mul_of_block_eq_zero (hblock j)]
  obtain ⟨c, hP_scalar⟩ := hComm P hcommP
  exact not_isNontrivialProjection_of_eq_smul_one hP_nt hP_scalar

/-- For a nontrivial projection `P`, the space of traceless matrices `M` with `(1 - P) M P = 0` has
dimension at most `D² - D`: the map `M ↦ (1 - P) M P` has rank `k (D - k) ≥ D - 1` for
`k = rank P`, and its kernel contains the identity, which is not traceless. -/
private theorem finrank_traceless_blockUT_add_D_le
    {P : Mat} (hP : IsNontrivialProjection P) :
    Module.finrank ℂ (blockUpperTriangularSubspace P ⊓ tracelessMatrixSubspace D :
      Submodule ℂ Mat) + D ≤ D ^ 2 := by
  have hone : (1 : Mat) ∈ blockUpperTriangularSubspace P :=
    mem_blockUpperTriangularSubspace_iff.2
      (by rw [Matrix.mul_one, IsIdempotentElem.one_sub_mul_self hP.1.2])
  have hD : D ≠ 0 := by
    rintro rfl
    exact hP.2.1 (Subsingleton.elim _ _)
  have hlt : blockUpperTriangularSubspace P ⊓ tracelessMatrixSubspace D <
      blockUpperTriangularSubspace P := by
    refine inf_le_left.lt_of_ne fun h ↦ ?_
    have htr : trace (1 : Mat) = 0 := (h.symm ▸ hone :
      (1 : Mat) ∈ blockUpperTriangularSubspace P ⊓ tracelessMatrixSubspace D).2
    rw [Matrix.trace_one, Fintype.card_fin, Nat.cast_eq_zero] at htr
    exact hD htr
  have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((LinearMap.mulLeft ℂ (1 - P)).comp (LinearMap.mulRight ℂ P))
  rw [Matrix.finrank_range_mulLeft_comp_mulRight, Module.finrank_matrix, Module.finrank_self,
    Fintype.card_fin, mul_one, ← sq] at hrn
  change _ + Module.finrank ℂ (blockUpperTriangularSubspace P) = _ at hrn
  have hsum := Matrix.rank_add_rank_one_sub hP.1.2
  rw [Fintype.card_fin] at hsum
  have h1 := Matrix.one_le_rank_of_ne_zero hP.2.1
  have h2 := Matrix.one_le_rank_of_ne_zero (sub_ne_zero.2 (Ne.symm hP.2.2))
  have hmul : P.rank + (1 - P).rank ≤ (1 - P).rank * P.rank + 1 := by nlinarith
  omega

/-- A minimum Lindblad rank greater than `D ^ 2 - D` forbids
block-upper-triangular Lindblad decompositions.

The hypothesis is stated as `rank + D ≥ D ^ 2 + 1`, an equivalent form that
avoids truncated subtraction on natural numbers. The source-facing
Kossakowski-matrix formulation of Wolf, Corollary 7.2(3), is
`TracelessBasisKossakowskiForm.large_rank_implies_no_blockUpperTriangular`. -/
theorem large_kossakowski_rank_implies_no_blockUpperTriangular
    (F : LindbladForm D)
    (hRank : kossakowskiRank F.toLinearMap + D ≥ D ^ 2 + 1) :
    ¬ HasBlockUpperTriangularLindblad F.toLinearMap := by
  intro ⟨P, G, hP_nt, hL_eq, hBlock, _hκ_block⟩
  obtain ⟨G', hG', htrace, hV, -⟩ := G.exists_traceless_in_submodule
    (blockUpperTriangularSubspace P) (mem_blockUpperTriangularSubspace_iff.2
      (by rw [Matrix.mul_one, IsIdempotentElem.one_sub_mul_self hP_nt.1.2]))
    fun j ↦ mem_blockUpperTriangularSubspace_iff.2 (hBlock j)
  obtain ⟨G'', hG'', hr⟩ := G'.exists_equivalent_rank_le_finrank
    (blockUpperTriangularSubspace P ⊓ tracelessMatrixSubspace D) fun j ↦ ⟨hV j, htrace j⟩
  have hkr : kossakowskiRank F.toLinearMap ≤ G''.r :=
    Nat.sInf_le ⟨G'', by rw [hG'', hG', hL_eq], rfl⟩
  have hfin := finrank_traceless_blockUT_add_D_le hP_nt
  omega

/-- Wolf, Corollary 7.2(3), with the source hypothesis
`D ^ 2 - D < rank(C)`: a Kossakowski matrix of this rank cannot admit a
block-upper-triangular Lindblad representation. -/
theorem TracelessBasisKossakowskiForm.large_rank_implies_no_blockUpperTriangular
    (K : TracelessBasisKossakowskiForm D)
    (hRank : D ^ 2 - D < K.C.rank) :
    ¬ HasBlockUpperTriangularLindblad K.toLinearMap := by
  have hRank' : kossakowskiRank K.toLinearMap + D ≥ D ^ 2 + 1 := by
    rw [K.kossakowskiRank_toLinearMap_eq_rank]
    omega
  have hNoBlock := large_kossakowski_rank_implies_no_blockUpperTriangular
    K.sqrtLindbladForm (by
      rw [← K.toLinearMap_eq_sqrtLindbladForm]
      exact hRank')
  rwa [← K.toLinearMap_eq_sqrtLindbladForm] at hNoBlock

/--
If a GKSL generator has no block-upper-triangular Lindblad decomposition,
then the generated quantum dynamical semigroup is not reducible.
-/
theorem not_isReducibleQDS_of_no_blockUpperTriangular_lindblad
    {L : Mat →ₗ[ℂ] Mat}
    (hGKSL : IsGKSLGenerator L)
    (hNoBlockUT : ¬ HasBlockUpperTriangularLindblad L) :
    ¬ HasInvariantCompression L := by
  intro hReducible
  exact hNoBlockUT (hasBlockUpperTriangularLindblad_of_hasInvariantCompression hGKSL hReducible)

/-- Wolf Corollary 7.2 condition (1): full algebra generation implies
non-reducibility. -/
theorem not_isReducible_of_generates_full_algebra
    (F : LindbladForm D)
    (hGen : Algebra.adjoin ℂ
      (Set.range F.L ∪ ({F.toGeneratorDecomp.κ} : Set Mat)) = ⊤) :
    ¬ HasInvariantCompression F.toLinearMap := by
  apply not_isReducibleQDS_of_no_blockUpperTriangular_lindblad
    ((gksl_iff_lindbladForm _).2 ⟨F, rfl⟩)
  exact full_algebra_generation_implies_no_blockUpperTriangular F hGen

/-- Wolf Corollary 7.2 condition (2): Hermitian Lindblad span + trivial
commutant implies non-reducibility. -/
theorem not_isReducible_of_hermitian_span_trivial_commutant
    (F : LindbladForm D)
    (hHerm : IsLindbladSpanHermitianClosed F)
    (hComm : HasLindbladSpanTrivialCommutant F) :
    ¬ HasInvariantCompression F.toLinearMap := by
  apply not_isReducibleQDS_of_no_blockUpperTriangular_lindblad
    ((gksl_iff_lindbladForm _).2 ⟨F, rfl⟩)
  exact hermitian_span_trivial_commutant_implies_no_blockUpperTriangular F hHerm hComm

/-- Wolf Corollary 7.2 condition (3): large Kossakowski rank implies
non-reducibility. -/
theorem not_isReducible_of_kossakowski_rank_ge
    (F : LindbladForm D)
    (hRank : kossakowskiRank F.toLinearMap + D ≥ D ^ 2 + 1) :
    ¬ HasInvariantCompression F.toLinearMap := by
  apply not_isReducibleQDS_of_no_blockUpperTriangular_lindblad
    ((gksl_iff_lindbladForm _).2 ⟨F, rfl⟩)
  exact large_kossakowski_rank_implies_no_blockUpperTriangular F hRank

/-- Wolf, Corollary 7.2(3), in the source notation: if
`rank(C) > D ^ 2 - D`, then the quantum dynamical semigroup is not reducible. -/
theorem TracelessBasisKossakowskiForm.not_isReducible_of_rank_gt
    (K : TracelessBasisKossakowskiForm D)
    (hRank : D ^ 2 - D < K.C.rank) :
    ¬ HasInvariantCompression K.toLinearMap := by
  apply not_isReducibleQDS_of_no_blockUpperTriangular_lindblad
  · exact (gksl_iff_tracelessBasisKossakowskiForm K.toLinearMap).2 ⟨K, rfl⟩
  · exact K.large_rank_implies_no_blockUpperTriangular hRank

end -- noncomputable section
