/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.ThreeRegion.Cut
public import QICLean.Algebra.OperatorSchmidt.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Right contractions of regional operators

Contracting the exterior of a region does not increase operator-Schmidt rank across
any smaller region. The proof uses the actual three-way cut coordinates and arbitrary
linear functionals, rather than an assumed product representation of the output.

Supporting algebra for Landau, Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`,
Claim `c:errorreduction`, lines 584--591.

Also includes the merged declarations for:
Operator decompositions whose left factors are right contractions.
-/

@[expose] public section

section OperatorRightContractionSection

open scoped BigOperators Kronecker

namespace Matrix

/-- Contract the right matrix factor by a linear functional. This supplies the left
factors in LVV13, `algo53.tex`, decomposition `e:decomp`, lines 584--591. -/
def operatorRightContraction {m n : Type*}
    (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) (K : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  fun x y ↦ φ (operatorBlock K x y)

/-- A shortest product decomposition can be chosen with every left factor obtained by
right contraction. Supporting algebra for LVV13, `algo53.tex`, `e:decomp`, lines 584--591. -/
theorem exists_operatorRightContraction_decomposition {m n : Type*}
    [Fintype m] [Finite n] (K : Matrix (m × n) (m × n) ℂ) :
    ∃ (φ : Fin (operatorSchmidtRank K) → Matrix n n ℂ →ₗ[ℂ] ℂ)
      (B : Fin (operatorSchmidtRank K) → Matrix n n ℂ),
      K = ∑ j, operatorRightContraction (φ j) K ⊗ₖ B j := by
  classical
  let S := operatorBlockSpan K
  let b := Module.finBasis ℂ S
  let φ := fun t ↦ (b.coord t).comp S.subtype.leftInverse
  have hblock (x y : m) : operatorBlock K x y ∈ S :=
    Submodule.subset_span ⟨(x, y), rfl⟩
  rw [operatorSchmidtRank_eq_finrank_operatorBlockSpan]
  refine ⟨φ, fun t ↦ (b t : Matrix n n ℂ), ?_⟩
  ext ⟨x, u⟩ ⟨y, v⟩
  have hrec := congrArg (fun X : S ↦ (X : Matrix n n ℂ))
    (b.sum_repr ⟨operatorBlock K x y, hblock x y⟩)
  have hφ (t) : φ t (operatorBlock K x y) = b.repr ⟨_, hblock x y⟩ t := by
    dsimp only [φ, LinearMap.comp_apply]
    change (b.coord t) (S.subtype.leftInverse (S.subtype ⟨_, hblock x y⟩)) = _
    rw [LinearMap.leftInverse_apply_of_inj S.ker_subtype]
    rfl
  have hentry := congrFun (congrFun hrec u) v
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply,
    Matrix.smul_apply, kroneckerMap_apply, operatorRightContraction, hφ, smul_eq_mul,
    operatorBlock_apply] using hentry.symm

/-- Contracting the last factor of a three-factor operator cannot increase its rank at
the first cut. Supporting algebra for LVV13, `algo53.tex`, Claim `c:errorreduction`,
the internal bond bound at line 591. Empty factors and zero ranks are included. -/
theorem operatorSchmidtRank_operatorRightContraction_le {a b c : Type*}
    [Fintype a] [Finite b] [Finite c]
    (φ : Matrix c c ℂ →ₗ[ℂ] ℂ) (K : Matrix ((a × b) × c) ((a × b) × c) ℂ) :
    operatorSchmidtRank (operatorRightContraction φ K) ≤
      operatorSchmidtRank (K.reindex (Equiv.prodAssoc a b c) (Equiv.prodAssoc a b c)) := by
  classical
  let := Fintype.ofFinite b
  obtain ⟨A, Y, hK⟩ := hasOperatorSchmidtDecomposition_operatorSchmidtRank
    (K.reindex (Equiv.prodAssoc a b c) (Equiv.prodAssoc a b c))
  apply operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition
  refine ⟨A, fun j ↦ operatorRightContraction φ (Y j), ?_⟩
  ext ⟨x, u⟩ ⟨y, v⟩
  have hblock : operatorBlock K (x, u) (y, v) =
      ∑ j, A j x y • operatorBlock (Y j) u v := by
    ext z z'
    simpa only [reindex_apply, submatrix_apply, Equiv.symm_symm,
      Equiv.prodAssoc_symm_apply, Matrix.sum_apply, kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul, operatorBlock_apply] using
      congrArg (fun M ↦ M (x, (u, z)) (y, (v, z'))) hK
  change φ (operatorBlock K (x, u) (y, v)) = _
  simp only [hblock, map_sum, map_smul, smul_eq_mul, Matrix.sum_apply,
    kroneckerMap_apply, operatorRightContraction]

end Matrix

end OperatorRightContractionSection

section RegionalRightContractionSection

open Matrix

namespace Entropy

variable {V : Type*} [Finite V] [DecidableEq V] {n : V → ℕ} {A B : Finset V}

private def outsideSplitEquiv (hAB : A ⊆ B) :
    ((v : {v : V // v ∉ A}) → Fin (n v)) ≃
      ((v : {v : V // v ∈ B \ A}) → Fin (n v)) × ((v : {v : V // v ∉ B}) → Fin (n v)) where
  toFun z := (fun v ↦ z ⟨v, (Finset.mem_sdiff.mp v.property).2⟩,
    fun v ↦ z ⟨v, fun h ↦ v.property (hAB h)⟩)
  invFun p v := if hv : v.val ∈ B then p.1 ⟨v, Finset.mem_sdiff.mpr ⟨hv, v.property⟩⟩
    else p.2 ⟨v, hv⟩
  left_inv z := by
    funext v
    by_cases hv : v.val ∈ B <;> simp [hv]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext v
      simp [(Finset.mem_sdiff.mp v.property).1]
    · funext v
      simp [v.property]

/-- Contracting the exterior of `B` preserves the rank bound across `A ⊆ B`.
Supporting algebra for LVV13, `algo53.tex`, Claim `c:errorreduction`, line 591. -/
theorem operatorSchmidtRank_rightContraction_subset_le (hAB : A ⊆ B)
    (K : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (φ : Matrix ((v : {v : V // v ∉ B}) → Fin (n v))
      ((v : {v : V // v ∉ B}) → Fin (n v)) ℂ →ₗ[ℂ] ℂ) :
    operatorSchmidtRank
      ((operatorRightContraction φ (ManyBody.cutOperator B K)).reindex
        (ManyBody.subsetSplitEquiv (fun v ↦ Fin (n v)) hAB)
        (ManyBody.subsetSplitEquiv (fun v ↦ Fin (n v)) hAB)) ≤
      operatorSchmidtRank (ManyBody.cutOperator A K) := by
  classical
  let := Fintype.ofFinite V
  let e := ManyBody.threeCutEquiv (fun v ↦ Fin (n v)) hAB
  let ρ := K.reindex e e
  have hcontract : (operatorRightContraction φ (ManyBody.cutOperator B K)).reindex
      (ManyBody.subsetSplitEquiv (fun v ↦ Fin (n v)) hAB)
      (ManyBody.subsetSplitEquiv (fun v ↦ Fin (n v)) hAB) =
      operatorRightContraction φ ρ := by
    ext x y
    apply congrArg φ
    ext z z'
    change K ((ManyBody.cutEquiv (fun v ↦ Fin (n v)) B).symm
        ((ManyBody.subsetSplitEquiv (fun v ↦ Fin (n v)) hAB).symm x, z))
      ((ManyBody.cutEquiv (fun v ↦ Fin (n v)) B).symm
        ((ManyBody.subsetSplitEquiv (fun v ↦ Fin (n v)) hAB).symm y, z')) =
      K ((ManyBody.threeCutEquiv (fun v ↦ Fin (n v)) hAB).symm (x, z))
        ((ManyBody.threeCutEquiv (fun v ↦ Fin (n v)) hAB).symm (y, z'))
    rw [ManyBody.threeCutEquiv_eq_trans]
    rfl
  have hcoords : e.trans (Equiv.prodAssoc _ _ _) =
      (ManyBody.cutEquiv (fun v ↦ Fin (n v)) A).trans
          ((Equiv.refl _).prodCongr (outsideSplitEquiv hAB)) := by
    ext σ <;> rfl
  rw [hcontract]
  refine (operatorSchmidtRank_operatorRightContraction_le φ ρ).trans_eq ?_
  change operatorSchmidtRank
    (K.reindex (e.trans (Equiv.prodAssoc _ _ _)) (e.trans (Equiv.prodAssoc _ _ _))) = _
  rw [hcoords]
  exact operatorSchmidtRank_reindex_prodCongr (ManyBody.cutOperator A K)
    (Equiv.refl _) (outsideSplitEquiv hAB)

end Entropy

end RegionalRightContractionSection
