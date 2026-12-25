/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Complex.Basic
public import QICLean.Init.EmptyIndex
public import Mathlib.LinearAlgebra.Matrix.Vec
public import QICLean.Algebra.Module.FinSpanOfFinrank
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-!
# Elementary facts on the rank of a matrix

This file proves that the rank of a finite matrix is invariant under scalar extension, and collects
rank--nullity counts.

## Main results

* `Matrix.rank_map_algebraMap`: extending scalars along a faithful field
  extension preserves the rank of a finite matrix.
* `Matrix.rank_add_finrank_ker`, `Matrix.rank_add_card_le_of_mulVec_eq_zero`: rank–nullity for a
  matrix with `n` columns, and the bound it gives when the matrix annihilates a linearly
  independent family.
* `Matrix.rank_add_le`, `Matrix.rank_sub_le`: subadditivity of the rank.
* `Matrix.rank_mul_mul_eq_of_mul_eq_one`: multiplication by a left-invertible matrix on the left
  and by a right-invertible matrix on the right preserves the rank.
* `Matrix.isUnit_iff_rank_eq_card`: a square matrix is invertible if and only if it has full rank.
* `Matrix.trace_eq_rank_of_idempotent`: the trace of a complex idempotent is its rank.

Moved from TNLean, `TNLean/MPS/FundamentalTheorem/Refinement/QubitRootRank.lean` at commit
`021ba0bd19` (Apache-2.0).
-/

@[expose] public section

open Matrix Module Submodule Set

namespace Matrix

variable {K m n : Type*} [Field K] [Finite n]

variable [Finite m]

/-- Extending scalars along a faithful field extension does not change the rank
of a finite matrix. -/
theorem rank_map_algebraMap {L : Type*}
    [Field L] [Algebra K L] [FaithfulSMul K L]
    (A : Matrix m n K) :
    (A.map (algebraMap K L)).rank = A.rank := by
  classical
  let _ := Fintype.ofFinite n
  have hli (s : ℕ) (j : Fin s → n) :
      LinearIndependent L (fun i ↦ (A.map (algebraMap K L)).col (j i)) ↔
        LinearIndependent K (fun i ↦ A.col (j i)) := by
    have hcols :
        (fun i ↦ (A.map (algebraMap K L)).col (j i)) =
          (fun i ↦ (algebraMap K L) ∘ A.col (j i)) := by
      funext i x
      rfl
    rw [hcols]
    exact linearIndependent_algebraMap_comp_iff
  apply le_antisymm
  · rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
    obtain ⟨v, hv_mem, _, hv_ind⟩ :=
      Submodule.exists_fun_fin_finrank_span_eq L
        (Set.range (A.map (algebraMap K L)).col)
    choose j hj using hv_mem
    have hselectedL :
        LinearIndependent L (fun i ↦ (A.map (algebraMap K L)).col (j i)) := by
      rw [funext hj]
      exact hv_ind
    have hselectedK : LinearIndependent K (fun i ↦ A.col (j i)) :=
      (hli _ j).mp hselectedL
    have hrange : Set.range (fun i ↦ A.col (j i)) ⊆ Set.range A.col := by
      rintro _ ⟨i, rfl⟩
      exact ⟨j i, rfl⟩
    simpa only [Fintype.card_fin] using
      (linearIndependent_iff_card_le_finrank_span.mp hselectedK).trans
      (Submodule.finrank_mono (Submodule.span_mono hrange))
  · rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
    obtain ⟨v, hv_mem, _, hv_ind⟩ :=
      Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
    choose j hj using hv_mem
    have hselectedK : LinearIndependent K (fun i ↦ A.col (j i)) := by
      rw [funext hj]
      exact hv_ind
    have hselectedL :
        LinearIndependent L (fun i ↦ (A.map (algebraMap K L)).col (j i)) :=
      (hli _ j).mpr hselectedK
    have hrange :
        Set.range (fun i ↦ (A.map (algebraMap K L)).col (j i)) ⊆
          Set.range (A.map (algebraMap K L)).col := by
      rintro _ ⟨i, rfl⟩
      exact ⟨j i, rfl⟩
    simpa only [Fintype.card_fin] using
      (linearIndependent_iff_card_le_finrank_span.mp hselectedL).trans
      (Submodule.finrank_mono (Submodule.span_mono hrange))

end Matrix

section MatrixRankKronecker

/-!
# Rank of a Kronecker product

This file proves that matrix rank is multiplicative under the Kronecker product over a field.

## Main results

* `Matrix.rank_kronecker`: the rank of `A ⊗ₖ B` is the product of the ranks of `A` and `B`.
* `Matrix.finrank_range_mulLeft_comp_mulRight`: the map `X ↦ A X B` has rank `rank A * rank B`.
* `Matrix.rank_add_rank_one_sub`: the ranks of an idempotent `P` and of `1 - P` add up to the size
  of the matrix.
-/

open scoped Kronecker

namespace Matrix

variable {K m n p q : Type*} [Field K] [Finite m] [Finite n] [Finite p] [Finite q]

/-- Matrix rank is multiplicative under the Kronecker product over a field. -/
theorem rank_kronecker (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let _ := Fintype.ofFinite n
  let _ := Fintype.ofFinite q
  rw [Matrix.rank_eq_finrank_range_toLin (A ⊗ₖ B)
      ((Pi.basisFun K m).tensorProduct (Pi.basisFun K p))
      ((Pi.basisFun K n).tensorProduct (Pi.basisFun K q)),
    Matrix.toLin_kronecker,
    TensorProduct.range_map,
    ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj
      (Module.Flat.tensorProduct_mapIncl_injective_of_left
        (LinearMap.range (Matrix.toLin (Pi.basisFun K n) (Pi.basisFun K m) A))
        (LinearMap.range (Matrix.toLin (Pi.basisFun K q) (Pi.basisFun K p) B))),
    Module.finrank_tensorProduct,
    ← Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun K m) (Pi.basisFun K n),
    ← Matrix.rank_eq_finrank_range_toLin B (Pi.basisFun K p) (Pi.basisFun K q)]

/-- The map `X ↦ A X B` has rank `rank A * rank B`. -/
theorem finrank_range_mulLeft_comp_mulRight {m : Type*} [Fintype m]
    (A B : Matrix m m K) :
    Module.finrank K (LinearMap.range ((LinearMap.mulLeft K A).comp (LinearMap.mulRight K B))) =
      A.rank * B.rank := by
  let e : Matrix m m K ≃ₗ[K] (m × m → K) :=
    { toFun := vec
      map_add' := vec_add
      map_smul' := vec_smul
      invFun := fun v ↦ of fun i j ↦ v (j, i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h : e.toLinearMap ∘ₗ (LinearMap.mulLeft K A).comp (LinearMap.mulRight K B) =
      (Bᵀ ⊗ₖ A).mulVecLin ∘ₗ e.toLinearMap := by
    ext1 X
    change vec (A * (X * B)) = (Bᵀ ⊗ₖ A) *ᵥ vec X
    rw [kronecker_mulVec_vec, transpose_transpose, Matrix.mul_assoc]
  have hr := congrArg LinearMap.range h
  rw [LinearMap.range_comp, LinearEquiv.range_comp] at hr
  rw [← e.finrank_map_eq, hr, finrank_range_mulVecLin, rank_kronecker, rank_transpose, mul_comm]

/-- A nonzero matrix acts nontrivially on some vector. -/
theorem exists_mulVec_ne_zero {m n : Type*} [Fintype n] {M : Matrix m n K} (hM : M ≠ 0) :
    ∃ x, M *ᵥ x ≠ 0 := by
  classical
  by_contra! h
  exact hM (Matrix.ext fun i j ↦ by simpa using congrFun (h (Pi.single j 1)) i)

/-- A nonzero matrix has rank at least one. -/
theorem one_le_rank_of_ne_zero {M : Matrix m n K} (hM : M ≠ 0) : 1 ≤ M.rank := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  obtain ⟨x, hx⟩ := exists_mulVec_ne_zero hM
  rw [← finrank_range_mulVecLin, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
    Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨⟨M *ᵥ x, x, rfl⟩, fun h ↦ hx (congrArg Subtype.val h)⟩

/-- The ranks of an idempotent and of its complement add up to the size of the matrix. -/
theorem rank_add_rank_one_sub {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n K}
    (hP : P * P = P) : P.rank + (1 - P).rank = Fintype.card n := by
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v
    exact ⟨by rintro ⟨w, rfl⟩; simp [mulVec_sub, mulVec_mulVec, hP],
      fun hv ↦ ⟨v, by simp [show P *ᵥ v = 0 from hv]⟩⟩
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, hrange,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

/-- A square matrix is invertible exactly when it has full rank. -/
theorem isUnit_iff_rank_eq_card {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K) :
    IsUnit A ↔ A.rank = Fintype.card n := by
  refine ⟨rank_of_isUnit A, fun h ↦ mulVec_surjective_iff_isUnit.1 ?_⟩
  change Function.Surjective A.mulVecLin
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_range_mulVecLin, finrank_pi, h]

/-- Rank–nullity for a matrix with `n` columns. -/
theorem rank_add_finrank_ker {m : Type*} {n : ℕ} (M : Matrix m (Fin n) K) :
    M.rank + finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [← finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker, finrank_pi,
    Fintype.card_fin]

/-- A matrix with `n` columns that annihilates a linearly independent family has rank at most
`n` minus the size of the family. -/
theorem rank_add_card_le_of_mulVec_eq_zero {m ι : Type*} [Fintype ι] {n : ℕ}
    {M : Matrix m (Fin n) K} {v : ι → Fin n → K} (hv : LinearIndependent K v)
    (hM : ∀ i, M *ᵥ v i = 0) : M.rank + Fintype.card ι ≤ n :=
  (Nat.add_le_add_left (hv.card_le_finrank_of_mem hM) _).trans_eq M.rank_add_finrank_ker

/-- Multiplication on the left by a matrix with a left inverse and on the right by a matrix with a
right inverse preserves the rank. -/
theorem rank_mul_mul_eq_of_mul_eq_one {l m n o : Type*} [Fintype l] [Fintype m] [Fintype n]
    [Fintype o] [DecidableEq m] [DecidableEq n] {A : Matrix l m K} {A' : Matrix m l K}
    {B : Matrix n o K} {B' : Matrix o n K} (hA : A' * A = 1) (hB : B * B' = 1)
    (X : Matrix m n K) : (A * X * B).rank = X.rank := by
  refine le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
  have h : A' * (A * X * B) * B' = X := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ B, hB, Matrix.mul_one, ← Matrix.mul_assoc, hA,
      Matrix.one_mul]
  exact (congrArg Matrix.rank h).ge.trans
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

/-- Rank is subadditive. -/
theorem rank_add_le {m n : Type*} [Finite m] [Finite n] (A B : Matrix m n K) :
    (A + B).rank ≤ A.rank + B.rank := by
  have := Fintype.ofFinite n
  rw [← finrank_range_mulVecLin (A + B), ← finrank_range_mulVecLin A, ← finrank_range_mulVecLin B]
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [mulVecLin_add]
  exact LinearMap.range_add_le _ _

/-- The rank of a difference is at most the sum of the ranks. -/
theorem rank_sub_le {m n : Type*} [Finite m] [Finite n] (A B : Matrix m n K) :
    (A - B).rank ≤ A.rank + B.rank := by
  classical
  have := Fintype.ofFinite n
  have hB : -B = B * (-1 : Matrix n n K) := by rw [Matrix.mul_neg, Matrix.mul_one]
  rw [sub_eq_add_neg, hB]
  exact (rank_add_le A _).trans (Nat.add_le_add_left (rank_mul_le_left B _) _)

/-- A diagonal matrix of size `n` with two zero diagonal entries has rank at most `n - 2`. -/
theorem rank_diagonal_add_two_le {n : ℕ} {w : Fin n → K} {a b : Fin n} (hab : a ≠ b)
    (ha : w a = 0) (hb : w b = 0) : (diagonal w).rank + 2 ≤ n := by
  classical
  rw [rank_diagonal, Fintype.card_subtype]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i ↦ w i ≠ 0
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h2 : ({a, b} : Finset (Fin n)).card ≤ (Finset.univ.filter fun i ↦ ¬w i ≠ 0).card :=
    Finset.card_le_card (by simp [Finset.insert_subset_iff, ha, hb])
  rw [Finset.card_pair hab] at h2
  omega

end Matrix

end MatrixRankKronecker

section

open scoped Matrix BigOperators

private abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

private def detPolar : LinearMap.BilinForm ℂ QubitMatrix :=
  LinearMap.mk₂ ℂ
    (fun A B => A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1)
    (by intro A B C; simp only [Matrix.add_apply]; ring)
    (by intro c A B; simp only [Matrix.smul_apply, smul_eq_mul]; ring)
    (by intro A B C; simp only [Matrix.add_apply]; ring)
    (by intro c A B; simp only [Matrix.smul_apply, smul_eq_mul]; ring)

private theorem detPolar_symm (A B : QubitMatrix) : detPolar A B = detPolar B A := by
  simp only [detPolar, LinearMap.mk₂_apply]
  ring

private theorem detPolar_left_nondegenerate (A : QubitMatrix)
    (hA : ∀ B, detPolar A B = 0) : A = 0 := by
  have h00 := hA (Matrix.single 1 1 1)
  have h01 := hA (Matrix.single 1 0 1)
  have h10 := hA (Matrix.single 0 1 1)
  have h11 := hA (Matrix.single 0 0 1)
  simp [detPolar] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using h00
  · simpa using h01
  · simpa using h10
  · simpa using h11

namespace Matrix

/-- An all-singular complex subspace of `2 × 2` matrices has dimension at
most two. Polarization of determinant makes the subspace isotropic for a
nondegenerate bilinear form on a four-dimensional space. This supplies
the low-dimensional root-rank argument for arXiv:1708.00029, Theorem 4.1. -/
theorem finrank_le_two_of_forall_det_eq_zero_fin_two
    (S : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (hDet : ∀ X ∈ S, X.det = 0) : Module.finrank ℂ S ≤ 2 := by
  have hNondeg : detPolar.Nondegenerate := by
    refine ⟨detPolar_left_nondegenerate, ?_⟩
    intro A hA
    apply detPolar_left_nondegenerate A
    intro B
    rw [detPolar_symm]
    exact hA B
  have hLe : S ≤ detPolar.orthogonal S := by
    intro A hA
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro B hB
    have hAB := hDet (B + A) (S.add_mem hB hA)
    have hA' := hDet A hA
    have hB' := hDet B hB
    simp only [Matrix.det_fin_two, Matrix.add_apply] at hAB hA' hB'
    change B 0 0 * A 1 1 + B 1 1 * A 0 0 - B 0 1 * A 1 0 - B 1 0 * A 0 1 = 0
    linear_combination hAB - hA' - hB'
  have hDim := Submodule.finrank_mono hLe
  have hTotal : Module.finrank ℂ QubitMatrix = 4 := by simp [Module.finrank_matrix]
  rw [LinearMap.BilinForm.finrank_orthogonal hNondeg, hTotal] at hDim
  change Module.finrank ℂ S ≤ 4 - Module.finrank ℂ S at hDim
  omega

/-- The trace of a complex idempotent is its rank. Hermiticity is unnecessary. -/
theorem trace_eq_rank_of_idempotent {n : Type*} [Fintype n]
    (P : Matrix n n ℂ) (hP : IsIdempotentElem P) : P.trace = (P.rank : ℂ) := by
  classical
  have hLin : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin.comp P.mulVecLin = P.mulVecLin
    rw [← Matrix.mulVecLin_mul, hP.eq]
  have hTrace := (LinearMap.IsIdempotentElem.isProj_range _ hLin).trace
  rw [Matrix.trace_mulVecLin_eq] at hTrace
  simpa only [Matrix.finrank_range_mulVecLin] using hTrace

end Matrix

end
