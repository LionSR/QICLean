/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.Grothendieck.RowColumn
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Analysis.Norm.Grothendieck.Bilinear
import QICLean.Analysis.Norm.Grothendieck.UnitaryAverage
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.MatrixL2Contraction

/-!
# Testing a functional on products costs a linear dimension factor

Expand a bipartite contraction in matrix units of its smaller factor.
Both the units and the corresponding blocks have row and column sums
of squares bounded by the dimension. Apply the noncommutative
Grothendieck inequality to these two families.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate

namespace Matrix.Grothendieck

open scoped Kronecker

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The square of the row-column norm of the matrix units is at most
the dimension. -/
theorem rowColumn_matrix_units :
    RowColumn (fun ij : n × n ↦ single ij.1 ij.2 (1 : ℂ)) (Fintype.card n) := by
  refine ⟨Nat.cast_nonneg _, ?_, ?_⟩
  · simp [Fintype.sum_prod_type, single_mul_single_same, sum_single_one, Nat.cast_smul_eq_nsmul]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [single_mul_single_same, sum_single_one, Nat.cast_smul_eq_nsmul]

private theorem col_blocks {Z : Matrix (n × m) (n × m) ℂ} (h : ‖Z‖ ≤ 1) :
    (∑ i, ∑ j, (Z.submatrix (j, ·) (i, ·))ᴴ * Z.submatrix (j, ·) (i, ·)) ≤
      (Fintype.card n : ℝ) • (1 : Matrix m m ℂ) := by
  have hz : Zᴴ * Z ≤ 1 := by
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (posSemidef_conjTranspose_mul_self Z).nonneg).mp ?_
    rw [← star_eq_conjTranspose, CStarRing.norm_star_mul_self, ← sq]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mpr h
  have hc (i : n) :
      (∑ j, (Z.submatrix (j, ·) (i, ·))ᴴ * Z.submatrix (j, ·) (i, ·)) ≤ 1 := by
    have he : (∑ j, (Z.submatrix (j, ·) (i, ·))ᴴ * Z.submatrix (j, ·) (i, ·)) =
        (Zᴴ * Z).submatrix (i, ·) (i, ·) := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.mul_apply, submatrix_apply, conjTranspose_apply,
        Fintype.sum_prod_type]
    rw [he, Matrix.le_iff]
    have ht := (Matrix.le_iff.mp hz).submatrix (i, ·)
    simpa only [submatrix_sub, Pi.sub_apply, submatrix_one _ (Prod.mk_right_injective i)]
      using ht
  simpa [Nat.cast_smul_eq_nsmul] using sum_le_sum (s := univ) (fun i _ ↦ hc i)

/-- Every bipartite contraction has row-column square at most the
number of block rows, even for singular or nonnormal operators. -/
theorem rowColumn_blocks {Z : Matrix (n × m) (n × m) ℂ} (h : ‖Z‖ ≤ 1) :
    RowColumn (fun ij : n × n ↦ Z.submatrix (ij.1, ·) (ij.2, ·)) (Fintype.card n) := by
  refine ⟨Nat.cast_nonneg _, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact col_blocks h
  · rw [Fintype.sum_prod_type]
    have ht := col_blocks (Z := Zᴴ) (by rwa [l2_opNorm_conjTranspose])
    have he (i j : n) : Zᴴ.submatrix (j, ·) (i, ·) = (Z.submatrix (i, ·) (j, ·))ᴴ := rfl
    simpa only [he, conjTranspose_conjTranspose] using ht

/-- Factor for extending a bound from product tests to joint tests
on a system of smaller dimension `d`. The elementary estimate saves
a factor of two for a one-dimensional system. -/
noncomputable def testCost (d : ℕ) : ℝ := min ((d : ℝ) ^ 2) (2 * d)

theorem testCost_nonneg (d : ℕ) : 0 ≤ testCost d := by unfold testCost; positivity

theorem testCost_le_sq {d e : ℕ} (h : d ≤ e) : testCost d ≤ (e : ℝ) ^ 2 :=
  (min_le_left _ _).trans (by gcongr)

theorem testCost_le_two_mul {d e : ℕ} (h : d ≤ e) : testCost d ≤ 2 * (e : ℝ) :=
  (min_le_right _ _).trans (by gcongr)

variable {ε : ℝ} {F : Matrix (n × m) (n × m) ℂ →ₗ[ℂ] ℂ}

private theorem bound_one (hε : 0 ≤ ε)
    (hF : ∀ X Y, ‖F (X ⊗ₖ Y)‖ ≤ ε * ‖X‖ * ‖Y‖)
    {Z : Matrix (n × m) (n × m) ℂ} (h : ‖Z‖ ≤ 1) :
    ‖F Z‖ ≤ testCost (Fintype.card n) * ε := by
  let T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ →ₗ[ℂ] ℂ :=
    (LinearMap.llcomp ℂ _ _ _ F).comp kroneckerBilinear
  have hs : (∑ ij : n × n, single ij.1 ij.2 (1 : ℂ) ⊗ₖ Z.submatrix (ij.1, ·) (ij.2, ·)) =
      Z := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp [Fintype.sum_prod_type, Matrix.sum_apply, single_apply, ite_and]
  have he := bilinear_le_mul (T := T) hε hF rowColumn_matrix_units (rowColumn_blocks h)
  rw [← hs, map_sum, testCost, min_mul_of_nonneg _ _ hε]
  refine le_min ?_ he
  calc
    _ ≤ ∑ _ : n × n, ε := by
      refine norm_sum_le_of_le _ fun ij _ ↦ (hF _ _).trans ?_
      rw [l2_opNorm_single_one, mul_one]
      exact mul_le_of_le_one_right hε ((l2_opNorm_submatrix_le_of_injective _
        (Prod.mk_right_injective _) (Prod.mk_right_injective _)).trans h)
    _ = _ := by simp [sq]

/-- A bound on products controls a functional on the full algebra
with a linear loss in the first dimension. -/
theorem norm_map_le_left (hε : 0 ≤ ε)
    (hF : ∀ X Y, ‖F (X ⊗ₖ Y)‖ ≤ ε * ‖X‖ * ‖Y‖) (Z : Matrix (n × m) (n × m) ℂ) :
    ‖F Z‖ ≤ testCost (Fintype.card n) * ε * ‖Z‖ := by
  by_cases hz : Z = 0
  · simp [hz]
  have hp : 0 < ‖Z‖ := norm_pos_iff.mpr hz
  have h : ‖(‖Z‖ : ℂ)⁻¹ • Z‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  have he := bound_one hε hF h
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le,
    inv_mul_le_iff₀ hp, mul_comm ‖Z‖] at he
  exact he

/-- **Linear dimension cost for product tests.** The smaller local
dimension suffices, regardless of the size of the other system. -/
theorem norm_map_le (hε : 0 ≤ ε)
    (hF : ∀ X Y, ‖F (X ⊗ₖ Y)‖ ≤ ε * ‖X‖ * ‖Y‖) (Z : Matrix (n × m) (n × m) ℂ) :
    ‖F Z‖ ≤ testCost (min (Fintype.card n) (Fintype.card m)) * ε * ‖Z‖ := by
  rcases le_total (Fintype.card n) (Fintype.card m) with h | h
  · rw [min_eq_left h]
    exact norm_map_le_left hε hF Z
  rw [min_eq_right h]
  let e := Equiv.prodComm n m
  let L := reindexLinearEquiv ℂ ℂ e e
  have hrev : ∀ X Y, ‖(F.comp L.symm.toLinearMap) (X ⊗ₖ Y)‖ ≤ ε * ‖X‖ * ‖Y‖ := by
    intro X Y
    have he : L.symm (X ⊗ₖ Y) = Y ⊗ₖ X := by
      ext ⟨i, a⟩ ⟨j, b⟩
      exact mul_comm _ _
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, mul_right_comm]
    exact hF _ _
  have h := norm_map_le_left hε hrev (L Z)
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, L.symm_apply_apply,
    show ‖L Z‖ = ‖Z‖ from l2_opNorm_reindex e e Z] at h
  exact h

/-- A uniform test on product unitaries gives a bound on arbitrary
product matrices with the same constant. -/
theorem norm_map_kronecker_le
    (hF : ∀ U : unitaryGroup n ℂ, ∀ V : unitaryGroup m ℂ, ‖F (U.val ⊗ₖ V.val)‖ ≤ ε)
    (X : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    ‖F (X ⊗ₖ Y)‖ ≤ ε * ‖X‖ * ‖Y‖ := by
  refine norm_map_of_unitaries (F := F.comp (kroneckerBilinear X)) ?_ Y
  intro V
  exact norm_map_of_unitaries (F := F.comp (kroneckerBilinear.flip V.val))
    (fun U ↦ hF U V) X

end Matrix.Grothendieck
