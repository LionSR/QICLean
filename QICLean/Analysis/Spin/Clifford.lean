/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Real Clifford systems and their elementary rotations

A real combination of pairwise anticommuting Hermitian involutions has
operator norm equal to the Euclidean norm of its coefficients. A product
of two generators times `-i/2` generates a unit rotation in their plane.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

variable {d ι : Type*} [Fintype d] [DecidableEq d] {C : ι → Matrix d d ℂ}

/-- A family of self-adjoint Clifford generators with unit squares. -/
structure IsCliffordFamily (C : ι → Matrix d d ℂ) : Prop where
  /-- The generators are observables. -/
  hermitian : ∀ i, (C i).IsHermitian
  /-- Each generator is an involution. -/
  square : ∀ i, C i * C i = 1
  /-- Different generators anticommute. -/
  anti : ∀ {i j}, i ≠ j → C i * C j = -(C j * C i)

/-- Hamiltonian for an oriented rotation from `C i` to `C j`. -/
noncomputable def cliffordPlane (C : ι → Matrix d d ℂ) (i j : ι) : Matrix d d ℂ :=
  (-Complex.I / 2) • (C j * C i)

namespace IsCliffordFamily

variable (h : IsCliffordFamily C) {i j : ι}

include h

theorem mem_unitary (i : ι) : C i ∈ unitary (Matrix d d ℂ) := by
  apply mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose, (h.hermitian i).eq, h.square]

theorem norm [Nonempty d] (i : ι) : ‖C i‖ = 1 :=
  CStarRing.norm_of_mem_unitary (h.mem_unitary i)

theorem sum_sq (S : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ S, a i • C i) ^ 2 = (∑ i ∈ S, a i ^ 2) • (1 : Matrix d d ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hc : a i • C i * (∑ j ∈ S, a j • C j) =
        -((∑ j ∈ S, a j • C j) * a i • C i) := by
      rw [mul_sum, sum_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      have hn : i ≠ j := by rintro rfl; contradiction
      rw [smul_mul_assoc, mul_smul_comm, h.anti hn, smul_neg, smul_neg,
        mul_smul_comm, smul_mul_assoc]
    rw [sq] at ih
    rw [sum_insert hi, sum_insert hi, sq, add_mul, mul_add, mul_add, hc, ih,
      smul_mul_assoc, mul_smul_comm, h.square, smul_smul, ← sq, add_smul]
    abel

/-- The operator norm gives exactly the sum of squares, including for
an incomplete family in a larger representation. -/
theorem norm_sum_sq [Nonempty d] (S : Finset ι) (a : ι → ℝ) :
    ‖∑ i ∈ S, a i • C i‖ ^ 2 = ∑ i ∈ S, a i ^ 2 := by
  have hstar : (∑ i ∈ S, a i • C i)ᴴ = ∑ i ∈ S, a i • C i := by
    simp only [conjTranspose_sum, conjTranspose_smul, star_trivial, (h.hermitian _).eq]
  rw [sq, ← CStarRing.norm_star_mul_self, star_eq_conjTranspose, hstar, ← sq, h.sum_sq,
    norm_smul, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]

theorem isHermitian_plane (hne : i ≠ j) : (cliffordPlane C i j).IsHermitian := by
  rw [IsHermitian, cliffordPlane, conjTranspose_smul, conjTranspose_mul,
    (h.hermitian _).eq, (h.hermitian _).eq, h.anti hne, smul_neg]
  simp [neg_div]

theorem norm_plane [Nonempty d] (i j : ι) : ‖cliffordPlane C i j‖ = 1 / 2 := by
  rw [cliffordPlane, norm_smul, CStarRing.norm_mul_mem_unitary _ (h.mem_unitary _), h.norm,
    norm_div, norm_neg, Complex.norm_I, mul_one]
  norm_num

omit h [DecidableEq d] in
private theorem plane_action (i j : ι) (A : Matrix d d ℂ) :
    Complex.I • (cliffordPlane C i j * A - A * cliffordPlane C i j) =
      (1 / 2 : ℂ) • (C j * C i * A - A * (C j * C i)) := by
  rw [cliffordPlane, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul]
  congr 1
  rw [← mul_div_assoc, mul_neg, Complex.I_mul_I]
  ring

/-- Action in the plane, vanishing on all other generators. -/
theorem plane_commutator [DecidableEq ι] (hne : i ≠ j) (k : ι) :
    Complex.I • (cliffordPlane C i j * C k - C k * cliffordPlane C i j) =
      (if k = i then C j else 0) - (if k = j then C i else 0) := by
  rw [plane_action]
  by_cases hi : k = i
  · subst k
    rw [ite_eq_left rfl, ite_eq_right hne, mul_assoc, h.square, mul_one, ← mul_assoc, h.anti hne,
      neg_mul, mul_assoc, h.square, mul_one]
    module
  by_cases hj : k = j
  · subst k
    rw [ite_eq_right hi, ite_eq_left rfl, mul_assoc, h.anti hne,
      mul_neg, ← mul_assoc, h.square, one_mul]
    module
  rw [ite_eq_right hi, ite_eq_right hj, ← mul_assoc (C k), h.anti hj, neg_mul, mul_assoc,
    mul_assoc, h.anti hi, mul_neg, neg_neg, sub_self, smul_zero, sub_self]

end IsCliffordFamily
end Matrix
