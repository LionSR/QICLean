/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.IsingStar
public import QICLean.ManyBody.Sites.BinarySpinParity
import QICLean.Algebra.Unitary.MatrixUnitaryBetween

/-!
# Spin parity and Pauli flips

The product of the `Z` operators over a set commutes with flips off
the set and anticommutes with flips inside. We will use the parity of
the entire exterior to detect a sum of propagated strings at once.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.Ising

variable {V : Type*} [Fintype V] [DecidableEq V] {x y : V} {S D : Finset V}
local notation "Spins" => (fun _ : V ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

/-- Product of the longitudinal Pauli observables on `S`. -/
noncomputable def parity (S : Finset V) : Op :=
  diagonal fun σ ↦ ((∏ x ∈ S, isingSpinSign (σ x) : ℝ) : ℂ)

theorem parity_mem (h : S ⊆ D) : parity S ∈ supportedOperators Spins D := by
  apply diagonal_mem_supportedOperators
  intro σ τ he
  exact congrArg Complex.ofReal (prod_congr rfl fun i hi ↦ congrArg _ (he i (h hi)))

omit [DecidableEq V] in
theorem parity_isHermitian (S : Finset V) : (parity S).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)

theorem parity_commute (S D : Finset V) : Commute (parity S) (parity D) := by
  unfold Commute SemiconjBy parity
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm]

omit [DecidableEq V] in
@[simp]
theorem parity_empty : parity (∅ : Finset V) = 1 := by
  simp [parity, diagonal_one]

@[simp]
theorem parity_mul_self (S : Finset V) : parity S * parity S = 1 := by
  rw [parity, diagonal_mul_diagonal]
  have he (σ : Ω) : (∏ x ∈ S, isingSpinSign (σ x)) * (∏ x ∈ S, isingSpinSign (σ x)) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun x _ ↦ by simp [isingSpinSign]; split <;> simp
  simp only [← Complex.ofReal_mul, he, Complex.ofReal_one, diagonal_one]

theorem parity_unitary (S : Finset V) : parity S ∈ unitary Op := by
  apply mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose, (parity_isHermitian _).eq, parity_mul_self]

@[simp] theorem norm_parity (S : Finset V) : ‖parity S‖ = 1 :=
  CStarRing.norm_of_mem_unitary (parity_unitary S)

theorem parity_insert (hx : x ∉ S) : parity (insert x S) = parity {x} * parity S := by
  simp [parity, diagonal_mul_diagonal, hx]

@[simp] theorem spinFlip_mul_self (x : V) : spinFlip x * spinFlip x = 1 := by
  have h : spinFlip x ∈ unitary Op := Equiv.Perm.permMatrix_mem_unitaryGroup (flipAt x)
  have he := Matrix.mem_unitaryGroup_iff.mp h
  rwa [star_eq_conjTranspose, (spinFlip_isHermitian x).eq] at he

theorem spinFlip_commute (h : x ≠ y) : Commute (spinFlip x) (spinFlip y) :=
  commute_of_mem_supportedOperators_of_disjoint (spinFlip_mem _) (spinFlip_mem _) (by simpa)

theorem spinFlip_parity_of_notMem (h : x ∉ S) : Commute (spinFlip x) (parity S) :=
  commute_of_mem_supportedOperators_of_disjoint (spinFlip_mem _)
    (parity_mem (Subset.refl S)) (disjoint_singleton_left.mpr h)

theorem spinFlip_parity_of_mem (h : x ∈ S) :
    spinFlip x * parity S = -(parity S * spinFlip x) := by
  have he : spinFlip x * parity {x} = -(parity {x} * spinFlip x) := by
    ext σ τ
    rw [Matrix.neg_apply, parity, mul_diagonal, diagonal_mul, spinFlip_apply]
    simp only [prod_singleton]
    split
    · rename_i hτ
      subst τ
      cases hσ : σ x <;> simp [isingSpinSign, flipAt, hσ]
    simp
  rw [← insert_erase h, parity_insert (notMem_erase _ _), ← mul_assoc, he, neg_mul, mul_assoc,
    (spinFlip_parity_of_notMem (notMem_erase x S)).eq, mul_assoc]

end ManyBody.Ising
