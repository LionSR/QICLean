/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Eigenvalue.VariationalBound
import QICLean.Analysis.Norm.Commutator
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Iterated commutators with a localized generator

A commuting remainder drops out in every order. Conversely, a unitary
which shifts the generator by a commuting Hermitian increment witnesses
the norm of every power on that observable.
-/

@[expose] public section

open GaussianFilter
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  {A L B D U : Matrix n n ℂ}
local notation "Mat" => Matrix n n ℂ

/-- Subtracting a commuting background preserves every positive order. -/
theorem commutatorCLM_pow_sub (B : Mat) (h : Commute A D) {k : ℕ} (hk : 0 < k) :
    (commutatorCLM A ^ k) (B - D) = (commutatorCLM A ^ k) B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [map_sub, pow_succ]
  change _ - (commutatorCLM A ^ k) (A * D - D * A) = _
  rw [h.eq, sub_self, map_zero, sub_zero]

/-- A commuting generator correction invisible to `B` remains invisible
along its full commutator orbit. -/
theorem commutatorCLM_pow_eq_of_sub_commute (h : Commute A L)
    (hc : Commute B (A - L)) (k : ℕ) :
    (commutatorCLM A ^ k) B = (commutatorCLM L ^ k) B := by
  have hl := h.symm.sub_right (Commute.refl L)
  suffices (commutatorCLM A ^ k) B = (commutatorCLM L ^ k) B ∧
      Commute ((commutatorCLM L ^ k) B) (A - L) from this.1
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [commutatorCLM_pow_succ_apply, commutatorCLM_pow_succ_apply, ih.1]
    refine ⟨?_, (hl.mul_left ih.2).sub_left (ih.2.mul_left hl)⟩
    have he := ih.2.eq
    rw [mul_sub, sub_mul] at he
    rw [← sub_eq_zero, sub_sub_sub_comm, ← he, sub_self]

/-- Powers of the derivation are bounded by a geometric sequence,
also on the empty space. -/
theorem norm_commutatorCLM_pow_le (A B : Mat) (k : ℕ) :
    ‖(commutatorCLM A ^ k) B‖ ≤ (2 * ‖A‖) ^ k * ‖B‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [commutatorCLM_pow_succ_apply, norm_sub_rev, pow_succ', mul_assoc]
    exact (norm_commutator_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (mul_nonneg zero_le_two (norm_nonneg A)))

/-- Under an intertwining relation, each commutation just multiplies
by another copy of the increment. -/
theorem commutatorCLM_pow_of_intertwine (h : A * B = B * (A + D))
    (hc : Commute D A) (k : ℕ) : (commutatorCLM A ^ k) B = B * D ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [commutatorCLM_pow_succ_apply, ih, ← mul_assoc, h, mul_assoc, add_mul,
      mul_assoc, (hc.pow_left k).eq, mul_add, add_sub_cancel_left, pow_succ']

/-- One unitary tests all derivation powers at once. -/
theorem norm_commutatorCLM_pow_of_unitary [Nonempty n] (hU : U ∈ unitary Mat)
    (h : A * U = U * (A + D)) (hc : Commute D A) (hd : D.IsHermitian) (k : ℕ) :
    ‖(commutatorCLM A ^ k) U‖ = ‖D‖ ^ k := by
  rw [commutatorCLM_pow_of_intertwine h hc, CStarRing.norm_mem_unitary_mul _ hU]
  by_cases hk : k = 0
  · simp [hk]
  exact CFC.norm_pow ℝ D k hk hd.isSelfAdjoint

end Matrix
