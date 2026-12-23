/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.QCccAdaptiveTeleport

/-!
# Matrix identities for adaptive block compilation

This module defines the three-wire Bell preparation and evaluates its basis amplitudes.
The matrix identities factor the unnormalized entries into active-site and spectator factors
and evaluate ancilla preparation after input wire reindexing.
-/

@[expose] public section

open Matrix ManyBody Complex
open scoped BigOperators Kronecker

namespace QuantumCircuit

/-- Three-qudit unitary swapping the third register into the first and preparing a `B`-dimensional
maximally entangled pair on the second and third registers. -/
noncomputable def swapBell (B : ℕ) [NeZero B] :
    Matrix ((Fin B × Fin B) × Fin B) ((Fin B × Fin B) × Fin B) ℂ :=
  ((1 : Matrix (Fin B) (Fin B) ℂ) ⊗ₖ bellPrep B).submatrix
    (Equiv.prodAssoc (Fin B) (Fin B) (Fin B)) (Equiv.prodAssoc (Fin B) (Fin B) (Fin B)) *
    basisInclusion (Equiv.toEmbedding
      { toFun := fun p : (Fin B × Fin B) × Fin B ↦ ((p.2, p.1.2), p.1.1)
        invFun := fun p ↦ ((p.2, p.1.2), p.1.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })

/-- `swapBell B` is unitary. -/
theorem swapBell_mem_unitaryGroup (B : ℕ) [NeZero B] :
    swapBell B ∈ unitaryGroup ((Fin B × Fin B) × Fin B) ℂ :=
  Submonoid.mul_mem _
    (submatrix_equiv_mem_unitary.mpr
      (kronecker_mem_unitary (one_mem _) (bellPrep_mem_unitaryGroup B)))
    (mem_unitaryGroup_iff'.mpr (by rw [star_eq_conjTranspose]; exact basisInclusion_isIsometry _))

/-- Amplitude of the Bell preparation on two zero ancillas and a live input basis state. -/
theorem swapBell_apply_zero {B : ℕ} [NeZero B] (a b c x : Fin B) :
    swapBell B ((a, b), c) ((0, 0), x) =
      if a = x ∧ b = c then invSqrt B else 0 := by
  unfold swapBell
  rw [mul_basisInclusion_apply]
  simp only [submatrix_apply, Equiv.prodAssoc_apply, kroneckerMap_apply, Matrix.one_apply,
    bellPrep_apply_zero, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  by_cases h1 : a = x <;> by_cases h2 : b = c <;> simp [h1, h2]

/-- Multiplying a product of site entries by a gate at one site leaves the other factors intact. -/
theorem prodEntry_mul_placeSingleSite {N B : ℕ}
    (entry : Fin N → Fin B → ℂ) (s₀ : Fin N) (M : Matrix (Fin B) (Fin B) ℂ)
    (x : Config (Qudits (Fin N) B)) :
    (∑ y : Config (Qudits (Fin N) B), (∏ i, entry i (y i)) *
      placeSingleSite (X := Qudits (Fin N) B) s₀ M y x) =
      (∏ i ∈ Finset.univ.erase s₀, entry i (x i)) *
        (∑ t : Fin B, entry s₀ t * M t (x s₀)) := by
  rw [Fintype.sum_equiv (Equiv.piSplitAt s₀ (Qudits (Fin N) B)) _
      (fun pair ↦ (∏ i, entry i (((Equiv.piSplitAt s₀ (Qudits (Fin N) B)).symm pair) i)) *
        placeSingleSite (X := Qudits (Fin N) B) s₀ M
          ((Equiv.piSplitAt s₀ (Qudits (Fin N) B)).symm pair) x)
      (fun j ↦ by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single (fun i : {j // j ≠ s₀} ↦ x i.val)]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hupd : (Equiv.piSplitAt s₀ (Qudits (Fin N) B)).symm
        (t, fun i : {j // j ≠ s₀} ↦ x i.val) = Function.update x s₀ t := by
      funext i; by_cases hi : i = s₀ <;> simp [hi]
    have hsite : placeSingleSite (X := Qudits (Fin N) B) s₀ M
        (Function.update x s₀ t) x = M t (x s₀) := by
      rw [placeSingleSite, piKronecker_apply,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀),
        Finset.prod_eq_one fun i hi ↦ by
          have hne := (Finset.mem_erase.mp hi).1
          rw [dite_eq_right hne, Function.update_of_ne hne, one_apply_eq],
        mul_one]
      simp only [↓reduceDIte, Function.update_self]
    rw [hupd, hsite, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀)]
    simp only [Function.update_self]
    have hprod : ∏ i ∈ Finset.univ.erase s₀, entry i (Function.update x s₀ t i) =
        ∏ i ∈ Finset.univ.erase s₀, entry i (x i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hprod]; ring
  · intro xrest _ hne; refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hex : ∃ i : Fin N, i ≠ s₀ ∧
        (Equiv.piSplitAt s₀ (Qudits (Fin N) B)).symm (t, xrest) i ≠ x i := by
      by_contra hall; push Not at hall; apply hne; funext ⟨i, hi⟩
      simpa [hi] using hall i hi
    obtain ⟨i, hi, hix⟩ := hex
    have hzero : placeSingleSite (X := Qudits (Fin N) B) s₀ M
        ((Equiv.piSplitAt s₀ (Qudits (Fin N) B)).symm (t, xrest)) x = 0 := by
      rw [placeSingleSite, piKronecker_apply,
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [dite_eq_right hi, one_apply_ne hix])]
    rw [hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end QuantumCircuit
