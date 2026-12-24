/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.QCccAdaptiveTeleport

/-!
# The three-wire Bell preparation of adaptive block compilation

The unitary `QuantumCircuit.swapBell B` moves the live state of a site from the wire that holds it
to a fresh wire and leaves a `B`-dimensional Bell pair on the other two.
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

end QuantumCircuit
