/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.ModularCycles
import QICLean.Algebra.Polynomial.PrimeOrbit

/-!
# Four distinct images modulo eleven

The degree-sixteen polynomial has no roots over the field of order
121. Rather than splitting it, we certify an inverse of the second
Frobenius displacement and a return at eight.
-/

@[expose] public section

open Polynomial Polynomial.NatHorner Equiv

namespace MatrixPencil.Line

/-- Power relation for the monic polynomial in characteristic eleven. -/
def residue11 : List ℕ := [6, 5, 3, 1, 4, 5, 2, 5, 0, 10, 4, 10, 10, 3, 1, 10]

private local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem return11 : variablePower 11 residue11 8 = variableVector residue11 := by
  decide +kernel

private def inverse11 : List ℕ := [8, 9, 8, 8, 1, 5, 7, 10, 5, 10, 9, 3, 6, 2, 9, 1]

private theorem inverse11_spec :
    residueProduct 11 residue11 (variablePower 11 residue11 2) inverse11 =
      addMultiple 11 1 (1 :: List.replicate (residue11.length - 1) 0)
        (residueProduct 11 residue11 (variableVector residue11) inverse11) := by
  decide +kernel

variable {k : Type*} [Field k] [CharP k 11]

/-- A square-free reduction from the eighth power of Frobenius. -/
theorem separable_residue11 : (relation residue11 : k[X]).Separable :=
  separable_relation_of_return 11 (by decide) (by decide) return11

/-- Even a single orbit of Frobenius has at least four points, starting
from any root. -/
theorem images_residue11 {ι : Type*} {r : ι → k} {π : Perm ι}
    (hr : Function.Injective r) (he : ∀ i, (relation residue11).eval (r i) = 0)
    (hπ : ∀ i, r (π i) = r i ^ 11) (x : ι) :
    Function.Injective fun j : Fin 4 => (π ^ (j : ℕ)) x := by
  have h₂ : (π ^ 2) x ≠ x := by
    intro e
    apply pow_ne_of_inverse 11 (by decide) inverse11_spec (he x)
    rw [← RootAction.perm_pow_apply hπ, e]
  have h₈ := return_pow hr he hπ (by decide) return11
  refine Perm.injective_orbit_segment fun n hn hm e => h₂ ?_
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
  · rw [show 2 = 1 + 1 by rfl, pow_add, Perm.mul_apply, e, e]
  · exact e
  · have h := DFunLike.congr_fun h₈ x
    rw [show 8 = 2 + (3 + 3) by rfl, pow_add, pow_add, Perm.mul_apply, Perm.mul_apply,
      e, e, Perm.one_apply] at h
    exact h

end MatrixPencil.Line
