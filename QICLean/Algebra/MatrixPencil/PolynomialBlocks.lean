/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.IntegralRemainder
public import Mathlib.Data.Matrix.Mul

/-!
# Bilinear polynomial identities of matrix pencils

Integer polynomials in one parameter can encode both a direction
of the pencil and a null vector. Each row can then be reduced
independently of all maximal minors.
-/

@[expose] public section

open Polynomial Matrix

namespace MatrixPencil

open IntHorner

variable {a b c : ℕ}

/-- Polynomial for a row of a matrix pencil applied to a vector. -/
def blockProduct (C : Fin a → Matrix (Fin b) (Fin c) ℤ)
    (f : Fin a → List ℤ) (g : Fin c → List ℤ) (r : Fin b) : List ℤ :=
  total fun i => product (f i) (total fun j => times (C i r j) (g j))

/-- Evaluate both the direction and the vector before applying the pencil. -/
theorem value_blockProduct {R : Type*} [CommRing R] (t : R)
    (C : Fin a → Matrix (Fin b) (Fin c) ℤ)
    (f : Fin a → List ℤ) (g : Fin c → List ℤ) (r : Fin b) :
    value t (blockProduct C f g r) =
      ((∑ i, value t (f i) • (C i).map (Int.castRingHom R)) *ᵥ
        fun j => value t (g j)) r := by
  simp only [blockProduct, value_total, value_product, value_times,
    Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, Matrix.map_apply, Int.coe_castRingHom]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

end MatrixPencil
