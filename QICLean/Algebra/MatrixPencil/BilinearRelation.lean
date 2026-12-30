/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.PencilCoordinates
public import QICLean.Algebra.MatrixPencil.Eliminant
public import QICLean.Algebra.Polynomial.IntegralRemainder
import Mathlib.Tactic.Ring

/-!
# The six kernel equations of the pencil

Work with the primitive equation, which has smaller coefficients
than the monic polynomial used for the Galois group. Direct reductions
of the six bilinear expressions suffice. There is no need to compute
the fifteen maximal minors of the pencil.
-/

@[expose] public section

open Polynomial Matrix

namespace MatrixPencil

open IntHorner

/-- Coefficient list of one row of the product of the pencil with the
parametrized vector. -/
def kernelEquation (r : Fin 6) : List ℤ :=
  total fun i : Fin 4 => product (inputCoeffs i)
    (total fun j : Fin 4 => times (blocksZ i r j) (kernelCoeffs j))

/-- Correctness of the polynomial representation of the six rows. -/
theorem value_kernelEquation {R : Type*} [CommRing R] (t : R) (r : Fin 6) :
    value t (kernelEquation r) = (pencil (inputPoint t) *ᵥ kernelPoint t) r := by
  simp only [kernelEquation, value_total, value_product, value_times,
    pencil, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, inputPoint, kernelPoint,
    blocks, Matrix.map_apply, Int.coe_castRingHom]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

private theorem equation_width :
    ∀ r : Fin 6, (kernelEquation r).length = lowerTerms.length + 10 := by decide +kernel

private theorem equation_remainders :
    ∀ r : Fin 6, reduce leading lowerTerms (kernelEquation r) 10 =
      List.replicate lowerTerms.length 0 := by decide +kernel

/-- Every root of the primitive equation gives an exact kernel identity. -/
theorem pencil_mulVec_kernelPoint {K : Type*} [Field K] [CharZero K] {t : K}
    (ht : (leading : K) * t ^ 20 = value t lowerTerms) :
    pencil (inputPoint t) *ᵥ kernelPoint t = 0 := by
  ext r
  rw [← value_kernelEquation, Pi.zero_apply]
  exact value_eq_zero_of_reduce (by decide : leading ≠ 0)
    (h := lowerTerms) ht (equation_width r) (equation_remainders r)

end MatrixPencil
