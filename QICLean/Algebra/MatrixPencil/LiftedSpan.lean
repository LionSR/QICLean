/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.PowerBasisSpan
public import QICLean.Algebra.MatrixPencil.PencilCoordinates
public import QICLean.Algebra.MatrixPencil.Eliminant

/-!
# Modular rank tests for both sides of the pencil

Coordinate polynomials and their products give matrices of
full row rank both for the inputs and the kernel vectors.
Small inverses modulo thirteen certify all four ranks.
-/

@[expose] public section

open Polynomial Matrix

namespace MatrixPencil

open IntHorner

/-- Lexicographic order of the ten unordered pairs, including diagonal pairs. -/
def symmetricPairs : Fin 10 → Fin 4 × Fin 4 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

/-- All degree-two monomials without a normalization factor on the off-diagonal. -/
def quadratic {R : Type*} [Mul R] (x : Fin 4 → R) : Fin 10 → R :=
  fun i => x (symmetricPairs i).1 * x (symmetricPairs i).2

/-- Products of the four input lists reduced to degree below twenty. -/
def quadraticRemainders (f : Fin 4 → List ℤ) (n : ℕ) (i : Fin 10) : List ℤ :=
  reduce leading lowerTerms (product (f (symmetricPairs i).1) (f (symmetricPairs i).2)) n

private def padInverse {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin 20) (Fin m) ℤ :=
  fun i j => if h : i.val < m then M ⟨i.val, h⟩ j else 0

private theorem quadratic_surjective {K : Type*} [Field K] [CharZero K] {t : Fin 20 → K}
    (ht : Function.Injective t) (he : ∀ i, (leading : K) * t i ^ 20 = value (t i) lowerTerms)
    (f : Fin 4 → List ℤ) (n : ℕ)
    (hw : ∀ i j, (product (f i) (f j)).length = lowerTerms.length + n)
    (B : Matrix (Fin 20) (Fin 10) ℤ)
    (hB : (coefficientMatrix 20 (quadraticRemainders f n) * B).map
      (Int.castRingHom (ZMod 13)) = 1) :
    Function.Surjective
      (Matrix.of fun i j => quadratic (fun a => value (t j) (f a)) i).mulVec := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  refine surjective_evaluation ht (quadraticRemainders f n) ?_ B hB (a := (leading : K) ^ n) ?_
  · intro i
    exact (reduce_spec (h := lowerTerms) (he 0)
      (hw (symmetricPairs i).1 (symmetricPairs i).2)).1.le
  · intro i j
    rw [quadraticRemainders, (reduce_spec (h := lowerTerms) (he j) (hw _ _)).2, value_product]
    rfl

private def inputLinearInverse : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, 4, 12, 2;
     5, 8, 11, 11;
     4, 12, 12, 9;
     8, 0, 4, 7]

private theorem inputLinearCertificate :
    (coefficientMatrix 20 inputCoeffs * padInverse inputLinearInverse).map
      (Int.castRingHom (ZMod 13)) = 1 := by decide +kernel

/-- Full span of the input vectors at any enumeration of the roots. -/
theorem input_surjective {K : Type*} [Field K] [CharZero K] {t : Fin 20 → K}
    (ht : Function.Injective t) :
    Function.Surjective (Matrix.of fun i j => inputPoint (t j) i).mulVec := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact surjective_evaluation ht inputCoeffs (by decide +kernel) (padInverse inputLinearInverse)
    inputLinearCertificate (a := 1) fun i j => (one_mul _).symm

private def inputQuadraticInverse : Matrix (Fin 10) (Fin 10) ℤ :=
  !![9, 4, 1, 6, 1, 12, 12, 10, 12, 7;
     1, 3, 6, 8, 0, 3, 2, 5, 9, 1;
     7, 1, 0, 11, 11, 11, 10, 8, 2, 0;
     4, 1, 11, 5, 7, 5, 6, 7, 12, 5;
     4, 8, 2, 6, 8, 3, 6, 4, 2, 5;
     8, 11, 12, 10, 1, 11, 1, 3, 9, 7;
     9, 1, 4, 0, 9, 11, 4, 4, 0, 0;
     7, 10, 12, 4, 9, 6, 5, 9, 10, 10;
     2, 10, 0, 12, 4, 11, 6, 1, 4, 1;
     3, 0, 3, 3, 1, 1, 0, 7, 4, 2]

private theorem inputQuadraticCertificate :
    (coefficientMatrix 20 (quadraticRemainders inputCoeffs 9) *
        padInverse inputQuadraticInverse).map
      (Int.castRingHom (ZMod 13)) = 1 := by decide +kernel

/-- Full span of the quadratic lifts of the input vectors at any enumeration of the roots. -/
theorem inputQuadratic_surjective {K : Type*} [Field K] [CharZero K] {t : Fin 20 → K}
    (ht : Function.Injective t) (he : ∀ i, (leading : K) * t i ^ 20 = value (t i) lowerTerms) :
    Function.Surjective (Matrix.of fun i j => quadratic (inputPoint (t j)) i).mulVec := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact quadratic_surjective ht he inputCoeffs 9 (by decide +kernel)
    (padInverse inputQuadraticInverse) inputQuadraticCertificate

private def kernelLinearInverse : Matrix (Fin 4) (Fin 4) ℤ :=
  !![9, 2, 2, 0;
     12, 12, 7, 10;
     11, 10, 9, 12;
     5, 1, 1, 12]

private theorem kernelLinearCertificate :
    (coefficientMatrix 20 kernelCoeffs * padInverse kernelLinearInverse).map
      (Int.castRingHom (ZMod 13)) = 1 := by decide +kernel

/-- Full span of the kernel vectors at any enumeration of the roots. -/
theorem kernel_surjective {K : Type*} [Field K] [CharZero K] {t : Fin 20 → K}
    (ht : Function.Injective t) :
    Function.Surjective (Matrix.of fun i j => kernelPoint (t j) i).mulVec := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact surjective_evaluation ht kernelCoeffs (by decide +kernel) (padInverse kernelLinearInverse)
    kernelLinearCertificate (a := 1) fun i j => (one_mul _).symm

private def kernelQuadraticInverse : Matrix (Fin 10) (Fin 10) ℤ :=
  !![10, 11, 6, 5, 3, 0, 1, 3, 7, 8;
     1, 9, 8, 9, 1, 4, 1, 12, 11, 7;
     1, 3, 9, 6, 5, 6, 3, 3, 11, 6;
     9, 3, 9, 5, 8, 11, 2, 9, 1, 7;
     10, 0, 8, 6, 6, 7, 10, 9, 1, 10;
     9, 9, 5, 5, 0, 2, 3, 10, 10, 5;
     0, 0, 7, 7, 7, 2, 8, 12, 12, 1;
     5, 2, 2, 10, 12, 10, 8, 3, 7, 1;
     8, 2, 9, 9, 6, 2, 0, 9, 5, 8;
     6, 3, 1, 12, 7, 12, 1, 10, 6, 0]

private theorem kernelQuadraticCertificate :
    (coefficientMatrix 20 (quadraticRemainders kernelCoeffs 11) *
        padInverse kernelQuadraticInverse).map
      (Int.castRingHom (ZMod 13)) = 1 := by decide +kernel

/-- Full span of the quadratic lifts of the kernel vectors at any enumeration of the roots. -/
theorem kernelQuadratic_surjective {K : Type*} [Field K] [CharZero K] {t : Fin 20 → K}
    (ht : Function.Injective t) (he : ∀ i, (leading : K) * t i ^ 20 = value (t i) lowerTerms) :
    Function.Surjective (Matrix.of fun i j => quadratic (kernelPoint (t j)) i).mulVec := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact quadratic_surjective ht he kernelCoeffs 11 (by decide +kernel)
    (padInverse kernelQuadraticInverse) kernelQuadraticCertificate

end MatrixPencil
