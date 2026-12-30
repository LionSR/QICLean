/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.LineCoordinates
public import QICLean.Algebra.MatrixPencil.LineEliminant
public import QICLean.Algebra.MatrixPencil.SymmetricCoordinates

/-!
# Two small rank tests for the degree-sixteen pencil

The tests are asymmetric. Full quadratic span is needed only on
the input side. On the other side even linear span will be enough.
-/

@[expose] public section

open Polynomial Matrix

namespace MatrixPencil.Line

open IntHorner

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def quadraticInverse : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 2, 1, 6, 1, 0, 4, 5, 3, 2;
     5, 3, 1, 0, 6, 2, 5, 5, 6, 0;
     4, 4, 5, 3, 1, 5, 4, 6, 0, 5;
     4, 0, 5, 5, 3, 4, 1, 6, 2, 0;
     0, 3, 2, 3, 2, 1, 3, 0, 5, 4;
     6, 1, 2, 3, 2, 6, 0, 5, 1, 1;
     6, 5, 1, 0, 1, 5, 5, 6, 4, 4;
     0, 5, 3, 0, 4, 4, 0, 4, 0, 1;
     5, 1, 2, 0, 5, 3, 1, 2, 0, 3;
     4, 6, 5, 2, 1, 0, 3, 1, 0, 5]

private theorem quadraticCertificate :
    (coefficientMatrix 16 (symmetricRemainders leading lowerTerms inputCoeffs 3) *
        padInverse 16 quadraticInverse).map
      (Int.castRingHom (ZMod 7)) = 1 := by decide +kernel

/-- All ten quadratic input coordinates are independent on the parameters. -/
theorem inputQuadratic_surjective {K : Type*} [Field K] [CharZero K] {t : Fin 16 → K}
    (ht : Function.Injective t) (he : ∀ i, (leading : K) * t i ^ 16 = value (t i) lowerTerms) :
    Function.Surjective (Matrix.of fun i j => quadratic (inputPoint (t j)) i).mulVec :=
  quadratic_surjective (m := 16) (d := leading) (v := lowerTerms) rfl ht he
    inputCoeffs 3 (by decide +kernel) (padInverse 16 quadraticInverse) quadraticCertificate

private def kernelInverse : Matrix (Fin 4) (Fin 4) ℤ :=
  !![5, 4, 6, 2;
     5, 0, 2, 6;
     4, 1, 2, 4;
     5, 5, 4, 0]

private theorem kernelCertificate :
    (coefficientMatrix 16 kernelCoeffs * padInverse 16 kernelInverse).map
      (Int.castRingHom (ZMod 7)) = 1 := by decide +kernel

/-- The null directions span all four dimensions. -/
theorem kernel_surjective {K : Type*} [Field K] [CharZero K] {t : Fin 16 → K}
    (ht : Function.Injective t) :
    Function.Surjective (Matrix.of fun i j => kernelPoint (t j) i).mulVec :=
  surjective_evaluation ht kernelCoeffs (by decide +kernel) (padInverse 16 kernelInverse)
    kernelCertificate (a := 1) fun i j => (one_mul _).symm

end MatrixPencil.Line
