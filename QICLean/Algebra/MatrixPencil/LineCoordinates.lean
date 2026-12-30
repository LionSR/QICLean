/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.HornerPolynomial
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul

/-!
# A pencil with a projective line of singular directions

The four six-by-four blocks come
from Tomás Correia, *An Unconditional Dimension-14 Counterexample
to the Real and Complex IPT-Squared Conjecture*, 2026,
doi:10.5281/zenodo.25091375.

The two lists of four polynomials describe sixteen singular
directions and corresponding null vectors. The degrees are at
most nine and eight respectively.
-/

@[expose] public section

open Polynomial Matrix

namespace MatrixPencil.Line

/-- The four six-by-four integer blocks defining the pencil. -/
def blocksZ : Fin 4 → Matrix (Fin 6) (Fin 4) ℤ :=
  ![!![1, 0, 0, 0;
        0, 1, 0, 0;
        0, 0, 1, 0;
        0, 0, 0, 0;
        0, 0, 0, 0;
        0, 0, 0, 0],
    !![-1, 0, 0, 0;
        0, 0, 0, 0;
        0, 0, 1, 0;
        1, 1, 1, 0;
        0, 0, 0, 0;
        0, 0, 0, 0],
    !![0, -1, -1, 0;
        -1, 1, -1, 0;
        -1, -1, -1, 0;
        1, 0, -1, 0;
        1, 1, 0, 1;
        -1, 0, 1, 0],
    !![1, -2, 0, 0;
        -2, 0, 2, 0;
        0, 2, 1, 0;
        1, -1, 1, 0;
        -1, 0, 1, 0;
        0, 1, -1, 1]]

/-- The same pencil blocks over any commutative ring. -/
def blocks {R : Type*} [CommRing R] (i : Fin 4) : Matrix (Fin 6) (Fin 4) R :=
  (blocksZ i).map (Int.castRingHom R)

/-- The linear pencil in homogeneous coordinates. -/
def pencil {R : Type*} [CommRing R] (x : Fin 4 → R) : Matrix (Fin 6) (Fin 4) R :=
  ∑ i, x i • blocks i

/-- Polynomials parametrizing the four coordinates of the input. -/
def inputCoeffs : Fin 4 → List ℤ :=
  ![[8, -52, -30, 145, -43, -106, 97, 18, -29, 1],
    [0, -116, -4, 393, -9, -392, 15, 116, -5, -1],
    [0, -8, 40, 34, -114, -40, 62, 16, 6, -2],
    [-8, 40, 34, -114, -40, 62, 16, 6, -2, 0]]

/-- Polynomials parametrizing the null vectors. -/
def kernelCoeffs : Fin 4 → List ℤ :=
  ![[8, 108, 100, -298, -222, 292, 94, -102, 8],
    [-20, -316, 71, 1038, -124, -942, 104, 250, -31],
    [8, 92, -100, -314, 190, 308, -94, -86, 8],
    [28, 408, -155, -1152, 330, 838, -214, -148, 23]]

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A direction in the parameter space. -/
def inputPoint (t : R) : Fin 4 → R := fun i => IntHorner.value t (inputCoeffs i)

/-- The candidate null direction for a singular output. -/
def kernelPoint (t : R) : Fin 4 → R := fun i => IntHorner.value t (kernelCoeffs i)

/-- The input parametrization is defined over the integers. -/
theorem map_inputPoint (φ : R →+* S) (t : R) (i : Fin 4) :
    φ (inputPoint t i) = inputPoint (φ t) i := IntHorner.map_value φ _ _

/-- The null directions are defined over the same field as the inputs. -/
theorem map_kernelPoint (φ : R →+* S) (t : R) (i : Fin 4) :
    φ (kernelPoint t i) = kernelPoint (φ t) i := IntHorner.map_value φ _ _

end MatrixPencil.Line
