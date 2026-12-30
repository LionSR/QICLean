/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.PowerBasisSpan
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Symmetric coordinates for integral parametrizations

One modular product certifies quadratic spanning in every field of
characteristic zero with sufficiently many distinct parameter values.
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

/-- Products reduced by a degree-`v.length` relation. -/
def symmetricRemainders (d : ℤ) (v : List ℤ) (f : Fin 4 → List ℤ) (n : ℕ)
    (i : Fin 10) : List ℤ :=
  reduce d v (product (f (symmetricPairs i).1) (f (symmetricPairs i).2)) n

/-- Complete a small modular inverse with zero rows. -/
def padInverse {m : ℕ} (n : ℕ) (M : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin n) (Fin m) ℤ :=
  fun i j => if h : i.val < m then M ⟨i.val, h⟩ j else 0

/-- Spanning of the quadratic coordinates, tested on an integral coefficient matrix. -/
theorem quadratic_surjective {K S : Type*} [Field K] [CharZero K] [CommRing S] [Nontrivial S]
    {d : ℤ} {v : List ℤ} {m : ℕ} [NeZero m] (hm : v.length = m) {t : Fin m → K}
    (ht : Function.Injective t) (he : ∀ i, (d : K) * t i ^ m = value (t i) v)
    (f : Fin 4 → List ℤ) (n : ℕ)
    (hw : ∀ i j, (product (f i) (f j)).length = v.length + n)
    (B : Matrix (Fin m) (Fin 10) ℤ)
    (hB : (coefficientMatrix m (symmetricRemainders d v f n) * B).map (Int.castRingHom S) = 1) :
    Function.Surjective
      (Matrix.of fun i j => quadratic (fun a => value (t j) (f a)) i).mulVec := by
  subst m
  refine surjective_evaluation ht (symmetricRemainders d v f n) ?_ B hB (a := (d : K) ^ n) ?_
  · intro i
    exact (reduce_spec (h := v) (he 0) (hw (symmetricPairs i).1 (symmetricPairs i).2)).1.le
  · intro i j
    rw [symmetricRemainders, (reduce_spec (h := v) (he j) (hw _ _)).2, value_product]
    rfl

end MatrixPencil
