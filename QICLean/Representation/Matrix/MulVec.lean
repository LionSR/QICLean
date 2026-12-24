/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Character

/-!
# Matrix representations acting on column vectors

A homomorphism `D : G →* Matrix n n R` makes `G` act on the column vectors `n → R` by
`v ↦ D(g) v`. This file names that representation, as the composite of `D` with the algebra
isomorphism `Matrix.toLinAlgEquiv'` between square matrices and endomorphisms of `n → R`. It also
names the contragredient `g ↦ D(g⁻¹)ᵀ`, the representation on the dual space written in the dual
basis, and the Kronecker product `g ↦ A(g) ⊗ B(g)` of two matrix representations of one group.

Adapted from LGTLean, `LGTLean/Rep/MatrixRepresentation.lean`,
`LGTLean/Rep/PiKroneckerRepresentation.lean` and `LGTLean/Rep/IntertwiningMatrices.lean` at commit
`6286afc`, ported from Lean v4.36 to v4.37; `kroneckerHom` and the character formula for the
invariants moved here.

## Main definitions

* `Matrix.mulVecRepresentation` — the representation `g ↦ (v ↦ D(g) v)` of `G` on `n → R`.
* `Matrix.dualHom` — the contragredient `g ↦ D(g⁻¹)ᵀ` of `D : G →* M_n(R)`.
* `Matrix.kroneckerHom` — the Kronecker product `g ↦ A(g) ⊗ B(g)`.

## Main results

* `Matrix.mulVecRepresentation_apply` — `mulVecRepresentation D g v = D g *ᵥ v`.
* `Matrix.kronecker_dualHom_mulVec` — `S ⊗ D^∨(h)` acts on a matrix `M` as `M ↦ S M D(h⁻¹)`.
* `Representation.finrank_invariants_mulVecRepresentation` — the dimension of the invariants of a
  matrix representation of a finite group is the average of its trace.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Matrix

section MulVec

variable {R G n : Type*} [CommSemiring R] [Monoid G] [Fintype n] [DecidableEq n]

/-- The representation `g ↦ (v ↦ D(g) v)` of `G` on the column vectors `n → R` given by a
homomorphism `D` into the `n × n` matrices. -/
noncomputable def mulVecRepresentation (D : G →* Matrix n n R) : Representation R G (n → R) :=
  (Matrix.toLinAlgEquiv' : Matrix n n R ≃ₐ[R] Module.End R (n → R)).toMonoidHom.comp D

/-- `mulVecRepresentation D g` acts by `v ↦ D(g) v`. -/
@[simp]
theorem mulVecRepresentation_apply (D : G →* Matrix n n R) (g : G) (v : n → R) :
    mulVecRepresentation D g v = D g *ᵥ v :=
  rfl

end MulVec

section Kronecker

variable {R G m n : Type*} [CommSemiring R] [Monoid G] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- The Kronecker product `g ↦ A(g) ⊗ B(g)` of two matrix representations of one monoid. -/
def kroneckerHom (A : G →* Matrix m m R) (B : G →* Matrix n n R) :
    G →* Matrix (m × n) (m × n) R where
  toFun g := A g ⊗ₖ B g
  map_one' := by simp
  map_mul' g h := by rw [map_mul, map_mul, mul_kronecker_mul]

@[simp]
theorem kroneckerHom_apply (A : G →* Matrix m m R) (B : G →* Matrix n n R) (g : G) :
    kroneckerHom A B g = A g ⊗ₖ B g :=
  rfl

end Kronecker

section Dual

variable {R G n : Type*} [CommRing R] [Group G] [Fintype n] [DecidableEq n]

/-- **The contragredient** `g ↦ D(g⁻¹)ᵀ` of a matrix representation: the representation on the
dual space, written in the dual basis. -/
def dualHom (D : G →* Matrix n n R) : G →* Matrix n n R where
  toFun g := (D g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by
    change (D (g * h)⁻¹)ᵀ = (D g⁻¹)ᵀ * (D h⁻¹)ᵀ
    rw [_root_.mul_inv_rev, map_mul, transpose_mul]

@[simp]
theorem dualHom_apply (D : G →* Matrix n n R) (g : G) : dualHom D g = (D g⁻¹)ᵀ :=
  rfl

/-- **The action of `S ⊗ D^∨` on a matrix written as a vector**:
`(S ⊗ D^∨(h)) vec(M) = vec(S M D(h⁻¹))`, the contragredient acting on the column index. -/
theorem kronecker_dualHom_mulVec {m : Type*} [Fintype m] (S : Matrix m m R)
    (D : G →* Matrix n n R) (h : G) (M : Matrix m n R) :
    (S ⊗ₖ dualHom D h) *ᵥ (fun p : m × n ↦ M p.1 p.2) = fun p ↦ (S * M * D h⁻¹) p.1 p.2 := by
  funext p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, dualHom_apply,
    transpose_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

end Dual

end Matrix

namespace Representation

variable {G : Type*} [Group G] [Fintype G] {m : Type*} [Fintype m] [DecidableEq m]

/-- **The dimension of the invariants of a matrix representation of a finite group is the
average of its trace**, `dim Inv = |G|⁻¹ Σ_g tr D(g)`. -/
theorem finrank_invariants_mulVecRepresentation (D : G →* Matrix m m ℂ) :
    (Module.finrank ℂ (Matrix.mulVecRepresentation D).invariants : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g, (D g).trace := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by rw [← Fintype.card_eq_nat_card]; exact_mod_cast Fintype.card_ne_zero)
  rw [← card_inv_mul_sum_char_eq_finrank, Fintype.card_eq_nat_card]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact Matrix.trace_mulVecLin_eq (D g)

end Representation
