/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.TensorMap
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Operator systems and complete positivity on operator systems

The definitions needed to state Wolf's proposition "Extending cp maps from operator systems"
(`Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`, lines 614--619): a completely
positive map defined on an operator system of a finite-dimensional `C^*`-algebra extends to a
completely positive map on the whole algebra. The proposition is proved in
`QICLean/Channel/OperatorSystem/Extension.lean`.

The finite-dimensional `C^*`-algebra is a finite direct sum `⊕_k M_{d_k}(ℂ)`, represented by the
functions `∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ` with the blockwise adjoint and
positivity. A `j × j` matrix over it is a family of bipartite matrices
`X k : Matrix (Fin (d k) × Fin j) (Fin (d k) × Fin j) ℂ`; its entries are the families of slices
`Matrix.bipartiteSlice (X k) i l`.

## Main definitions

* `Matrix.IsOperatorSystemDirectSum`: a subspace containing the unit and closed under the adjoint.
* `Matrix.tensorSubmoduleDirectSum`: the matrices over the algebra whose entries lie in `S`.
* `Matrix.IsCPOnOperatorSystemDirectSum`: complete positivity of a map defined on `S`.
* `Matrix.IsCPMapDirectSum`: complete positivity of a map defined on the whole algebra.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 1][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {r : ℕ} {d : Fin r → ℕ} {p : ℕ}

/-- **Operator system in a direct sum of matrix algebras** (Wolf Ch. 1,
`Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`, line 614): a subspace `S` of
`⊕_k M_{d_k}(ℂ)` closed under the adjoint and containing the unit. -/
def IsOperatorSystemDirectSum (S : Submodule ℂ (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ)) :
    Prop :=
  (1 : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ) ∈ S ∧ ∀ ⦃x⦄, x ∈ S → (fun k => (x k)ᴴ) ∈ S

/-- The subspace `S ⊗ M_j(ℂ)` of the `j × j` matrices over a direct sum of matrix algebras: families
of bipartite matrices all of whose slices, at every pair of `M_j` indices, lie in `S`. -/
def tensorSubmoduleDirectSum
    (S : Submodule ℂ (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ)) (j : ℕ) :
    Submodule ℂ (∀ k : Fin r, Matrix (Fin (d k) × Fin j) (Fin (d k) × Fin j) ℂ) where
  carrier := {X | ∀ i l : Fin j, (fun k => Matrix.bipartiteSlice (X k) i l) ∈ S}
  zero_mem' _ _ := S.zero_mem
  add_mem' hX hY i l := S.add_mem (hX i l) (hY i l)
  smul_mem' c _ hX i l := S.smul_mem c (hX i l)

/-- `T ⊗ id_j` on `S ⊗ M_j(ℂ)`: `T` applied to every slice. -/
noncomputable def tensorMapIdSubDirectSum
    {S : Submodule ℂ (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ)}
    (T : ↥S →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ) {j : ℕ}
    (X : ↥(tensorSubmoduleDirectSum S j)) : Matrix (Fin p × Fin j) (Fin p × Fin j) ℂ :=
  fun a b => T ⟨fun k => Matrix.bipartiteSlice (X.val k) a.2 b.2, X.property a.2 b.2⟩ a.1 b.1

/-- **`T` is completely positive on the operator system `S`** (Wolf Ch. 1, line 622): `T ⊗ id_j`
preserves positive semidefiniteness for every `j`. -/
def IsCPOnOperatorSystemDirectSum
    {S : Submodule ℂ (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ)}
    (T : ↥S →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ) : Prop :=
  ∀ j : ℕ, ∀ X : ↥(tensorSubmoduleDirectSum S j), (∀ k, (X.val k).PosSemidef) →
    (tensorMapIdSubDirectSum T X).PosSemidef

/-- `T ⊗ id_j` for a linear map defined on the whole direct sum of matrix algebras. -/
noncomputable def tensorMapIdDirectSum
    (T : (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ) →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ) {j : ℕ}
    (X : ∀ k, Matrix (Fin (d k) × Fin j) (Fin (d k) × Fin j) ℂ) :
    Matrix (Fin p × Fin j) (Fin p × Fin j) ℂ :=
  fun a b => T (fun k => Matrix.bipartiteSlice (X k) a.2 b.2) a.1 b.1

/-- **`T` is completely positive on a direct sum of matrix algebras** (Wolf Ch. 1,
lines 616--626): `T ⊗ id_j` preserves positive semidefiniteness for every `j`. -/
def IsCPMapDirectSum
    (T : (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ) →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ) : Prop :=
  ∀ j : ℕ, ∀ X : ∀ k, Matrix (Fin (d k) × Fin j) (Fin (d k) × Fin j) ℂ,
    (∀ k, (X k).PosSemidef) → (tensorMapIdDirectSum T X).PosSemidef

end Matrix
