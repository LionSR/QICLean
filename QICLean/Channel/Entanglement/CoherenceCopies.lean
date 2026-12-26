/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.SeparableOperationTensor

/-!
# Taking powers of local matrix filters

First take independent copies on each party. Then regroup the input copies
into blocks. The same index equivalence acts on the filtered joint matrix.
-/

@[expose] public section

open scoped Kronecker Matrix
open Matrix
namespace QuantumInfo

/-- Repeat a local filter on each block of copies. -/
def localMatrixCopies {A : Type} (t n : ℕ) (X : Matrix (Fin n → A) (Fin n → A) ℂ) :
    Matrix (Fin (t * n) → A) (Fin (t * n) → A) ℂ :=
  (Matrix.piKronecker (fun _ : Fin t ↦ X)).submatrix
    (flattenCopiesEquiv t n A) (flattenCopiesEquiv t n A)

/-- Pulling back the joint product filter commutes with taking powers. -/
theorem kronecker_localMatrixCopies {A B : Type} (t n : ℕ)
    (X : Matrix (Fin n → A) (Fin n → A) ℂ) (Y : Matrix (Fin n → B) (Fin n → B) ℂ) :
    localMatrixCopies t n X ⊗ₖ localMatrixCopies t n Y =
      (bipartiteCopies t (X ⊗ₖ Y)).submatrix
        ((flattenCopiesEquiv t n A).prodCongr (flattenCopiesEquiv t n B))
        ((flattenCopiesEquiv t n A).prodCongr (flattenCopiesEquiv t n B)) := by
  classical
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [localMatrixCopies, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Matrix.piKronecker_apply, bipartiteCopies_apply, Equiv.prodCongr_apply, Prod.map_apply]
  exact Finset.prod_mul_distrib.symm

/-- The bipartite copy order is multiplicative as a map on all matrices, not just states. -/
theorem bipartiteCopies_map_mul {A B : Type} [Fintype A] [Fintype B] (t : ℕ)
    (X Y : Matrix (A × B) (A × B) ℂ) :
    bipartiteCopies t (X * Y) = bipartiteCopies t X * bipartiteCopies t Y := by
  classical
  let e := Equiv.arrowProdEquivProdArrow (Fin t) (fun _ ↦ A) (fun _ ↦ B)
  change (Matrix.piKronecker (fun _ : Fin t ↦ X * Y)).submatrix e.symm e.symm =
    (Matrix.piKronecker (fun _ : Fin t ↦ X)).submatrix e.symm e.symm *
    (Matrix.piKronecker (fun _ : Fin t ↦ Y)).submatrix e.symm e.symm
  rw [Matrix.submatrix_mul_equiv, Matrix.piKronecker_mul]

/-- Off-diagonal matrix filtering intertwines blocking and taking copies. -/
theorem sandwich_localMatrixCopies {A B : Type} [Fintype A] [Fintype B] (t n : ℕ)
    (R : Matrix (A × B) (A × B) ℂ)
    (L₀ L₁ : Matrix (Fin n → A) (Fin n → A) ℂ)
    (M₀ M₁ : Matrix (Fin n → B) (Fin n → B) ℂ) :
    let e := (flattenCopiesEquiv t n A).prodCongr (flattenCopiesEquiv t n B)
    (localMatrixCopies t n L₀ ⊗ₖ localMatrixCopies t n M₀) * bipartiteCopies (t * n) R *
        (localMatrixCopies t n L₁ ⊗ₖ localMatrixCopies t n M₁)ᴴ =
      (bipartiteCopies t ((L₀ ⊗ₖ M₀) * bipartiteCopies n R * (L₁ ⊗ₖ M₁)ᴴ)).submatrix e e := by
  dsimp only
  rw [kronecker_localMatrixCopies, kronecker_localMatrixCopies, bipartiteCopies_mul_eq_submatrix,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    conjTranspose_bipartiteCopies, ← bipartiteCopies_map_mul, ← bipartiteCopies_map_mul]

end QuantumInfo
