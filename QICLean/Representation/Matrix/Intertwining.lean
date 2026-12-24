/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.Matrix.PiKronecker

/-!
# Matrices intertwining two matrix representations

The matrices `M` with `A(g) M = M B(g)` for all `g` (`Matrix.intertwiningMatrices`) are the
invariant vectors of `A ⊗ B^∨` (`Matrix.mem_intertwiningMatrices_iff_vec`). For Kronecker products
`⊗_v R_v(k_v)` and `⊗_v R'_v(k_v)` of representations of a product group they are spanned by the
products `Π_v T_v(x_v, x'_v)` of intertwining matrices of the factors, and their dimension is the
product of the dimensions (`Matrix.intertwiningMatrices_piKroneckerHom_eq_span`,
`Matrix.finrank_intertwiningMatrices_piKroneckerHom`). The group is arbitrary and nothing is
averaged.

Adapted from LGTLean, `LGTLean/Rep/IntertwiningMatrices.lean` at commit `6286afc`, ported from
Lean v4.36 to v4.37; `kroneckerHom` moved to `QICLean/Representation/Matrix/MulVec.lean` and
`pairVec` is renamed `piPairVecEquiv`.

## Main definitions

* `Matrix.intertwiningMatrices` — the matrices `M` with `A(g) M = M B(g)` for every `g`.
* `Matrix.piPairVecEquiv` — a matrix with rows and columns indexed by families, as a function of
  families of pairs.

## Main results

* `Matrix.mem_intertwiningMatrices_iff_vec` — intertwining matrices are the invariants of
  `A ⊗ B^∨`.
* `Matrix.intertwiningMatrices_piKroneckerHom_eq_span` — for Kronecker products, they are spanned
  by products of intertwining matrices of the factors.
* `Matrix.finrank_intertwiningMatrices_piKroneckerHom` — their dimension is the product of the
  dimensions for the factors.
-/

@[expose] public section

open scoped Matrix Kronecker

noncomputable section

namespace Matrix

variable {G : Type*} [Group G]

section Two

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The intertwining matrices** from the representation `B` to the representation `A`: the
matrices `M` with `A(g) M = M B(g)` for every `g`. -/
def intertwiningMatrices (A : G →* Matrix m m ℂ) (B : G →* Matrix n n ℂ) :
    Submodule ℂ (Matrix m n ℂ) where
  carrier := {M | ∀ g, A g * M = M * B g}
  add_mem' hM hM' g := by rw [Matrix.mul_add, Matrix.add_mul, hM g, hM' g]
  zero_mem' g := by rw [Matrix.mul_zero, Matrix.zero_mul]
  smul_mem' c _ hM g := by rw [Matrix.mul_smul, Matrix.smul_mul, hM g]

theorem mem_intertwiningMatrices {A : G →* Matrix m m ℂ} {B : G →* Matrix n n ℂ}
    {M : Matrix m n ℂ} : M ∈ intertwiningMatrices A B ↔ ∀ g, A g * M = M * B g :=
  Iff.rfl

/-- **A matrix intertwines `B` and `A` exactly when it is an invariant vector of `A ⊗ B^∨`.** -/
theorem mem_intertwiningMatrices_iff_vec {A : G →* Matrix m m ℂ} {B : G →* Matrix n n ℂ}
    {M : Matrix m n ℂ} :
    M ∈ intertwiningMatrices A B ↔ (fun p : m × n ↦ M p.1 p.2) ∈
      (mulVecRepresentation (kroneckerHom A (dualHom B))).invariants := by
  rw [mem_intertwiningMatrices, Representation.mem_invariants]
  refine forall_congr' fun g ↦ ?_
  rw [mulVecRepresentation_apply, kroneckerHom_apply, kronecker_dualHom_mulVec]
  have hB : B g⁻¹ * B g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hB' : B g * B g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  constructor
  · intro h
    rw [h, Matrix.mul_assoc, hB', Matrix.mul_one]
  · intro h
    have h' : A g * M * B g⁻¹ = M := Matrix.ext fun a b ↦ congrFun h (a, b)
    conv_rhs => rw [← h']
    rw [Matrix.mul_assoc (A g * M), hB, Matrix.mul_one]

end Two

variable {V : Type*} [Fintype V] [DecidableEq V] {X X' : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Fintype (X' v)] [∀ v, DecidableEq (X' v)]
  (R : ∀ v, G →* Matrix (X v) (X v) ℂ) (R' : ∀ v, G →* Matrix (X' v) (X' v) ℂ)

/-- A matrix with rows and columns indexed by families, as an array of families of pairs. -/
def piPairVecEquiv : Matrix (∀ v, X v) (∀ v, X' v) ℂ ≃ₗ[ℂ] ((∀ v, X v × X' v) → ℂ) where
  toFun M c := M (fun v ↦ (c v).1) fun v ↦ (c v).2
  invFun F x x' := F fun v ↦ (x v, x' v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The intertwining matrices of two Kronecker products are the invariant arrays of the Kronecker
product of the representations `R_v ⊗ R'_v^∨`. -/
theorem intertwiningMatrices_piKroneckerHom_eq_map :
    intertwiningMatrices (piKroneckerHom R) (piKroneckerHom R') =
      (mulVecRepresentation (piKroneckerHom fun v ↦
        kroneckerHom (R v) (dualHom (R' v)))).invariants.map
          (piPairVecEquiv (X := X) (X' := X')).symm.toLinearMap := by
  ext M
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, mem_intertwiningMatrices_iff_vec]
  let σ : (∀ v, X v × X' v) ≃ (∀ v, X v) × (∀ v, X' v) := Equiv.arrowProdEquivProdArrow V X X'
  refine forall_congr' fun k ↦ ?_
  have h : piKroneckerHom (fun v ↦ kroneckerHom (R v) (dualHom (R' v))) k =
      (kroneckerHom (piKroneckerHom R) (dualHom (piKroneckerHom R')) k).submatrix σ σ := by
    ext c c'
    simp [σ, Equiv.arrowProdEquivProdArrow, Finset.prod_mul_distrib]
  rw [mulVecRepresentation_apply, mulVecRepresentation_apply, h]
  change _ ↔ _ *ᵥ ((fun p : (∀ v, X v) × (∀ v, X' v) ↦ M p.1 p.2) ∘ σ) =
    (fun p : (∀ v, X v) × (∀ v, X' v) ↦ M p.1 p.2) ∘ σ
  rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  exact σ.surjective.injective_comp_right.eq_iff.symm

/-- **The intertwining matrices of two Kronecker products of representations of a product group
are spanned by the products of intertwining matrices of the factors**, for any group. -/
theorem intertwiningMatrices_piKroneckerHom_eq_span :
    intertwiningMatrices (piKroneckerHom R) (piKroneckerHom R') =
      Submodule.span ℂ {M | ∃ T : ∀ v, Matrix (X v) (X' v) ℂ,
        (∀ v, T v ∈ intertwiningMatrices (R v) (R' v)) ∧
          M = Matrix.of fun x x' ↦ ∏ v, T v (x v) (x' v)} := by
  rw [intertwiningMatrices_piKroneckerHom_eq_map, invariants_piKroneckerHom_eq_span,
    Submodule.map_span]
  congr 1
  ext M
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨fun v ↦ Matrix.of fun a b ↦ T v (a, b),
      fun v ↦ mem_intertwiningMatrices_iff_vec.mpr (hT v), rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨_, ⟨fun v p ↦ T v p.1 p.2, fun v ↦ mem_intertwiningMatrices_iff_vec.mp (hT v), rfl⟩, rfl⟩

/-- **The dimension of the intertwining matrices of two Kronecker products** is the product of the
dimensions of those of the factors, for any group. -/
theorem finrank_intertwiningMatrices_piKroneckerHom :
    Module.finrank ℂ (intertwiningMatrices (piKroneckerHom R) (piKroneckerHom R')) =
      ∏ v, Module.finrank ℂ (intertwiningMatrices (R v) (R' v)) := by
  rw [intertwiningMatrices_piKroneckerHom_eq_map, LinearEquiv.finrank_map_eq,
    finrank_invariants_piKroneckerHom]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  let e : Matrix (X v) (X' v) ℂ ≃ₗ[ℂ] (X v × X' v → ℂ) :=
    { toFun := fun M p ↦ M p.1 p.2
      invFun := fun F a b ↦ F (a, b)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h : intertwiningMatrices (R v) (R' v) =
      (mulVecRepresentation (kroneckerHom (R v) (dualHom (R' v)))).invariants.map
        e.symm.toLinearMap := by
    ext M
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm]
    exact mem_intertwiningMatrices_iff_vec
  rw [h, LinearEquiv.finrank_map_eq]

end Matrix
