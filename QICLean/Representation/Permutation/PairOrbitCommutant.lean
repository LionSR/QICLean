/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.RepresentationTheory.Character

/-!
# The commutant of a finite group of matrices

For a finite group `K` acting on a finite set `X` of basis states by invertible matrices `ρ(k)`,
the commutant of the group is the space of matrices `O` with `ρ(k) O = O ρ(k)` for every `k`.
This file counts its dimension in two ways.

* **Permutation matrices.** If `ρ(k)` is the permutation matrix of an action of `K` on `X`, a
  matrix commutes with `ρ(k)` exactly when its entries are invariant under the simultaneous
  action of `k` on both indices, `O (k • i) (k • j) = O i j`. The commutant is the space of
  functions on the orbits of `K` on `X × X`; over a nontrivial ring its dimension is the number
  of these orbits, and by Burnside's lemma this number times `|K|` is `Σ_k |Fix(k)|²`.
* **Any representation.** Over a field in which `|K|` is invertible, the dimension of the
  commutant times `|K|` is `Σ_k tr ρ(k) tr ρ(k⁻¹)`: the commutant is the space of invariants
  of the representation on `Hom(ℂ^X, ℂ^X)`, whose character is `tr ρ(k⁻¹) tr ρ(k)`.

## Main definitions

* `Matrix.centralizerPermEquiv`: the commutant of the permutation matrices of an action as the
  functions on the orbits of pairs.

## Main results

* `Matrix.span_range_single_one`: the matrix units span the matrices.
* `Matrix.commute_toPEquiv_toMatrix_iff`: a matrix commutes with a permutation matrix exactly
  when its entries are invariant.
* `Matrix.commute_toPerm_symm_iff`: the same for the permutation matrix of a group element.
* `Matrix.finrank_centralizer_toPerm`: the dimension of the commutant is the number of orbits
  on pairs.
* `Matrix.finrank_centralizer_toPerm_mul`: Burnside's count of that number.
* `Matrix.finrank_centralizer_mul_card`: the character count for any finite group of
  invertible matrices.

Adapted from LGTLean (Apache-2.0), `LGTLean/Net/MatrixCommutant.lean`, commit
`6286afcbd224f29a6415cef997bf71cc654ee273`. Changes: none.
-/

@[expose] public section

open Module

noncomputable section

namespace Matrix

variable {X 𝕜 : Type*} [Fintype X] [DecidableEq X]

section CommRing

variable [CommRing 𝕜]

/-- **A matrix commutes with the permutation matrix of `τ` exactly when its entries are invariant
under `τ`**: `O (τ i) (τ j) = O i j`. -/
theorem commute_toPEquiv_toMatrix_iff (τ : X ≃ X) (O : Matrix X X 𝕜) :
    Commute (τ.toPEquiv.toMatrix : Matrix X X 𝕜) O ↔ ∀ i j, O (τ i) (τ j) = O i j := by
  rw [Commute, SemiconjBy, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  constructor
  · intro h i j
    simpa using congrFun (congrFun h i) (τ j)
  · intro h
    ext i j
    simp only [submatrix_apply, id]
    rw [← h i (τ.symm j), Equiv.apply_symm_apply]

omit [Fintype X] in
/-- The matrix units `|i⟩⟨j|` span the matrices. -/
theorem span_range_single_one [Finite X] :
    Submodule.span 𝕜 (Set.range fun x : X × X ↦ single x.1 x.2 (1 : 𝕜)) = ⊤ := by
  have := Fintype.ofFinite X
  have h : (fun x : X × X ↦ single x.1 x.2 (1 : 𝕜)) = stdBasis 𝕜 X X :=
    funext fun x ↦ (stdBasis_eq_single 𝕜 x.1 x.2).symm
  rw [h]
  exact (stdBasis 𝕜 X X).span_eq

variable {K : Type*} [Group K] [MulAction K X]

/-- **A matrix commutes with the permutation matrix of a group element `k` exactly when its
entries are invariant under the simultaneous action of `k`**: `O (k • i) (k • j) = O i j`. The
permutation matrix sends the basis state `i` to `k • i`. -/
theorem commute_toPerm_symm_iff (k : K) (O : Matrix X X 𝕜) :
    Commute ((MulAction.toPerm k : Equiv.Perm X).symm.toPEquiv.toMatrix : Matrix X X 𝕜) O ↔
      ∀ i j, O (k • i) (k • j) = O i j := by
  rw [commute_toPEquiv_toMatrix_iff]
  constructor
  · intro h i j
    have := h (k • i) (k • j)
    rw [show (MulAction.toPerm k : Equiv.Perm X).symm (k • i) = i from
        (Equiv.symm_apply_eq _).mpr rfl,
      show (MulAction.toPerm k : Equiv.Perm X).symm (k • j) = j from
        (Equiv.symm_apply_eq _).mpr rfl] at this
    exact this.symm
  · intro h i j
    have := h ((MulAction.toPerm k : Equiv.Perm X).symm i) ((MulAction.toPerm k).symm j)
    rw [show k • (MulAction.toPerm k : Equiv.Perm X).symm i = i from
        (MulAction.toPerm k).apply_symm_apply i,
      show k • (MulAction.toPerm k : Equiv.Perm X).symm j = j from
        (MulAction.toPerm k).apply_symm_apply j] at this
    exact this.symm

variable (X 𝕜 K) in
/-- **The commutant of the permutation matrices of an action, as functions on the orbits of
pairs**: a matrix of the commutant is a function of the orbit of `(i, j)` under the diagonal
action. -/
def centralizerPermEquiv :
    Subalgebra.centralizer 𝕜 (Set.range fun k : K ↦
        ((MulAction.toPerm k : Equiv.Perm X).symm.toPEquiv.toMatrix : Matrix X X 𝕜)) ≃ₗ[𝕜]
      (Quotient (MulAction.orbitRel K (X × X)) → 𝕜) where
  toFun O := Quotient.lift (fun x ↦ O.val x.1 x.2) (by
    rintro x y ⟨k, rfl⟩
    exact (commute_toPerm_symm_iff k O.val).mp
      ((Subalgebra.mem_centralizer_iff 𝕜).mp O.property _ ⟨k, rfl⟩) y.1 y.2)
  invFun f := ⟨of fun i j ↦ f ⟦(i, j)⟧, by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨k, rfl⟩
    refine (commute_toPerm_symm_iff k _).mpr fun i j ↦ ?_
    exact congrArg f (Quotient.sound ⟨k, rfl⟩)⟩
  left_inv O := by
    ext i j
    rfl
  right_inv f := by
    funext x
    induction x using Quotient.ind
    rfl
  map_add' O O' := by
    funext x
    induction x using Quotient.ind
    rfl
  map_smul' a O := by
    funext x
    induction x using Quotient.ind
    rfl

/-- **The dimension of the commutant of the permutation matrices of an action is the number of
orbits on pairs.** -/
theorem finrank_centralizer_toPerm [Nontrivial 𝕜] :
    finrank 𝕜 (Subalgebra.centralizer 𝕜 (Set.range fun k : K ↦
        ((MulAction.toPerm k : Equiv.Perm X).symm.toPEquiv.toMatrix : Matrix X X 𝕜))) =
      Nat.card (Quotient (MulAction.orbitRel K (X × X))) := by
  classical
  rw [(centralizerPermEquiv X 𝕜 K).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- **Burnside's count**: the dimension of the commutant of the permutation matrices of an action
of a finite group `K`, times `|K|`, is the sum over `k` of the square of the number of points
fixed by `k`. -/
theorem finrank_centralizer_toPerm_mul [Nontrivial 𝕜] [Fintype K] :
    finrank 𝕜 (Subalgebra.centralizer 𝕜 (Set.range fun k : K ↦
        ((MulAction.toPerm k : Equiv.Perm X).symm.toPEquiv.toMatrix : Matrix X X 𝕜))) *
        Fintype.card K =
      ∑ k : K, Nat.card (MulAction.fixedBy X k) ^ 2 := by
  classical
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group K (X × X)
  rw [finrank_centralizer_toPerm, Nat.card_eq_fintype_card, ← hB]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, sq, ← Nat.card_prod]
  exact Nat.card_congr ((Equiv.subtypeEquivRight
      (q := fun x : X × X ↦ x.1 ∈ MulAction.fixedBy X k ∧ x.2 ∈ MulAction.fixedBy X k)
      fun x ↦ by
        rw [MulAction.mem_fixedBy, Prod.ext_iff]
        rfl).trans
    (Equiv.subtypeProdEquivProd (p := (· ∈ MulAction.fixedBy X k))
      (q := (· ∈ MulAction.fixedBy X k))))

end CommRing

section Field

variable [Field 𝕜] {K : Type*} [Group K] [Fintype K]

/-- **The character count of a commutant**: for a finite group `K` of invertible matrices
`ρ(k)` over a field in which `|K|` is invertible, the dimension of the commutant times `|K|` is
`Σ_k tr ρ(k) tr ρ(k⁻¹)`. -/
theorem finrank_centralizer_mul_card [Invertible (Fintype.card K : 𝕜)]
    (ρ : K →* (Matrix X X 𝕜)ˣ) :
    (finrank 𝕜 (Subalgebra.centralizer 𝕜 (Set.range fun k ↦ (ρ k : Matrix X X 𝕜))) : 𝕜) *
        Fintype.card K =
      ∑ k, trace (ρ k : Matrix X X 𝕜) * trace (ρ k⁻¹ : Matrix X X 𝕜) := by
  let r : Representation 𝕜 K (X → 𝕜) :=
    (Matrix.toLinAlgEquiv' : Matrix X X 𝕜 ≃ₐ[𝕜] Module.End 𝕜 (X → 𝕜)).toMonoidHom.comp
      ((Units.coeHom _).comp ρ)
  have hr : ∀ k, r k = Matrix.mulVecLin (ρ k : Matrix X X 𝕜) := fun _ ↦ rfl
  have hchar : ∀ k, r.character k = trace (ρ k : Matrix X X 𝕜) := fun k ↦ by
    rw [Representation.character, hr, Matrix.trace_mulVecLin_eq]
  have : Invertible (Nat.card K : 𝕜) := by rwa [Nat.card_eq_fintype_card]
  have key := Representation.card_inv_mul_sum_char_eq_finrank (Representation.linHom r r)
  simp only [Representation.char_linHom, hchar] at key
  have hmem : ∀ M : Matrix X X 𝕜, Matrix.mulVecLin M ∈ (Representation.linHom r r).invariants ↔
      M ∈ Subalgebra.centralizer 𝕜 (Set.range fun k ↦ (ρ k : Matrix X X 𝕜)) := fun M ↦ by
    rw [Representation.mem_invariants, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
    refine forall_congr' fun k ↦ ?_
    rw [Representation.linHom_apply, hr, hr, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul,
      Matrix.mulVecLin_inj, map_inv, ← mul_assoc, Units.mul_inv_eq_iff_eq_mul]
  have hmap : (Representation.linHom r r).invariants.map
      ((LinearMap.toMatrix' : Module.End 𝕜 (X → 𝕜) ≃ₗ[𝕜] Matrix X X 𝕜) :
        Module.End 𝕜 (X → 𝕜) →ₗ[𝕜] Matrix X X 𝕜) =
      Subalgebra.toSubmodule (Subalgebra.centralizer 𝕜 (Set.range fun k ↦
        (ρ k : Matrix X X 𝕜))) := by
    ext M
    rw [Submodule.mem_map_equiv, Subalgebra.mem_toSubmodule, ← hmem]
    rfl
  have hfin : finrank 𝕜 (Subalgebra.centralizer 𝕜 (Set.range fun k ↦ (ρ k : Matrix X X 𝕜))) =
      finrank 𝕜 (Representation.linHom r r).invariants := by
    rw [← LinearEquiv.finrank_map_eq LinearMap.toMatrix', hmap]
    rfl
  have hK : (Nat.card K : 𝕜) ≠ 0 := Invertible.ne_zero _
  rw [hfin, ← key, ← Nat.card_eq_fintype_card, mul_comm, ← mul_assoc, mul_inv_cancel₀ hK,
    one_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

end Field

end Matrix

end
