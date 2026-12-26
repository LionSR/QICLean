/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LocalInteraction
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import QICLean.ManyBody.Sites.SumSites

/-!
# Interactions on a system of sites

An interaction on a system of sites `X` assigns to every index `i` of a type `ι` an operator
supported on the region `S i`. The index type and the supports are parameters: a chain, a
domain of a lattice, a square with its site and edge terms are interactions for particular
choices of the sites, the basis types and the supports, and several terms may share a
support. Hermiticity, norm bounds, the range and the degree of an interaction are not part of
the structure; the statements that use them take them as hypotheses. In particular a family
whose sum is Hermitian, but whose terms are not, is an interaction.

When the index type is finite, the Hamiltonian of an interaction is the sum of its terms.
Statements about the evolution that an interaction generates are stated with
`ManyBody.LocalInteraction.hamiltonian`; that is the one spelling of the sum of the terms.

This is the object of the dynamics layer in TNLean's `docs/many_body_circuit_architecture.md`
("a family of Hermitian terms with supports, and the evolution it generates"); it replaces the
separate arguments `(h : κ → Matrix _ _ ℂ) (T : κ → Set ι)
(hSupport : ∀ j, h j ∈ _)` of TNLean's Lieb–Robinson modules.

## Main definitions

* `ManyBody.Interaction` — terms indexed by a type, each supported on a given region.
  This is `ManyBody.LocalInteraction` for the supported operators; the sum of the terms is
  `ManyBody.LocalInteraction.hamiltonian`.

## Main results

* `ManyBody.Interaction.isHermitian_hamiltonian` — Hermitian terms have a Hermitian sum.
* `ManyBody.Interaction.sum`, `ManyBody.Interaction.hamiltonian_sum`: the interaction of two systems
  side by side.
-/

@[expose] public section

open Matrix

section

namespace ManyBody

/-- An interaction of Hermitian matrices has a Hermitian Hamiltonian. -/
theorem LocalInteraction.isHermitian_hamiltonian {V n B ι : Type*} [SetLike B (Matrix n n ℂ)]
    [Fintype ι] {region : Finset V → B} {S : ι → Finset V} {Φ : LocalInteraction region S}
    (hΦ : ∀ i, (Φ.term i).IsHermitian) : Φ.hamiltonian.IsHermitian :=
  (isSelfAdjoint_sum Finset.univ fun i _ ↦ (hΦ i).isSelfAdjoint).isHermitian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An interaction on the system `X` with supports `S`: a term for every index `i`, supported
on the region `S i`. Hermiticity and norm bounds are hypotheses of the statements that need
them. -/
abbrev Interaction (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {ι : Type*} (S : ι → Finset V) :=
  LocalInteraction (supportedOperators X) S

namespace Interaction

variable {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type*}
  {S : ι → Finset V}

/-- An interaction of Hermitian terms has a Hermitian Hamiltonian. -/
theorem isHermitian_hamiltonian [Fintype ι] {Φ : Interaction X S}
    (hΦ : ∀ i, (Φ.term i).IsHermitian) : Φ.hamiltonian.IsHermitian :=
  LocalInteraction.isHermitian_hamiltonian hΦ

end Interaction

end ManyBody

end

section InteractionSum

/-!
## The interaction of two systems side by side

Two interactions, `Φ` on the sites `A` and `Ψ` on the sites `B`, give an interaction on the
sites `A ⊕ B`: its terms are the terms `h ⊗ 1` of `Φ`, supported on `T i ⊔ ∅`, and the terms
`1 ⊗ k` of `Ψ`, supported on `∅ ⊔ U j`. Its Hamiltonian is `H_Φ ⊗ 1 + 1 ⊗ H_Ψ`. Two copies of
one interaction are described by the doubled interaction `ManyBody.Interaction.doubled`, on
paired sites.

### Main definitions

* `ManyBody.Interaction.sum` — the interaction of two systems side by side.

### Main results

* `ManyBody.Interaction.hamiltonian_sum` — its Hamiltonian is `H_Φ ⊗ 1 + 1 ⊗ H_Ψ`.
-/

open scoped Kronecker

namespace ManyBody.Interaction

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {Z : A ⊕ B → Type*} [∀ v, Fintype (Z v)] [∀ v, DecidableEq (Z v)]
  {ι κ : Type*} {T : ι → Finset A} {U : κ → Finset B}

/-- **The interaction of two systems side by side.** The terms of `Φ` act on the first
system, with supports `T i ⊔ ∅`, and the terms of `Ψ` on the second, with supports
`∅ ⊔ U j`. -/
noncomputable def sum (Φ : Interaction (fun a ↦ Z (.inl a)) T)
    (Ψ : Interaction (fun b ↦ Z (.inr b)) U) :
    Interaction Z (Sum.elim (fun i ↦ (T i).disjSum ∅) fun j ↦ (∅ : Finset A).disjSum (U j)) where
  term := Sum.elim (fun i ↦ inlOp (Φ.term i)) fun j ↦ inrOp (Ψ.term j)
  mem
    | .inl i => inlOp_mem_supportedOperators (Φ.mem i)
    | .inr j => inrOp_mem_supportedOperators (Ψ.mem j)

/-- The Hamiltonian of two systems side by side is `H_Φ ⊗ 1 + 1 ⊗ H_Ψ`. -/
theorem hamiltonian_sum [Fintype ι] [Fintype κ] (Φ : Interaction (fun a ↦ Z (.inl a)) T)
    (Ψ : Interaction (fun b ↦ Z (.inr b)) U) :
    (Φ.sum Ψ).hamiltonian = inlOp Φ.hamiltonian + inrOp Ψ.hamiltonian := by
  simp [LocalInteraction.hamiltonian, sum, Fintype.sum_sum_type, inlOp_sum, inrOp_sum]

end ManyBody.Interaction

end InteractionSum
