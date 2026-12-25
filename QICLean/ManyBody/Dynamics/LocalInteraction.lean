/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.LocalNet
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Interactions for a family of local operators

Let `region` assign to every finite region `D` of a set of sites the operators localized in `D`,
as a subobject of an ambient algebra. An interaction assigns to every index `i` a term localized
in the region `S i`. Hermiticity and norm bounds are not part of the structure, and neither is the
hypothesis that `region` is a net (`ManyBody.IsLocalNet`), which only the statements about
locality use.

For a system of finitely many sites with finite basis types `X`, the family is
`ManyBody.supportedOperators X`, and the interactions are abbreviated `ManyBody.Interaction X S`.

## Main definitions

* `ManyBody.LocalInteraction`: terms indexed by a type, each localized in a given region.
* `ManyBody.LocalInteraction.hamiltonian`: the sum of the terms.
* `ManyBody.LocalInteraction.termCentralizer`: the operators commuting with every term.
* `ManyBody.interactionBoundary`: the sites of a region that a term connects to its exterior.

## Main results

* `ManyBody.LocalInteraction.hamiltonian_mem`: the Hamiltonian is localized in every region that
  contains all the supports.
* `ManyBody.LocalInteraction.commute_term_of_disjoint`: an operator localized away from the support
  of a term commutes with it.
* `ManyBody.LocalInteraction.commute_hamiltonian`: an operator commuting with every term commutes
  with the Hamiltonian.

Adapted from LGTLean (Apache-2.0), `LGTLean/Net/LocalNet.lean`, commit
`6286afcbd224f29a6415cef997bf71cc654ee273`. Changes: the interaction is defined for a family of
subobjects, so that `ManyBody.Interaction` is a case of it.
-/

@[expose] public section

namespace ManyBody

section Boundary

variable {V ι : Type*}

open scoped Classical in
/-- The sites of `A` that an interaction term connects to the exterior of `A`. Only nonzero terms
should be indexed: the support of every index counts. Nachtergaele, Sims and Young,
arXiv:1810.02428, Section 3.1. -/
noncomputable def interactionBoundary (S : ι → Finset V) (A : Finset V) : Finset V :=
  {a ∈ A | ∃ i, a ∈ S i ∧ ¬ S i ⊆ A}

theorem mem_interactionBoundary {S : ι → Finset V} {A : Finset V} {a : V} :
    a ∈ interactionBoundary S A ↔ a ∈ A ∧ ∃ i, a ∈ S i ∧ ¬ S i ⊆ A := by
  simp [interactionBoundary]

/-- The boundary of a region is part of the region. -/
theorem interactionBoundary_subset (S : ι → Finset V) (A : Finset V) :
    interactionBoundary S A ⊆ A := fun _ h ↦ (mem_interactionBoundary.mp h).1

/-- A support that meets a region and leaves it meets the boundary of the region. -/
theorem not_disjoint_interactionBoundary {S : ι → Finset V} {A : Finset V} {i : ι}
    (h : ¬ Disjoint A (S i)) (h' : ¬ S i ⊆ A) : ¬ Disjoint (interactionBoundary S A) (S i) := by
  obtain ⟨a, ha, hai⟩ := Finset.not_disjoint_iff.mp h
  exact Finset.not_disjoint_iff.mpr
    ⟨a, mem_interactionBoundary.mpr ⟨ha, i, hai, h'⟩, hai⟩

/-- A support that meets a region and leaves it has at least two sites. -/
theorem one_lt_card_of_crossing {S : ι → Finset V} {A : Finset V} {i : ι}
    (h : ¬ Disjoint A (S i)) (h' : ¬ S i ⊆ A) : 1 < (S i).card := by
  obtain ⟨a, ha, hai⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨c, hci, hc⟩ := Finset.not_subset.mp h'
  exact Finset.one_lt_card.mpr ⟨a, hai, c, hci, fun hac ↦ hc (hac ▸ ha)⟩

end Boundary

/-- An interaction with supports `S` for the family `region` of local operators: a term for every
index `i`, localized in the region `S i`. Several terms may share a support. Hermiticity and norm
bounds are hypotheses of the statements that need them. -/
@[ext]
structure LocalInteraction {V B 𝒜 : Type*} [SetLike B 𝒜] (region : Finset V → B)
    {ι : Type*} (S : ι → Finset V) where
  /-- The term with index `i`. -/
  term : ι → 𝒜
  /-- The term with index `i` is localized in the region `S i`. -/
  mem : ∀ i, term i ∈ region (S i)

namespace LocalInteraction

variable {V B 𝒜 ι : Type*} [SetLike B 𝒜] {region : Finset V → B} {S : ι → Finset V}

section Sum

variable [Fintype ι]

/-- The Hamiltonian `H = ∑ᵢ hᵢ` of an interaction with finitely many terms. -/
def hamiltonian [AddCommMonoid 𝒜] (Φ : LocalInteraction region S) : 𝒜 :=
  ∑ i, Φ.term i

/-- An operator that commutes with every term commutes with the Hamiltonian. -/
theorem commute_hamiltonian [NonUnitalNonAssocSemiring 𝒜] (Φ : LocalInteraction region S) {a : 𝒜}
    (h : ∀ i, Commute a (Φ.term i)) : Commute a Φ.hamiltonian :=
  Commute.sum_right _ _ _ fun i _ ↦ h i

end Sum

section Neg

variable [SubtractionCommMonoid 𝒜] [NegMemClass B 𝒜]

/-- The negated interaction, with the same supports. -/
instance : Neg (LocalInteraction region S) :=
  ⟨fun Φ ↦ ⟨fun i ↦ -Φ.term i, fun i ↦ neg_mem (Φ.mem i)⟩⟩

@[simp]
theorem neg_term (Φ : LocalInteraction region S) (i : ι) : (-Φ).term i = -Φ.term i :=
  rfl

theorem hamiltonian_neg [Fintype ι] (Φ : LocalInteraction region S) :
    (-Φ).hamiltonian = -Φ.hamiltonian := by
  simp [hamiltonian]

end Neg

/-! ### Interactions on a net -/

/-- An operator localized in a region disjoint from the support of a term commutes with that
term. -/
theorem commute_term_of_disjoint [Mul 𝒜] (hr : IsLocalNet region) (Φ : LocalInteraction region S)
    {D : Finset V} {a : 𝒜} (ha : a ∈ region D) {i : ι} (h : Disjoint D (S i)) :
    Commute a (Φ.term i) :=
  hr.commute_of_disjoint h ha (Φ.mem i)

/-- The Hamiltonian is localized in every region that contains all the supports. -/
theorem hamiltonian_mem [Fintype ι] [NonUnitalNonAssocSemiring 𝒜] [AddSubmonoidClass B 𝒜]
    (hr : IsLocalNet region) (Φ : LocalInteraction region S) {D : Finset V} (hD : ∀ i, S i ⊆ D) :
    Φ.hamiltonian ∈ region D :=
  sum_mem fun i _ ↦ hr.mono (hD i) (Φ.mem i)

/-- An operator localized in a region commutes with the Hamiltonian once it commutes with the
terms whose supports meet that region. -/
theorem commute_hamiltonian_of_mem_region [Fintype ι] [NonUnitalNonAssocSemiring 𝒜]
    (hr : IsLocalNet region) (Φ : LocalInteraction region S) {D : Finset V} {a : 𝒜}
    (ha : a ∈ region D) (h : ∀ i, ¬Disjoint D (S i) → Commute a (Φ.term i)) :
    Commute a Φ.hamiltonian :=
  Φ.commute_hamiltonian fun i ↦ by
    by_cases hi : Disjoint D (S i)
    · exact Φ.commute_term_of_disjoint hr ha hi
    · exact h i hi

/-! ### The centralizer of the terms -/

section Centralizer

variable (𝕜 : Type*) [CommSemiring 𝕜] [Semiring 𝒜] [Algebra 𝕜 𝒜]

/-- The operators commuting with every term of an interaction: the centralizer of its terms.
The symmetries of the terms, such as the gauge transformations of a gauge-invariant interaction,
lie in this subalgebra. -/
def termCentralizer (Φ : LocalInteraction region S) : Subalgebra 𝕜 𝒜 :=
  Subalgebra.centralizer 𝕜 (Set.range Φ.term)

variable {𝕜}

theorem mem_termCentralizer_iff {Φ : LocalInteraction region S} {a : 𝒜} :
    a ∈ Φ.termCentralizer 𝕜 ↔ ∀ i, Commute a (Φ.term i) := by
  simp only [termCentralizer, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  exact forall_congr' fun i ↦ ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

end Centralizer

end LocalInteraction

end ManyBody
