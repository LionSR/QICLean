/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Interaction
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

/-!
# Partial sums, real multiples and restrictions of an interaction on a net

Let `region` assign to every finite region a `*`-algebra of matrices, for instance the supported
operators of a spin system or the even algebras of lattice fermions. This file defines the partial
Hamiltonians, the real multiples and the restrictions of an interaction for `region`. The
operations that need the tensor product structure of a spin system are in
`QICLean.ManyBody.Dynamics.InteractionOperations`.

## Main definitions

* `ManyBody.LocalInteraction.partialHamiltonian` — the sum of the terms of a set of indices.
* `ManyBody.LocalInteraction.restrict` — the terms with a property, and zero for the others.
* The instance `SMul ℝ (ManyBody.LocalInteraction region S)`.

## Main results

* `ManyBody.LocalInteraction.partialHamiltonian_mem`,
  `ManyBody.LocalInteraction.norm_partialHamiltonian_le`.
* `ManyBody.LocalInteraction.hamiltonian_smul`, `ManyBody.LocalInteraction.hamiltonian_restrict`.
* `ManyBody.LocalInteraction.hamiltonian_restrict_le`,
  `ManyBody.LocalInteraction.hamiltonian_restrict_add_hamiltonian_restrict_le`,
  `ManyBody.LocalInteraction.sum_hamiltonian_restrict_eq_hamiltonian_restrict`,
  `ManyBody.LocalInteraction.commute_hamiltonian_restrict` — order, sums and commutation of the
  Hamiltonians of restrictions.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

namespace LocalInteraction

variable {V n : Type*} [Fintype n] [DecidableEq n]
  {region : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} {ι : Type*} {S : ι → Finset V}

/-! ### Partial Hamiltonians -/

section Partial

/-- The partial Hamiltonian `H_s = ∑_{i ∈ s} hᵢ` of a finite set `s` of indices. Hastings,
arXiv:0705.2024v4, `law16.tex`, lines 775–778. -/
noncomputable def partialHamiltonian (Φ : LocalInteraction region S) (s : Finset ι) :
    Matrix n n ℂ :=
  ∑ i ∈ s, Φ.term i

variable (Φ : LocalInteraction region S)

/-- The partial Hamiltonian of the empty set of indices vanishes. -/
@[simp]
theorem partialHamiltonian_empty : Φ.partialHamiltonian ∅ = 0 :=
  Finset.sum_empty

/-- The partial Hamiltonian of all indices is the Hamiltonian. -/
@[simp]
theorem partialHamiltonian_univ [Fintype ι] : Φ.partialHamiltonian Finset.univ = Φ.hamiltonian :=
  rfl

/-- The Hamiltonian is the sum of the partial Hamiltonians of the indices with a property and of
those without it. -/
theorem partialHamiltonian_filter_add_filter_not [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    Φ.partialHamiltonian (Finset.univ.filter p) +
        Φ.partialHamiltonian (Finset.univ.filter fun i ↦ ¬ p i) = Φ.hamiltonian :=
  Finset.sum_filter_add_sum_filter_not _ _ _

/-- A partial Hamiltonian of terms localized in `D` is localized in `D`. -/
theorem partialHamiltonian_mem [IsLocalNet region] {s : Finset ι} {D : Finset V}
    (hs : ∀ i ∈ s, S i ⊆ D) : Φ.partialHamiltonian s ∈ region D :=
  sum_mem fun i hi ↦ IsLocalNet.mono (hs i hi) (Φ.mem i)

variable {Φ}

/-- A partial Hamiltonian of Hermitian terms is Hermitian. -/
theorem isHermitian_partialHamiltonian {s : Finset ι}
    (hΦ : ∀ i ∈ s, (Φ.term i).IsHermitian) : (Φ.partialHamiltonian s).IsHermitian :=
  (isSelfAdjoint_sum s fun i hi ↦ (hΦ i hi).isSelfAdjoint).isHermitian

/-- A partial Hamiltonian of `|s|` terms of norm at most `J` has norm at most `|s| J`. -/
theorem norm_partialHamiltonian_le {s : Finset ι} {J : ℝ} (hΦ : ∀ i ∈ s, ‖Φ.term i‖ ≤ J) :
    ‖Φ.partialHamiltonian s‖ ≤ s.card * J := by
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul s _ _ hΦ

end Partial

/-! ### Real multiples -/

section Smul

/-- The real multiple `c Φ = (c hᵢ)ᵢ` of an interaction, with the same supports. -/
noncomputable instance : SMul ℝ (LocalInteraction region S) :=
  ⟨fun c Φ ↦ ⟨fun i ↦ c • Φ.term i, fun i ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c (Φ.term i)]
    exact (region (S i)).smul_mem (Φ.mem i) (c : ℂ)⟩⟩

variable (c : ℝ) (Φ : LocalInteraction region S)

@[simp]
theorem smul_term (i : ι) : (c • Φ).term i = c • Φ.term i :=
  rfl

/-- The Hamiltonian of `c Φ` is `c H`. -/
theorem hamiltonian_smul [Fintype ι] : (c • Φ).hamiltonian = c • Φ.hamiltonian :=
  (Finset.smul_sum ..).symm

variable {Φ}

/-- Real multiples of Hermitian terms are Hermitian. -/
theorem isHermitian_smul_term {i : ι} (hΦ : (Φ.term i).IsHermitian) :
    ((c • Φ).term i).IsHermitian :=
  hΦ.smul (IsSelfAdjoint.all c)

variable (Φ) in
/-- The terms of `c Φ` have norm `|c| ‖hᵢ‖`. -/
theorem norm_smul_term (i : ι) : ‖(c • Φ).term i‖ = |c| * ‖Φ.term i‖ := by
  rw [smul_term, RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal]

end Smul

/-! ### Restriction to a set of indices -/

section Restrict

variable (Φ : LocalInteraction region S) (p : ι → Prop) [DecidablePred p]

/-- **Restricting an interaction to the indices with a property.** The interaction with the
supports of `Φ` whose term with index `i` is `hᵢ` when `p i` holds and `0` otherwise. The
Hamiltonian of the restriction is the partial Hamiltonian of the indices with the property,
and its terms are the terms of `Φ` or zero, so they keep every termwise bound that zero
satisfies. -/
def restrict : LocalInteraction region S :=
  { term := fun i ↦ if p i then Φ.term i else 0
    mem := fun i ↦ by
      split_ifs
      exacts [Φ.mem i, zero_mem _] }

theorem restrict_term (i : ι) : (Φ.restrict p).term i = if p i then Φ.term i else 0 :=
  rfl

variable {Φ p}

@[simp]
theorem restrict_term_of_pos {i : ι} (hi : p i) : (Φ.restrict p).term i = Φ.term i :=
  by simp [restrict_term, hi]

@[simp]
theorem restrict_term_of_neg {i : ι} (hi : ¬ p i) : (Φ.restrict p).term i = 0 :=
  by simp [restrict_term, hi]

/-- A property of operators that holds for zero and for the term of `Φ` with index `i` holds for
the term of the restriction with index `i`. -/
theorem forall_restrict_term {P : Matrix n n ℂ → Prop} (h0 : P 0) {i : ι}
    (hΦ : P (Φ.term i)) : P ((Φ.restrict p).term i) := by
  by_cases hi : p i
  · simpa [hi] using hΦ
  · simpa [hi] using h0

variable (Φ p)

/-- A partial Hamiltonian of the restriction is the partial Hamiltonian of the indices with the
property. -/
theorem partialHamiltonian_restrict (s : Finset ι) :
    (Φ.restrict p).partialHamiltonian s = Φ.partialHamiltonian (s.filter p) :=
  Finset.sum_filter _ _ |>.symm

/-- The Hamiltonian of the restriction is the partial Hamiltonian of the indices with the
property. -/
theorem hamiltonian_restrict [Fintype ι] :
    (Φ.restrict p).hamiltonian = Φ.partialHamiltonian (Finset.univ.filter p) :=
  partialHamiltonian_restrict Φ p Finset.univ

variable {Φ p}

/-- On a set of indices with the property, the restriction has the partial Hamiltonian of `Φ`. -/
theorem partialHamiltonian_restrict_of_forall {s : Finset ι} (hs : ∀ i ∈ s, p i) :
    (Φ.restrict p).partialHamiltonian s = Φ.partialHamiltonian s :=
  Finset.sum_congr rfl fun _ hi ↦ restrict_term_of_pos (hs _ hi)

/-- On a set of indices without the property, the partial Hamiltonian of the restriction
vanishes. -/
theorem partialHamiltonian_restrict_eq_zero {s : Finset ι} (hs : ∀ i ∈ s, ¬ p i) :
    (Φ.restrict p).partialHamiltonian s = 0 :=
  Finset.sum_eq_zero fun _ hi ↦ restrict_term_of_neg (hs _ hi)

/-- The restriction of a Hermitian term is Hermitian. -/
theorem isHermitian_restrict_term {i : ι} (hΦ : (Φ.term i).IsHermitian) :
    ((Φ.restrict p).term i).IsHermitian :=
  forall_restrict_term isHermitian_zero hΦ

/-- The restriction of a positive term is positive. -/
theorem restrict_term_nonneg {i : ι} (hΦ : 0 ≤ Φ.term i) : 0 ≤ (Φ.restrict p).term i :=
  forall_restrict_term le_rfl hΦ

/-- The restriction of a term bounded by the identity is bounded by the identity. -/
theorem restrict_term_le_one {i : ι} (hΦ : Φ.term i ≤ 1) : (Φ.restrict p).term i ≤ 1 :=
  forall_restrict_term (P := fun M ↦ M ≤ 1) zero_le_one hΦ

variable (Φ p) in
/-- The terms of the restriction have at most the norms of the terms. -/
theorem norm_restrict_term_le (i : ι) : ‖(Φ.restrict p).term i‖ ≤ ‖Φ.term i‖ :=
  forall_restrict_term (P := fun M ↦ ‖M‖ ≤ ‖Φ.term i‖) (by simp) le_rfl

variable [Fintype ι]

/-- The Hamiltonians of two restrictions of an interaction commute when every term of the first
commutes with every term of the second. -/
theorem commute_hamiltonian_restrict (p q : ι → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ i j, p i → q j → Commute (Φ.term i) (Φ.term j)) :
    Commute (Φ.restrict p).hamiltonian (Φ.restrict q).hamiltonian :=
  Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ by
    by_cases hi : p i
    · by_cases hj : q j
      · simpa [hi, hj] using h i j hi hj
      · simp [hj]
    · simp [hi]

/-- For positive terms, the Hamiltonian of a restriction of an interaction is below the
Hamiltonian. -/
theorem hamiltonian_restrict_le (hΦ : ∀ i, 0 ≤ Φ.term i) (p : ι → Prop) [DecidablePred p] :
    (Φ.restrict p).hamiltonian ≤ Φ.hamiltonian :=
  Finset.sum_le_sum fun i _ ↦ forall_restrict_term (P := (· ≤ Φ.term i)) (hΦ i) le_rfl

/-- Summing the Hamiltonians of a family of restrictions of an interaction gives the Hamiltonian
of one restriction when every index of the latter lies in exactly one member of the family and
no other index lies in any. -/
theorem sum_hamiltonian_restrict_eq_hamiltonian_restrict {κ : Type*} (s : Finset κ)
    (P : κ → ι → Prop) [∀ n, DecidablePred (P n)] (Q : ι → Prop) [DecidablePred Q] (g : ι → κ)
    (hg : ∀ i, Q i → g i ∈ s) (h : ∀ i, ∀ n ∈ s, P n i ↔ Q i ∧ n = g i) :
    ∑ n ∈ s, (Φ.restrict (P n)).hamiltonian = (Φ.restrict Q).hamiltonian := by
  simp only [hamiltonian, restrict_term]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hQ : Q i
  · rw [ite_eq_left hQ, Finset.sum_eq_single_of_mem (g i) (hg i hQ) fun n hn hne ↦
      ite_eq_right fun hP ↦ hne ((h i n hn).mp hP).2]
    exact ite_eq_left ((h i _ (hg i hQ)).mpr ⟨hQ, rfl⟩)
  · rw [ite_eq_right hQ]
    exact Finset.sum_eq_zero fun n hn ↦ ite_eq_right fun hP ↦ hQ ((h i n hn).mp hP).1

/-- For positive terms, the Hamiltonians of two restrictions of an interaction to disjoint
sets of indices add up to at most the Hamiltonian. -/
theorem hamiltonian_restrict_add_hamiltonian_restrict_le (hΦ : ∀ i, 0 ≤ Φ.term i)
    (p q : ι → Prop) [DecidablePred p] [DecidablePred q] (hpq : ∀ i, p i → ¬q i) :
    (Φ.restrict p).hamiltonian + (Φ.restrict q).hamiltonian ≤ Φ.hamiltonian := by
  simp only [hamiltonian, restrict_term]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hp : p i
  · rw [ite_eq_left hp, ite_eq_right (hpq i hp), add_zero]
  · rw [ite_eq_right hp, zero_add]
    split_ifs
    exacts [le_rfl, hΦ i]

end Restrict

end LocalInteraction

end ManyBody
