/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.AreaLaw
import QICLean.Analysis.Norm.MatrixOperatorSpace

/-!
# Norm budgets modulo local fields

A support may contain a large part local to one side of a cut.
Measure only the remaining coupling. The subtracted operators may
depend on the cut. Scalar shifts and arbitrary one-site terms are free.
Only the full Hamiltonian needs to be Hermitian.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Finset Matrix ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {ι : Type*} {S : ι → Finset V}
    {Φ : Interaction X S} {w : ι → ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

namespace Interaction

/-- Cost of a term after subtraction of operators on the separate sides.
There is no consistency requirement on the choices for different cuts. -/
def IsCouplingWeight (Φ : Interaction X S) (w : ι → ℝ) : Prop :=
  ∀ i D, ∃ L ∈ supportedOperators X D, ∃ R ∈ supportedOperators X Dᶜ,
    ‖Φ.term i - (L + R)‖ ≤ w i

/-- The unmodified term norms give admissible costs. -/
theorem isCouplingWeight_norm (Φ : Interaction X S) :
    Φ.IsCouplingWeight (fun i ↦ ‖Φ.term i‖) :=
  fun i D ↦ ⟨0, zero_mem _, 0, zero_mem _, by simp⟩

/-- One may choose a different scalar center for each interaction. -/
theorem isCouplingWeight_center (Φ : Interaction X S) (c : ι → ℂ) :
    Φ.IsCouplingWeight (fun i ↦ ‖Φ.term i - c i • (1 : Op)‖) :=
  fun i D ↦ ⟨_, SMulMemClass.smul_mem (c i) (one_mem _), 0, zero_mem _, by simp⟩

/-- **Arbitrary fields inside a many-site term.** Subtract a
different one-site field at every site before taking the norm. -/
theorem isCouplingWeight_sub_onsite (Φ : Interaction X S)
    (F : ι → V → Op) (hF : ∀ i x, F i x ∈ supportedOperators X {x}) :
    Φ.IsCouplingWeight (fun i ↦ ‖Φ.term i - ∑ x, F i x‖) := by
  intro i D
  refine ⟨∑ x ∈ D, F i x, ?_, ∑ x ∈ Dᶜ, F i x, ?_, by rw [sum_add_sum_compl]⟩
  · exact sum_mem fun x hx ↦ supportedOperators_mono (singleton_subset_iff.mpr hx) (hF i x)
  exact sum_mem fun x hx ↦ supportedOperators_mono (singleton_subset_iff.mpr hx) (hF i x)

namespace IsCouplingWeight

theorem nonneg (h : Φ.IsCouplingWeight w) (i : ι) : 0 ≤ w i := by
  obtain ⟨_, _, _, _, hw⟩ := h i ∅
  exact (norm_nonneg _).trans hw

variable [Fintype ι]

/-- It suffices to certify genuinely crossing terms. -/
theorem of_crossing (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i D, i ∈ crossingTerms S D →
      ∃ L ∈ supportedOperators X D, ∃ R ∈ supportedOperators X Dᶜ,
        ‖Φ.term i - (L + R)‖ ≤ w i) : Φ.IsCouplingWeight w := by
  intro i D
  by_cases hl : S i ⊆ D
  · exact ⟨_, supportedOperators_mono hl (Φ.mem i), 0, zero_mem _, by simpa using hw i⟩
  by_cases hr : S i ⊆ Dᶜ
  · exact ⟨0, zero_mem _, _, supportedOperators_mono hr (Φ.mem i), by simpa using hw i⟩
  obtain ⟨x, hx, hx'⟩ := not_subset.mp hr
  exact h i D (mem_crossingTerms.mpr ⟨⟨x, hx, by simpa using hx'⟩, not_subset.mp hl⟩)

/-- For a given cut the residual norm is controlled by its total
crossing weight. The chosen residual is Hermitian. -/
theorem split (h : Φ.IsCouplingWeight w) (hH : Φ.hamiltonian.IsHermitian) (A : Finset V) :
    ∃ L ∈ supportedOperators X A, ∃ R ∈ supportedOperators X Aᶜ, ∃ K : Op,
      Φ.hamiltonian = L + K + R ∧ K.IsHermitian ∧ ‖K‖ ≤ ∑ i ∈ crossingTerms S A, w i := by
  obtain ⟨L, hL, R, hR, he⟩ := Φ.exists_hamiltonian_eq_add_crossing A
  choose l hl r hr hc using fun i ↦ h i A
  let I := crossingTerms S A
  let P := L + ∑ i ∈ I, l i
  let Q := R + ∑ i ∈ I, r i
  have hp : P ∈ supportedOperators X A := add_mem hL (sum_mem fun i _ ↦ hl i)
  have hq : Q ∈ supportedOperators X Aᶜ := add_mem hR (sum_mem fun i _ ↦ hr i)
  have hm {D : Finset V} {M : Matrix (Config X) (Config X) ℂ} (hM : M ∈ supportedOperators X D) :
      (selfAdjointPart ℝ M : Op) ∈ supportedOperators X D := by
    change (⅟(2 : ℝ)) • (M + star M) ∈ _
    rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ (add_mem hM (star_mem hM))
  refine ⟨_, hm hp, _, hm hq, Φ.hamiltonian - (selfAdjointPart ℝ (P + Q) : Op),
    ?_, hH.sub (selfAdjointPart ℝ (P + Q)).property, ?_⟩
  · rw [map_add (selfAdjointPart ℝ) P Q, AddSubgroup.coe_add]
    abel
  refine (hH.norm_sub_selfAdjointPart_le (P + Q)).trans ?_
  have hsum : Φ.hamiltonian - (P + Q) = ∑ i ∈ I, (Φ.term i - (l i + r i)) := by
    rw [he, LocalInteraction.partialHamiltonian, sum_sub_distrib, sum_add_distrib]
    unfold P Q I
    abel
  rw [hsum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ hc i)

end IsCouplingWeight

end Interaction

end ManyBody
