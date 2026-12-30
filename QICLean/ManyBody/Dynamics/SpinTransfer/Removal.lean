/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CutPropagator
public import QICLean.ManyBody.Dynamics.ExponentialPerturbation
import QICLean.ManyBody.Dynamics.InteractionOperations
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Comparing a spin system to its restriction by cutting boundary terms

Keep both internal and external terms in the comparison Hamiltonian.
The two sides commute, so for an internal observable only the internal
evolution remains. The estimate uses the commutators along the original
dynamics, with separate weights on the crossing terms.
-/

@[expose] public section

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody.Interaction

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} [Fintype ι] {T : ι → Finset V}
  {Φ : Interaction X T} {A : Matrix (Config X) (Config X) ℂ} {D : Finset V}

/-- The open-boundary evolution is an actual observable in the region. -/
theorem heisenbergEvolution_inside_mem (Φ : Interaction X T)
    (hA : A ∈ supportedOperators X D) (t : ℝ) :
    heisenbergEvolution (Φ.partialHamiltonian (insideTerms T D)) t A ∈
      supportedOperators X D := by
  have h := Φ.partialHamiltonian_mem_supportedOperators
    (s := insideTerms T D) (fun _ hi ↦ mem_insideTerms.mp hi)
  exact mul_mem (mul_mem (hermitianUnitaryPath_mem_supportedOperators h t) hA)
    (hermitianUnitaryPath_mem_supportedOperators h (-t))

/-- One integration of the perturbation along all the crossing bonds. -/
theorem norm_sub_inside_le_exp (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hA : A ∈ supportedOperators X D) (ε : ι → ℝ) {c : ℝ}
    (h : ∀ i ∈ crossingTerms T D, ∀ s : ℝ,
      ‖Φ.term i * heisenbergEvolution Φ.hamiltonian s A -
        heisenbergEvolution Φ.hamiltonian s A * Φ.term i‖ ≤ ε i * c * exp (c * |s|)) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A -
      heisenbergEvolution (Φ.partialHamiltonian (insideTerms T D)) t A‖ ≤
      (∑ i ∈ crossingTerms T D, ε i) * (exp (c * |t|) - 1) := by
  let L := Φ.partialHamiltonian (insideTerms T D)
  let R := Φ.partialHamiltonian (outsideTerms T D)
  have hL : L ∈ supportedOperators X D :=
    Φ.partialHamiltonian_mem_supportedOperators fun _ hi ↦ mem_insideTerms.mp hi
  have hR : R ∈ supportedOperators X Dᶜ := by
    refine Φ.partialHamiltonian_mem_supportedOperators fun i hi j hj ↦ ?_
    exact mem_compl.mpr (disjoint_left.mp (mem_outsideTerms.mp hi).2 hj)
  have hc := commute_of_mem_supportedOperators_of_disjoint hL hR disjoint_compl_right
  have hc' := commute_of_mem_supportedOperators_of_disjoint hR hA disjoint_compl_left
  have hH : (L + R).IsHermitian :=
    (LocalInteraction.isHermitian_partialHamiltonian (Φ := Φ) (s := insideTerms T D)
      fun i _ ↦ hΦ i).add (LocalInteraction.isHermitian_partialHamiltonian fun i _ ↦ hΦ i)
  have he : Φ.hamiltonian - (L + R) = ∑ i ∈ crossingTerms T D, Φ.term i := by
    rw [← Φ.partialHamiltonian_inside_add_outside_add_crossing D, add_sub_cancel_left]
    rfl
  rw [← heisenbergEvolution_add_of_commute hc hc']
  apply norm_heisenbergEvolution_sub_le_exp hH
  intro s
  rw [he, sum_mul, mul_sum, ← sum_sub_distrib, sum_mul, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ h i hi s)

end ManyBody.Interaction
