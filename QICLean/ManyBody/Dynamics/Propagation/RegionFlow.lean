/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Cut
import QICLean.ManyBody.Dynamics.CutPropagatorSupport
import QICLean.ManyBody.Dynamics.DecayPropagation
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# The flow generated inside a region

Locality of the propagator uses continuity of the terms.
Unitarity follows just from pointwise Hermiticity.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

theorem hamiltonian_restrict_mem_supportedOperators
    {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (Ψ : Interaction X T) (W : Finset V) :
    (Ψ.restrict fun k ↦ T k ⊆ W).hamiltonian ∈ supportedOperators X W := by
  rw [LocalInteraction.hamiltonian_restrict]
  exact Interaction.partialHamiltonian_mem_supportedOperators _ fun k hk ↦
    (Finset.mem_filter.mp hk).2

variable {V : Type*} [DecidableEq V] [Fintype V] {ι : Type*} {T : ι → Finset V}
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [Fintype ι]
  {Φ : ℝ → Interaction X T} {Y : ℝ → Matrix (Config X) (Config X) ℂ} {D S : Finset V} {t : ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Flow of the terms contained in a specified region. -/
structure IsRegionalFlow (Φ : ℝ → Interaction X T) (D : Finset V) (Y : ℝ → Op) : Prop where
  zero : Y 0 = 1
  deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Y
    (Complex.I • (((Φ s).restrict fun k ↦ T k ⊆ D).hamiltonian * Y s)) (Icc 0 1) s

theorem exists_isRegionalFlow
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1)) (D : Finset V) :
    ∃ Y : ℝ → Op, IsRegionalFlow Φ D Y := by
  let p (k : ι) := T k ⊆ D
  obtain ⟨Y, hY, hY', -⟩ := MatrixEvolution.exists_unitary_solution_Icc
    (G := fun s ↦ ((Φ s).restrict p).hamiltonian) zero_le_one
    (LocalInteraction.continuousOn_hamiltonian (Φ := fun s ↦ (Φ s).restrict p)
      (Interaction.continuousOn_restrict_term hc p))
    (fun _ hs ↦ Interaction.isHermitian_hamiltonian fun k ↦
      LocalInteraction.isHermitian_restrict_term (hH _ hs k))
  exact ⟨Y, hY, hY'⟩

theorem IsRegionalFlow.unitary_of_hermitian (hY : IsRegionalFlow Φ D Y)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (ht : t ∈ Icc (0 : ℝ) 1) : Y t ∈ unitaryGroup (Config X) ℂ :=
  MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
    (G := fun s ↦ ((Φ s).restrict fun k ↦ T k ⊆ D).hamiltonian)
    (fun _ hs ↦ Interaction.isHermitian_hamiltonian fun k ↦
      LocalInteraction.isHermitian_restrict_term (hH _ hs k))
    hY.zero hY.deriv ht

theorem IsRegionalFlow.mem_of_continuous (hY : IsRegionalFlow Φ D Y)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (ht : t ∈ Icc (0 : ℝ) 1) : Y t ∈ supportedOperators X D := by
  let p (k : ι) := T k ⊆ D
  exact mem_supportedOperators_of_hasDerivWithinAt_Icc
    (G := fun s ↦ ((Φ s).restrict p).hamiltonian)
    (LocalInteraction.continuousOn_hamiltonian (Φ := fun s ↦ (Φ s).restrict p)
      (Interaction.continuousOn_restrict_term hc p))
    (fun s _ ↦ hamiltonian_restrict_mem_supportedOperators (Φ s) D) hY.zero hY.deriv ht

theorem IsRegionalFlow.conj_mem_of_continuous (hY : IsRegionalFlow Φ D Y)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    {A : Op} (hA : A ∈ supportedOperators X S) (hs : S ⊆ D) (ht : t ∈ Icc (0 : ℝ) 1) :
    (Y t)ᴴ * A * Y t ∈ supportedOperators X D := by
  have hy := hY.mem_of_continuous hc ht
  exact mul_mem (mul_mem (star_mem hy) (supportedOperators_mono hs hA)) hy

end ManyBody
