/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Convexity.TwirlCubature
public import QICLean.ManyBody.Dynamics.LocalInteraction
public import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Symmetric representatives of local interactions

For any set of Hamiltonians use **one** finite twirl over all unitary
symmetries preserving the local algebras and fixing those Hamiltonians.
This imposes every such symmetry term by term. It preserves the original
supports and all upper bounds on distances from scalar operators.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {n V ι : Type*} [Fintype n] [DecidableEq n] {T : ι → Finset V}
  (𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)) (s : Set (Matrix n n ℂ))

/-- Unitaries preserving the local algebras and commuting with every
member of a given family. -/
def localSymmetries : Set (unitaryGroup n ℂ) :=
  {U | (∀ D, ∀ A ∈ 𝓡 D, U.val * A * U.valᴴ ∈ 𝓡 D) ∧ ∀ H ∈ s, Commute H U.val}

theorem isCompact_localSymmetries : IsCompact (localSymmetries 𝓡 s) := by
  apply IsClosed.isCompact
  unfold localSymmetries
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter
  · refine isClosed_iInter fun D ↦ isClosed_iInter fun A ↦ isClosed_iInter fun h ↦ ?_
    have hc := Submodule.isClosed_of_finiteDimensional (𝓡 D).toSubalgebra.toSubmodule
    exact hc.preimage ((continuous_subtypeVal.mul_const A).mul continuous_subtypeVal.star)
  refine isClosed_iInter fun H ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq (continuous_subtypeVal.const_mul H) (continuous_subtypeVal.mul_const H)

/-- A common finite average over support-preserving symmetries. -/
theorem exists_localTwirl :
    ∃ μ : UnitaryTwirl n, μ.size ≤ 2 * Fintype.card n ^ 4 + 1 ∧
      (∀ i, μ.op i ∈ localSymmetries 𝓡 s) ∧
      ∀ A U, U ∈ localSymmetries 𝓡 s → Commute (μ.avg A) U.val := by
  refine exists_unitaryTwirl (isCompact_localSymmetries 𝓡 s) ⟨1, ?_⟩ ?_
  · exact ⟨fun D A h ↦ by simpa, fun H _ ↦ Commute.one_right _⟩
  intro U hu W hw
  refine ⟨fun D A h ↦ ?_, fun H h ↦ (hu.2 H h).mul_right (hw.2 H h)⟩
  change U.val * W.val * A * (U.val * W.val)ᴴ ∈ 𝓡 D
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using
    hu.1 D _ (hw.1 D A h)

/-- A simultaneous finite symmetrization for a family of Hamiltonians. -/
noncomputable def localTwirl : UnitaryTwirl n := (exists_localTwirl 𝓡 s).choose

theorem localTwirl_size : (localTwirl 𝓡 s).size ≤ 2 * Fintype.card n ^ 4 + 1 :=
  (exists_localTwirl 𝓡 s).choose_spec.1

theorem localTwirl_invariant {U : unitaryGroup n ℂ} (hU : U ∈ localSymmetries 𝓡 s)
    (A : Matrix n n ℂ) : Commute ((localTwirl 𝓡 s).avg A) U.val :=
  (exists_localTwirl 𝓡 s).choose_spec.2.2 A U hU

theorem localTwirl_fixed {H : Matrix n n ℂ} (hH : H ∈ s) :
    (localTwirl 𝓡 s).avg H = H :=
  (localTwirl 𝓡 s).avg_eq fun i ↦ ((exists_localTwirl 𝓡 s).choose_spec.2.1 i).2 H hH

theorem localTwirl_mem {D : Finset V} {A : Matrix n n ℂ} (ha : A ∈ 𝓡 D) :
    (localTwirl 𝓡 s).avg A ∈ 𝓡 D :=
  (localTwirl 𝓡 s).avg_mem
    ((𝓡 D).toSubalgebra.toSubmodule.restrictScalars ℝ).convex
    fun i ↦ ((exists_localTwirl 𝓡 s).choose_spec.2.1 i).1 D A ha

namespace LocalInteraction

variable {𝓡} (Φ : LocalInteraction 𝓡 T)

/-- Symmetrize a decomposition, with the same supports, at all symmetries
of the full family `s`. -/
noncomputable def symmetrize : LocalInteraction 𝓡 T where
  term i := (localTwirl 𝓡 s).avg (Φ.term i)
  mem i := localTwirl_mem 𝓡 s (Φ.mem i)

theorem hamiltonian_symmetrize [Fintype ι] (h : Φ.hamiltonian ∈ s) :
    (Φ.symmetrize s).hamiltonian = Φ.hamiltonian := by
  simpa only [hamiltonian, map_sum, symmetrize] using localTwirl_fixed 𝓡 s h

theorem commute_symmetrize {U : unitaryGroup n ℂ} (hu : U ∈ localSymmetries 𝓡 s) (i : ι) :
    Commute ((Φ.symmetrize s).term i) U.val :=
  localTwirl_invariant 𝓡 s hu _

theorem norm_symmetrize_le (i : ι) :
    ‖(Φ.symmetrize s).term i‖ ≤ ‖Φ.term i‖ :=
  (localTwirl 𝓡 s).norm_avg_le _

theorem norm_symmetrize_sub_scalar_le (i : ι) (c : ℂ) :
    ‖(Φ.symmetrize s).term i - c • 1‖ ≤ ‖Φ.term i - c • 1‖ :=
  (localTwirl 𝓡 s).norm_avg_sub_scalar_le _ _

theorem isHermitian_symmetrize {i : ι} (h : (Φ.term i).IsHermitian) :
    ((Φ.symmetrize s).term i).IsHermitian :=
  (localTwirl 𝓡 s).isHermitian_avg h

end LocalInteraction

end ManyBody
