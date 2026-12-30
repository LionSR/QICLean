/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DrivenInteraction
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Static Hamiltonians as drives

For the Heisenberg sign convention of the library, pull a constant
Hamiltonian back to the unit interval with speed `-t`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody.DrivenInteraction

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {G : SimpleGraph V} {F : ℕ∞ → ℝ}

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {Φ : Interaction X T} {b : ℝ}

/-- Static evolution for signed time as a drive of length `|t| b`.
Only the multiple-site weights enter the strength. -/
theorem exists_static (h : ∀ i, (Φ.term i).IsHermitian) (hb : 0 ≤ b)
    (hd : HasDecayBound G T Φ.multiWeight F b) (t : ℝ) :
    ∃ P : DrivenInteraction G X T F, P.length = |t| * b ∧
      ∀ A : Op, P.evolve A = heisenbergEvolution Φ.hamiltonian t A := by
  let H := (Φ.rescale (-t)).hamiltonian
  have hder (s : ℝ) : HasDerivAt (hermitianUnitaryPath H)
      (Complex.I • (H * hermitianUnitaryPath H s)) s := by
    rw [← smul_mul_assoc]
    exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • H) s
  let P : DrivenInteraction G X T F :=
    { terms := fun _ ↦ Φ.rescale (-t)
      speed := fun _ ↦ |t| * b
      path := hermitianUnitaryPath H
      hermitian := fun _ _ ↦ Interaction.isHermitian_rescale h _
      continuous := fun _ ↦ continuousOn_const
      continuous_speed := continuousOn_const
      nonneg := fun _ _ ↦ by positivity
      decay := fun _ _ ↦ by simpa only [abs_neg] using Interaction.hasDecayBound_rescale hd (-t)
      initial := hermitianUnitaryPath_zero _
      deriv := fun s _ ↦ (hder s).hasDerivWithinAt }
  refine ⟨P, ?_, fun A ↦ ?_⟩
  · simp [length, P]
  have hp : P.path 1 = hermitianUnitaryPath Φ.hamiltonian (-t) := by
    change hermitianUnitaryPath (Φ.rescale (-t)).hamiltonian 1 = _
    rw [Interaction.hamiltonian_rescale, hermitianUnitaryPath, hermitianUnitaryPath, one_smul,
      smul_comm Complex.I]
  have hH : Φ.hamiltonian.IsHermitian := LocalInteraction.isHermitian_hamiltonian h
  have ha : (hermitianUnitaryPath Φ.hamiltonian (-t))ᴴ =
      hermitianUnitaryPath Φ.hamiltonian t := by
    rw [hermitianUnitaryPath, hermitianUnitaryPath, ← Matrix.exp_conjTranspose]
    simp [Matrix.conjTranspose_smul, hH.eq]
  rw [evolve, hp, ha, heisenbergEvolution]

end ManyBody.DrivenInteraction
