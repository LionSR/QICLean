/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Moment
public import QICLean.ManyBody.Dynamics.Propagation.RegionFlow
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# Static interactions as drives of unit duration

Rescale the generator once, absorbing signed time into the interaction.
The same rescaling works for every regional restriction.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- The propagator of the constant generator `-t M` at time `1` conjugates as the Heisenberg
evolution of `M` for the time `t`. -/
theorem conjTranspose_hermitianUnitaryPath_neg_smul_mul_mul {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℂ} (hM : M.IsHermitian) (t : ℝ) (A : Matrix n n ℂ) :
    (hermitianUnitaryPath ((-t) • M) 1)ᴴ * A * hermitianUnitaryPath ((-t) • M) 1 =
      heisenbergEvolution M t A := by
  have h : hermitianUnitaryPath ((-t) • M) 1 = hermitianUnitaryPath M (-t) := by
    simp only [hermitianUnitaryPath, one_smul, smul_comm (-t) Complex.I M]
  rw [h, SpectralFilter.hermitianUnitaryPath_conjTranspose hM, neg_neg, heisenbergEvolution]

/-- The exponential `s ↦ e^{isM}` solves `∂_s U = i M U`. -/
theorem hasDerivWithinAt_hermitianUnitaryPath {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (S : Set ℝ) (u : ℝ) :
    HasDerivWithinAt (hermitianUnitaryPath M) (Complex.I • (M * hermitianUnitaryPath M u)) S u := by
  have h : HasDerivAt (hermitianUnitaryPath M) ((Complex.I • M) * hermitianUnitaryPath M u) u :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • M) u
  exact h.hasDerivWithinAt.congr_deriv (smul_mul_assoc _ _ _)

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V}

/-- The terms of `c • Ψ` inside a region are `c` times those of `Ψ`. -/
theorem Interaction.hamiltonian_restrict_smul (Ψ : Interaction X T) (c : ℝ) (p : κ → Prop)
    [DecidablePred p] : ((c • Ψ).restrict p).hamiltonian = c • (Ψ.restrict p).hamiltonian := by
  simp only [LocalInteraction.hamiltonian_restrict, LocalInteraction.partialHamiltonian,
    LocalInteraction.smul_term, Finset.smul_sum]

variable {Ψ : Interaction X T} {G : SimpleGraph V} {W : ℕ → ℝ} {M : ℝ}

omit [Fintype κ] in
theorem Interaction.multiWeight_smul (Ψ : Interaction X T) (c : ℝ) (k : κ) :
    (c • Ψ).multiWeight k = |c| * Ψ.multiWeight k := by
  simp only [Interaction.multiWeight, LocalInteraction.norm_smul_term, mul_ite, mul_zero]

theorem HasSiteMoment.smul (h : HasSiteMoment G T Ψ.multiWeight W M) (c : ℝ) :
    HasSiteMoment G T (c • Ψ).multiWeight W (M * |c|) := by
  intro L x
  simp only [siteSum, Interaction.multiWeight_smul, mul_assoc, ← Finset.mul_sum]
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (h L x) (abs_nonneg c)

/-- Propagator of a rescaled time-independent restriction. -/
theorem Interaction.isRegionalFlow_smul (Ψ : Interaction X T) (D : Finset V) (c : ℝ) :
    IsRegionalFlow (fun _ ↦ c • Ψ) D
      (hermitianUnitaryPath (c • (Ψ.restrict fun k ↦ T k ⊆ D).hamiltonian)) := by
  refine ⟨hermitianUnitaryPath_zero _, fun s _ ↦ ?_⟩
  rw [Interaction.hamiltonian_restrict_smul]
  exact hasDerivWithinAt_hermitianUnitaryPath _ _ s

end ManyBody
