/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.RobustDecoupling
public import QICLean.Entropy.Relative.TiltBound

/-!
# Attainable distance and free-energy pairs

A pair is attainable at field budget `t` if a cut of a finite spin
system, a state and a thermal reference realize it. All dimensions
and all internal Hamiltonians are allowed. The first coordinate
uses the full trace norm.
-/

@[expose] public section

open Matrix Finset ManyBody.GlobalMarkov Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

/-- Feasible distance `d` to the product of the input marginals
and relative entropy `E` to a thermal state, at coupling budget `t`. -/
inductive IsThermalPair (t : ℝ) : ℝ → ℝ → Prop where
  /-- A finite-dimensional witness with any scalar centering. -/
  | cut {V : Type} [Fintype V] [DecidableEq V]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
      {A : Finset V} {L R H K ρ : Matrix (Config X) (Config X) ℂ}
      (hL : L ∈ supportedOperators X A) (hR : R ∈ supportedOperators X Aᶜ)
      (hH : H.IsHermitian) (he : H = L + K + R) (β : ℝ)
      (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {c : ℝ}
      (hK : |β| * ‖K - c • (1 : Matrix (Config X) (Config X) ℂ)‖ ≤ t) :
      IsThermalPair t (traceNorm (productOfMarginals ρ A Aᶜ - ρ))
        (quantumRelativeEntropy ρ (gibbsState β H))

namespace IsThermalPair

variable {t d E : ℝ}

/-- Every attainable pair lies in the physical domain. -/
theorem bounds (h : IsThermalPair t d E) :
    0 ≤ t ∧ d ∈ Set.Ico (0 : ℝ) 2 ∧ 0 ≤ E := by
  cases h with
  | cut hL hR hH he β hρ ht hK =>
    obtain ⟨q, _, hb⟩ := exists_tiltPenalty_productOfMarginals hL hR hH he β hρ ht hK
    refine ⟨le_trans (by positivity) hK, ⟨traceNorm_nonneg _, ?_⟩, by simpa using hb 0 le_rfl⟩
    exact traceNorm_productOfMarginals_sub_lt_two hρ ht _

/-- Supporting half-spaces of the attainable set. -/
theorem affine (h : IsThermalPair t d E) {a : ℝ} (ha : 0 ≤ a) :
    d * a - E ≤ tiltCost t a := by
  cases h with
  | cut hL hR hH he β hρ ht hK =>
    obtain ⟨q, hq, hb⟩ := exists_tiltPenalty_productOfMarginals hL hR hH he β hρ ht hK
    exact le_trans (by linarith only [hb a ha])
      (tiltPenalty_le_tiltCost hq (le_trans (by positivity) hK) ha)

/-- The half-field sech controls the square-root response. -/
theorem distance (h : IsThermalPair t d E) :
    d ≤ 2 * tanh (t / 2) + √(2 * E) / cosh (t / 2) := by
  cases h with
  | cut hL hR hH he β hρ ht hK =>
    exact traceNorm_productOfMarginals_sub_le_tanh_add_sqrt hL hR hH he β hρ ht hK

end IsThermalPair

end ManyBody
