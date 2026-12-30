/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DrivenInteraction
import QICLean.ManyBody.Dynamics.DecayPropagation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Short-interval propagation with a time-varying strength bound
-/

@[expose] public section

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody.DrivenInteraction

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {G : SimpleGraph V} {F : ℕ∞ → ℝ}

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable (P : DrivenInteraction G X T F) {A B : Matrix (Config X) (Config X) ℂ}

/-- Compare the pair kernel of a drive with any decay function.
On-site fields play no role and the speed is integrated in time. -/
theorem norm_commutator_le_of_decay {J : ℕ∞ → ℝ} {M N C : ℝ}
    (hJ : IsDecayFunction G J N C) (hC : 0 < C) (hM : 0 ≤ M) (hle : ∀ r, F r ≤ M * J r)
    {S D : Finset V} (hd : Disjoint S D) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X D) :
    ‖P.evolve A * B - B * P.evolve A‖ ≤
      2 * ‖A‖ * ‖B‖ * ((exp (2 * C * (M * P.length)) - 1) / C) *
        ∑ x ∈ S, ∑ y ∈ D, J (G.edist x y) := by
  have hs (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDecayBound G T (P.terms t).multiWeight J (M * P.speed t) := by
    intro x y
    rw [mul_comm M, mul_assoc]
    exact (P.decay t ht x y).trans (mul_le_mul_of_nonneg_left (hle _) (P.nonneg _ ht))
  have h := norm_commutator_propagator_le_of_continuousOn G hJ hC P.terms
    (fun i t ↦ (P.terms t).multiWeight i) (fun t ↦ M * P.speed t)
    P.hermitian P.continuous P.continuous_multiWeight
    (continuousOn_const.mul P.continuous_speed) (fun t _ ↦ (P.terms t).multiWeight_nonneg)
    (fun t ht ↦ mul_nonneg hM (P.nonneg t ht)) (fun t _ i hi ↦ by
      rw [Interaction.multiWeight, ite_eq_left hi]) hs P.path P.initial P.deriv hd hA hB
    ⟨zero_le_one, le_rfl⟩
  rw [intervalIntegral.integral_const_mul] at h
  have hl := P.length_nonneg
  have : 0 ≤ exp (2 * C * (M * P.length)) - 1 := sub_nonneg.mpr (one_le_exp (by positivity))
  exact h.trans (mul_le_mul_of_nonneg_left (sum_interactionBoundary_le hJ.nonneg T S D)
    (show 0 ≤ 2 * ‖A‖ * ‖B‖ * ((exp (2 * C * (M * P.length)) - 1) / C) by positivity))

/-- For a decay function one can use the given kernel directly. -/
theorem norm_commutator_le {N C : ℝ} (hF : IsDecayFunction G F N C) (hC : 0 < C)
    {S D : Finset V} (hd : Disjoint S D) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X D) :
    ‖P.evolve A * B - B * P.evolve A‖ ≤
      2 * ‖A‖ * ‖B‖ * ((exp (2 * C * P.length) - 1) / C) *
        ∑ x ∈ S, ∑ y ∈ D, F (G.edist x y) := by
  simpa only [one_mul] using P.norm_commutator_le_of_decay hF hC zero_le_one
    (fun _ ↦ (one_mul _).symm.le) hd hA hB

end ManyBody.DrivenInteraction
