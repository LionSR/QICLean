/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Mode
public import QICLean.ManyBody.Hamiltonian.GroundVariance
import QICLean.Analysis.Norm.Commutator
import QICLean.Analysis.Projection.ProjectionAngle
import QICLean.Spectral.Projection.KernelProjection
import Mathlib.Tactic.Ring

/-!
# Mode estimates at arbitrary ground rank

A single global conservation law gives a sum of *squared* oscillations
of the profile for the double commutator. All scalar centers are free.
The bounds depend on no norm of the full Hamiltonian.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {q : V → Matrix (Config X) (Config X) ℂ} {D S : Finset V}
  {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T}
local notation "Op" => Matrix (Config X) (Config X) ℂ

namespace IsOnSiteObservable

variable [Fintype ι] {r : V → ℝ} {c : V → ℂ} {E δ : ℝ}
  {Ω : EuclideanSpace ℂ (Config X)}

/-- Centering a single conserving term controls both commutators. -/
theorem mode_commutator_single (hq : IsOnSiteObservable q)
    {B : Op} (hB : B ∈ supportedOperators X S)
    (hc : Commute B (regionCharge q Finset.univ)) (f : V → ℂ) (a z : ℂ)
    {b : ℝ} (hL : ‖localMode q S f c a‖ ≤ b) :
    ‖B * chargeMode q f - chargeMode q f * B‖ ≤ 2 * b * ‖B - z • 1‖ ∧
    ‖doubleCommutator B (chargeMode q f)‖ ≤ 4 * b ^ 2 * ‖B - z • 1‖ := by
  let L := localMode q S f c a
  let C := B - z • 1
  change ‖L‖ ≤ b at hL
  have ht : ‖C * L - L * C‖ ≤ 2 * b * ‖C‖ :=
    (_root_.norm_commutator_le _ _).trans (by gcongr)
  rw [hq.mode_commutator_eq hB hc f c a z, hq.mode_doubleCommutator_eq hB hc f c a z]
  refine ⟨ht, ?_⟩
  rw [doubleCommutator, norm_sub_rev]
  refine (_root_.norm_commutator_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hL zero_le_two) ht (norm_nonneg _)
    (mul_nonneg zero_le_two ((norm_nonneg _).trans hL))).trans_eq (by unfold C; ring)

/-- Local modes may be bounded by arbitrary nonnegative radii after
subtracting a different background on each support. -/
theorem mode_commutator_bounds_of_norm
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (f : V → ℂ) (a z : ι → ℂ) {b : ι → ℝ}
    (hb : ∀ i, ‖localMode q (T i) f c (a i)‖ ≤ b i) :
    ‖Φ.hamiltonian * chargeMode q f - chargeMode q f * Φ.hamiltonian‖ ≤
      2 * ∑ i, b i * ‖Φ.term i - z i • 1‖ ∧
    ‖doubleCommutator Φ.hamiltonian (chargeMode q f)‖ ≤
      4 * ∑ i, b i ^ 2 * ‖Φ.term i - z i • 1‖ := by
  let Ψ := Φ.symmetrize {Φ.hamiltonian}
  have he : Ψ.hamiltonian = Φ.hamiltonian := Φ.hamiltonian_symmetrize _ rfl
  have hi (i) := hq.mode_commutator_single (Ψ.mem i)
    (hq.commute_symmetrize_singleton hc i) f (a i) (z i) (hb i)
  have hn (i) : ‖Ψ.term i - z i • 1‖ ≤ ‖Φ.term i - z i • 1‖ :=
    Φ.norm_symmetrize_sub_scalar_le _ i _
  rw [← he, LocalInteraction.hamiltonian, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  constructor
  · rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hi i).1.trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn i) (mul_nonneg zero_le_two
      ((norm_nonneg _).trans (hb i)))
  rw [doubleCommutator, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib,
    Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hi i).2.trans ?_)
  rw [← mul_assoc]
  gcongr
  exact hn i

/-- **Current and oscillator strength.** Each term pays only for
the profile relative to a constant chosen on its own support. The
assumption is on the Hamiltonian, even if its original terms break
the symmetry. -/
theorem mode_commutator_bounds
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hr : ∀ v, ‖q v - c v • 1‖ ≤ r v)
    (f : V → ℂ) (a z : ι → ℂ) :
    ‖Φ.hamiltonian * chargeMode q f - chargeMode q f * Φ.hamiltonian‖ ≤
      2 * ∑ i, modeCost (T i) r f (a i) * ‖Φ.term i - z i • 1‖ ∧
    ‖doubleCommutator Φ.hamiltonian (chargeMode q f)‖ ≤
      4 * ∑ i, (modeCost (T i) r f (a i)) ^ 2 * ‖Φ.term i - z i • 1‖ :=
  hq.mode_commutator_bounds_of_norm hc f a z fun _ ↦ norm_localMode_le hr _ _ _

/-- **Feynman bound** for the static variance of a complex mode in a
unique ground state. Multiplying by the gap avoids any division by zero. -/
theorem variance_chargeMode_le
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hr : ∀ v, ‖q v - c v • 1‖ ≤ r v)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (f : V → ℂ) (a z : ι → ℂ) :
    δ * vectorVariance Ω (chargeMode q f) ≤
      2 * ∑ i, (modeCost (T i) r f (a i)) ^ 2 * ‖Φ.term i - z i • 1‖ := by
  have he := (h.variance_le_of_normal hH hδ (hq.normal_chargeMode f) hΩ hline).trans
    (hq.mode_commutator_bounds hc hr f a z).2
  linarith

/-- At arbitrary ground rank a real mode controls the whole commutator
with the ground projection with the same constant. -/
theorem ground_chargeMode_le
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hr : ∀ v, ‖q v - c v • 1‖ ≤ r v)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (f : V → ℂ) (hf : star f = f) (a z : ι → ℂ) :
    let P := kernelProjection (Φ.hamiltonian - (E : ℂ) • 1)
    let A := chargeMode q f
    δ * ‖A * P - P * A‖ ^ 2 ≤
      2 * ∑ i, (modeCost (T i) r f (a i)) ^ 2 * ‖Φ.term i - z i • 1‖ := by
  have ha : (chargeMode q f).IsHermitian := by rw [IsHermitian, hq.conjTranspose_chargeMode, hf]
  have he := (h.norm_ground_transition_sq_le_doubleCommutator hH hδ ha).trans
    (hq.mode_commutator_bounds hc hr f a z).2
  dsimp only
  rw [norm_commutator_projection_eq_of_isHermitian (isStarProjection_kernelProjection _) ha]
  linarith

end IsOnSiteObservable

end ManyBody
