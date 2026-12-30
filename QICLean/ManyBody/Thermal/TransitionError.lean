/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.MatrixEnergyEntropy
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import QICLean.Analysis.Exponential.Tangent
import QICLean.Entropy.Relative.LiebTraceExponential

/-!
# Error in thermal weights for a prescribed energy transfer

For a fixed energy transfer the two Boltzmann weights are intertwined up to
a scalar. For a general family of transitions the gap in the supporting
line estimate for energy–entropy balance controls the error in this relation
for the square roots of the weights. The converse estimate uses the residual
in the energy equation, measured against the two thermal weights.

The correlations are those of arXiv:2311.18706, (37), extended to rectangular
transitions. The two error bounds below follow from the scalar exponential.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace ManyBody

variable {α δ ι : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
  {H : Matrix α α ℂ} {K : Matrix δ δ ℂ}

/-- Error in the relative energy equation at dimensionless transfer `t`. -/
noncomputable def energyTransferResidual (β t : ℝ) (H : Matrix α α ℂ)
    (K : Matrix δ δ ℂ) (a : ι → Matrix δ α ℂ) (i : ι) : Matrix δ α ℂ :=
  β • (K * a i - a i * H) - t • a i

/-- Difference between the two square roots of the thermal weights acting
on a transition, after accounting for a dimensionless transfer `t`. -/
noncomputable def thermalAmplitudeDifference (β t : ℝ) (H : Matrix α α ℂ)
    (K : Matrix δ δ ℂ) (a : ι → Matrix δ α ℂ) (i : ι) : Matrix δ α ℂ :=
  a i * exp ((-β / 2) • H) - Real.exp (t / 2) • (exp ((-β / 2) • K) * a i)

/-- The residual columns are obtained by applying the shifted generator. -/
theorem thermalColumns_energyTransferResidual (β t : ℝ) (H : Matrix α α ℂ)
    (K : Matrix δ δ ℂ) (a : ι → Matrix δ α ℂ) :
    thermalColumns β K (energyTransferResidual β t H K a) =
      (β • transitionGenerator H K - t • 1) * thermalColumns β K a := by
  let S := exp ((-β / 2) • K)
  have hc : K * S = S * K := ((Commute.refl K).smul_right (-β / 2)).exp_right.eq
  ext p i
  rw [mul_apply']
  change vec (S * (β • (K * a i - a i * H) - t • a i)) p =
    ((β • transitionGenerator H K - t • 1) *ᵥ vec (S * a i)) p
  rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, transitionGenerator_mulVec,
    ← Matrix.mul_assoc K, hc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_sub, ← Matrix.mul_assoc S, ← Matrix.mul_assoc S, vec_sub, vec_smul, vec_smul]

/-- The analogous formula for the half exponential gives the columns
of the thermal amplitude difference with no additional weight. -/
theorem thermalColumns_thermalAmplitudeDifference (β t : ℝ) (H : Matrix α α ℂ)
    (K : Matrix δ δ ℂ) (a : ι → Matrix δ α ℂ) :
    thermalColumns 0 K (thermalAmplitudeDifference β t H K a) =
      (exp ((1 / 2 : ℝ) • β • transitionGenerator H K) -
        Real.exp (t / 2) • 1) * thermalColumns β K a := by
  have he : exp ((β / 2) • K) * exp ((-β / 2) • K) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl K).smul_left _).smul_right _),
      ← add_smul, show β / 2 + -β / 2 = 0 by ring, zero_smul, NormedSpace.exp_zero]
  ext p i
  rw [mul_apply']
  let b := exp ((-β / 2) • K) * a i
  change vec (exp ((-(0 : ℝ) / 2) • K) * thermalAmplitudeDifference β t H K a i) p =
    ((exp ((1 / 2 : ℝ) • β • transitionGenerator H K) -
      Real.exp (t / 2) • 1) *ᵥ vec b) p
  dsimp only [b, thermalAmplitudeDifference]
  rw [neg_zero, zero_div, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, vec_sub, vec_smul,
    sub_mulVec, smul_mulVec, one_mulVec, smul_smul, show 1 / 2 * β = β / 2 by ring,
    exp_transitionGenerator_mulVec, ← Matrix.mul_assoc, he, Matrix.one_mul, neg_div]

/-- Two-sided bounds for the matrix supporting line of the energy–entropy
inequality, using unnormalized Gibbs weights. The lower bound is the Gram
matrix of the amplitude differences. The upper bound is quadratic in the
energy residuals, with both thermal weights retained. -/
theorem energyChange_tangent_bounds (β t : ℝ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (a : ι → Matrix δ α ℂ) :
    let ρ := exp (-β • H)
    let σ := exp (-β • K)
    let U := thermalAmplitudeDifference β t H K a
    let W := energyTransferResidual β t H K a
    β • energyChange ρ H K a - (1 + t) • forwardCorrelation ρ a +
        Real.exp t • backwardCorrelation σ a ∈
      Set.Icc (forwardCorrelation 1 U)
        ((1 / 3 : ℝ) • forwardCorrelation ρ W +
          (Real.exp t / 6) • backwardCorrelation σ W) := by
  let L := transitionGenerator H K
  let V := thermalColumns β K a
  let U := thermalAmplitudeDifference β t H K a
  let W := energyTransferResidual β t H K a
  have hL : (β • L).IsHermitian :=
    (transitionGenerator_isHermitian hH hK).smul (IsSelfAdjoint.all β)
  obtain ⟨hA, hB, hC⟩ := thermalColumns_gram β H hK a
  obtain ⟨hR, hS, _⟩ := thermalColumns_gram β H hK W
  have hU := (thermalColumns_gram 0 H hK U).1
  rw [neg_zero, zero_smul, NormedSpace.exp_zero, zero_smul, NormedSpace.exp_zero,
    Matrix.mul_one] at hU
  have h := hL.exp_tangent_error_gram_bounds t V
  dsimp only [V, L] at h
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    ← thermalColumns_energyTransferResidual, ← thermalColumns_thermalAmplitudeDifference] at h
  rw [← hC, ← hA, ← hB, ← hU, ← hR, ← hS] at h
  exact h


end ManyBody
