/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.IndependentBlocks
public import QICLean.Analysis.Real.TiltResponse
public import QICLean.ManyBody.Entropy.GibbsMarkov.MarginalExtension
import QICLean.Analysis.Exponential.Involution
import QICLean.ManyBody.Thermal.GeneralizedCovariance

/-!
# Projection Hamiltonians with uniform marginals

A projection with a scalar conditional mean on each side of a cut has
thermal information equal to a binary tilt. The rank fraction controls
the degeneracies and the width controls the tilt. No diagonality or
tensor factorization of the eigenspaces is required.
-/

@[expose] public section

open Matrix NormedSpace ManyBody.GlobalMarkov
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

section Projection

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℂ} {p : ℝ} (hP : P.IsHermitian) (hs : P * P = P)
    (ht : P.trace.re = Fintype.card n * p) (hp : p ∈ Set.Icc (0 : ℝ) 1)

omit [Nonempty n] in
/-- Shift and rescale a two-level Hamiltonian without changing the thermal state. -/
theorem gibbsState_reflection (β : ℝ) (P : Matrix n n ℂ) :
    gibbsState β (1 - (2 : ℝ) • P) = gibbsState (-(2 * β)) P := by
  rw [sub_eq_add_neg, add_comm, ← one_smul ℝ (1 : Matrix n n ℂ), gibbsState_add_smul_one]
  unfold gibbsState
  rw [smul_neg, smul_smul, neg_mul, neg_neg, neg_smul, neg_neg, mul_comm β]

include hP hs ht

omit [Nonempty n] in
/-- Partition function of a projection after tilting by `w`. -/
theorem trace_exp_smul_projection (w : ℝ) :
    (exp (w • P)).trace.re = Fintype.card n * Real.binaryPartition p w := by
  rw [hP.exp_smul_of_idempotent hs, trace_add, trace_smul, trace_one, Complex.add_re,
    Complex.natCast_re, Complex.smul_re, smul_eq_mul, ht, Real.binaryPartition]
  ring

include hp

/-- Thermal occupation of a projection as a binary tilt. -/
theorem trace_gibbsState_mul_projection (w : ℝ) :
    (gibbsState (-w) P * P).trace.re = Real.binaryTilt p w := by
  have hd : (Fintype.card n : ℝ) ≠ 0 := by positivity
  have hz := (Real.binaryPartition_pos hp w).ne'
  unfold Real.binaryTilt
  unfold gibbsState
  dsimp only
  rw [neg_neg, trace_exp_smul_projection hP hs ht, hP.exp_smul_of_idempotent hs,
    Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hs, trace_smul,
    trace_add, trace_smul, Complex.smul_re, Complex.add_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul, ht]
  field_simp
  ring

/-- Entropy deficit for a thermal projection of any rank. -/
theorem vonNeumannEntropy_gibbsState_projection (w : ℝ) :
    vonNeumannEntropy (gibbsState (-w) P) (gibbsState_isHermitian (-w) hP) =
      Real.log (Fintype.card n) - Real.binaryTiltInformation p w := by
  have hd : (Fintype.card n : ℝ) ≠ 0 := by positivity
  have hz := (Real.binaryPartition_pos hp w).ne'
  have he := trace_gibbsState_mul_projection hP hs ht hp w
  unfold Real.binaryTilt at he
  have h := freeEnergy_gibbsState_eq_neg_log (-w) hP
  rw [freeEnergy, he, neg_neg, trace_exp_smul_projection hP hs ht, Real.log_mul hd hz] at h
  rw [Real.binaryTiltInformation, mul_div_assoc]
  linarith only [h]

end Projection

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A : Finset V}
    {P : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {p : ℝ} (hP : P.IsHermitian) (hs : P * P = P) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ha : regionExpectation A P = p • (1 : Matrix (Config X) (Config X) ℂ))
    (hb : regionExpectation Aᶜ P = p • (1 : Matrix (Config X) (Config X) ℂ))

include ha in
omit [∀ v, Nonempty (X v)] in
/-- A scalar regional expectation determines the normalized full trace. -/
theorem trace_projection_of_flat :
    P.trace.re = Fintype.card (Config X) * p := by
  rw [← trace_regionExpectation (D := A), ha, trace_smul, trace_one, Complex.smul_re,
    Complex.natCast_re, smul_eq_mul, mul_comm]

include hP hs hp ha

omit [∀ v, Nonempty (X v)] in
/-- A flat conditional mean of the projection gives a flat thermal marginal. -/
theorem regionExpectation_gibbsState_projection (w : ℝ) :
    regionExpectation A (gibbsState (-w) P) =
      (Fintype.card (Config X) : ℝ)⁻¹ • (1 : Op) := by
  have h := trace_projection_of_flat ha
  have hz := (Real.binaryPartition_pos hp w).ne'
  unfold gibbsState
  dsimp only
  rw [neg_neg, trace_exp_smul_projection hP hs h, hP.exp_smul_of_idempotent hs,
    regionExpectation_real_smul, regionExpectation_add, regionExpectation_one,
    regionExpectation_real_smul, ha, smul_smul]
  have he : (1 : Op) + ((Real.exp w - 1) * p) • (1 : Op) = Real.binaryPartition p w • (1 : Op) := by
    rw [show Real.binaryPartition p w = 1 + (Real.exp w - 1) * p by
      unfold Real.binaryPartition
      ring, add_smul, one_smul]
  rw [he, smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ hz, mul_one]

include hb

/-- Thermal mutual information for a projection with both conditional means flat. -/
theorem stateMutualInformation_gibbsState_projection (w : ℝ) :
    stateMutualInformation (gibbsState (-w) P) (gibbsState_isHermitian (-w) hP) A Aᶜ =
      Real.binaryTiltInformation p w := by
  have h := trace_projection_of_flat ha
  have h0 := stateMutualInformation_gibbsState_zero (X := X)
    (show Disjoint A Aᶜ from disjoint_compl_right) 0
  have he : gibbsState (-(0 : ℝ)) P = gibbsState 0 (0 : Op) := by simp [gibbsState]
  have hi : stateMutualInformation (gibbsState (-(0 : ℝ)) P)
      (gibbsState_isHermitian _ hP) A Aᶜ = 0 := by
    simpa only [he] using h0
  have heq (D : Finset V) (hd : regionExpectation D P = p • (1 : Op)) :
      regionEntropyOf (gibbsState (-w) P) (gibbsState_isHermitian _ hP) D =
      regionEntropyOf (gibbsState (-(0 : ℝ)) P) (gibbsState_isHermitian _ hP) D := by
    apply vonNeumannEntropy_congr
    rw [← regionMatrix_regionExpectation D, regionExpectation_gibbsState_projection hP hs hp hd,
      ← regionMatrix_regionExpectation D (gibbsState (-(0 : ℝ)) P),
      regionExpectation_gibbsState_projection hP hs hp hd]
  rw [stateMutualInformation, Finset.union_compl, regionEntropyOf_univ,
    vonNeumannEntropy_gibbsState_projection hP hs h hp, Real.binaryTiltInformation_zero] at hi
  rw [stateMutualInformation, Finset.union_compl, regionEntropyOf_univ,
    vonNeumannEntropy_gibbsState_projection hP hs h hp, heq A ha, heq Aᶜ hb]
  linarith only [hi]

/-- Shift and rescale the projection to a norm-one involution. -/
theorem stateMutualInformation_gibbsState_reflection (β : ℝ) :
    stateMutualInformation (gibbsState β (1 - (2 : ℝ) • P))
      (gibbsState_isHermitian β (isHermitian_one.sub (hP.smul (IsSelfAdjoint.all (2 : ℝ)))))
      A Aᶜ = Real.binaryTiltInformation p (2 * β) := by
  simpa only [gibbsState_reflection] using
    stateMutualInformation_gibbsState_projection hP hs hp ha hb (2 * β)

end ManyBody
