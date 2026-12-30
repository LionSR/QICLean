/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.EnergyEntropyVariational
public import QICLean.ManyBody.Thermal.MatrixEnergyEntropy
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Entropy.Relative.LiebTraceExponential

/-!
# Energy–entropy balance between normalized Gibbs states

For rectangular transitions the two equilibrium states may have different
partition functions. Normalizing them separately adds the logarithm of
the ratio of partition functions to the energy–entropy inequality. This
is a finite-dimensional consequence of the matrix bound in
arXiv:2311.18706, Theorem 3.4, applied with a common normalization.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix NormedSpace ManyBody.GlobalMarkov

namespace ManyBody

variable {α δ ι : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
  [Fintype ι] [DecidableEq ι] {H : Matrix α α ℂ} {K : Matrix δ δ ℂ}

/-- The partition function of a finite Hamiltonian at inverse temperature `β`. -/
noncomputable def gibbsPartition (β : ℝ) (H : Matrix α α ℂ) : ℝ :=
  (exp (-β • H)).trace.re

/-- On a nonempty space the partition function is strictly positive. -/
theorem gibbsPartition_pos [Nonempty α] (β : ℝ) (hH : H.IsHermitian) :
    0 < gibbsPartition β H :=
  (Complex.pos_iff.mp (hH.smul (IsSelfAdjoint.all (-β))).posDef_exp.trace_pos).1

variable [Nonempty α] [Nonempty δ]

/-- Matrix energy–entropy balance with a separate Gibbs normalization in
each of the two systems. The correction is the log partition function of
the target minus that of the source. -/
theorem energyEntropyBound_between_gibbsStates (β : ℝ) (hH : H.IsHermitian)
    (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ) :
    let A := forwardCorrelation (gibbsState β H) a
    let B := backwardCorrelation (gibbsState β K) a
    let C := energyChange (gibbsState β H) H K a
    EnergyEntropyBound 1 A B
      (β • C + Real.log (gibbsPartition β K / gibbsPartition β H) • A) := by
  let c := gibbsPartition β K / gibbsPartition β H
  have hh := gibbsPartition_pos β hH
  have hk := gibbsPartition_pos β hK
  have hc : 0 < c := div_pos hk hh
  have h := (energyEntropyBound_smul_exp β hH hK a (inv_nonneg.mpr hh.le)).smul_right
    (inv_pos.mpr hc)
  have he : c⁻¹ * (gibbsPartition β H)⁻¹ = (gibbsPartition β K)⁻¹ := by
    dsimp only [c]
    rw [← mul_inv, div_mul_cancel₀ _ hh.ne']
  have hb : c⁻¹ • backwardCorrelation ((gibbsPartition β H)⁻¹ • exp (-β • K)) a =
      backwardCorrelation (gibbsState β K) a := by
    ext i j
    rw [Matrix.smul_apply, backwardCorrelation, backwardCorrelation, of_apply, of_apply,
      Matrix.smul_mul, trace_smul, smul_smul, he]
    change _ = ((gibbsPartition β K)⁻¹ • exp (-β • K) * (a j * (a i)ᴴ)).trace
    rw [Matrix.smul_mul, trace_smul]
  rw [hb, Real.log_inv, neg_smul (Real.log c), sub_neg_eq_add] at h
  exact h

/-- A family of transitions gives a lower bound on the log partition
ratio through its two correlation matrices and its mean energy change. -/
theorem quantumRelativeEntropy_le_log_gibbsPartition_ratio (β : ℝ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ) :
    let A := forwardCorrelation (gibbsState β H) a
    let B := backwardCorrelation (gibbsState β K) a
    let C := energyChange (gibbsState β H) H K a
    quantumRelativeEntropy A B - β * C.trace.re ≤
      Real.log (gibbsPartition β K / gibbsPartition β H) * A.trace.re := by
  have h := (energyEntropyBound_between_gibbsStates β hH hK a).quantumRelativeEntropy_le
  rw [one_mul, trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re,
    Complex.smul_re, smul_eq_mul, smul_eq_mul] at h
  exact sub_le_iff_le_add'.mpr h

omit [DecidableEq ι] in
/-- A comparison of thermal weights in two separately normalized systems,
tested by a positive matrix on the index space of the observables. -/
theorem trace_mul_le_gibbsPartition_ratio (β : ℝ) (hH : H.IsHermitian)
    (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ) {P : Matrix ι ι ℂ} (hP : P.PosSemidef)
    {t : ℝ} (hC : β * (P * energyChange (gibbsState β H) H K a).trace.re ≤
      t * (P * forwardCorrelation (gibbsState β H) a).trace.re) :
    (P * forwardCorrelation (gibbsState β H) a).trace.re ≤
      Real.exp t * (gibbsPartition β K / gibbsPartition β H) *
        (P * backwardCorrelation (gibbsState β K) a).trace.re := by
  classical
  have hc := div_pos (gibbsPartition_pos β hK) (gibbsPartition_pos β hH)
  rw [← Real.exp_log hc, ← Real.exp_add]
  apply (energyEntropyBound_between_gibbsStates β hH hK a).trace_mul_le_exp_mul hP
  rw [one_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul,
    trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul,
    add_mul]
  exact add_le_add hC le_rfl


omit [Nonempty α] [Nonempty δ] in
/-- An operator with fixed energy transfer intertwines the Boltzmann
weights up to the Boltzmann factor of the transferred energy. -/
theorem mul_exp_of_energy_transfer (β : ℝ) {a : Matrix δ α ℂ} {u : ℝ}
    (h : K * a - a * H = u • a) :
    a * exp (-β • H) = Real.exp (β * u) • (exp (-β • K) * a) := by
  have hh : (β • transitionGenerator H K) *ᵥ vec a = ((β * u : ℝ) : ℂ) • vec a := by
    rw [smul_mulVec, transitionGenerator_mulVec, h, vec_smul, smul_smul, Complex.coe_smul]
  have he := SpectralFilter.exp_mulVec_of_mulVec_eq_smul _ hh
  rw [exp_transitionGenerator_mulVec, ← Complex.ofReal_exp, Complex.coe_smul,
    ← vec_smul, vec_inj] at he
  have hi : exp (-β • K) * exp (β • K) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl K).smul_left _).smul_right _),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have he' := congrArg (exp (-β • K) * ·) he
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.one_mul, Matrix.mul_smul] at he'

omit [Fintype ι] [DecidableEq ι] in
/-- For a fixed energy transfer the comparison is an identity of matrices.
The observable family may be linearly dependent. -/
theorem forwardCorrelation_eq_of_energy_transfer (β : ℝ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ)
    {u : ℝ} (ha : ∀ i, K * a i - a i * H = u • a i) :
    forwardCorrelation (gibbsState β H) a =
      (Real.exp (β * u) * (gibbsPartition β K / gibbsPartition β H)) •
        backwardCorrelation (gibbsState β K) a := by
  have hc : (gibbsPartition β H)⁻¹ * Real.exp (β * u) =
      Real.exp (β * u) * (gibbsPartition β K / gibbsPartition β H) *
        (gibbsPartition β K)⁻¹ := by
    have hh := (gibbsPartition_pos β hH).ne'
    have hk := (gibbsPartition_pos β hK).ne'
    field_simp
  ext i j
  rw [forwardCorrelation, Matrix.smul_apply, backwardCorrelation, of_apply, of_apply]
  change ((gibbsPartition β H)⁻¹ • exp (-β • H) * ((a i)ᴴ * a j)).trace =
    _ • ((gibbsPartition β K)⁻¹ • exp (-β • K) * (a j * (a i)ᴴ)).trace
  rw [Matrix.smul_mul, trace_smul, Matrix.smul_mul, trace_smul,
    Matrix.trace_mul_comm (exp (-β • H)), Matrix.mul_assoc (a i)ᴴ,
    mul_exp_of_energy_transfer β (ha j), Matrix.mul_smul, trace_smul,
    Matrix.trace_mul_comm (a i)ᴴ, Matrix.mul_assoc (exp (-β • K)), smul_smul, smul_smul, hc]


end ManyBody
