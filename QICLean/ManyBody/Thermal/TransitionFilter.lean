/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.TransitionEquality
public import QICLean.Analysis.Exponential.Phase
public import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import QICLean.Analysis.Exponential.KroneckerExponential
import QICLean.Analysis.Real.ExponentialPhase
import QICLean.Analysis.TraceNorm.JordanSupport
import QICLean.Entropy.Relative.LiebTraceExponential

/-!
# Resolving the energy transfer of thermal transitions

The error in a comparison of Gibbs weights bounds the contribution from
each part of the transfer spectrum. The bounds hold simultaneously for
all linear combinations of transitions, even between systems of different
dimensions. The only energy variable is the dimensionless difference
between target and source energies.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open Matrix NormedSpace ManyBody.GlobalMarkov

namespace ManyBody

variable {α δ ι : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
  {H : Matrix α α ℂ} {K : Matrix δ δ ℂ}

/-- Multiply the component with energy transfer `v` by `f (β * v)`.
The matrix acts on the vectorization in column order. -/
noncomputable def filterTransition (β : ℝ) (H : Matrix α α ℂ) (K : Matrix δ δ ℂ)
    (f : ℂ → ℂ) (a : ι → Matrix δ α ℂ) (i : ι) : Matrix δ α ℂ :=
  Matrix.of fun p q ↦ (cfc f (β • transitionGenerator H K) *ᵥ vec (a i)) (q, p)

/-- The defining formula for the vectorization of a filtered transition. -/
theorem vec_filterTransition (β : ℝ) (H : Matrix α α ℂ) (K : Matrix δ δ ℂ)
    (f : ℂ → ℂ) (a : ι → Matrix δ α ℂ) (i : ι) :
    vec (filterTransition β H K f a i) = cfc f (β • transitionGenerator H K) *ᵥ vec (a i) :=
  rfl

/-- Filtering the transition before or after multiplying by the square root
of the target Boltzmann weight gives the same thermal column. -/
theorem thermalColumns_filterTransition (β : ℝ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (f : ℂ → ℂ) (a : ι → Matrix δ α ℂ) :
    thermalColumns β K (filterTransition β H K f a) =
      cfc f (β • transitionGenerator H K) * thermalColumns β K a := by
  let S := exp ((-β / 2) • K)
  let T := (1 : Matrix α α ℂ) ⊗ₖ S
  let X := β • transitionGenerator H K
  have hh : X.IsHermitian := (transitionGenerator_isHermitian hH hK).smul (IsSelfAdjoint.all β)
  have hc : Commute X T := by
    have hk : K * S = S * K := ((Commute.refl K).smul_right (-β / 2)).exp_right.eq
    apply Commute.smul_left
    change transitionGenerator H K * T = T * transitionGenerator H K
    simp only [transitionGenerator, T, Matrix.sub_mul, Matrix.mul_sub, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, hk]
  have he := hc.cfc (by rw [Matrix.star_eq_conjTranspose, hh.eq]; exact hc) f
  have ht (b : Matrix δ α ℂ) : vec (S * b) = T *ᵥ vec b := by
    rw [show T = (1 : Matrix α α ℂ) ⊗ₖ S from rfl, kronecker_mulVec_vec,
      transpose_one, Matrix.mul_one]
  ext p i
  rw [mul_apply']
  change vec (S * filterTransition β H K f a i) p = (cfc f X *ᵥ vec (S * a i)) p
  rw [ht, ht, vec_filterTransition, mulVec_mulVec, mulVec_mulVec, he.eq]

/-- The gap in the supporting line for the separately normalized Gibbs
states at dimensionless energy transfer `t`. -/
noncomputable def gibbsTransitionDeficit (β t : ℝ) (H : Matrix α α ℂ) (K : Matrix δ δ ℂ)
    (a : ι → Matrix δ α ℂ) : Matrix ι ι ℂ :=
  β • energyChange (gibbsState β H) H K a -
    (1 + t) • forwardCorrelation (gibbsState β H) a +
    (Real.exp t * (gibbsPartition β K / gibbsPartition β H)) •
      backwardCorrelation (gibbsState β K) a

variable [Nonempty δ]

/-- With the ratio of partition functions on the backward correlation,
all three Gram representations have the same normalizing factor. -/
theorem thermalColumns_gibbs_gram (β : ℝ) (H : Matrix α α ℂ) (hK : K.IsHermitian)
    (a : ι → Matrix δ α ℂ) :
    let V := thermalColumns β K a
    let L := transitionGenerator H K
    let Δ := exp (β • L)
    let z := (gibbsPartition β H)⁻¹
    forwardCorrelation (gibbsState β H) a = z • (Vᴴ * Δ * V) ∧
      (gibbsPartition β K / gibbsPartition β H) • backwardCorrelation (gibbsState β K) a =
        z • (Vᴴ * V) ∧
      energyChange (gibbsState β H) H K a = z • (Vᴴ * (Δ * L) * V) := by
  have hh : gibbsState β H = (gibbsPartition β H)⁻¹ • exp (-β • H) := rfl
  have hk : gibbsState β K = (gibbsPartition β K)⁻¹ • exp (-β • K) := rfl
  have hr : gibbsPartition β K / gibbsPartition β H * (gibbsPartition β K)⁻¹ =
      (gibbsPartition β H)⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (gibbsPartition_pos β hK).ne', one_mul]
  obtain ⟨ha, hb, hc⟩ := thermalColumns_gram β H hK a
  dsimp only
  rw [hh, hk, forwardCorrelation_smul, backwardCorrelation_smul, energyChange_smul, ha, hb, hc,
    smul_smul, hr]
  exact ⟨rfl, rfl, rfl⟩

/-- The deficit is the compression of the exponential tangent error of
the relative generator to the thermal columns. -/
theorem gibbsTransitionDeficit_eq_gram (β t : ℝ) (H : Matrix α α ℂ) (hK : K.IsHermitian)
    (a : ι → Matrix δ α ℂ) :
    let V := thermalColumns β K a
    let X := β • transitionGenerator H K
    gibbsTransitionDeficit β t H K a =
      (gibbsPartition β H)⁻¹ • (Vᴴ * (exp X * X - (1 + t) • exp X + Real.exp t • 1) * V) := by
  obtain ⟨ha, hb, hc⟩ := thermalColumns_gibbs_gram β H hK a
  dsimp only
  rw [gibbsTransitionDeficit, mul_smul, ha, hb, hc, smul_comm β, smul_comm (1 + t),
    smul_comm (Real.exp t), ← smul_sub, ← smul_add]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]


variable [Nonempty α]

/-- A scalar inequality on the energy differences of the two systems
bounds the corresponding linear combination of filtered correlations.
No sign condition is required on the coefficients. -/
theorem weighted_filter_le_gibbsTransitionDeficit (β t : ℝ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ)
    (f : ℂ → ℂ) (p q d : ℝ)
    (hf : ∀ x ∈ spectrum ℝ (β • transitionGenerator H K),
      ‖f x‖ ^ 2 * (p * Real.exp x + q * Real.exp t) ≤
        d * (Real.exp x * x - (1 + t) * Real.exp x + Real.exp t)) :
    let b := filterTransition β H K f a
    let c := Real.exp t * (gibbsPartition β K / gibbsPartition β H)
    p • forwardCorrelation (gibbsState β H) b +
      q • (c • backwardCorrelation (gibbsState β K) b) ≤ d • gibbsTransitionDeficit β t H K a := by
  let V := thermalColumns β K a
  let X := β • transitionGenerator H K
  let z := (gibbsPartition β H)⁻¹
  have hh : X.IsHermitian := (transitionGenerator_isHermitian hH hK).smul (IsSelfAdjoint.all β)
  have hm {B C : Matrix (α × δ) (α × δ) ℂ} (h : B ≤ C) :
      z • (Vᴴ * B * V) ≤ z • (Vᴴ * C * V) := by
    rw [Matrix.le_iff, ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact ((Matrix.le_iff.mp h).conjTranspose_mul_mul_same V).smul
      (inv_nonneg.mpr (gibbsPartition_pos β hH).le)
  have hp := hm (hh.weighted_cfc_le_exp_tangent_error t f p q d hf)
  obtain ⟨ha, hb, _⟩ := thermalColumns_gibbs_gram β H hK (filterTransition β H K f a)
  dsimp only
  rw [ha, mul_smul (Real.exp t), hb, thermalColumns_filterTransition β hH hK,
    gibbsTransitionDeficit_eq_gram β t H hK, smul_comm (Real.exp t) z, smul_comm p z,
    smul_comm q z, ← smul_add, smul_comm d z]
  simpa only [X, V, z, conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] using hp

/-- Every filter bounded by `M` and dominated by `L` times the distance
to `t` on the transfer spectrum has its forward correlation and its
backward correlation weighted by `c` controlled by the same deficit. -/
theorem gibbsTransitionDeficit_filter_bounds (β t : ℝ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ)
    (f : ℂ → ℂ) {L M : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ spectrum ℝ (β • transitionGenerator H K),
      ‖f x‖ ≤ L * |x - t| ∧ ‖f x‖ ≤ M) :
    let b := filterTransition β H K f a
    let D := gibbsTransitionDeficit β t H K a
    let c := Real.exp t * (gibbsPartition β K / gibbsPartition β H)
    forwardCorrelation (gibbsState β H) b ≤ (2 * L ^ 2 + L * M) • D ∧
    c • backwardCorrelation (gibbsState β K) b ≤ (2 * L ^ 2 + 2 * L * M + M ^ 2) • D := by
  have hh (x : ℝ) (hx : x ∈ spectrum ℝ (β • transitionGenerator H K)) :=
    Real.sq_le_exp_tangent_error_of_le hL (norm_nonneg _) (hf x hx).1 (hf x hx).2
  constructor
  · have h := weighted_filter_le_gibbsTransitionDeficit β t hH hK a f 1 0 (2 * L ^ 2 + L * M)
      (fun x hx ↦ by simpa only [one_mul, zero_mul, add_zero] using (hh x hx).1)
    simpa only [one_smul, zero_smul, add_zero] using h
  · have h := weighted_filter_le_gibbsTransitionDeficit β t hH hK a f 0 1
      (2 * L ^ 2 + 2 * L * M + M ^ 2)
      (fun x hx ↦ by simpa only [one_mul, zero_mul, zero_add] using (hh x hx).2)
    simpa only [one_smul, zero_smul, zero_add] using h

omit [Nonempty α] [Nonempty δ] in
/-- The unitary path of the dimensionless generator acts by ordinary
time evolution in the target space and reversed evolution in the source.
The physical time in both cases is `u * β`. -/
theorem hermitianUnitaryPath_transitionGenerator_mulVec (β u : ℝ)
    (H : Matrix α α ℂ) (K : Matrix δ δ ℂ) (a : Matrix δ α ℂ) :
    hermitianUnitaryPath (β • transitionGenerator H K) u *ᵥ vec a =
      vec (hermitianUnitaryPath K (u * β) * a * hermitianUnitaryPath H (-(u * β))) := by
  have he (X : Matrix (α × δ) (α × δ) ℂ) :
      u • (Complex.I • (β • X)) = (((u * β : ℝ) : ℂ) * Complex.I) • X := by
    rw [smul_comm Complex.I β, smul_smul, mul_smul _ Complex.I, Complex.coe_smul]
  rw [hermitianUnitaryPath, he, complex_exp_transitionGenerator_mulVec,
    hermitianUnitaryPath, hermitianUnitaryPath, mul_smul, Complex.coe_smul, neg_smul, neg_smul,
    mul_smul _ Complex.I, Complex.coe_smul]

omit [Nonempty α] [Nonempty δ] in
/-- Filtering by the difference of two phases gives the exact difference
between real-time evolution and a single reference frequency. -/
theorem filterTransition_phase (β t u : ℝ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (a : ι → Matrix δ α ℂ) :
    filterTransition β H K
        (fun z : ℂ ↦ Complex.exp (u * Complex.I * z) - Complex.exp (u * Complex.I * t)) a =
      fun i ↦ hermitianUnitaryPath K (u * β) * a i * hermitianUnitaryPath H (-(u * β)) -
        Complex.exp (u * Complex.I * t) • a i := by
  have hh := (transitionGenerator_isHermitian hH hK).smul (IsSelfAdjoint.all β)
  funext i
  apply vec_inj.mp
  rw [vec_filterTransition, hh.cfc_exp_mul_I_sub, sub_mulVec, smul_mulVec, one_mulVec,
    hermitianUnitaryPath_transitionGenerator_mulVec, vec_sub, vec_smul]

/-- At physical time `u * β` the two weighted mean square errors of
single-frequency evolution are bounded by the same thermal deficit. -/
theorem gibbsTransitionDeficit_evolution_bounds (β t u : ℝ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ) :
    let b := fun i ↦ hermitianUnitaryPath K (u * β) * a i * hermitianUnitaryPath H (-(u * β)) -
      Complex.exp (u * Complex.I * t) • a i
    let D := gibbsTransitionDeficit β t H K a
    let c := Real.exp t * (gibbsPartition β K / gibbsPartition β H)
    forwardCorrelation (gibbsState β H) b ≤ (2 * u ^ 2 + 2 * |u|) • D ∧
    c • backwardCorrelation (gibbsState β K) b ≤ (2 * u ^ 2 + 4 * |u| + 4) • D := by
  have h := gibbsTransitionDeficit_filter_bounds β t hH hK a
    (fun z : ℂ ↦ Complex.exp (u * Complex.I * z) - Complex.exp (u * Complex.I * t))
    (abs_nonneg u) (fun x _ ↦ Real.norm_exp_mul_I_sub_le u x t)
  dsimp only at h
  rw [filterTransition_phase β t u hH hK, sq_abs, show 2 * |u| * 2 = 4 * |u| by ring,
    mul_comm |u| 2, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  exact h


variable [Fintype ι] {P : Matrix ι ι ℂ}

omit [Nonempty α] [Nonempty δ] in
/-- Under the mean energy condition the tested deficit is bounded by the
error in the comparison of the two correlations alone. -/
theorem trace_mul_gibbsTransitionDeficit_le (β t : ℝ) (H : Matrix α α ℂ) (K : Matrix δ δ ℂ)
    (a : ι → Matrix δ α ℂ)
    (hC : β * (P * energyChange (gibbsState β H) H K a).trace.re ≤
      t * (P * forwardCorrelation (gibbsState β H) a).trace.re) :
    (P * gibbsTransitionDeficit β t H K a).trace.re ≤
      Real.exp t * (gibbsPartition β K / gibbsPartition β H) *
        (P * backwardCorrelation (gibbsState β K) a).trace.re -
          (P * forwardCorrelation (gibbsState β H) a).trace.re := by
  simp only [gibbsTransitionDeficit, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, trace_add,
    trace_sub, trace_smul, Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  linarith only [hC]

/-- Near equality in the thermal comparison implies approximate evolution
with a single phase in mean square, averaged with the positive test. -/
theorem trace_mul_gibbs_evolution_error_le (β t u : ℝ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (a : ι → Matrix δ α ℂ) (hP : P.PosSemidef)
    (hC : β * (P * energyChange (gibbsState β H) H K a).trace.re ≤
      t * (P * forwardCorrelation (gibbsState β H) a).trace.re) :
    let b := fun i ↦ hermitianUnitaryPath K (u * β) * a i * hermitianUnitaryPath H (-(u * β)) -
      Complex.exp (u * Complex.I * t) • a i
    let c := Real.exp t * (gibbsPartition β K / gibbsPartition β H)
    let ε := c * (P * backwardCorrelation (gibbsState β K) a).trace.re -
      (P * forwardCorrelation (gibbsState β H) a).trace.re
    (P * forwardCorrelation (gibbsState β H) b).trace.re ≤ (2 * u ^ 2 + 2 * |u|) * ε ∧
      c * (P * backwardCorrelation (gibbsState β K) b).trace.re ≤
        (2 * u ^ 2 + 4 * |u| + 4) * ε := by
  obtain ⟨hl, hr⟩ := gibbsTransitionDeficit_evolution_bounds β t u hH hK a
  have h1 := hP.re_trace_mul_le_re_trace_mul hl
  have h2 := hP.re_trace_mul_le_re_trace_mul hr
  simp only [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul] at h1 h2
  have he := trace_mul_gibbsTransitionDeficit_le β t H K a hC
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left he (by positivity)),
    h2.trans (mul_le_mul_of_nonneg_left he (by positivity))⟩


end ManyBody
