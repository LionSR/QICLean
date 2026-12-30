/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.TransitionError
public import QICLean.ManyBody.Thermal.TransitionPartition
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.JordanSupport
import QICLean.Analysis.Exponential.Intertwining
import QICLean.Entropy.Relative.LiebTraceExponential

/-!
# Equality in the thermal comparison for transitions

In the comparison of separately normalized Gibbs states the energy bound
implies a bound on the ratio of correlations. Equality forces the energy
transfer equation on the combinations selected by the positive test. Its
kernel is allowed to be nontrivial. The assertions use the dimensionless
energy transfer so they include zero inverse temperature.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix NormedSpace ManyBody.GlobalMarkov

namespace ManyBody

variable {α δ ι : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
  {H : Matrix α α ℂ} {K : Matrix δ δ ℂ}

/-- For each transition, equality of the two thermal amplitudes is
equivalent to the energy equation with the proposed transfer. -/
theorem thermalAmplitudeDifference_eq_zero_iff (β t : ℝ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (a : ι → Matrix δ α ℂ) (i : ι) :
    thermalAmplitudeDifference β t H K a i = 0 ↔ energyTransferResidual β t H K a i = 0 := by
  have hh := hH.smul (IsSelfAdjoint.all (-β / 2))
  have hk := hK.smul (IsSelfAdjoint.all (-β / 2))
  rw [thermalAmplitudeDifference, sub_eq_zero, eq_comm,
    hk.smul_exp_mul_eq_mul_exp_iff hh (a i) (t / 2), Matrix.smul_mul, Matrix.mul_smul,
    energyTransferResidual, sub_eq_zero, smul_sub]
  constructor
  · intro h
    have h' := congrArg (fun M ↦ (2 : ℝ) • M) h
    rw [smul_add, smul_smul, smul_smul, smul_smul, show 2 * (t / 2) = t by ring,
      show 2 * (-β / 2) = -β by ring, neg_smul, neg_smul] at h'
    linear_combination (norm := module) -h'
  · intro h
    have h' := congrArg (fun M ↦ (1 / 2 : ℝ) • M) h
    rw [smul_sub, smul_smul, smul_smul, smul_smul, show 1 / 2 * t = t / 2 by ring,
      show 1 / 2 * β = β / 2 by ring] at h'
    rw [neg_div, neg_smul, neg_smul]
    linear_combination (norm := module) -h'

/-- With separate Gibbs normalizations the ratio of partition functions
multiplies the backward terms in both inequalities. -/
theorem energyChange_gibbs_tangent_bounds [Nonempty α] [Nonempty δ] (β t : ℝ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ) :
    let ρ := gibbsState β H
    let σ := gibbsState β K
    let c := Real.exp t * (gibbsPartition β K / gibbsPartition β H)
    let U := thermalAmplitudeDifference β t H K a
    let W := energyTransferResidual β t H K a
    β • energyChange ρ H K a - (1 + t) • forwardCorrelation ρ a +
        c • backwardCorrelation σ a ∈
      Set.Icc ((gibbsPartition β H)⁻¹ • forwardCorrelation 1 U)
        ((1 / 3 : ℝ) • forwardCorrelation ρ W + (c / 6) • backwardCorrelation σ W) := by
  let z := (gibbsPartition β H)⁻¹
  have hz : 0 ≤ z := inv_nonneg.mpr (gibbsPartition_pos β hH).le
  have hk := (gibbsPartition_pos β hK).ne'
  let r := gibbsPartition β K / gibbsPartition β H
  have hr : r * (gibbsPartition β K)⁻¹ = z := by
    dsimp only [r, z]
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hk, one_mul]
  have hb (b : ι → Matrix δ α ℂ) :
      r • backwardCorrelation (gibbsState β K) b =
      z • backwardCorrelation (exp (-β • K)) b := by
    change r • backwardCorrelation ((gibbsPartition β K)⁻¹ • exp (-β • K)) b = _
    rw [backwardCorrelation_smul, smul_smul, hr]
  have hs : gibbsState β H = z • exp (-β • H) := rfl
  have h := energyChange_tangent_bounds β t hH hK a
  dsimp only
  rw [hs, energyChange_smul, forwardCorrelation_smul, forwardCorrelation_smul,
    show Real.exp t * r / 6 = Real.exp t / 6 * r by ring, mul_smul, mul_smul,
    hb, hb, smul_comm β z, smul_comm (1 + t) z, smul_comm (Real.exp t) z,
    smul_comm (1 / 3 : ℝ) z, smul_comm (Real.exp t / 6) z, ← smul_sub, ← smul_add, ← smul_add]
  have hm {A B : Matrix ι ι ℂ} (h : A ≤ B) : z • A ≤ z • B := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp h).smul hz
  exact ⟨hm h.1, hm h.2⟩


variable [Fintype ι] {κ : Type*}

/-- Linear combinations of a family of transitions, one for each column of
the coefficient matrix. -/
noncomputable def transitionCombination (a : ι → Matrix δ α ℂ) (P : Matrix ι κ ℂ)
    (i : κ) : Matrix δ α ℂ :=
  ∑ j, P j i • a j

omit [DecidableEq α] [DecidableEq δ] in
/-- Right multiplication acts on the unstarred transition in the forward
correlation. -/
theorem forwardCorrelation_mul_apply (ρ : Matrix α α ℂ) (a : ι → Matrix δ α ℂ)
    (P : Matrix ι κ ℂ) (i : ι) (j : κ) :
    (forwardCorrelation ρ a * P) i j =
      (ρ * ((a i)ᴴ * transitionCombination a P j)).trace := by
  simp only [Matrix.mul_apply, forwardCorrelation, of_apply, transitionCombination,
    Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, mul_comm (P _ _)]

omit [DecidableEq α] [DecidableEq δ] in
/-- Right multiplication acts on the unstarred transition in the backward
correlation. -/
theorem backwardCorrelation_mul_apply (σ : Matrix δ δ ℂ) (a : ι → Matrix δ α ℂ)
    (P : Matrix ι κ ℂ) (i : ι) (j : κ) :
    (backwardCorrelation σ a * P) i j =
      (σ * (transitionCombination a P j * (a i)ᴴ)).trace := by
  simp only [Matrix.mul_apply, backwardCorrelation, of_apply, transitionCombination,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul, mul_comm (P _ _)]

omit [DecidableEq α] [DecidableEq δ] in
/-- The same rule holds with the energy difference inserted. -/
theorem energyChange_mul_apply (ρ H : Matrix α α ℂ) (K : Matrix δ δ ℂ) (a : ι → Matrix δ α ℂ)
    (P : Matrix ι κ ℂ) (i : ι) (j : κ) :
    (energyChange ρ H K a * P) i j =
      (ρ * ((a i)ᴴ *
        (K * transitionCombination a P j - transitionCombination a P j * H))).trace := by
  simp only [Matrix.mul_apply, energyChange, of_apply, transitionCombination, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_sub_distrib, ← smul_sub,
    trace_sum, trace_smul, smul_eq_mul, mul_comm (P _ _)]


/-- The two thermal amplitude differences combine linearly. -/
theorem transitionCombination_thermalAmplitudeDifference (β t : ℝ)
    (H : Matrix α α ℂ) (K : Matrix δ δ ℂ) (a : ι → Matrix δ α ℂ) (P : Matrix ι κ ℂ) :
    transitionCombination (thermalAmplitudeDifference β t H K a) P =
      thermalAmplitudeDifference β t H K (transitionCombination a P) := by
  funext i
  simp only [thermalAmplitudeDifference, transitionCombination, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul, smul_sub, smul_comm (P _ _) (Real.exp _),
    Finset.sum_sub_distrib, Finset.smul_sum]

omit [DecidableEq α] [DecidableEq δ] in
/-- The energy residual combines linearly. -/
theorem transitionCombination_energyTransferResidual (β t : ℝ)
    (H : Matrix α α ℂ) (K : Matrix δ δ ℂ) (a : ι → Matrix δ α ℂ) (P : Matrix ι κ ℂ) :
    transitionCombination (energyTransferResidual β t H K a) P =
      energyTransferResidual β t H K (transitionCombination a P) := by
  funext i
  simp only [energyTransferResidual, transitionCombination, Matrix.sum_mul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.mul_smul, smul_sub, smul_comm (P _ _) β, smul_comm (P _ _) t,
    Finset.sum_sub_distrib, Finset.smul_sum]

omit [DecidableEq δ] in
/-- A positive test of the Gram matrix vanishes exactly when all
transitions in the range of the test vanish. -/
theorem trace_mul_forwardCorrelation_one_nonpos_iff (a : ι → Matrix δ α ℂ)
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    (P * forwardCorrelation 1 a).trace.re ≤ 0 ↔ ∀ i, transitionCombination a P i = 0 := by
  classical
  let V := thermalColumns 0 (0 : Matrix δ δ ℂ) a
  have h := (thermalColumns_gram 0 (0 : Matrix α α ℂ)
    (Matrix.isHermitian_zero : (0 : Matrix δ δ ℂ).IsHermitian) a).1
  rw [neg_zero, zero_smul, NormedSpace.exp_zero, zero_smul, NormedSpace.exp_zero,
    Matrix.mul_one] at h
  have hV (p : α × δ) (i : ι) : (V * P) p i = transitionCombination a P i p.2 p.1 := by
    simp only [V, thermalColumns, Matrix.mul_apply, of_apply, neg_zero, zero_div, zero_smul,
      NormedSpace.exp_zero, Matrix.one_mul, transitionCombination, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (P _ _)]
    rfl
  rw [Matrix.trace_mul_comm, h]
  change (Vᴴ * V * P).trace.re ≤ 0 ↔ _
  have hp := posSemidef_conjTranspose_mul_self V
  constructor
  · intro hn i
    have hh := Complex.nonneg_iff.mp (hp.trace_mul_nonneg hP)
    have htr : (Vᴴ * V * P).trace = 0 := Complex.ext (le_antisymm hn hh.1) hh.2.symm
    have he := (conjTranspose_mul_self_mul_eq_zero V P).mp
      (hp.mul_eq_zero_of_trace_mul_eq_zero hP htr)
    ext j k
    rw [← hV (k, j) i, he, Matrix.zero_apply, Matrix.zero_apply]
  · intro h0
    have he : V * P = 0 := by
      ext p i
      rw [hV, h0, Matrix.zero_apply, Matrix.zero_apply]
    rw [Matrix.mul_assoc, he, Matrix.mul_zero, trace_zero, Complex.zero_re]


variable [Nonempty α] [Nonempty δ] {P : Matrix ι ι ℂ}

/-- For a positive test the error in the tangent inequality is nonpositive
precisely when the proposed dimensionless energy transfer holds on the
range of the test. The opposite inequality always holds. -/
theorem trace_mul_energyChange_tangent_nonpos_iff (β t : ℝ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ) (hP : P.PosSemidef) :
    let ρ := gibbsState β H
    let σ := gibbsState β K
    let c := Real.exp t * (gibbsPartition β K / gibbsPartition β H)
    β * (P * energyChange ρ H K a).trace.re - (1 + t) * (P * forwardCorrelation ρ a).trace.re +
        c * (P * backwardCorrelation σ a).trace.re ≤ 0 ↔
      ∀ i, energyTransferResidual β t H K (transitionCombination a P) i = 0 := by
  let ρ := gibbsState β H
  let σ := gibbsState β K
  let W := energyTransferResidual β t H K a
  obtain ⟨hl, hu⟩ := energyChange_gibbs_tangent_bounds β t hH hK a
  have he (X Y Z : Matrix ι ι ℂ) (c : ℝ) :
      (P * (β • X - (1 + t) • Y + c • Z)).trace.re =
        β * (P * X).trace.re - (1 + t) * (P * Y).trace.re + c * (P * Z).trace.re := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, trace_add, trace_sub, trace_smul,
      Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  dsimp only
  rw [← he]
  constructor
  · intro hn i
    have h := (hP.re_trace_mul_le_re_trace_mul hl).trans hn
    rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul] at h
    have h0 := (trace_mul_forwardCorrelation_one_nonpos_iff _ hP).mp
      (nonpos_of_mul_nonpos_right h (inv_pos.mpr (gibbsPartition_pos β hH)))
    rw [transitionCombination_thermalAmplitudeDifference] at h0
    exact (thermalAmplitudeDifference_eq_zero_iff β t hH hK _ i).mp (h0 i)
  · intro hw
    have h0 : ∀ i, transitionCombination W P i = 0 := by
      unfold W
      rw [transitionCombination_energyTransferResidual]
      exact hw
    have ha : forwardCorrelation ρ W * P = 0 := by
      ext i j
      rw [forwardCorrelation_mul_apply, h0, Matrix.mul_zero, Matrix.mul_zero, trace_zero,
        Matrix.zero_apply]
    have hb : backwardCorrelation σ W * P = 0 := by
      ext i j
      rw [backwardCorrelation_mul_apply, h0, Matrix.zero_mul, Matrix.mul_zero, trace_zero,
        Matrix.zero_apply]
    refine (hP.re_trace_mul_le_re_trace_mul hu).trans ?_
    rw [Matrix.trace_mul_comm, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, ha, hb,
      smul_zero, smul_zero, add_zero, trace_zero, Complex.zero_re]


omit [Nonempty α] [Nonempty δ] [DecidableEq α] [DecidableEq δ] in
/-- Each column satisfying the transfer equation makes the corresponding
columns of the energy and correlation matrices proportional. -/
theorem energyChange_mul_of_energyTransferResidual_eq_zero (β t : ℝ)
    (ρ H : Matrix α α ℂ) (K : Matrix δ δ ℂ) (a : ι → Matrix δ α ℂ)
    {Q : Matrix ι κ ℂ}
    (h : ∀ i, energyTransferResidual β t H K (transitionCombination a Q) i = 0) :
    β • (energyChange ρ H K a * Q) = t • (forwardCorrelation ρ a * Q) := by
  ext i j
  have he := h j
  rw [energyTransferResidual, sub_eq_zero] at he
  rw [Matrix.smul_apply, Matrix.smul_apply, energyChange_mul_apply, forwardCorrelation_mul_apply,
    ← trace_smul, ← trace_smul, ← Matrix.mul_smul,
    ← Matrix.mul_smul, he, Matrix.mul_smul, Matrix.mul_smul]

/-- Equality in the Gibbs weight comparison at a bound on the mean energy
transfer. For a singular test, only combinations in its range are constrained.
At zero inverse temperature and zero proposed transfer the energy equation
is automatic. -/
theorem trace_mul_eq_gibbsPartition_ratio_iff (β t : ℝ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (a : ι → Matrix δ α ℂ) (hP : P.PosSemidef)
    (hC : β * (P * energyChange (gibbsState β H) H K a).trace.re ≤
      t * (P * forwardCorrelation (gibbsState β H) a).trace.re) :
    (P * forwardCorrelation (gibbsState β H) a).trace.re =
      Real.exp t * (gibbsPartition β K / gibbsPartition β H) *
        (P * backwardCorrelation (gibbsState β K) a).trace.re ↔
    ∀ i, energyTransferResidual β t H K (transitionCombination a P) i = 0 := by
  have h := trace_mul_energyChange_tangent_nonpos_iff β t hH hK a hP
  dsimp only at h
  constructor
  · intro he
    apply h.mp
    rw [← he, add_mul, one_mul]
    linarith only [hC]
  · intro hw
    have hc := congrArg (fun M : Matrix ι ι ℂ ↦ M.trace.re)
      (energyChange_mul_of_energyTransferResidual_eq_zero β t (gibbsState β H) H K a hw)
    simp only [trace_smul, Complex.smul_re, smul_eq_mul] at hc
    rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm (forwardCorrelation _ _)] at hc
    refine le_antisymm (trace_mul_le_gibbsPartition_ratio β hH hK a hP hC) ?_
    have hl := h.mpr hw
    rw [hc, add_mul, one_mul] at hl
    linarith only [hl]


end ManyBody
