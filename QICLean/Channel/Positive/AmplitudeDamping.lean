/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.PartialTrace
public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
public import QICLean.Analysis.TraceNorm.Variational
public import QICLean.Channel.KrausMap.KrausCPTP
public import QICLean.Channel.Positive.ProjectiveTraceContraction
public import QICLean.Channel.Positive.TraceNormContractionCoefficient

/-!
# Qubit amplitude damping

The survival amplitude `r` is the square root of the survival probability.
The channel with Kraus matrices `diag(1,r)` and
`sqrt(1-r²) |0⟩⟨1|` has trace contraction coefficient exactly `r`
for `0 ≤ r ≤ 1`. See arXiv:2605.00157, Appendix A, Example 5.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Topology
open Filter Set

noncomputable section

namespace Matrix

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- The two Kraus operators of the qubit damping channel, in survival-amplitude coordinates. -/
def amplitudeDampingKraus (r : ℝ) : Fin 2 → M₂ :=
  ![!![1, 0; 0, (r : ℂ)], !![0, (Real.sqrt (1 - r ^ 2) : ℂ); 0, 0]]

/-- Qubit amplitude damping with survival amplitude `r`. -/
def amplitudeDamping (r : ℝ) : Module.End ℂ M₂ :=
  Kraus.mapLM (amplitudeDampingKraus r)

private theorem amplitudeDamping_cast_sq {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (↑(Real.sqrt (1 - r ^ 2)) : ℂ) * ↑(Real.sqrt (1 - r ^ 2)) = 1 - (r : ℂ) ^ 2 := by
  have hn : 0 ≤ 1 - r ^ 2 := by nlinarith
  exact_mod_cast Real.mul_self_sqrt hn

/-- The Kraus family resolves the identity, so damping is trace-preserving
and completely positive. -/
theorem amplitudeDamping_isChannel {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    IsChannel (amplitudeDamping r) := by
  apply Kraus.isChannel_mapLM
  have hs := amplitudeDamping_cast_sq hr hr₁
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, Matrix.mul_apply, amplitudeDampingKraus]
  linear_combination hs

/-- Entrywise action of qubit amplitude damping. -/
theorem amplitudeDamping_apply {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (X : M₂) :
    amplitudeDamping r X =
      !![X 0 0 + (1 - (r : ℂ) ^ 2) * X 1 1, (r : ℂ) * X 0 1;
        (r : ℂ) * X 1 0, (r : ℂ) ^ 2 * X 1 1] := by
  have hs := amplitudeDamping_cast_sq hr hr₁
  change (∑ i, amplitudeDampingKraus r i * X * (amplitudeDampingKraus r i)ᴴ) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, Matrix.mul_apply,
      amplitudeDampingKraus] <;> ring_nf
  linear_combination X 1 1 * hs

/-- Survival amplitudes multiply under composition of damping channels. -/
theorem amplitudeDamping_comp {r s : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    (amplitudeDamping r).comp (amplitudeDamping s) = amplitudeDamping (r * s) := by
  have h₀ := mul_nonneg hr hs
  have h₁ : r * s ≤ 1 := by
    calc
      r * s ≤ 1 * s := mul_le_mul_of_nonneg_right hr₁ hs
      _ ≤ 1 := by simpa using hs₁
  ext1 X
  rw [LinearMap.comp_apply, amplitudeDamping_apply h₀ h₁,
    amplitudeDamping_apply hr hr₁, amplitudeDamping_apply hs hs₁]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Every finite power of the damping channel is damping with the corresponding power amplitude. -/
theorem amplitudeDamping_pow {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (n : ℕ) :
    amplitudeDamping r ^ n = amplitudeDamping (r ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    ext1 X
    rw [amplitudeDamping_apply zero_le_one le_rfl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ', ih, Module.End.mul_eq_comp,
      amplitudeDamping_comp hr hr₁ (pow_nonneg hr n) (pow_le_one₀ hr hr₁), pow_succ']

private def centeredQubit (a : ℝ) (z : ℂ) : M₂ :=
  !![(a : ℂ), z; star z, -(a : ℂ)]

private theorem centeredQubit_isHermitian (a : ℝ) (z : ℂ) : (centeredQubit a z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [centeredQubit]

private theorem centeredQubit_trace (a : ℝ) (z : ℂ) : (centeredQubit a z).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, centeredQubit]

private theorem eq_centeredQubit_of_trace_zero {X : M₂} (hX : X.IsHermitian) (htr : X.trace = 0) :
    X = centeredQubit (X 0 0).re (X 0 1) := by
  have hdiag := congrFun (congrFun hX.eq (0 : Fin 2)) (0 : Fin 2)
  have hc : X 0 0 = ((X 0 0).re : ℂ) := by
    apply Complex.ext
    · simp
    · have h := congrArg Complex.im hdiag
      simp at h
      simpa using (neg_eq_self.mp h)
  have hoff := congrFun (congrFun hX.eq (1 : Fin 2)) (0 : Fin 2)
  change star (X 0 1) = X 1 0 at hoff
  have ht : X 0 0 + X 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [centeredQubit, ← hc, hoff]
  linear_combination ht

private theorem centeredQubit_square (a : ℝ) (z : ℂ) :
    centeredQubit a z * centeredQubit a z =
      (a ^ 2 + Complex.normSq z) • (1 : M₂) := by
  have hz : z * (starRingEnd ℂ) z = (Complex.normSq z : ℂ) := by
    simpa using (Complex.mul_conj z)
  have hzr : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by rw [mul_comm, hz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, centeredQubit, hz, hzr, ← Complex.coe_smul] <;> ring

private theorem traceNorm_centeredQubit (a : ℝ) (z : ℂ) :
    traceNorm (centeredQubit a z) = 2 * Real.sqrt (a ^ 2 + Complex.normSq z) := by
  rw [traceNorm_eq_re_trace_abs]
  change (CFC.sqrt ((centeredQubit a z)ᴴ * centeredQubit a z)).trace.re = _
  rw [(centeredQubit_isHermitian a z).eq, centeredQubit_square,
    PosSemidef.one.sqrt_smul (add_nonneg (sq_nonneg a) (Complex.normSq_nonneg z))]
  have hone : CFC.sqrt (1 : M₂) = 1 := by
    apply (CFC.sqrt_eq_iff (1 : M₂) 1 (by simp) (by simp)).2
    exact one_mul _
  rw [hone, ← Complex.coe_smul, trace_smul, trace_one]
  norm_num [Complex.mul_re, mul_comm]

private theorem amplitudeDamping_centeredQubit {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (a : ℝ) (z : ℂ) :
    amplitudeDamping r (centeredQubit a z) = centeredQubit (r ^ 2 * a) ((r : ℂ) * z) := by
  rw [amplitudeDamping_apply hr hr₁]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [centeredQubit]
  ring

/-- The trace norm of a centered Hermitian input contracts by at most the survival amplitude. -/
theorem traceNorm_amplitudeDamping_le {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    {X : M₂} (hX : X.IsHermitian) (htr : X.trace = 0) :
    traceNorm (amplitudeDamping r X) ≤ r * traceNorm X := by
  rw [eq_centeredQubit_of_trace_zero hX htr, amplitudeDamping_centeredQubit hr hr₁,
    traceNorm_centeredQubit, traceNorm_centeredQubit]
  generalize (X 0 0).re = a
  generalize X 0 1 = z
  have hsq : 0 ≤ r ^ 2 := sq_nonneg r
  have hr₂ : r ^ 2 ≤ 1 := by nlinarith
  have ha : (r ^ 2 * a) ^ 2 + Complex.normSq ((r : ℂ) * z) ≤
      r ^ 2 * (a ^ 2 + Complex.normSq z) := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal]
    have h := mul_nonneg (sub_nonneg.mpr hr₂) (mul_nonneg hsq (sq_nonneg a))
    nlinarith only [h]
  have h := Real.sqrt_le_sqrt ha
  rw [Real.sqrt_mul hsq, Real.sqrt_sq hr] at h
  nlinarith only [h]

private def halfRoot : ℝ := Real.sqrt (1 / 2)

private def plusQubit : Fin 2 → ℂ := ![(halfRoot : ℂ), (halfRoot : ℂ)]

private def minusQubit : Fin 2 → ℂ := ![(halfRoot : ℂ), -(halfRoot : ℂ)]

private theorem halfRoot_mul : (halfRoot : ℂ) * (halfRoot : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, show halfRoot * halfRoot = 1 / 2 from
    Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem plusQubit_unit : IsUnitVector plusQubit := by
  norm_num [IsUnitVector, dotProduct, Fin.sum_univ_two, plusQubit, halfRoot_mul]

private theorem minusQubit_unit : IsUnitVector minusQubit := by
  norm_num [IsUnitVector, dotProduct, Fin.sum_univ_two, minusQubit, halfRoot_mul]

private theorem plusQubit_orthogonal_minusQubit : AreOrthogonal plusQubit minusQubit := by
  simp [AreOrthogonal, dotProduct, Fin.sum_univ_two, plusQubit, minusQubit]

private theorem plusQubit_proj_sub_minusQubit_proj :
    pureStateProj plusQubit - pureStateProj minusQubit = centeredQubit 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pureStateProj, centeredQubit, plusQubit, minusQubit, vecMulVec, halfRoot_mul] <;> norm_num

/-- The trace contraction coefficient equals the survival amplitude. The upper
bound is attained on the pair of orthogonal equatorial pure states. -/
theorem sSup_traceNormContractionRatios_amplitudeDamping {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    sSup (traceNormContractionRatios (amplitudeDamping r)) = r := by
  rw [traceNorm_contraction_coefficient_eq_half_sSup_orthogonal]
  let S := orthogonalPureStateTraceNorms (amplitudeDamping r)
  have hnorm :
      traceNorm (amplitudeDamping r (pureStateProj plusQubit - pureStateProj minusQubit)) =
        2 * r := by
    rw [plusQubit_proj_sub_minusQubit_proj, amplitudeDamping_centeredQubit hr hr₁,
      traceNorm_centeredQubit]
    simp [Complex.normSq_ofReal, Real.sqrt_mul_self hr]
  have hmem : 2 * r ∈ S :=
    ⟨plusQubit, minusQubit, plusQubit_unit, minusQubit_unit,
      plusQubit_orthogonal_minusQubit, hnorm.symm⟩
  have hub : ∀ t ∈ S, t ≤ 2 * r := by
    rintro t ⟨ψ, φ, hψ, hφ, horth, rfl⟩
    have hh : (pureStateProj ψ - pureStateProj φ).IsHermitian :=
      (Matrix.posSemidef_vecMulVec_self_star ψ).isHermitian.sub
        (Matrix.posSemidef_vecMulVec_self_star φ).isHermitian
    have ht : (pureStateProj ψ - pureStateProj φ).trace = 0 := by
      have hp := (pureStateProj_mem_densityMatrices hψ).2
      have hq := (pureStateProj_mem_densityMatrices hφ).2
      rw [trace_sub, hp, hq, sub_self]
    have h := traceNorm_amplitudeDamping_le hr hr₁ hh ht
    rw [traceNorm_pureStateProj_sub_eq_two hψ hφ horth] at h
    simpa [mul_comm] using h
  have hs : sSup S = 2 * r := le_antisymm (csSup_le ⟨_, hmem⟩ hub)
    (le_csSup ⟨_, hub⟩ hmem)
  change 1 / 2 * sSup S = r
  rw [hs]
  ring

/-- The exact trace contraction coefficient of the `n`th damping power is `r^n`. -/
theorem sSup_traceNormContractionRatios_amplitudeDamping_pow {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (n : ℕ) :
    sSup (traceNormContractionRatios (amplitudeDamping r ^ n)) = r ^ n := by
  rw [amplitudeDamping_pow hr hr₁]
  exact sSup_traceNormContractionRatios_amplitudeDamping (pow_nonneg hr n) (pow_le_one₀ hr hr₁)

/-- The ground-state density matrix of the computational qubit basis. -/
def dampingGroundState : M₂ := !![1, 0; 0, 0]

/-- The excited-state density matrix of the computational qubit basis. -/
def dampingExcitedState : M₂ := !![0, 0; 0, 1]

/-- The ground-state projector is a density matrix. -/
theorem dampingGroundState_mem_densityMatrices : dampingGroundState ∈ densityMatrices 2 := by
  let ψ : Fin 2 → ℂ := ![1, 0]
  have hu : IsUnitVector ψ := by simp [ψ, IsUnitVector, dotProduct, Fin.sum_univ_two]
  convert pureStateProj_mem_densityMatrices hu using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ψ, dampingGroundState, pureStateProj, vecMulVec]

/-- The excited-state projector is a density matrix. -/
theorem dampingExcitedState_mem_densityMatrices : dampingExcitedState ∈ densityMatrices 2 := by
  let ψ : Fin 2 → ℂ := ![0, 1]
  have hu : IsUnitVector ψ := by simp [ψ, IsUnitVector, dotProduct, Fin.sum_univ_two]
  convert pureStateProj_mem_densityMatrices hu using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ψ, dampingExcitedState, pureStateProj, vecMulVec]

/-- The ground state is fixed by each damping channel. -/
theorem amplitudeDamping_groundState {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    amplitudeDamping r dampingGroundState = dampingGroundState := by
  rw [amplitudeDamping_apply hr hr₁]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dampingGroundState]

/-- Damping transfers the lost excited-state weight to the ground state. -/
theorem amplitudeDamping_excitedState {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    amplitudeDamping r dampingExcitedState =
      !![1 - (r : ℂ) ^ 2, 0; 0, (r : ℂ) ^ 2] := by
  rw [amplitudeDamping_apply hr hr₁]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dampingExcitedState]

/-- Each damping power converges exponentially toward the ground state on density inputs,
with the same rate as its trace contraction coefficient. -/
theorem traceNorm_amplitudeDamping_pow_sub_groundState_le {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (n : ℕ) {ρ : M₂} (hρ : ρ ∈ densityMatrices 2) :
    traceNorm ((amplitudeDamping r ^ n) ρ - dampingGroundState) ≤
      r ^ n * traceNorm (ρ - dampingGroundState) := by
  rw [amplitudeDamping_pow hr hr₁]
  have h₀ := pow_nonneg hr n
  have h₁ := pow_le_one₀ hr hr₁ (n := n)
  have heq : amplitudeDamping (r ^ n) (ρ - dampingGroundState) =
      amplitudeDamping (r ^ n) ρ - dampingGroundState := by
    rw [map_sub, amplitudeDamping_groundState h₀ h₁]
  rw [← heq]
  have hgd := dampingGroundState_mem_densityMatrices
  apply traceNorm_amplitudeDamping_le h₀ h₁ (hρ.1.isHermitian.sub hgd.1.isHermitian)
  rw [trace_sub, hρ.2, hgd.2, sub_self]

/-- For survival amplitude below one, the trace-norm error tends to zero. -/
theorem tendsto_traceNorm_amplitudeDamping_pow_sub_groundState {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < 1) {ρ : M₂} (hρ : ρ ∈ densityMatrices 2) :
    Filter.Tendsto (fun n : ℕ ↦ traceNorm ((amplitudeDamping r ^ n) ρ - dampingGroundState))
      Filter.atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁).mul_const
    (traceNorm (ρ - dampingGroundState))
  rw [zero_mul] at h
  exact squeeze_zero (fun n ↦ traceNorm_nonneg _) (fun n ↦
    traceNorm_amplitudeDamping_pow_sub_groundState_le hr hr₁.le n hρ) h

/-- Amplitude damping maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem amplitudeDamping_posSemidef {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (X : M₂)
    (hX : X.PosSemidef) : (amplitudeDamping r X).PosSemidef :=
  (amplitudeDamping_isChannel hr hr₁).map_posSemidef hX

private theorem dampingGroundState_mulVec_excited :
    dampingGroundState *ᵥ (![0, 1] : Fin 2 → ℂ) = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, dampingGroundState]

/-- At every positive survival amplitude, two computational basis states yield outputs with
different support, so the interior projective diameter is infinite. -/
theorem positiveMapProjectiveDiameter_amplitudeDamping_eq_top {r : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) :
    positiveMapProjectiveDiameter (amplitudeDamping r)
      (amplitudeDamping_posSemidef hr.le hr₁) = ⊤ := by
  by_contra hd
  have heq := kernel_eq_of_positiveMapProjectiveDiameter_ne_top
    (amplitudeDamping_posSemidef hr.le hr₁) (amplitudeDamping_isChannel hr.le hr₁).tp hd
    dampingGroundState_mem_densityMatrices dampingExcitedState_mem_densityMatrices
    (![0, 1] : Fin 2 → ℂ)
  rw [amplitudeDamping_groundState hr.le hr₁, amplitudeDamping_excitedState hr.le hr₁] at heq
  have hnil := congrFun (heq.mp dampingGroundState_mulVec_excited) (1 : Fin 2)
  have hh : (r : ℂ) ^ 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hnil
  exact (pow_ne_zero _ (by exact_mod_cast hr.ne') : (r : ℂ) ^ 2 ≠ 0) hh

/-- Every finite damping power has infinite interior projective diameter if the survival
amplitude is positive, despite the strictly contracting trace coefficient for `r < 1`. -/
theorem positiveMapProjectiveDiameter_amplitudeDamping_pow_eq_top {r : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (n : ℕ)
    (h : IsPositiveMap (amplitudeDamping r ^ n)) :
    positiveMapProjectiveDiameter (amplitudeDamping r ^ n) h = ⊤ := by
  generalize heq : amplitudeDamping r ^ n = T at h ⊢
  have heq' : T = amplitudeDamping (r ^ n) := heq.symm.trans (amplitudeDamping_pow hr.le hr₁ n)
  clear heq
  subst T
  exact positiveMapProjectiveDiameter_amplitudeDamping_eq_top (pow_pos hr n)
    (pow_le_one₀ hr.le hr₁)

private def realQubit (p q : ℝ) : Fin 2 → ℂ := ![(p : ℂ), (q : ℂ)]

private theorem realQubit_isUnitVector {p q : ℝ} (h : p ^ 2 + q ^ 2 = 1) :
    IsUnitVector (realQubit p q) := by
  have hc : (p : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast h
  simpa [IsUnitVector, realQubit, dotProduct, Fin.sum_univ_two, pow_two] using hc

private theorem damping_realQubit_proj {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (p q : ℝ) :
    amplitudeDamping r (pureStateProj (realQubit p q)) =
      pureStateProj (realQubit p (r * q)) + ((1 - r ^ 2) * q ^ 2) • dampingGroundState := by
  rw [amplitudeDamping_apply hr hr₁]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realQubit, dampingGroundState, pureStateProj, vecMulVec, ← Complex.coe_smul] <;> ring_nf
  simp only [true_or]

private theorem eq_smul_dampingGroundState_of_posSemidef_le {B : M₂} (hB : B.PosSemidef)
    (hle : B ≤ dampingGroundState) : B = (B 0 0).re • dampingGroundState := by
  have hd : (dampingGroundState - B).PosSemidef := Matrix.le_iff.mp hle
  have hsum : (B + (dampingGroundState - B)) *ᵥ (![0, 1] : Fin 2 → ℂ) = 0 := by
    rw [add_sub_cancel, dampingGroundState_mulVec_excited]
  have hBv := hB.mulVec_eq_zero_left hd (![0, 1] : Fin 2 → ℂ) hsum
  have hcol (i : Fin 2) : B i 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hBv i
  have hrow : B 1 0 = 0 := by
    have hh := congrFun (congrFun hB.isHermitian.eq (1 : Fin 2)) (0 : Fin 2)
    change star (B 0 1) = B 1 0 at hh
    simpa [hcol] using hh.symm
  have hre : B 0 0 = ((B 0 0).re : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp (hB.diag_nonneg (i := 0))).2.symm)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dampingGroundState, ← Complex.coe_smul, hcol, hrow, ← hre]

private theorem damping_minorant_le_probe_weight
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) {p q b : ℝ} (hq : 0 < q)
    (hle : b • dampingGroundState ≤ amplitudeDamping r (pureStateProj (realQubit p q))) :
    b ≤ (1 - r ^ 2) * q ^ 2 := by
  let v := realQubit p (r * q)
  let w := realQubit (r * q) (-p)
  have hw : (fun i ↦ star (v i)) ⬝ᵥ w = 0 := by
    simp [v, w, realQubit, dotProduct, Fin.sum_univ_two]
    ring
  have hproj : pureStateProj v *ᵥ w = 0 := by
    rw [pureStateProj, Matrix.vecMulVec_mulVec, hw]
    simp
  rw [damping_realQubit_proj hr.le hr₁] at hle
  let a := (1 - r ^ 2) * q ^ 2 - b
  have hp : (pureStateProj v + a • dampingGroundState).PosSemidef := by
    have hz := Matrix.le_iff.mp hle
    change (pureStateProj v + ((1 - r ^ 2) * q ^ 2) • dampingGroundState -
      b • dampingGroundState).PosSemidef at hz
    rw [add_sub_assoc, ← sub_smul] at hz
    exact hz
  have h := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg w)).1
  rw [Matrix.add_mulVec, hproj, zero_add] at h
  have hqf : (star w ⬝ᵥ (a • dampingGroundState) *ᵥ w).re = a * (r * q) ^ 2 := by
    simp [w, realQubit, dampingGroundState, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, ← Complex.coe_smul, Complex.mul_re]
    ring
  rw [hqf] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (sq_pos_of_pos (mul_pos hr hq)))

/-- For positive survival amplitude, the only common positive-semidefinite
lower bound to all density outputs is zero. This is the state-level
minorization obstruction of arXiv:2605.00157, Appendix A, Example 5. -/
theorem eq_zero_of_le_all_amplitudeDamping_density_outputs
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) {B : M₂} (hB : B.PosSemidef)
    (hle : ∀ ρ ∈ densityMatrices 2, B ≤ amplitudeDamping r ρ) : B = 0 := by
  have hb₀ : B ≤ dampingGroundState := by
    simpa only [amplitudeDamping_groundState hr.le hr₁] using
      hle dampingGroundState dampingGroundState_mem_densityMatrices
  let b := (B 0 0).re
  have hB_eq : B = b • dampingGroundState := eq_smul_dampingGroundState_of_posSemidef_le hB hb₀
  have hb : 0 ≤ b := (Complex.nonneg_iff.mp (hB.diag_nonneg (i := 0))).1
  by_contra hne
  have hbpos : 0 < b := lt_of_le_of_ne hb (fun h ↦ hne (by simp [hB_eq, ← h]))
  let q := min (b / 2) (1 / 2)
  have hq : 0 < q := lt_min (half_pos hbpos) (by norm_num)
  have hqh : q ≤ 1 / 2 := min_le_right _ _
  have hqb : q ≤ b / 2 := min_le_left _ _
  let p := Real.sqrt (1 - q ^ 2)
  have hu : IsUnitVector (realQubit p q) := by
    apply realQubit_isUnitVector
    rw [show p ^ 2 = 1 - q ^ 2 from Real.sq_sqrt (by nlinarith [hq.le, hqh])]
    ring
  have htest := hle _ (pureStateProj_mem_densityMatrices hu)
  rw [hB_eq] at htest
  have hbound := damping_minorant_le_probe_weight hr hr₁ hq htest
  have hscale : (1 - r ^ 2) * q ^ 2 ≤ q ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg q) (by nlinarith [sq_nonneg r])
  have hqq : q ^ 2 ≤ q := by nlinarith [mul_nonneg hq.le (show 0 ≤ 1 - q by linarith)]
  linarith [hbound.trans (hscale.trans hqq), hqb]

/-- No nonzero positive trace-and-prepare map can be subtracted from amplitude damping
in completely positive order. In particular there is no positive CP-order Doeblin
minorization, as in arXiv:2605.00157, Appendix A, Example 5. -/
theorem not_isCPMap_amplitudeDamping_sub_tracePrepare
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) {B : M₂} (hB : B.PosSemidef) (hB₀ : B ≠ 0) :
    ¬ IsCPMap (amplitudeDamping r - tracePrepareMap B) := by
  intro hCP
  apply hB₀ (eq_zero_of_le_all_amplitudeDamping_density_outputs hr hr₁ hB ?_)
  intro ρ hρ
  have hp := hCP.map_posSemidef hρ.1
  rw [LinearMap.sub_apply, tracePrepareMap_apply, hρ.2, one_smul] at hp
  exact Matrix.le_iff.mpr hp

end Matrix
