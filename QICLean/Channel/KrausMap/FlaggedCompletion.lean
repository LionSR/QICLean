/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.KrausMap.SupportCompletion

/-!
# Flagged trace-preserving completion

A scaled completely positive map is the success operation in Wolf,
*Quantum Channels & Operations*, Eq. (8.97). The positive defect of its trace
effect determines the failure probability. For equal input and output matrix
sizes the defect square root itself is the failure Kraus operator. With
different sizes, one can discard its output and prepare a fixed output state.
The success block and its probability are unchanged.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace Matrix

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The diagonal entry in the flag register selects an unnormalized outcome. -/
def flagBlock (j : Fin 2) (Y : Matrix (β × Fin 2) (β × Fin 2) ℂ) :
    Matrix β β ℂ :=
  Y.submatrix (fun b => (b, j)) (fun b => (b, j))

/-- Place the success operation at flag one and the failure operation at flag zero. -/
noncomputable def flaggedOperations
    (S F : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    Matrix α α ℂ →ₗ[ℂ] Matrix (β × Fin 2) (β × Fin 2) ℂ :=
  (preparationMap (single 1 1 1 : Matrix (Fin 2) (Fin 2) ℂ)).comp S +
    (preparationMap (single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ)).comp F

private theorem flagProjector_posSemidef (j : Fin 2) :
    (single j j (1 : ℂ)).PosSemidef := by
  rw [← diagonal_single, posSemidef_diagonal_iff]
  intro i
  by_cases hi : i = j <;> simp [hi]

omit [Fintype α] [DecidableEq α] in
/-- The two diagonal flag blocks recover the two operations. -/
theorem flaggedOperations_blocks
    (S F : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (X : Matrix α α ℂ) :
    flagBlock 1 (flaggedOperations S F X) = S X ∧
      flagBlock 0 (flaggedOperations S F X) = F X := by
  constructor <;> ext i j <;>
    simp [flaggedOperations, flagBlock, preparationMap]

/-- Flagging two completely positive operations is trace preserving if the two
outcome traces add up to the input trace. -/
theorem flaggedOperations_isKrausCPTP
    {S F : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hS : IsKrausCP S)
    (hF : IsKrausCP F) (htr : ∀ X, (S X).trace + (F X).trace = X.trace) :
    IsKrausCPTP (flaggedOperations S F) := by
  apply isKrausCPTP_of_isKrausCP_trace_preserving
  · exact (isKrausCP_comp hS (preparationMap_isKrausCP _ (flagProjector_posSemidef 1))).add
      (isKrausCP_comp hF (preparationMap_isKrausCP _ (flagProjector_posSemidef 0)))
  · intro X
    change (S X ⊗ₖ (single 1 1 1 : Matrix (Fin 2) (Fin 2) ℂ) +
      F X ⊗ₖ (single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = X.trace
    simpa only [trace_add, trace_kronecker, trace_single_eq_same, mul_one] using htr X

private theorem trace_defect_kraus_add
    (S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (hS : traceAdjointMap S 1 ≤ 1) (X : Matrix α α ℂ) :
    (S X).trace + (singleKrausMap (CFC.sqrt (1 - traceAdjointMap S 1)) X).trace =
      X.trace := by
  let D : Matrix α α ℂ := 1 - traceAdjointMap S 1
  have hD : D.PosSemidef := le_iff.mp hS
  have haux := trace_traceAdjointMap_mul S 1 X
  rw [one_mul] at haux
  change (S X).trace + (singleKrausMap (CFC.sqrt D) X).trace = X.trace
  rw [← haux, singleKrausMap_apply, conjTranspose_cfc_sqrt,
    trace_mul_comm ((CFC.sqrt D) * X) (CFC.sqrt D), ← mul_assoc,
    CFC.sqrt_mul_sqrt_self D hD.nonneg,
    ← trace_add, ← add_mul]
  simp [D]

/-- In equal dimensions the failure block is the single-Kraus operation of
Wolf Eq. (8.97), with Kraus operator the positive square root of the defect. -/
theorem flaggedDefectSquare_isKrausCPTP
    {S : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ} (hS : IsKrausCP S)
    (hle : traceAdjointMap S 1 ≤ 1) :
    IsKrausCPTP (flaggedOperations S
      (singleKrausMap (CFC.sqrt (1 - traceAdjointMap S 1)))) :=
  flaggedOperations_isKrausCPTP hS (singleKrausMap_isKrausCP _)
    (trace_defect_kraus_add S hle)

/-- A failure outcome in a rectangular operation has the same trace as the
defect square-root operation but prepares a state in the output space. -/
noncomputable def flaggedDefectCompletion
    (S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (τ : Matrix β β ℂ) :
    Matrix α α ℂ →ₗ[ℂ] Matrix (β × Fin 2) (β × Fin 2) ℂ :=
  flaggedOperations S
    ((tracePrepareMap τ).comp (singleKrausMap (CFC.sqrt (1 - traceAdjointMap S 1))))

/-- The rectangular defect completion is a channel, with the originally
specified operation as its success block. -/
theorem flaggedDefectCompletion_spec
    {S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hS : IsKrausCP S)
    (hle : traceAdjointMap S 1 ≤ 1)
    {τ : Matrix β β ℂ} (hτ : τ.PosSemidef) (hτtr : τ.trace = 1) :
    IsKrausCPTP (flaggedDefectCompletion S τ) ∧
      ∀ X, flagBlock 1 (flaggedDefectCompletion S τ X) = S X := by
  refine ⟨flaggedOperations_isKrausCPTP hS
    (isKrausCP_comp (singleKrausMap_isKrausCP _) (tracePrepareMap_isKrausCP τ hτ)) ?_,
    fun X => (flaggedOperations_blocks S _ X).1⟩
  intro X
  simpa only [LinearMap.comp_apply, tracePrepareMap_trace, hτtr, mul_one] using
    trace_defect_kraus_add S hle X

private theorem isKrausCP_nonneg_smul
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hT : IsKrausCP T)
    {c : ℝ} (hc : 0 ≤ c) : IsKrausCP ((c : ℂ) • T) := by
  obtain ⟨r, K, hK⟩ := hT
  refine ⟨r, (fun i => (Real.sqrt c : ℂ) • K i), ?_⟩
  intro X
  rw [LinearMap.smul_apply, hK, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]

private theorem norm_inv_smul_trace_effect_le_one
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hT : IsKrausCP T)
    (hE : traceAdjointMap T 1 ≠ 0) :
    traceAdjointMap ((↑‖traceAdjointMap T 1‖⁻¹ : ℂ) • T) 1 ≤ 1 := by
  let E := traceAdjointMap T 1
  have hEpsd : E.PosSemidef := hT.traceAdjointMap.map_posSemidef PosSemidef.one
  have hEbound : E ≤ ‖E‖ • (1 : Matrix α α ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact IsSelfAdjoint.le_algebraMap_norm_self E hEpsd.isHermitian.isSelfAdjoint
  have hnorm : ‖E‖ ≠ 0 := norm_ne_zero_iff.mpr hE
  have h := smul_le_smul_of_nonneg_left hEbound (inv_nonneg.mpr (norm_nonneg E))
  rw [smul_smul, inv_mul_cancel₀ hnorm, one_smul] at h
  convert h using 1
  apply ext_iff_trace_mul_right.mpr
  intro X
  simp [trace_traceAdjointMap_mul, E, trace_smul, ← Complex.coe_smul]

/-- The inverse-effect-norm scaling in Wolf Eq. (8.97) gives the stated
single-Kraus failure operation when the input and output spaces agree. -/
theorem flaggedChannel_square_of_isKrausCP
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ} (hT : IsKrausCP T)
    (hE : traceAdjointMap T 1 ≠ 0) :
    let c : ℝ := ‖traceAdjointMap T 1‖⁻¹
    let S := (c : ℂ) • T
    IsKrausCPTP (flaggedOperations S
      (singleKrausMap (CFC.sqrt (1 - traceAdjointMap S 1)))) :=
  flaggedDefectSquare_isKrausCPTP (isKrausCP_nonneg_smul hT (inv_nonneg.mpr (norm_nonneg _)))
    (norm_inv_smul_trace_effect_le_one hT hE)

/-- Wolf Eq. (8.97) for rectangular maps: every specified transformation with
a positive output multiplier succeeds with positive probability after the
common inverse-effect-norm rescaling. -/
theorem exists_flaggedChannel_of_isKrausCP
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hT : IsKrausCP T)
    (hE : traceAdjointMap T 1 ≠ 0)
    {τ : Matrix β β ℂ} (hτ : τ.PosSemidef) (hτtr : τ.trace = 1) :
    ∃ (U : Matrix α α ℂ →ₗ[ℂ] Matrix (β × Fin 2) (β × Fin 2) ℂ),
      IsKrausCPTP U ∧ ∀ (X : Matrix α α ℂ) (Y : Matrix β β ℂ) (r : ℝ),
        0 < r → T X = (r : ℂ) • Y → Y.trace = 1 →
        let p : ℝ := ‖traceAdjointMap T 1‖⁻¹ * r
        0 < p ∧ flagBlock 1 (U X) = (p : ℂ) • Y ∧
          (flagBlock 1 (U X)).trace = (p : ℂ) := by
  let c := ‖traceAdjointMap T 1‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hE)
  let S := (c : ℂ) • T
  obtain ⟨hU, hS⟩ := flaggedDefectCompletion_spec (isKrausCP_nonneg_smul hT hc.le)
    (norm_inv_smul_trace_effect_le_one hT hE) hτ hτtr
  refine ⟨flaggedDefectCompletion S τ, hU, ?_⟩
  intro X Y r hr heq htr
  have hblock : flagBlock 1 (flaggedDefectCompletion S τ X) = ((c * r : ℝ) : ℂ) • Y := by
    rw [hS X, LinearMap.smul_apply, heq, smul_smul, Complex.ofReal_mul]
  refine ⟨mul_pos hc hr, hblock, ?_⟩
  change (flagBlock 1 (flaggedDefectCompletion S τ X)).trace = ((c * r : ℝ) : ℂ)
  rw [hblock, trace_smul, htr, smul_eq_mul, mul_one]

/-- A nonempty family with positive output multipliers has a nonzero trace
effect, so a single flagged channel realizes every transformation in the family. -/
theorem exists_flaggedChannel_of_isKrausCP_family
    {ι : Type*} [Nonempty ι]
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hT : IsKrausCP T)
    (X : ι → Matrix α α ℂ) (Y : ι → Matrix β β ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hXY : ∀ i, T (X i) = (r i : ℂ) • Y i)
    (hYpsd : ∀ i, (Y i).PosSemidef) (hY : ∀ i, (Y i).trace = 1) :
    ∃ (U : Matrix α α ℂ →ₗ[ℂ] Matrix (β × Fin 2) (β × Fin 2) ℂ),
      IsKrausCPTP U ∧ ∀ i,
        let p : ℝ := ‖traceAdjointMap T 1‖⁻¹ * r i
        0 < p ∧ flagBlock 1 (U (X i)) = (p : ℂ) • Y i ∧
          (flagBlock 1 (U (X i))).trace = (p : ℂ) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hE : traceAdjointMap T 1 ≠ 0 := by
    intro hz
    have h := trace_traceAdjointMap_mul T 1 (X i)
    rw [hz, zero_mul, trace_zero, one_mul, hXY i, trace_smul, hY i, smul_eq_mul, mul_one] at h
    exact (Complex.ofReal_ne_zero.mpr (hr i).ne') h.symm
  obtain ⟨U, hU, h⟩ := exists_flaggedChannel_of_isKrausCP hT hE (hYpsd i) (hY i)
  exact ⟨U, hU, fun i => h (X i) (Y i) (r i) (hr i) (hXY i) (hY i)⟩

end Matrix
