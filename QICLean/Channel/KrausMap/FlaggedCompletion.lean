/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausCPTP
import QICLean.Channel.KrausMap.SupportCompletion
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Flagged trace-preserving completion

A scaled completely positive map is the success operation in Wolf,
*Quantum Channels & Operations*, Eq. (8.97). The positive defect of its trace
effect determines the failure probability. For equal input and output matrix
sizes the defect square root itself is the failure Kraus operator. With
different sizes, one can discard its output and prepare a fixed output state.
The success block and its probability are unchanged.

**Local fix (rectangular failure space):** The failure matrix in Eq. (8.97)
belongs to the input algebra. Its trace times an output density matrix
gives a failure operation in the required output algebra.
See docs/paper-gaps/wolf_eq897_rectangular_failure.tex.
-/

@[expose] public section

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

omit [DecidableEq α] in
/-- Flagging two completely positive operations is trace preserving if the two
outcome traces add up to the input trace. -/
theorem flaggedOperations_isChannel
    {S F : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hS : IsCPMap S)
    (hF : IsCPMap F) (htr : ∀ X, (S X).trace + (F X).trace = X.trace) :
    IsChannel (flaggedOperations S F) := by
  classical
  constructor
  · exact ((preparationMap_isCPMap _ (flagProjector_posSemidef 1)).comp hS).add
      ((preparationMap_isCPMap _ (flagProjector_posSemidef 0)).comp hF)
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
theorem flaggedDefectSquare_isChannel
    {S : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ} (hS : IsCPMap S)
    (hle : traceAdjointMap S 1 ≤ 1) :
    IsChannel (flaggedOperations S
      (singleKrausMap (CFC.sqrt (1 - traceAdjointMap S 1)))) :=
  flaggedOperations_isChannel hS (singleKrausMap_isCPMap _)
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
    {S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hS : IsCPMap S)
    (hle : traceAdjointMap S 1 ≤ 1)
    {τ : Matrix β β ℂ} (hτ : τ.PosSemidef) (hτtr : τ.trace = 1) :
    IsChannel (flaggedDefectCompletion S τ) ∧
      ∀ X, flagBlock 1 (flaggedDefectCompletion S τ X) = S X := by
  refine ⟨flaggedOperations_isChannel hS
    ((tracePrepareMap_isCPMap τ hτ).comp (singleKrausMap_isCPMap _)) ?_,
    fun X => (flaggedOperations_blocks S _ X).1⟩
  intro X
  simpa only [LinearMap.comp_apply, tracePrepareMap_trace, hτtr, mul_one] using
    trace_defect_kraus_add S hle X

private theorem norm_inv_smul_trace_effect_le_one
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hT : IsCPMap T)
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
  rw [traceAdjointMap_smul, LinearMap.smul_apply, Complex.coe_smul]
  exact h

/-- The inverse-effect-norm scaling in Wolf Eq. (8.97) gives the stated
single-Kraus failure operation when the input and output spaces agree. -/
theorem flaggedChannel_square_of_isCPMap
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ} (hT : IsCPMap T)
    (hE : traceAdjointMap T 1 ≠ 0) :
    let c : ℝ := ‖traceAdjointMap T 1‖⁻¹
    let S := (c : ℂ) • T
    IsChannel (flaggedOperations S
      (singleKrausMap (CFC.sqrt (1 - traceAdjointMap S 1)))) :=
  flaggedDefectSquare_isChannel (hT.smul_nonneg (inv_nonneg.mpr (norm_nonneg _)))
    (norm_inv_smul_trace_effect_le_one hT hE)

/-- Wolf Eq. (8.97) for rectangular maps: every specified transformation with
a positive output multiplier succeeds with positive probability after the
common inverse-effect-norm rescaling. -/
theorem exists_flaggedChannel_of_isCPMap
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hT : IsCPMap T)
    (hE : traceAdjointMap T 1 ≠ 0)
    {τ : Matrix β β ℂ} (hτ : τ.PosSemidef) (hτtr : τ.trace = 1) :
    ∃ (U : Matrix α α ℂ →ₗ[ℂ] Matrix (β × Fin 2) (β × Fin 2) ℂ),
      IsChannel U ∧ ∀ (X : Matrix α α ℂ) (Y : Matrix β β ℂ) (r : ℝ),
        0 < r → T X = (r : ℂ) • Y → Y.trace = 1 →
        let p : ℝ := ‖traceAdjointMap T 1‖⁻¹ * r
        0 < p ∧ flagBlock 1 (U X) = (p : ℂ) • Y ∧
          (flagBlock 1 (U X)).trace = (p : ℂ) := by
  let c := ‖traceAdjointMap T 1‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hE)
  let S := (c : ℂ) • T
  obtain ⟨hU, hS⟩ := flaggedDefectCompletion_spec (hT.smul_nonneg hc.le)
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
theorem exists_flaggedChannel_of_isCPMap_family
    {ι : Type*} [Nonempty ι]
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hT : IsCPMap T)
    (X : ι → Matrix α α ℂ) (Y : ι → Matrix β β ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hXY : ∀ i, T (X i) = (r i : ℂ) • Y i)
    (hYpsd : ∀ i, (Y i).PosSemidef) (hY : ∀ i, (Y i).trace = 1) :
    ∃ (U : Matrix α α ℂ →ₗ[ℂ] Matrix (β × Fin 2) (β × Fin 2) ℂ),
      IsChannel U ∧ ∀ i,
        let p : ℝ := ‖traceAdjointMap T 1‖⁻¹ * r i
        0 < p ∧ flagBlock 1 (U (X i)) = (p : ℂ) • Y i ∧
          (flagBlock 1 (U (X i))).trace = (p : ℂ) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hE : traceAdjointMap T 1 ≠ 0 := by
    intro hz
    have h := trace_traceAdjointMap_mul T 1 (X i)
    rw [hz, zero_mul, trace_zero, one_mul, hXY i, trace_smul, hY i, smul_eq_mul, mul_one] at h
    exact (Complex.ofReal_ne_zero.mpr (hr i).ne') h.symm
  obtain ⟨U, hU, h⟩ := exists_flaggedChannel_of_isCPMap hT hE (hYpsd i) (hY i)
  exact ⟨U, hU, fun i => h (X i) (Y i) (r i) (hr i) (hXY i) (hY i)⟩

end Matrix
