/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceNorm.CoordinateBlockPinching
public import QICLean.Channel.POVM.ProjectiveDiameter
public import QICLean.Channel.KrausMap.LocalizedKrausCPTP

/-!
# Real diagonal replacement centers for finite measurement readout

In optimizing measurement replacement error with a finite reference, no
arbitrary complex center improves on its real diagonal. The reduction
holds for each joint input separately and therefore works uniformly over
reference dimensions. It preserves any prescribed real trace and sends
density centers to diagonal density centers.
-/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder Matrix

noncomputable section

namespace Matrix

variable {α β δ : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

/-- Real diagonal of a proposed replacement matrix. -/
def realDiagonalCenter (ζ : Matrix β β ℂ) : Matrix β β ℂ :=
  diagonal (fun i ↦ (ζ i i).re)

omit [Fintype α] [DecidableEq α] in
/-- The diagonal projection preserves the real part of the trace, and the
projected trace has imaginary part zero. -/
theorem trace_realDiagonalCenter [Fintype β] (ζ : Matrix β β ℂ) :
    (realDiagonalCenter ζ).trace = (ζ.trace.re : ℂ) := by
  simp [realDiagonalCenter, trace, diag, Complex.re_sum, Complex.ofReal_sum]

omit [Fintype α] [DecidableEq α] in
/-- A positive semidefinite center stays positive after diagonal projection. -/
theorem PosSemidef.realDiagonalCenter {ζ : Matrix β β ℂ} (hζ : ζ.PosSemidef) :
    (realDiagonalCenter ζ).PosSemidef := by
  exact PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr
    ⟨(Complex.nonneg_iff.mp (hζ.diag_nonneg (i := i))).1, rfl⟩

private theorem half_add_star_eq_ofReal_re (z : ℂ) :
    (2⁻¹ : ℂ) * (z + star z) = (z.re : ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re]
    ring
  · simp [Complex.mul_im]

/-- Pinching by output labels followed by taking the Hermitian part
of the joint replacement amounts to taking the real diagonal of its
center. Only Hermiticity of the joint input is needed. -/
theorem tensorMapId_tracePrepareMap_realDiagonalCenter [Fintype β]
    (ζ : Matrix β β ℂ) {ρ : Matrix (α × δ) (α × δ) ℂ} (hρ : ρ.IsHermitian) :
    tensorMapId (tracePrepareMap (α := α) (realDiagonalCenter ζ)) ρ =
      (2⁻¹ : ℂ) •
        (coordinateBlockPinch Prod.fst (tensorMapId (tracePrepareMap (α := α) ζ) ρ) +
          (coordinateBlockPinch Prod.fst (tensorMapId (tracePrepareMap (α := α) ζ) ρ))ᴴ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have htrace : star (bipartiteSlice ρ b a).trace = (bipartiteSlice ρ a b).trace := by
    rw [← trace_conjTranspose, ← bipartiteSlice_conjTranspose, hρ.eq]
  by_cases hij : i = j
  · subst j
    simp only [tensorMapId_apply, tracePrepareMap_apply, Matrix.smul_apply, smul_eq_mul,
      realDiagonalCenter, diagonal_apply_eq, Matrix.add_apply, coordinateBlockPinch,
      conjTranspose_apply, ite_true, star_mul, htrace]
    rw [← half_add_star_eq_ofReal_re (ζ i i)]
    ring
  · have hji := Ne.symm hij
    simp [tensorMapId_apply, realDiagonalCenter, coordinateBlockPinch, hij, hji]

end Matrix

namespace POVM

variable {d n k : ℕ}

local notation "Mat" a:max => Matrix (Fin a) (Fin a) ℂ
local notation "Joint" a:max r:max => Matrix (Fin a × Fin r) (Fin a × Fin r) ℂ

/-- The real diagonal of a density matrix is again a density matrix. -/
theorem realDiagonalCenter_mem_density {ζ : Mat n} (hζ : ζ ∈ densityMatrices n) :
    realDiagonalCenter ζ ∈ densityMatrices n := by
  exact ⟨hζ.1.realDiagonalCenter, by simp [trace_realDiagonalCenter, hζ.2]⟩

/-- The joint measurement readout has no off-diagonal entries in its
classical outcome register, even if the input is not positive. -/
theorem coordinateBlockPinch_tensorMapId_effectReadoutMap (F : Fin n → Mat d)
    (ρ : Joint d k) :
    coordinateBlockPinch Prod.fst (tensorMapId (effectReadoutMap F) ρ) =
      tensorMapId (effectReadoutMap F) ρ := by
  apply coordinateBlockPinch_eq_self
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  change i ≠ j at h
  simp [tensorMapId_apply, h]

/-- For every positive joint input, changing a replacement center to its
real diagonal cannot increase the error. This uses one center projection
independent of the state and the reference dimension. -/
theorem referenceReplacement_realDiagonalCenter_le (E : POVM d n)
    (ζ : Mat n) {ρ : Joint d k} (hρ : ρ.PosSemidef) :
    traceNorm (tensorMapId (effectReadoutMap E.ops) ρ -
      tensorMapId (tracePrepareMap (α := Fin d) (realDiagonalCenter ζ)) ρ) ≤
    traceNorm (tensorMapId (effectReadoutMap E.ops) ρ -
      tensorMapId (tracePrepareMap (α := Fin d) ζ) ρ) := by
  have hT := effectReadoutMap_isChannel_of_POVM E
  have hH : (tensorMapId (effectReadoutMap E.ops) ρ).IsHermitian := by
    exact ((tensorMapIdLM_isChannel hT).map_posSemidef hρ).isHermitian
  rw [tensorMapId_tracePrepareMap_realDiagonalCenter ζ hρ.isHermitian]
  exact traceNorm_sub_hermitian_coordinateBlockPinch_le Prod.fst hH
    (coordinateBlockPinch_tensorMapId_effectReadoutMap E.ops ρ) _

/-- A replacement bound uniform in the reference register and joint density input. -/
def FiniteReferenceReadoutBound (E : POVM d n) (ζ : Mat n) (C : ℝ) : Prop :=
  ∀ (k : ℕ) (ρ : Joint d k), ρ.PosSemidef → ρ.trace = 1 →
    traceNorm (tensorMapId (effectReadoutMap E.ops) ρ -
      tensorMapId (tracePrepareMap (α := Fin d) ζ) ρ) ≤ C

/-- A finite-reference bound survives projection of the center to its
real diagonal. -/
theorem FiniteReferenceReadoutBound.realDiagonalCenter {E : POVM d n} {ζ : Mat n}
    {C : ℝ} (h : FiniteReferenceReadoutBound E ζ C) :
    FiniteReferenceReadoutBound E (Matrix.realDiagonalCenter ζ) C :=
  fun _ ρ hρ ht ↦ (E.referenceReplacement_realDiagonalCenter_le ζ hρ).trans (h _ ρ hρ ht)

/-- Unrestricted complex centers and real diagonal centers attain the same
uniform bounds over all finite reference systems. -/
theorem exists_finiteReferenceReadoutBound_iff (E : POVM d n) (C : ℝ) :
    (∃ ζ : Mat n, FiniteReferenceReadoutBound E ζ C) ↔
      ∃ p : Fin n → ℝ, FiniteReferenceReadoutBound E (diagonal (fun i ↦ (p i : ℂ))) C := by
  constructor
  · rintro ⟨ζ, h⟩
    exact ⟨fun i ↦ (ζ i i).re, h.realDiagonalCenter⟩
  · rintro ⟨p, h⟩
    exact ⟨diagonal (fun i ↦ (p i : ℂ)), h⟩

/-- At any prescribed real trace, arbitrary complex replacement centers
have exactly the same attainable bounds as real diagonal centers. -/
theorem exists_finiteReferenceReadoutBound_trace_iff (E : POVM d n) (t C : ℝ) :
    (∃ ζ : Mat n, ζ.trace = (t : ℂ) ∧ FiniteReferenceReadoutBound E ζ C) ↔
      ∃ p : Fin n → ℝ, (∑ i, p i) = t ∧
        FiniteReferenceReadoutBound E (diagonal (fun i ↦ (p i : ℂ))) C := by
  constructor
  · rintro ⟨ζ, ht, h⟩
    refine ⟨fun i ↦ (ζ i i).re, ?_, h.realDiagonalCenter⟩
    simpa [trace, diag, Complex.re_sum] using congrArg Complex.re ht
  · rintro ⟨p, ht, h⟩
    refine ⟨diagonal (fun i ↦ (p i : ℂ)), ?_, h⟩
    simp [trace_diagonal, ← Complex.ofReal_sum, ht]

/-- Optimizing over density centers is equivalent to optimizing over
diagonal probability centers for arbitrary finite references. -/
theorem exists_finiteReferenceReadoutBound_density_iff (E : POVM d n) (C : ℝ) :
    (∃ ζ ∈ densityMatrices n, FiniteReferenceReadoutBound E ζ C) ↔
      ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
        FiniteReferenceReadoutBound E (diagonal (fun i ↦ (p i : ℂ))) C := by
  constructor
  · rintro ⟨ζ, hζ, h⟩
    refine ⟨fun i ↦ (ζ i i).re,
      fun i ↦ (Complex.nonneg_iff.mp (hζ.1.diag_nonneg (i := i))).1, ?_,
      h.realDiagonalCenter⟩
    simpa [trace, diag, Complex.re_sum] using congrArg Complex.re hζ.2
  · rintro ⟨p, hp, ht, h⟩
    refine ⟨diagonal (fun i ↦ (p i : ℂ)), ⟨?_, ?_⟩, h⟩
    · exact PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr ⟨hp i, rfl⟩
    · simp [trace_diagonal, ← Complex.ofReal_sum, ht]

end POVM
