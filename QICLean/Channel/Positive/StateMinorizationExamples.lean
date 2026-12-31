/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Positive.AmplitudeDamping
public import QICLean.Channel.Positive.StateMinorization
import QICLean.Channel.Positive.TraceMemoryReplacement
import QICLean.Analysis.Norm.MatrixOperatorSpace

/-!
# State-level minorization: threshold and examples

Mass one characterizes replacement maps. Finite interior projective diameter
gives positive mass, even when the common output support is proper.
Amplitude damping at positive survival amplitude has mass zero, despite
strict trace-memory contraction when the survival amplitude is less than one.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

namespace Matrix

variable {a b : ℕ}

local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ

/-- A positive trace-preserving matrix map has mass one precisely when it
replaces every input by the output of one fixed input state. -/
theorem stateMinorizationMass_eq_one_iff_eq_tracePrepare
    {T : Mat a →ₗ[ℂ] Mat b} (hT : IsPositiveMap T)
    (htr : IsTracePreservingMap T) {τ : Mat a} (hτ : τ ∈ densityMatrices a) :
    stateMinorizationMass T = 1 ↔ T = tracePrepareMap (α := Fin a) (T τ) := by
  constructor
  · intro hm
    have hu := traceMemoryCoefficient_le_one_sub_stateMinorizationMass hT htr hτ
    rw [hm, sub_self] at hu
    exact (traceMemoryCoefficient_eq_zero_iff_eq_tracePrepare T hτ).1
      (le_antisymm hu (traceMemoryCoefficient_nonneg T))
  · intro h
    have hm : T τ ∈ stateMinorants T := by
      apply mem_stateMinorants_iff_le_density_outputs.2
      refine ⟨hT _ hτ.1, fun P hP => ?_⟩
      have hp := LinearMap.congr_fun h P
      rw [tracePrepareMap_apply, hP.2, one_smul] at hp
      exact hp.ge
    have hl := trace_le_stateMinorizationMass htr hτ hm
    rw [htr, hτ.2, Complex.one_re] at hl
    exact le_antisymm (stateMinorizationMass_mem_Icc hT htr hτ).2 hl

/-- A common output kernel gives a positive minorization mass: a positive
multiple of any reference output is feasible. -/
theorem stateMinorizationMass_pos_of_common_kernel [NeZero a]
    {T : Mat a →ₗ[ℂ] Mat b} (hT : IsPositiveMap T)
    (htr : IsTracePreservingMap T)
    (hker : ∀ P ∈ densityMatrices a, ∀ Q ∈ densityMatrices a,
      ∀ z, T P *ᵥ z = 0 ↔ T Q *ᵥ z = 0) :
    0 < stateMinorizationMass T := by
  obtain ⟨τ, hτ⟩ := densityMatrices_nonempty (Nat.pos_of_ne_zero (NeZero.ne a))
  obtain ⟨q, hq, hbound⟩ := exists_uniform_order_of_common_kernel hT htr hker
  have hB : q • T τ ∈ stateMinorants T := by
    apply mem_stateMinorants_iff_le_density_outputs.2
    exact ⟨(hT _ hτ.1).smul hq.le, fun P hP => le_iff.mpr (hbound P hP τ hτ)⟩
  have ht := trace_le_stateMinorizationMass htr hτ hB
  have htrace : ((q • T τ).trace).re = q := by
    rw [trace_smul, htr, hτ.2]
    simp
  exact hq.trans_le (htrace ▸ ht)

/-- Finite interior projective diameter supplies a positive common
minorant without requiring full rank of the outputs. -/
theorem stateMinorizationMass_pos_of_projectiveDiameter_ne_top [NeZero a]
    {T : Mat a →ₗ[ℂ] Mat b} (hT : IsPositiveMap T)
    (htr : IsTracePreservingMap T)
    (hfin : positiveMapProjectiveDiameter T hT ≠ ⊤) :
    0 < stateMinorizationMass T :=
  stateMinorizationMass_pos_of_common_kernel hT htr
    ((positiveMapProjectiveDiameter_ne_top_iff_common_kernel hT htr).1 hfin)

/-- The Markov–Dobrushin mass of qubit amplitude damping is zero at
every nonzero survival amplitude. -/
theorem stateMinorizationMass_amplitudeDamping_eq_zero {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    stateMinorizationMass (amplitudeDamping r) = 0 := by
  have hT := amplitudeDamping_isChannel hr.le hr₁
  obtain ⟨B, hB, hmass⟩ := exists_stateMinorant_trace_eq_mass
    hT.cp.isPositiveMap hT.tp qubitZeroProjection_mem_densityMatrices
  obtain ⟨hBpos, hBle⟩ := mem_stateMinorants_iff_le_density_outputs.1 hB
  have hz := eq_zero_of_le_all_amplitudeDamping_density_outputs hr hr₁ hBpos hBle
  simpa [hz] using hmass.symm

/-- Complete damping is a reset and has state-minorization mass one. -/
theorem stateMinorizationMass_amplitudeDamping_zero_eq_one :
    stateMinorizationMass (amplitudeDamping 0) = 1 := by
  have hT := amplitudeDamping_isChannel (r := 0) le_rfl zero_le_one
  apply (stateMinorizationMass_eq_one_iff_eq_tracePrepare hT.cp.isPositiveMap
    hT.tp qubitZeroProjection_mem_densityMatrices).2
  rw [amplitudeDamping_groundState le_rfl zero_le_one]
  apply LinearMap.ext
  intro X
  rw [amplitudeDamping_apply le_rfl zero_le_one, tracePrepareMap_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitZeroProjection, Matrix.trace, Fin.sum_univ_two]

/-- Damping can contract trace memory strictly while its state-level
minorization estimate is exactly the trivial bound one. -/
theorem amplitudeDamping_strict_traceMemory_no_stateMinorization
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    traceMemoryCoefficient (amplitudeDamping r) < 1 ∧
      1 - stateMinorizationMass (amplitudeDamping r) = 1 := by
  constructor
  · rw [traceMemoryCoefficient, sSup_traceNormContractionRatios_amplitudeDamping hr.le hr₁.le]
    exact hr₁
  · rw [stateMinorizationMass_amplitudeDamping_eq_zero hr hr₁.le, sub_zero]

end Matrix
