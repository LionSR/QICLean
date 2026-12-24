/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.POVM.ProjectiveDiameter
public import QICLean.Channel.Positive.TraceMemoryCoefficient
import QICLean.Analysis.Optimization.JungRadius
import QICLean.Channel.POVM.TraceMemory
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Density replacement centers for finite measurement readout

For an n-outcome POVM, there is a diagonal density matrix whose worst-case
ordinary-input trace-norm error is at most (1-1/n) times the output diameter.
An arbitrary, possibly non-Hermitian center has radius at least half the
output diameter, so insisting on a density matrix costs at most a factor
2(1-1/n). These assertions concern ordinary inputs without a reference.
-/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder Matrix MatrixOrder

noncomputable section

namespace POVM

variable {d n : ℕ} (E : POVM d n)

local notation "Mat " m:max => Matrix (Fin m) (Fin m) ℂ

private def probabilities (P : Mat d) : Fin n → ℝ :=
  fun i ↦ (E.ops i * P).trace.re

private theorem probabilities_mem {P : Mat d} (hP : P ∈ densityMatrices d) :
    E.probabilities P ∈ probabilitySimplex _ := by
  exact ⟨fun i ↦ (Complex.nonneg_iff.mp ((E.posSemidef i).trace_mul_nonneg hP.1)).1,
    E.sum_effectReadout_probabilities hP⟩

private theorem traceNorm_readout_sub_diagonal_eq_l1 {P : Mat d} (hP : P ∈ densityMatrices d)
    (p : Fin n → ℝ) :
    traceNorm (effectReadoutMap E.ops P - diagonal (fun i ↦ (p i : ℂ))) =
      ProbabilitySimplex.l1Distance (E.probabilities P) p := by
  rw [E.effectReadoutMap_apply_density hP, diagonal_sub]
  change traceNorm (diagonal (fun i ↦ ((E.probabilities P i : ℂ) - (p i : ℂ)))) = _
  simp only [← Complex.ofReal_sub, traceNorm_diagonal_ofReal, ProbabilitySimplex.l1Distance]

private theorem diagonal_mem_density {p : Fin n → ℝ} (hp : p ∈ probabilitySimplex _) :
    diagonal (fun i ↦ (p i : ℂ)) ∈ densityMatrices n := by
  refine ⟨PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr ⟨hp.1 i, rfl⟩, ?_⟩
  rw [trace_diagonal, ← Complex.ofReal_sum, hp.2, Complex.ofReal_one]

/-- Every bound on the pairwise output diameter gives a diagonal density
center with error at most (1-1/n) times that bound. -/
theorem exists_diagonal_density_center_of_diameter [Nonempty (Fin n)]
    {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ P ∈ densityMatrices d, ∀ Q ∈ densityMatrices d,
      traceNorm (effectReadoutMap E.ops P - effectReadoutMap E.ops Q) ≤ D) :
    ∃ p : Fin n → ℝ, diagonal (fun i ↦ (p i : ℂ)) ∈ densityMatrices n ∧
      ∀ P ∈ densityMatrices d,
        traceNorm (effectReadoutMap E.ops P - diagonal (fun i ↦ (p i : ℂ))) ≤
          (1 - 1 / (n : ℝ)) * D := by
  let S := E.probabilities '' densityMatrices d
  have hs : S ⊆ probabilitySimplex _ := by
    rintro _ ⟨P, hP, rfl⟩
    exact E.probabilities_mem hP
  obtain ⟨p, hp, hclose⟩ := ProbabilitySimplex.exists_probability_jung_center hs hD (by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    rw [← E.traceNorm_readout_sub_diagonal_eq_l1 hP]
    change traceNorm (effectReadoutMap E.ops P -
      diagonal (fun i ↦ ((E.ops i * Q).trace.re : ℂ))) ≤ D
    rw [← E.effectReadoutMap_apply_density hQ]
    exact hdiam P hP Q hQ)
  refine ⟨p, diagonal_mem_density hp, fun P hP ↦ ?_⟩
  have hh := hclose (E.probabilities P) ⟨P, hP, rfl⟩
  rw [E.traceNorm_readout_sub_diagonal_eq_l1 hP]
  rw [ProbabilitySimplex.l1Distance_comm]
  simpa only [Fintype.card_fin] using hh

/-- The diagonal density radius for ordinary inputs is bounded by the trace
memory coefficient times 2(1-1/n). -/
theorem exists_diagonal_density_center_traceMemory [Nonempty (Fin d)] [Nonempty (Fin n)] :
    ∃ p : Fin n → ℝ, diagonal (fun i ↦ (p i : ℂ)) ∈ densityMatrices n ∧
      ∀ P ∈ densityMatrices d,
        traceNorm (effectReadoutMap E.ops P - diagonal (fun i ↦ (p i : ℂ))) ≤
          (1 - 1 / (n : ℝ)) * (2 * traceMemoryCoefficient (effectReadoutMap E.ops)) := by
  apply E.exists_diagonal_density_center_of_diameter
    (mul_nonneg (by norm_num) (traceMemoryCoefficient_nonneg _))
  intro P hP Q hQ
  rw [E.traceMemoryCoefficient_effectReadout]
  exact E.isGreatest_outputStateTraceNorms_effectReadout.2 ⟨P, hP, Q, hQ, rfl⟩

/-- If an arbitrary matrix center has error at most r, a diagonal density
center has error at most 2(1-1/n)r on all ordinary density inputs. -/
theorem exists_diagonal_density_center_of_arbitrary [Nonempty (Fin n)]
    {C : Mat n} {r : ℝ} (hr : 0 ≤ r)
    (hC : ∀ P ∈ densityMatrices d, traceNorm (effectReadoutMap E.ops P - C) ≤ r) :
    ∃ p : Fin n → ℝ, diagonal (fun i ↦ (p i : ℂ)) ∈ densityMatrices n ∧
      ∀ P ∈ densityMatrices d,
        traceNorm (effectReadoutMap E.ops P - diagonal (fun i ↦ (p i : ℂ))) ≤
          (1 - 1 / (n : ℝ)) * (2 * r) := by
  apply E.exists_diagonal_density_center_of_diameter (mul_nonneg (by norm_num) hr)
  intro P hP Q hQ
  let X := effectReadoutMap E.ops P - C
  let Y := effectReadoutMap E.ops Q - C
  have hXY : effectReadoutMap E.ops P - effectReadoutMap E.ops Q = X + -Y := by
    dsimp [X, Y]
    abel
  rw [hXY]
  exact (traceNorm_add_le X (-Y)).trans (by
    have hneg : traceNorm (-Y) = traceNorm Y := by
      rw [show -Y = (-1 : ℂ) • Y by simp, traceNorm_smul]
      simp
    rw [hneg, two_mul]
    exact add_le_add (hC P hP) (hC Q hQ))

end POVM
