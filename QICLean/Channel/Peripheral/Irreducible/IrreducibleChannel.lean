/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Peripheral.Spectrum.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import QICLean.Channel.Irreducible.Basic
public import QICLean.Channel.Schwarz.AbstractMultiplicativeDomain
import QICLean.Spectral.Radius.PowerDecay
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Channel.FixedPoint.MeanErgodic.MeanErgodicAdjoint
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.Irreducible.CollatzWielandt
import QICLean.Channel.Irreducible.Ergodicity
import QICLean.Channel.Determinant.Bound
import QICLean.Channel.Schwarz.TwoPositive

/-!
# Channel-level formulations for peripheral spectrum and primitivity

This file collects the general positive-map and channel-level results on the
peripheral spectrum from Wolf Chapter 6.

## Main results

* `IsPositiveMap.fixedPoint_eq_zero_of_trace_eq_zero_of_irreducible`:
  for an irreducible positive trace-preserving map, any fixed point with trace
  `0` is `0`
* `IsPositiveMap.peripheral_isRootOfUnity_of_irreducible_of_traceAdjoint_schwarz`:
  peripheral eigenvalues of an irreducible positive trace-preserving map whose
  trace adjoint satisfies the Schwarz inequality are roots of unity;
  `IsChannel.peripheral_isRootOfUnity_of_irreducible` is the case of a channel
* `compl_eigenvalue_norm_lt_one_of_primitive_of_irreducible_channel`:
  every eigenvalue of the complementary map has modulus below one
* `spectralRadius_compl_lt_one_of_primitive_fixedPoint_of_irreducible_channel`:
  primitive irreducible channels have a strict complementary spectral-radius gap

The roots-of-unity proof passes directly to the bilinear trace-pairing adjoint:
trace preservation makes the trace adjoint unital, positivity and irreducibility
pass across the trace pairing, the bilinear trace adjoint has the same
eigenvalues as the original map, and `SchwarzMap.peripheral_isRootOfUnity`
applies directly.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Operator ComplexOrder MatrixOrder BigOperators NNReal ENNReal
open Matrix Finset Complex

noncomputable section

variable {D : ℕ}

/-- For an irreducible positive trace-preserving map, any fixed point with
trace `0` is the zero matrix. -/
theorem IsPositiveMap.fixedPoint_eq_zero_of_trace_eq_zero_of_irreducible
    [NeZero D]
    {E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hE : IsPositiveMap E) (hTP : IsTracePreservingMap E)
    (hIrr : IsIrreducibleMap E)
    (X : Matrix (Fin D) (Fin D) ℂ)
    (hXfix : E X = X)
    (htrX : Matrix.trace X = 0) :
    X = 0 := by
  obtain ⟨σ, hσ_mem, hσ_pd, hσ_fix, -⟩ :=
    IsPositiveMap.exists_unique_density_fixedPoint_of_irreducible E hE hTP hIrr
  obtain ⟨c, rfl⟩ := eigenvector_eq_smul_of_irreducible_positive E hE hIrr
    zero_le_one hσ_pd (by simpa using hσ_fix) (by simpa using hXfix)
  rw [Matrix.trace_smul, hσ_mem.2, smul_eq_mul, mul_one] at htrX
  simp [htrX]

/-- Peripheral eigenvalues of an irreducible positive trace-preserving map
whose trace adjoint satisfies the Schwarz inequality are roots of unity.

Trace preservation makes the trace-pairing adjoint `E*` unital, positivity and
irreducibility pass to `E*`, and the bilinear trace adjoint has the same
eigenvalues as `E`, so `SchwarzMap.peripheral_isRootOfUnity` applies directly.

Source: Wolf, *Quantum Channels & Operations*, Theorem 6.6(1) applied to the
trace-pairing adjoint. -/
theorem IsPositiveMap.peripheral_isRootOfUnity_of_irreducible_of_traceAdjoint_schwarz
    [NeZero D]
    {E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hE : IsPositiveMap E) (hTP : IsTracePreservingMap E)
    (hIrr : IsIrreducibleMap E)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap E)) :
    ∀ μ : ℂ, μ ∈ peripheralEigenvalues E → ∃ p : ℕ, 0 < p ∧ μ ^ p = 1 := by
  intro μ hμ
  exact SchwarzMap.peripheral_isRootOfUnity (Matrix.traceAdjointMap E)
    hE.traceAdjointMap (isTracePreservingMap_iff_traceAdjointMap_one.mp hTP)
    hSchwarz (hIrr.traceAdjointMap hE)
    ⟨(Matrix.traceAdjointMap_hasEigenvalue_iff E μ).mpr hμ.1, hμ.2⟩

/-- Peripheral eigenvalues of an irreducible channel are roots of unity: complete positivity gives
the Schwarz inequality for the trace adjoint. -/
theorem IsChannel.peripheral_isRootOfUnity_of_irreducible [NeZero D]
    {E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hE : IsChannel E) (hIrr : IsIrreducibleMap E) {μ : ℂ} (hμ : μ ∈ peripheralEigenvalues E) :
    ∃ p : ℕ, 0 < p ∧ μ ^ p = 1 := by
  refine hE.pos.peripheral_isRootOfUnity_of_irreducible_of_traceAdjoint_schwarz hE.tp hIrr
    (fun Y ↦ ?_) μ hμ
  simpa only [hE.cp.traceAdjointMap.isPositiveMap.map_conjTranspose Y] using
    hE.cp.traceAdjointMap.kadison_schwarz_of_map_one_eq_one hE.traceAdjointMap_one Y

/-- Channel-level formulation for `compl_eigenvalue_norm_lt_one_of_primitive`.

For an irreducible channel, the auxiliary hypotheses needed by the general
complementary-gap lemma are automatic: channel eigenvalues have norm at most `1`,
and trace-zero fixed points vanish by irreducibility. -/
theorem compl_eigenvalue_norm_lt_one_of_primitive_of_irreducible_channel
    [NeZero D]
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hE : IsChannel E) (hIrr : IsIrreducibleMap E)
    (ρ : Matrix (Fin D) (Fin D) ℂ)
    (_hρ_fix : E ρ = ρ) (_hρ_ne : ρ ≠ 0)
    (htr : Matrix.trace ρ ≠ 0)
    (hPrim : IsPrimitive E)
    (ν : ℂ) (hν : Module.End.HasEigenvalue (E - fixedPointProj ρ htr) ν) :
    ‖ν‖ < 1 :=
  _root_.compl_eigenvalue_norm_lt_one_of_primitive
    (E := E) (ρ := ρ) htr hE.tp hPrim
    (hE.pos.eigenvalue_norm_le_one_of_tracePreserving hE.tp)
    (IsPositiveMap.fixedPoint_eq_zero_of_trace_eq_zero_of_irreducible hE.pos hE.tp hIrr)
    ν hν

/-- A primitive irreducible channel has spectral radius less than one after subtracting
the projection onto any nonzero positive-semidefinite fixed point. -/
theorem spectralRadius_compl_lt_one_of_primitive_fixedPoint_of_irreducible_channel
    [NeZero D]
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hE : IsChannel E)
    (hIrr : IsIrreducibleMap E)
    (hPrim : IsPrimitive E)
    (ρ : Matrix (Fin D) (Fin D) ℂ)
    (hρ_psd : ρ.PosSemidef)
    (hρ_ne : ρ ≠ 0)
    (hρ_fix : E ρ = ρ) :
    ∃ htr : Matrix.trace ρ ≠ 0,
      spectralRadius ℂ
        ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
          (E - fixedPointProj (D := D) ρ htr)) < 1 := by
  have htr : Matrix.trace ρ ≠ 0 := by
    intro htr0
    exact hρ_ne ((Matrix.PosSemidef.trace_eq_zero_iff hρ_psd).1 htr0)
  refine ⟨htr, spectralRadius_lt_one_of_eigenvalues_lt_one
    (E - fixedPointProj (D := D) ρ htr) ?_⟩
  intro ν hν
  exact compl_eigenvalue_norm_lt_one_of_primitive_of_irreducible_channel
    E hE hIrr ρ hρ_fix hρ_ne htr hPrim ν hν
