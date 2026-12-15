/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Order.ComplexPhasePositivity
import QICLean.Channel.Peripheral.Irreducible.PeripheralUnitary
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Peripheral eigenvalue group structure for finite Kraus maps

This file retains the finite-Kraus specializations of the cyclic-group and
multiplicity-one conclusions of Wolf Theorem 6.6 for downstream compatibility,
delegating directly to the source-general Schwarz-map theorems in
`AbstractEigenvectors`.

**Scope restriction (complete positivity and adjoint fixed point):** Wolf
Theorem 6.6 assumes an irreducible positive unital Schwarz map. The declarations
here retain finite-Kraus signatures carrying an adjoint fixed-point argument.
See `docs/paper-gaps/wolf_thm6_6_kraus_scope.tex`.

## Main results

* `peripheral_eigenvalues_cyclic_structure` — the cyclic group structure
* `peripheral_eigenvalue_multiplicity_one` — each eigenvalue has multiplicity 1

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 6.2, Theorem 6.6]
* [Evans, Høegh-Krohn, *Spectral properties of positive maps*, 1978]
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Finset Complex

variable {D : ℕ}

namespace PeripheralSpectrum

/-- **The peripheral eigenvalues form a cyclic group** for a finite Kraus map.

Delegates to `SchwarzMap.peripheralEigenvalues_mul_mem` and the common
finite-set cyclicity theorem. The adjoint-weight arguments are retained for
downstream compatibility. -/
theorem peripheral_eigenvalues_cyclic_structure
    {ι : Type*} [Fintype ι] [NeZero D]
    (K : ι → MatrixAlg D)
    (hUnital : Kraus.IsUnital (ι := ι) (n := Fin D) K)
    (ρ : MatrixAlg D) (hρ : ρ.PosDef)
    (hρfix : Kraus.adjointMap K ρ = ρ)
    (hIrr : IsIrreducibleMap (Kraus.mapLM K)) :
    ∃ (m : ℕ) (γ : ℂ),
      0 < m ∧
      IsPrimitiveRoot γ m ∧
      peripheralEigenvalues (Kraus.mapLM K) =
        {z : ℂ | ∃ k : Fin m, z = γ ^ (k : ℕ)} := by
  have _ := hρ
  have _ := hρfix
  have hOne : Kraus.mapLM K 1 = 1 := by
    simpa only [Kraus.mapLM_apply] using Kraus.map_one_of_isUnital K hUnital
  obtain ⟨hm, -, hγprim, hperiph⟩ :=
    peripheralEigenvalues_eq_range_exp_of_mul_mem (Kraus.mapLM K)
      (one_mem_peripheralEigenvalues (Kraus.mapLM K) 1 hOne one_ne_zero)
      (fun _ _ hμ hν => SchwarzMap.peripheralEigenvalues_mul_mem (Kraus.mapLM K)
        (Kraus.isPositiveMap_mapLM K) hOne (Kraus.mapLM_isSchwarzMap K hUnital) hIrr hμ hν)
  refine ⟨_, _, hm, hγprim, hperiph.trans ?_⟩
  ext z
  simp [Set.mem_range, eq_comm]

/-- **Each peripheral eigenvalue has multiplicity 1** (Wolf Theorem 6.6).

Delegates to `SchwarzMap.peripheral_eigenspace_finrank_eq_one`. The
adjoint-weight arguments are retained for downstream compatibility. -/
theorem peripheral_eigenvalue_multiplicity_one
    {ι : Type*} [Fintype ι] [NeZero D]
    (K : ι → MatrixAlg D)
    (hUnital : Kraus.IsUnital (ι := ι) (n := Fin D) K)
    (ρ : MatrixAlg D) (hρ : ρ.PosDef)
    (hρfix : Kraus.adjointMap K ρ = ρ)
    (hIrr : IsIrreducibleMap (Kraus.mapLM K))
    {γ : ℂ}
    (hγ : γ ∈ peripheralEigenvalues (Kraus.mapLM K)) :
    Module.finrank ℂ
      (Module.End.eigenspace (Kraus.mapLM K) γ) = 1 := by
  have _ := hρ
  have _ := hρfix
  exact SchwarzMap.peripheral_eigenspace_finrank_eq_one (Kraus.mapLM K)
    (Kraus.isPositiveMap_mapLM K)
    (by simpa only [Kraus.mapLM_apply] using Kraus.map_one_of_isUnital K hUnital)
    (Kraus.mapLM_isSchwarzMap K hUnital) hIrr hγ

end PeripheralSpectrum
