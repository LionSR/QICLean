/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.Peripheral.Irreducible.ClosureFixedPointKraus
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Channel.Peripheral.Spectrum.Spectrum
import QICLean.Channel.Schwarz.Basic

/-!
# Finite-Kraus specializations of peripheral cyclicity

This historical declaration retains its signature. Cyclicity delegates to the
abstract Schwarz product-closure theorem `SchwarzMap.peripheralEigenvalues_mul_mem`
and the common finite-set argument. The source-general four-clause result,
including the order bound, is `SchwarzMap.wolf_theorem_6_6` in
`AbstractEigenvectors`.

## References

* Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem 6.6.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Finset Complex

namespace Kraus

variable {ι : Type*} [Fintype ι] {D : ℕ}

/-- Cyclicity for a finite Kraus map, by the common finite-set theorem.
Wolf's source-general result with all four clauses and the order bound is
`SchwarzMap.wolf_theorem_6_6`. The historical stationary-weight arguments are
retained for downstream compatibility. -/
theorem peripheralEigenvalues_eq_range_primitiveRoot [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (h_unital : Kraus.IsUnital (ι := ι) (n := Fin D) K)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (hfix : Kraus.adjointMap K ρ = ρ)
    (hIrr : IsIrreducibleMap (Kraus.mapLM K)) :
    let E := Kraus.mapLM K
    let hfin := peripheralEigenvalues_finite (f := E)
    let m := hfin.toFinset.card
    0 < m ∧
    ∃ (γ : ℂ), IsPrimitiveRoot γ m ∧
      peripheralEigenvalues E = Set.range (fun j : Fin m => γ ^ (j : ℕ)) := by
  have _ := hρ
  have _ := hfix
  have hOne : Kraus.mapLM K 1 = 1 := by
    simpa only [Kraus.mapLM_apply] using Kraus.map_one_of_isUnital K h_unital
  obtain ⟨hm, -, hγ, hperiph⟩ :=
    peripheralEigenvalues_eq_range_exp_of_mul_mem (Kraus.mapLM K)
      (one_mem_peripheralEigenvalues (Kraus.mapLM K) 1 hOne one_ne_zero)
      (fun _ _ hμ hν => SchwarzMap.peripheralEigenvalues_mul_mem (Kraus.mapLM K)
        (Kraus.isPositiveMap_mapLM K) hOne (Kraus.mapLM_isSchwarzMap K h_unital) hIrr hμ hν)
  exact ⟨hm, _, hγ, hperiph⟩

end Kraus
