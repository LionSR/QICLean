/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.Irreducible.FixedPointUniqueness
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Channel.Peripheral.Spectrum.Spectrum
import QICLean.Channel.Schwarz.Basic

/-!
# Peripheral roots of unity for finite Kraus maps

This file retains the finite-Kraus specialization of the roots-of-unity
conclusion in Wolf Theorem 6.6(1), delegating to the abstract Schwarz-map
product-closure theorem `SchwarzMap.peripheralEigenvalues_mul_mem`.

**Scope restriction (complete positivity and adjoint fixed point):** Wolf
Theorem 6.6 assumes an irreducible positive unital Schwarz map. This module
retains a finite-Kraus specialization carrying an adjoint fixed-point
argument for downstream compatibility. See
`docs/paper-gaps/wolf_thm6_6_kraus_scope.tex`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Finset Complex

namespace Kraus

/-- For irreducible unital Kraus maps with a positive definite adjoint fixed point,
all peripheral eigenvalues are roots of unity.

Delegates to `SchwarzMap.peripheralEigenvalues_mul_mem` and
`peripheral_isRootOfUnity_of_closed_powers`. The adjoint-weight arguments are
retained for downstream compatibility. -/
theorem peripheral_isRootOfUnity_of_irreducible_unital_of_adjoint_fixedPoint
    {ι : Type*} [Fintype ι] {D : ℕ} [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (h_unital : Kraus.IsUnital (ι := ι) (n := Fin D) K)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (hfix : Kraus.adjointMap K ρ = ρ)
    (hIrr : IsIrreducibleMap (Kraus.mapLM K)) :
    ∀ μ : ℂ,
      μ ∈ peripheralEigenvalues (Kraus.mapLM K) →
        ∃ p : ℕ, 0 < p ∧ μ ^ p = 1 := by
  have _ := hρ
  have _ := hfix
  have hOne : Kraus.mapLM K 1 = 1 := by
    simpa only [Kraus.mapLM_apply] using Kraus.map_one_of_isUnital K h_unital
  have hclosed :
      ∀ ν : ℂ, ν ∈ peripheralEigenvalues (Kraus.mapLM K) →
        ∀ n : ℕ, ν ^ n ∈ peripheralEigenvalues (Kraus.mapLM K) := by
    intro ν hν n
    induction n with
    | zero =>
        simpa using one_mem_peripheralEigenvalues (Kraus.mapLM K) 1 hOne one_ne_zero
    | succ k ih =>
        rw [pow_succ]
        exact SchwarzMap.peripheralEigenvalues_mul_mem (Kraus.mapLM K)
          (Kraus.isPositiveMap_mapLM K) hOne (Kraus.mapLM_isSchwarzMap K h_unital) hIrr ih hν
  intro μ hμ
  exact peripheral_isRootOfUnity_of_closed_powers
    (E := Kraus.mapLM K) (fun ν hν n _ => hclosed ν hν n) μ hμ

end Kraus
