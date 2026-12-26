/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Schwarz.AbstractMultiplicativeDomain
import QICLean.Channel.FixedPoint.Algebra.AbstractAlgebra

/-!
# Choi--Effros identities from fixed-point multiplicativity

In this file we prove a fixed-point-algebra form of the Choi--Effros projected-product
identities for an idempotent positive Schwarz map whose trace-pairing adjoint has a
positive definite fixed point.

## Main results

- `SchwarzMap.map_mem_multiplicativeDomain_of_idempotent`: every projected element lies
  in the multiplicative domain.
- `SchwarzMap.choi_effros_sandwich`: the product of two projected factors is itself fixed.
- `SchwarzMap.choi_effros_left`: if the left factor is already projected, then projecting the
  right factor does not change the final projected product.
- `SchwarzMap.choi_effros_right`: the symmetric statement for the right factor.
- `SchwarzMap.choi_effros_left_eq_right`: the left and right projected-product formulas agree.

The proof is short: idempotence makes `E(X)` and `E(Y)` fixed points, Wolf Theorem 6.12
places fixed points in the multiplicative domain, and the multiplicative-domain identities
from Chapter 5 give the projected-product formulas.

This is the version needed later for projected multiplications on ranges of idempotent
maps. The more general completely positive contractive projection theorem is not
formalized here.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

namespace SchwarzMap

variable {n : Type*}

local notation "Mat" => Matrix n n ℂ

private theorem map_fixes_range_of_idempotent
    (E : Mat →ₗ[ℂ] Mat) (hIdem : E ∘ₗ E = E) (X : Mat) :
    E (E X) = E X :=
  LinearMap.congr_fun hIdem X

variable [Fintype n]

/-- For an idempotent positive Schwarz map with a positive definite trace-adjoint fixed
point, every projected element lies in the multiplicative domain. -/
theorem map_mem_multiplicativeDomain_of_idempotent
    (E : Mat →ₗ[ℂ] Mat) (hEpos : IsPositiveMap E) (hE : IsSchwarzMap E)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : Matrix.traceAdjointMap E ρ = ρ)
    (hIdem : E ∘ₗ E = E) (X : Mat) :
    E X ∈ multiplicativeDomain E :=
  mem_multiplicativeDomain_of_mem_fixedPoints E hEpos hE hρ hρ_fix
    (map_fixes_range_of_idempotent E hIdem X)

/-- The product of two projected factors is itself fixed. -/
theorem choi_effros_sandwich
    (E : Mat →ₗ[ℂ] Mat) (hEpos : IsPositiveMap E) (hE : IsSchwarzMap E)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : Matrix.traceAdjointMap E ρ = ρ)
    (hIdem : E ∘ₗ E = E) (X Y : Mat) :
    E (E X * E Y) = E X * E Y := by
  have hEX_md := map_mem_multiplicativeDomain_of_idempotent E hEpos hE hρ hρ_fix hIdem X
  rw [hEX_md.2 (E Y), map_fixes_range_of_idempotent E hIdem X,
    map_fixes_range_of_idempotent E hIdem Y]

/-- Left absorption for the projected product attached to an idempotent Schwarz map. -/
theorem choi_effros_left
    (E : Mat →ₗ[ℂ] Mat) (hEpos : IsPositiveMap E) (hE : IsSchwarzMap E)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : Matrix.traceAdjointMap E ρ = ρ)
    (hIdem : E ∘ₗ E = E) (X Y : Mat) :
    E (E X * Y) = E (E X * E Y) := by
  have hEX_md := map_mem_multiplicativeDomain_of_idempotent E hEpos hE hρ hρ_fix hIdem X
  calc
    E (E X * Y) = E (E X) * E Y := hEX_md.2 Y
    _ = E X * E Y := by rw [map_fixes_range_of_idempotent E hIdem X]
    _ = E (E X * E Y) := (choi_effros_sandwich E hEpos hE hρ hρ_fix hIdem X Y).symm

/-- Right absorption for the projected product attached to an idempotent Schwarz map. -/
theorem choi_effros_right
    (E : Mat →ₗ[ℂ] Mat) (hEpos : IsPositiveMap E) (hE : IsSchwarzMap E)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : Matrix.traceAdjointMap E ρ = ρ)
    (hIdem : E ∘ₗ E = E) (X Y : Mat) :
    E (X * E Y) = E (E X * E Y) := by
  have hEY_md := map_mem_multiplicativeDomain_of_idempotent E hEpos hE hρ hρ_fix hIdem Y
  calc
    E (X * E Y) = E X * E (E Y) := hEY_md.1 X
    _ = E X * E Y := by rw [map_fixes_range_of_idempotent E hIdem Y]
    _ = E (E X * E Y) := (choi_effros_sandwich E hEpos hE hρ hρ_fix hIdem X Y).symm

/-- The left and right projected-product identities agree. -/
theorem choi_effros_left_eq_right
    (E : Mat →ₗ[ℂ] Mat) (hEpos : IsPositiveMap E) (hE : IsSchwarzMap E)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : Matrix.traceAdjointMap E ρ = ρ)
    (hIdem : E ∘ₗ E = E) (X Y : Mat) :
    E (E X * Y) = E (X * E Y) := by
  rw [choi_effros_left E hEpos hE hρ hρ_fix hIdem X Y,
    choi_effros_right E hEpos hE hρ hρ_fix hIdem X Y]

end SchwarzMap
