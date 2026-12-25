/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Hermitian.CornerCompression
public import QICLean.Channel.KrausMap.KrausAction
import Mathlib.Analysis.Matrix.Order

/-!
# Compression of a finite Kraus family to a projection corner

A finite matrix family supported on an orthogonal projection can be represented on the
support coordinates of that projection. The resulting family is trace-preserving when the
ambient normalization equals the projection. The support isometry identifies its Kraus map
and adjoint map with the corresponding ambient corner actions.

## Main results

* `Kraus.map_compressed_eq_conj`: Schrödinger-map intertwining for a compressed family.
* `Kraus.map_compressed_fixedPoint`: preservation of a supported fixed point under
  compression.
* `Kraus.exists_corner_compression_of_supported_projection`: compression of a supported
  finite Kraus family to the support matrix algebra.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder MatrixOrder
open Matrix Finset Complex

namespace Kraus

variable {ι : Type*} [Fintype ι] {D : ℕ}

/-- The Schrödinger map of a Kraus family compressed along `V` is the compression of the
ambient Schrödinger map after expanding its argument along `V`. -/
theorem map_compressed_eq_conj {n : ℕ}
    (A : ι → MatrixAlg D) (C : ι → MatrixAlg n)
    (V : Matrix (Fin D) (Fin n) ℂ)
    (hC : ∀ i : ι, C i = Vᴴ * A i * V) (Z : MatrixAlg n) :
    map C Z = Vᴴ * map A (V * Z * Vᴴ) * V := by
  calc
    map C Z = ∑ i : ι, C i * Z * (C i)ᴴ := by rw [map_apply]
    _ = ∑ i : ι, Vᴴ * (A i * (V * Z * Vᴴ) * (A i)ᴴ) * V := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hCiH : (C i)ᴴ = Vᴴ * (A i)ᴴ * V := by
        rw [hC i]
        simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      rw [hCiH, hC i]
      simp [Matrix.mul_assoc]
    _ = Vᴴ * (∑ i : ι, A i * (V * Z * Vᴴ) * (A i)ᴴ) * V := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = Vᴴ * map A (V * Z * Vᴴ) * V := by rw [map_apply]

/-- Compression along `V` preserves a fixed point supported on the range projection
`V * Vᴴ`. -/
theorem map_compressed_fixedPoint {n : ℕ}
    (A : ι → MatrixAlg D) (C : ι → MatrixAlg n)
    (V : Matrix (Fin D) (Fin n) ℂ) (P X : MatrixAlg D)
    (hC : ∀ i : ι, C i = Vᴴ * A i * V) (hVVt : V * Vᴴ = P)
    (hXmem : P * X * P = X) (hXfix : map A X = X) :
    map C (Vᴴ * X * V) = Vᴴ * X * V := by
  calc
    map C (Vᴴ * X * V) = Vᴴ * map A (V * (Vᴴ * X * V) * Vᴴ) * V :=
      map_compressed_eq_conj A C V hC _
    _ = Vᴴ * map A X * V := by
      rw [show V * (Vᴴ * X * V) * Vᴴ = X by
        calc
          V * (Vᴴ * X * V) * Vᴴ = (V * Vᴴ) * X * (V * Vᴴ) := by
            simp [Matrix.mul_assoc]
          _ = P * X * P := by rw [hVVt]
          _ = X := hXmem]
    _ = Vᴴ * X * V := by rw [hXfix]

/-- Compress a finite matrix family supported on an orthogonal projection to the support
matrix algebra. The result includes the corner equivalence, its support isometry, the
trace-preserving normalization, the adjoint-map intertwining, and the algebraic identities
needed to move between the compressed and ambient corners. -/
theorem exists_corner_compression_of_supported_projection
    (A : ι → MatrixAlg D) (P : MatrixAlg D)
    (hP : IsOrthogonalProjection P)
    (hSupp : ∀ i : ι, P * A i * P = A i)
    (hTP : ∑ i : ι, (A i)ᴴ * A i = P) :
    ∃ (n : ℕ) (C : ι → MatrixAlg n)
      (φ : MatrixAlg n ≃ₗ[ℂ] cornerSubmodule P)
      (V : Matrix (Fin D) (Fin n) ℂ),
      ((n : ℂ) = Matrix.trace P) ∧
      IsTP C ∧
      (∀ X : MatrixAlg n,
        (φ (adjointMap C X)).val = adjointMap A (φ X).val) ∧
      (∀ X Y : MatrixAlg n, (φ (X * Y)).val = (φ X).val * (φ Y).val) ∧
      (∀ X : MatrixAlg n, (φ Xᴴ).val = ((φ X).val)ᴴ) ∧
      (∀ i : ι, (φ (C i)).val = A i) ∧
      (∀ i : ι, C i = Vᴴ * A i * V) ∧
      Vᴴ * V = 1 ∧
      V * Vᴴ = P ∧
      (∀ X : MatrixAlg n, (φ X).val = V * X * Vᴴ) := by
  obtain ⟨n, V, htrace, hV, hVP⟩ := hP.exists_support_isometry
  let φ := cornerCompressionLinearEquiv V hV hVP
  have hmul (X Y : MatrixAlg n) : (φ (X * Y)).val = (φ X).val * (φ Y).val :=
    cornerCompressionLinearEquiv_mul_coe V hV hVP X Y
  have hstar (X : MatrixAlg n) : (φ Xᴴ).val = ((φ X).val)ᴴ :=
    cornerCompressionLinearEquiv_conjTranspose_coe V hV hVP X
  let C : ι → MatrixAlg n := fun i ↦ φ.symm ⟨A i, hSupp i⟩
  have hC (i : ι) : (φ (C i)).val = A i := congrArg Subtype.val (φ.apply_symm_apply _)
  have hadj (X : MatrixAlg n) : (φ (adjointMap C X)).val = adjointMap A (φ X).val := by
    simp only [adjointMap_apply, map_sum, Submodule.coe_sum, hmul, hstar, hC]
  have hone : (φ 1).val = P := by
    rw [cornerCompressionLinearEquiv_apply_coe, Matrix.mul_one, hVP]
  refine ⟨n, C, φ, V, htrace, ?_, hadj, hmul, hstar, hC, fun _ ↦ rfl, hV, hVP, fun _ ↦ rfl⟩
  change ∑ i, (C i)ᴴ * C i = 1
  refine φ.injective (Subtype.ext ?_)
  simp only [map_sum, Submodule.coe_sum, hmul, hstar, hC, hTP, hone]

end Kraus
