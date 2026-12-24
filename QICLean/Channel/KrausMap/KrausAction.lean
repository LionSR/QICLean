/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.Order

/-!
# The action of a finite Kraus family

For a finite family of matrices `K : ι → Matrix n n ℂ` this file defines the Kraus map
$X \mapsto \sum_i K_i X K_i^\dagger$, its adjoint $X \mapsto \sum_i K_i^\dagger X K_i$, their
linear-map versions, and the unitality and trace-preservation conditions on the family.

## Main declarations

* `Kraus.map`, `Kraus.mapLM`: the Kraus map of a family.
* `Kraus.adjointMap`, `Kraus.adjointMapLM`: its adjoint for the trace pairing.
* `Kraus.IsUnital`, `Kraus.IsTP`: the conditions `∑ᵢ Kᵢ Kᵢ† = 1` and `∑ᵢ Kᵢ† Kᵢ = 1`.
* `Kraus.trace_map_of_isTP`, `Kraus.isUnital_conjTranspose`: trace preservation and
  adjoint unitality of trace-preserving Kraus families.
* `Kraus.trace_mul_map_eq_trace_adjointMap_mul`: `tr(ρ · E(X)) = tr(E†(ρ) · X)`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder BigOperators

namespace Kraus

open Matrix Finset Complex

variable {ι m n : Type*}
variable [Fintype ι]

/-- Apply a rectangular Kraus map: `map K X = ∑ᵢ Kᵢ X Kᵢ†`,
sending `M_n(ℂ)` to `M_m(ℂ)`. -/
noncomputable def map [Fintype n] (K : ι → Matrix m n ℂ) (X : Matrix n n ℂ) :
    Matrix m m ℂ :=
  ∑ i : ι, K i * X * (K i)ᴴ

lemma map_apply [Fintype n] (K : ι → Matrix m n ℂ) (X : Matrix n n ℂ) :
    map K X = ∑ i : ι, K i * X * (K i)ᴴ := rfl

/-- The rectangular Kraus map as a `ℂ`-linear map: `mapLM K X = ∑ᵢ Kᵢ X Kᵢ†`. -/
noncomputable def mapLM [Fintype n] (K : ι → Matrix m n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun := map K
  map_add' X Y := by
    simp only [map, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [map, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]

@[simp] lemma mapLM_apply [Fintype n] (K : ι → Matrix m n ℂ) (X : Matrix n n ℂ) :
    mapLM K X = map K X := rfl

/-- Relabeling a finite rectangular Kraus family along an equivalence does not change its
Kraus map. -/
theorem mapLM_equiv {ι' : Type*} [Fintype ι'] [Fintype n]
    (e : ι ≃ ι') (K : ι → Matrix m n ℂ) :
    mapLM (fun j : ι' => K (e.symm j)) = mapLM K := by
  apply LinearMap.ext
  intro X
  exact Equiv.sum_comp e.symm (fun i : ι => K i * X * (K i)ᴴ)

/-- Apply the adjoint rectangular Kraus map: `adjointMap K X = ∑ᵢ Kᵢ† X Kᵢ`. -/
noncomputable def adjointMap [Fintype m] (K : ι → Matrix m n ℂ) (X : Matrix m m ℂ) :
    Matrix n n ℂ :=
  ∑ i : ι, (K i)ᴴ * X * K i

lemma adjointMap_apply [Fintype m] (K : ι → Matrix m n ℂ) (X : Matrix m m ℂ) :
    adjointMap K X = ∑ i : ι, (K i)ᴴ * X * K i := rfl

/-- The adjoint Kraus map of the conjugate-transposed family is the Kraus map of the
original family. -/
@[simp] theorem adjointMap_conjTranspose_eq_map [Fintype n]
    (K : ι → Matrix m n ℂ) (X : Matrix n n ℂ) :
    adjointMap (fun i => (K i)ᴴ) X = map K X := by
  simp [adjointMap, map, Matrix.conjTranspose_conjTranspose]

/-- The adjoint rectangular Kraus map as a `ℂ`-linear map:
`adjointMapLM K X = ∑ᵢ Kᵢ† X Kᵢ`. -/
noncomputable def adjointMapLM [Fintype m] (K : ι → Matrix m n ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := adjointMap K
  map_add' X Y := by
    simp only [adjointMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [adjointMap, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]

@[simp] lemma adjointMapLM_apply [Fintype m] (K : ι → Matrix m n ℂ) (X : Matrix m m ℂ) :
    adjointMapLM K X = adjointMap K X := rfl

/-- Unitality: `∑ᵢ Kᵢ Kᵢ† = I`. -/
def IsUnital [Fintype n] [DecidableEq n] (K : ι → Matrix n n ℂ) : Prop :=
  ∑ i : ι, K i * (K i)ᴴ = 1

/-- Trace-preserving condition: `∑ᵢ Kᵢ† Kᵢ = I`, for a finite family of matrices
`Kᵢ : ℂ^n → ℂ^m`. This is the one notion of trace preservation of a Kraus family: the bundled
`KrausFamily.IsTP` is this condition on the operators of the family. Wolf, *Quantum Channels &
Operations*, Thm. 2.1. -/
def IsTP [Fintype m] [DecidableEq n] (K : ι → Matrix m n ℂ) : Prop :=
  ∑ i : ι, (K i)ᴴ * K i = 1

@[simp]
theorem map_one_of_isUnital [Fintype n] [DecidableEq n]
    (K : ι → Matrix n n ℂ) (h : IsUnital K) :
    map K (1 : Matrix n n ℂ) = 1 := by
  -- Reduce directly to unitality.
  simpa [map, IsUnital, Matrix.mul_one] using h

/-- Conjugate-transpose commutes with a rectangular Kraus map. -/
theorem map_conjTranspose [Fintype n] (K : ι → Matrix m n ℂ) (X : Matrix n n ℂ) :
    (map K X)ᴴ = map K Xᴴ := by
  classical
  simp [map, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Conjugate-transpose commutes with an adjoint rectangular Kraus map. -/
theorem adjointMap_conjTranspose [Fintype m] (K : ι → Matrix m n ℂ) (X : Matrix m m ℂ) :
    adjointMap K Xᴴ = (adjointMap K X)ᴴ := by
  classical
  simp only [adjointMap, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Scalar-linearity of a rectangular Kraus map. -/
theorem map_smul [Fintype n] (K : ι → Matrix m n ℂ) (c : ℂ) (X : Matrix n n ℂ) :
    map K (c • X) = c • map K X := by
  simp only [map, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **Weighted trace / adjointness identity** for rectangular Kraus maps:

`tr(ρ · E(X)) = tr(E†(ρ) · X)`. -/
theorem trace_mul_map_eq_trace_adjointMap_mul [Fintype m] [Fintype n]
    (K : ι → Matrix m n ℂ) (ρ : Matrix m m ℂ) (X : Matrix n n ℂ) :
    Matrix.trace (ρ * map K X) = Matrix.trace (adjointMap K ρ * X) := by
  classical
  -- Expand both sides to a sum over the Kraus index and use cyclicity termwise.
  simp only [map, adjointMap, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_assoc]
  refine Finset.sum_congr rfl ?_
  intro i _
  calc
    Matrix.trace (ρ * (K i * (X * (K i)ᴴ)))
        = Matrix.trace ((ρ * K i) * X * (K i)ᴴ) := by
            simp [Matrix.mul_assoc]
    _ = Matrix.trace ((K i)ᴴ * (ρ * K i) * X) := by
            simpa using (Matrix.trace_mul_cycle (ρ * K i) X (K i)ᴴ)
    _ = Matrix.trace ((K i)ᴴ * (ρ * (K i * X))) := by
            simp [Matrix.mul_assoc]

/-- A trace-preserving rectangular Kraus family preserves the matrix trace. -/
theorem trace_map_of_isTP [Fintype m] [Fintype n] [DecidableEq n]
    (K : ι → Matrix m n ℂ) (h_tp : IsTP K) (X : Matrix n n ℂ) :
    Matrix.trace (map K X) = Matrix.trace X := by
  simp only [map, Matrix.trace_sum]
  conv_lhs => arg 2; ext i; rw [Matrix.trace_mul_cycle]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, show ∑ i : ι, (K i)ᴴ * K i = 1 from h_tp,
    Matrix.one_mul]

/-- The conjugate-transposed operators of a trace-preserving family form a unital family. -/
theorem isUnital_conjTranspose [Fintype n] [DecidableEq n]
    {K : ι → Matrix n n ℂ} (h : IsTP K) :
    IsUnital (fun i => (K i)ᴴ) := by
  change ∑ i, (K i)ᴴ * ((K i)ᴴ)ᴴ = 1
  simp only [Matrix.conjTranspose_conjTranspose]
  exact h

attribute [simp] map_apply adjointMap_apply

end Kraus
