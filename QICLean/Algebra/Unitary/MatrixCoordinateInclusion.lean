/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Coordinate inclusions

An injection between finite basis indices defines an isometric inclusion of
the corresponding complex coordinate spaces. These inclusions place two
coordinate spaces in a common direct sum, as in
arXiv:1010.3732, Section II.F.2, equation `eq:1d-sym:jointsym`, and characterize
the coordinate-subspace embeddings of arXiv:1001.3807, Section 7, lines
3008--3019.

Moved from TNLean, `TNLean/Algebra/MatrixCoordinateInclusion.lean` at commit
`49b78ed821` (Apache-2.0). The vector-action and range laws are adapted from
`TNLean/Algebra/EndpointEmbeddingMatrix.lean` and
`TNLean/PEPS/Injectivity/Multiplicity/SemiRegularBondSparseAction.lean` at
commit `3203f27710` (Apache-2.0), restated on `Matrix.coordinateInclusion`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-- The matrix sending each basis vector to its injected coordinate.
Source context: arXiv:1010.3732, Section II.F.2,
`eq:1d-sym:jointsym`, inclusions of the two summands. -/
def coordinateInclusion {n m : Type*} [DecidableEq m] (e : n ↪ m) : Matrix m n ℂ :=
  fun i j => if i = e j then 1 else 0

/-- A coordinate inclusion has orthonormal columns. Source context:
arXiv:1010.3732, Section II.F.2, `eq:1d-sym:jointsym`. -/
theorem coordinateInclusion_isometry {n m : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq n] (e : n ↪ m) :
    (coordinateInclusion e)ᴴ * coordinateInclusion e = 1 := by
  ext i j
  simp [coordinateInclusion, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, eq_comm]

/-- The adjoint of a coordinate inclusion extracts the selected rows.
Source context: arXiv:1010.3732, Section II.F.2,
`eq:1d-sym:jointsym`, restriction to a summand. -/
theorem conjTranspose_coordinateInclusion_mul
    {n m p : Type*} [Fintype m] [DecidableEq m]
    (e : n ↪ m) (A : Matrix m p ℂ) :
    (coordinateInclusion e)ᴴ * A = A.submatrix e id := by
  ext i j
  simp [coordinateInclusion, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Multiplication by a coordinate inclusion extracts the selected columns.
Source context: arXiv:1010.3732, Section II.F.2,
`eq:1d-sym:jointsym`, restriction to a summand. -/
theorem mul_coordinateInclusion
    {n m p : Type*} [Fintype m] [DecidableEq m]
    (e : n ↪ m) (A : Matrix p m ℂ) :
    A * coordinateInclusion e = A.submatrix id e := by
  ext i j
  simp [coordinateInclusion, Matrix.mul_apply]

/-- Compression by a coordinate inclusion selects its square submatrix.
Source context: arXiv:1010.3732, Section II.F.2,
`eq:1d-sym:jointsym`, compression to a summand. -/
theorem coordinateInclusion_compression
    {n m : Type*} [Fintype m] [DecidableEq m]
    (e : n ↪ m) (A : Matrix m m ℂ) :
    (coordinateInclusion e)ᴴ * A * coordinateInclusion e = A.submatrix e e := by
  rw [conjTranspose_coordinateInclusion_mul, mul_coordinateInclusion]
  rfl

/-- Projection onto the included coordinates fixes a matrix supported on
those rows. Source context: arXiv:1010.3732, Section II.F.2,
`eq:sym:omega-gamma`, endpoint support. -/
theorem coordinateInclusion_projection_mul_of_rowSupport
    {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (e : n ↪ m) (A : Matrix m p ℂ)
    (hA : ∀ i, i ∉ Set.range e → ∀ j, A i j = 0) :
    coordinateInclusion e * (coordinateInclusion e)ᴴ * A = A := by
  classical
  rw [Matrix.mul_assoc, conjTranspose_coordinateInclusion_mul]
  ext i j
  by_cases hi : i ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hi
    simp [coordinateInclusion, Matrix.mul_apply, e.injective.eq_iff]
  · simpa [coordinateInclusion, Matrix.mul_apply,
      show ∀ a, i ≠ e a from fun a h => hi ⟨a, h.symm⟩] using (hA i hi j).symm

/-- A row-supported square matrix intertwines the coordinate inclusion
with its compression. Source context: arXiv:1010.3732, Section II.F.2,
`eq:sym:omega-gamma`, restriction to the occupied endpoint summand. -/
theorem coordinateInclusion_intertwine_of_rowSupport
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (e : n ↪ m) (A : Matrix m m ℂ)
    (hA : ∀ i, i ∉ Set.range e → ∀ j, A i j = 0) :
    A * coordinateInclusion e = coordinateInclusion e * A.submatrix e e := by
  rw [← coordinateInclusion_compression e A, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    coordinateInclusion_projection_mul_of_rowSupport e A hA]

/-- A coordinate inclusion recovers each original coordinate at its image.
Source context: SCP10, arXiv:1001.3807, Section 7, lines 3008--3019. -/
theorem coordinateInclusion_mulVec_image {n m : Type*}
    [Fintype n] [DecidableEq m] (e : n ↪ m) (x : n → ℂ) (i : n) :
    (coordinateInclusion e *ᵥ x) (e i) = x i := by
  classical
  simp [Matrix.mulVec, dotProduct, coordinateInclusion, e.injective.eq_iff]

/-- A coordinate inclusion vanishes outside the embedded coordinate set.
Source context: SCP10, arXiv:1001.3807, Section 7, lines 3008--3019. -/
theorem coordinateInclusion_mulVec_eq_zero_of_notMem_range {n m : Type*}
    [Fintype n] [DecidableEq m] (e : n ↪ m) (x : n → ℂ) (a : m)
    (ha : a ∉ Set.range e) : (coordinateInclusion e *ᵥ x) a = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  have hne : a ≠ e b := fun h ↦ ha ⟨b, h.symm⟩
  simp [coordinateInclusion, hne]

/-- The adjoint of a coordinate inclusion restricts a vector to the included coordinates.
Source context: SCP10, arXiv:1001.3807, Section 7, lines 3008--3019. -/
theorem conjTranspose_coordinateInclusion_mulVec {n m : Type*}
    [Fintype m] [DecidableEq m] (e : n ↪ m) (x : m → ℂ) (i : n) :
    ((coordinateInclusion e)ᴴ *ᵥ x) i = x (e i) := by
  simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, coordinateInclusion]

/-- The range of a coordinate inclusion consists precisely of vectors vanishing off the
included coordinates. Source context: SCP10, arXiv:1001.3807, Section 7, lines 3008--3019. -/
theorem mem_range_coordinateInclusion_iff {n m : Type*}
    [Fintype n] [DecidableEq m] (e : n ↪ m) (ψ : m → ℂ) :
    ψ ∈ (Matrix.mulVecLin (coordinateInclusion e)).range ↔
      ∀ a, a ∉ Set.range e → ψ a = 0 := by
  constructor
  · rintro ⟨χ, rfl⟩ a ha
    exact coordinateInclusion_mulVec_eq_zero_of_notMem_range e χ a ha
  · intro hψ
    refine ⟨fun b ↦ ψ (e b), ?_⟩
    funext a
    by_cases ha : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := ha
      exact coordinateInclusion_mulVec_image e _ b
    · exact (coordinateInclusion_mulVec_eq_zero_of_notMem_range e _ a ha).trans
        (hψ a ha).symm

/-- The adjoint of a coordinate bijection is the coordinate inclusion of its inverse. -/
theorem conjTranspose_coordinateInclusion_equiv {n m : Type*}
    [DecidableEq n] [DecidableEq m] (e : n ≃ m) :
    (coordinateInclusion e.toEmbedding)ᴴ = coordinateInclusion e.symm.toEmbedding := by
  ext i j
  simp [coordinateInclusion, Matrix.conjTranspose_apply, Equiv.eq_symm_apply, eq_comm]

/-- A coordinate bijection acts on vectors by precomposition with its inverse. -/
theorem coordinateInclusion_equiv_mulVec {n m : Type*}
    [Fintype n] [DecidableEq m] (e : n ≃ m) (x : n → ℂ) (y : m) :
    (coordinateInclusion e.toEmbedding *ᵥ x) y = x (e.symm y) := by
  simpa using coordinateInclusion_mulVec_image e.toEmbedding x (e.symm y)

end Matrix
