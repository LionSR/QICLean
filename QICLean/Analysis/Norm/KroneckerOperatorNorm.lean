/-
Copyright (c) 2026 TNLean and QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors, QICLean contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Matrix.KroneckerEmbed
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Analysis.Norm.RootChannel

/-!
# Operator norm after tensoring with an identity

Tensoring a square complex matrix with the identity of a nonempty finite space
preserves its Euclidean operator norm. The matrix space itself may have dimension zero.

The conclusion strengthens the reverse inequality proved in
`TNLean/MPS/AreaLaw/ViableSet/Gluing.lean`, commit
`111c9fe461af184e1aa20be8091ec1d1a775a68a`. The proof uses the existing
Kronecker star-algebra homomorphism and Mathlib's isometry theorem for injective
complex C-star-algebra homomorphisms, instead of extracting an isometric corner.

For rectangular matrices, tensoring with an identity on either side does not increase the
operator norm, and the operator norm is multiplicative for Kronecker products, with no
nonemptiness hypothesis. `Matrix.l2_opNorm_one_kronecker_le` is taken from TNLean,
`TNLean/Algebra/MatrixKroneckerContraction.lean` at commit `868d2c9`, where it is
`l2_opNorm_one_kronecker_rect_le`.

## Main results

* `Matrix.l2_opNorm_one_kronecker`, `Matrix.l2_opNorm_kronecker_one` — equality for a square
  matrix and a nonempty identity.
* `Matrix.l2_opNorm_one_kronecker_le` — `‖1 ⊗ B‖ ≤ ‖B‖`.
* `Matrix.exists_unit_toEuclideanLin_norm_eq_l2_opNorm` — attainment on a unit vector.
* `Matrix.l2_opNorm_kronecker` — `‖A ⊗ B‖ = ‖A‖ ‖B‖`.
-/

@[expose] public section

open scoped Kronecker Matrix.Norms.L2Operator

namespace Matrix

/-- Tensoring a complex matrix with an identity on a nonempty finite space preserves
its Euclidean operator norm, including when the matrix has no rows or columns. -/
theorem l2_opNorm_one_kronecker {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] (K : Matrix Y Y ℂ) :
    ‖(1 : Matrix X X ℂ) ⊗ₖ K‖ = ‖K‖ := by
  change ‖rightKroneckerEmbed (m := X) K‖ = ‖K‖
  apply NonUnitalStarAlgHom.norm_map
  intro A B h
  ext i j
  simpa using congrFun (congrFun h (Classical.choice ‹Nonempty X›, i))
    (Classical.choice ‹Nonempty X›, j)

/-- Transposition preserves the Hilbert-space operator norm of a square complex matrix. -/
theorem l2_opNorm_transpose {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℂ) : ‖Aᵀ‖ = ‖A‖ := by
  let f : Matrix X X ℂ →⋆ₐ[ℂ] (Matrix X X ℂ)ᵐᵒᵖ :=
    { (transposeAlgEquiv X ℂ ℂ).toAlgHom with
      map_star' := fun A ↦ by
        apply MulOpposite.unop_injective
        rfl }
  exact NonUnitalStarAlgHom.norm_map f (transposeAlgEquiv X ℂ ℂ).injective A

/-- Tensoring with an identity on the right preserves the operator norm. -/
theorem l2_opNorm_kronecker_one {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty Y] (K : Matrix X X ℂ) :
    ‖K ⊗ₖ (1 : Matrix Y Y ℂ)‖ = ‖K‖ := by
  change ‖leftKroneckerEmbed (n := Y) K‖ = ‖K‖
  apply NonUnitalStarAlgHom.norm_map
  intro A B h
  ext i j
  simpa using congrFun (congrFun h (i, Classical.choice ‹Nonempty Y›))
    (j, Classical.choice ‹Nonempty Y›)

/-- Tensoring a rectangular matrix with an identity on the left does not increase its
operator norm. -/
theorem l2_opNorm_one_kronecker_le {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] (B : Matrix m n ℂ) :
    ‖(1 : Matrix κ κ ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
  have h : (1 : Matrix κ κ ℂ) ⊗ₖ B =
      reindex (Equiv.prodComm m κ) (Equiv.prodComm n κ) (B ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [kroneckerMap_apply, mul_comm]
  rw [h]
  exact (l2_opNorm_reindex_le _ _ _).trans (l2_opNorm_kronecker_one_le B)

/-- Every rectangular matrix with a nonempty input space attains its Euclidean
operator norm at a unit vector, even if the matrix or output space is zero. -/
theorem exists_unit_toEuclideanLin_norm_eq_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n ℂ) :
    ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ ‖toEuclideanLin A x‖ = ‖A‖ := by
  let T := toEuclideanLin.trans LinearMap.toContinuousLinearMap A
  have hs : (Metric.sphere (0 : EuclideanSpace ℂ n) 1).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact ⟨EuclideanSpace.single i 1, by simp⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn hs
    (T.continuous.norm.continuousOn)
  rw [Metric.mem_sphere, dist_zero_right] at hx
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · change ‖T x‖ ≤ ‖T‖
    simpa only [hx, mul_one] using T.le_opNorm x
  · change ‖T‖ ≤ ‖T x‖
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro y hy
    exact hmax (by simpa only [Metric.mem_sphere, dist_zero_right] using hy)

private theorem norm_toLp_prod {α β : Type*} [Fintype α] [Fintype β]
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    ‖(WithLp.toLp 2 fun r : α × β ↦ u r.1 * v r.2 : EuclideanSpace ℂ (α × β))‖ = ‖u‖ * ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  congr 1
  simp only [Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul_sum]

/-- The Euclidean operator norm is multiplicative for rectangular Kronecker
products, with no restriction on any of the four dimensions. -/
theorem l2_opNorm_kronecker {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] [DecidableEq q] (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    ‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have hA : A = 0 := Subsingleton.elim _ _
    simp [hA]
  rcases isEmpty_or_nonempty q with hq | hq
  · have hB : B = 0 := Subsingleton.elim _ _
    simp [hB]
  have hle : ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
    classical
    have h : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix p p ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [h]
    exact (l2_opNorm_mul _ _).trans (mul_le_mul (l2_opNorm_kronecker_one_le A)
      (l2_opNorm_one_kronecker_le B) (norm_nonneg _) (norm_nonneg _))
  obtain ⟨x, hx, hxA⟩ := exists_unit_toEuclideanLin_norm_eq_l2_opNorm A
  obtain ⟨y, hy, hyB⟩ := exists_unit_toEuclideanLin_norm_eq_l2_opNorm B
  let xy : EuclideanSpace ℂ (n × q) := WithLp.toLp 2 fun r ↦ x r.1 * y r.2
  have hxy : ‖xy‖ = 1 := by
    simpa only [xy, hx, hy, one_mul] using norm_toLp_prod x y
  have happly : toEuclideanLin (A ⊗ₖ B) xy =
      WithLp.toLp 2 fun r : m × p ↦ toEuclideanLin A x r.1 * toEuclideanLin B y r.2 := by
    ext ⟨i, j⟩
    simp only [toLpLin_apply, PiLp.toLp_apply, xy, mulVec, dotProduct, kroneckerMap_apply,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  apply le_antisymm hle
  have h := (toEuclideanLin.trans LinearMap.toContinuousLinearMap (A ⊗ₖ B)).le_opNorm xy
  change ‖toEuclideanLin (A ⊗ₖ B) xy‖ ≤ ‖A ⊗ₖ B‖ * ‖xy‖ at h
  rw [happly, norm_toLp_prod (toEuclideanLin A x) (toEuclideanLin B y), hxA, hyB, hxy,
    mul_one] at h
  exact h

end Matrix

section OrthonormalMatrixNorm

/-!
# Operator norms in arbitrary orthonormal coordinates

Changing the input and output coordinates by orthonormal bases conjugates a
continuous linear map by linear isometric equivalences. Its matrix therefore
has exactly the same Euclidean operator norm. No relation between the input and
output dimensions is required.
-/

noncomputable section
open scoped Matrix.Norms.L2Operator
open ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 E F m n : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [Fintype m] [Fintype n] [DecidableEq n]

/-- Passing to arbitrary finite orthonormal coordinates preserves the operator norm. -/
theorem norm_toMatrix_orthonormal (T : E →L[𝕜] F)
    (bIn : OrthonormalBasis n 𝕜 E) (bOut : OrthonormalBasis m 𝕜 F) :
    ‖LinearMap.toMatrix bIn.toBasis bOut.toBasis T.toLinearMap‖ = ‖T‖ := by
  classical
  let C : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m :=
    (bOut.repr : F →L[𝕜] EuclideanSpace 𝕜 m) ∘L T ∘L
      (bIn.repr.symm : EuclideanSpace 𝕜 n →L[𝕜] E)
  have hM : LinearMap.toMatrix bIn.toBasis bOut.toBasis T.toLinearMap =
      Matrix.toEuclideanLin.symm C.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    ext i j
    simp [LinearMap.toMatrix_apply, C]
  rw [hM, Matrix.l2_opNorm_def, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change ‖C‖ = ‖T‖
  dsimp only [C]
  rw [opNorm_linearIsometryEquiv_comp, opNorm_comp_linearIsometryEquiv]

end ContinuousLinearMap
end

end OrthonormalMatrixNorm
