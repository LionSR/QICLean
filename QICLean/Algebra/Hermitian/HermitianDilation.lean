/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Hermitian dilation of a rectangular matrix

The Hermitian dilation of a rectangular matrix `Z` is the block matrix `𝒟(Z) = [[0, Z], [Z*, 0]]`.
It is Hermitian and real-linear in `Z`, and its square is the block-diagonal matrix with blocks
`Z Z*` and `Z* Z`. Its operator norm is computed in `QICLean.Analysis.Exponential.HermitianDilation`
and its trace norm in `QICLean.Analysis.TraceNorm.OffDiagonalHermitianDouble`.

## References

* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Found. Comput. Math. 12
  (2012), §2.6.
* J. A. Tropp, *An introduction to matrix concentration inequalities*, Found. Trends Mach. Learn. 8
  (2015), §2.1.16.
* J. Watrous, *The Theory of Quantum Information*, Lemma 3.50 and equation (3.284).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {m n : Type*}

/-- The **Hermitian dilation** `𝒟(Z) = [[0, Z], [Z*, 0]]` of a rectangular matrix `Z`
(Tropp 2012, equation (2.10); Tropp 2015, Definition 2.1.5). -/
def hermitianDilation (Z : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  fromBlocks 0 Z Zᴴ 0

/-- The Hermitian dilation is Hermitian (Tropp 2012, §2.6). -/
theorem isHermitian_hermitianDilation (Z : Matrix m n ℂ) : (hermitianDilation Z).IsHermitian := by
  rw [hermitianDilation, isHermitian_fromBlocks_iff]
  simp [IsHermitian]

/-- The square of the Hermitian dilation is block diagonal with blocks `Z Z*` and `Z* Z`
(Tropp 2012, equation (2.11); Tropp 2015, equation (2.1.27)). -/
theorem hermitianDilation_mul_self [Fintype m] [Fintype n] (Z : Matrix m n ℂ) :
    hermitianDilation Z * hermitianDilation Z = fromBlocks (Z * Zᴴ) 0 0 (Zᴴ * Z) := by
  simp [hermitianDilation, fromBlocks_multiply]

/-- The square of the Hermitian dilation, as a power (Tropp 2012, equation (2.11)). -/
theorem hermitianDilation_sq [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Z : Matrix m n ℂ) :
    hermitianDilation Z ^ 2 = fromBlocks (Z * Zᴴ) 0 0 (Zᴴ * Z) := by
  rw [sq, hermitianDilation_mul_self]

/-- The dilation of zero is zero. -/
@[simp]
theorem hermitianDilation_zero : hermitianDilation (0 : Matrix m n ℂ) = 0 := by
  simp [hermitianDilation]

/-- The Hermitian dilation is additive (Tropp 2015, §2.1.16). -/
theorem hermitianDilation_add (Z W : Matrix m n ℂ) :
    hermitianDilation (Z + W) = hermitianDilation Z + hermitianDilation W := by
  simp [hermitianDilation, fromBlocks_add]

/-- The Hermitian dilation commutes with real scalar multiplication (Tropp 2015, §2.1.16). -/
theorem hermitianDilation_smul (r : ℝ) (Z : Matrix m n ℂ) :
    hermitianDilation (r • Z) = r • hermitianDilation Z := by
  simp [hermitianDilation, fromBlocks_smul, conjTranspose_smul]

/-- The Hermitian dilation of a finite sum is the sum of the dilations. -/
theorem hermitianDilation_sum {ι : Type*} (s : Finset ι) (Z : ι → Matrix m n ℂ) :
    hermitianDilation (∑ k ∈ s, Z k) = ∑ k ∈ s, hermitianDilation (Z k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hermitianDilation_add, ih]

end Matrix
