/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.TypeStar

/-!
# Scalar identity matrices

This file records positivity and trace formulas for scalar multiples of identity matrices.

Moved from TNLean, `TNLean/Algebra/MatrixScalarIdentity.lean` at commit `49b78ed821`
(Apache-2.0).
-/

@[expose] public section

namespace Matrix

namespace PosSemidef

/-- A nonnegative scalar multiple of the identity matrix is positive semidefinite. -/
theorem smul_one {n α R : Type*} [DecidableEq n] [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [CommSemiring α] [PartialOrder α] [StarRing α] [StarOrderedRing α]
    [Algebra α R] [StarModule α R] [PosSMulMono α R] {a : α} (ha : 0 ≤ a) :
    (a • (1 : Matrix n n R)).PosSemidef :=
  PosSemidef.one.smul ha

end PosSemidef

namespace PosDef

/-- A positive scalar multiple of the identity matrix is positive definite. -/
theorem smul_one {n α R : Type*} [DecidableEq n] [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [NoZeroDivisors R] [CommSemiring α] [PartialOrder α] [StarRing α]
    [StarOrderedRing α] [Algebra α R] [StarModule α R] [PosSMulStrictMono α R] {a : α}
    (ha : 0 < a) : (a • (1 : Matrix n n R)).PosDef :=
  PosDef.one.smul ha

end PosDef

/-- The trace of a scalar multiple of the identity is the scalar multiple of the dimension. -/
theorem trace_smul_one {n α R : Type*} [Fintype n] [DecidableEq n] [AddCommMonoidWithOne R]
    [DistribSMul α R] (a : α) :
    trace (a • (1 : Matrix n n R)) = a • (Fintype.card n : R) := by
  rw [trace_smul, trace_one]

open scoped ComplexOrder in
/-- A complex matrix that is positive semidefinite after subtracting a real multiple of the
identity is Hermitian. -/
theorem isHermitian_of_posSemidef_sub_smul {n : Type*} [DecidableEq n]
    {M : Matrix n n ℂ} {c : ℝ} (hM : (M - (c : ℂ) • 1).PosSemidef) : M.IsHermitian := by
  have hc : ((c : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
    simp [IsHermitian, conjTranspose_smul]
  simpa using hM.isHermitian.add hc

end Matrix
