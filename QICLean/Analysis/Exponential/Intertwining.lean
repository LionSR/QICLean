/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.Exponential.ExponentialSeries

/-!
# Intertwining two Hermitian exponentials

The exponential of a Hermitian matrix determines its generator. A rectangular
matrix intertwining two such exponentials therefore intertwines their
generators as well. A positive scalar factor in the exponential equation
becomes a scalar difference in the generator equation.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

variable {α δ : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
  {A : Matrix α α ℂ} {B : Matrix δ δ ℂ}

/-- For Hermitian matrices the intertwining relation is equivalent to that of
their exponentials. No rank condition is imposed on the intertwiner. -/
theorem IsHermitian.exp_mul_eq_mul_exp_iff (hA : A.IsHermitian) (hB : B.IsHermitian)
    (V : Matrix α δ ℂ) :
    NormedSpace.exp A * V = V * NormedSpace.exp B ↔ A * V = V * B := by
  constructor
  · intro h
    have hh := ConditionalMovement.QuantumSSA.cfc_intertwine hA.exp hB.exp V h Real.log
    change CFC.log (NormedSpace.exp A) * V = V * CFC.log (NormedSpace.exp B) at hh
    rwa [CFC.log_exp A hA.isSelfAdjoint, CFC.log_exp B hB.isSelfAdjoint] at hh
  · intro h
    have hh := ConditionalMovement.QuantumSSA.cfc_intertwine hA hB V h Real.exp
    rwa [CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint,
      CFC.real_exp_eq_normedSpace_exp hB.isSelfAdjoint] at hh

/-- Transferring a real scalar through the exponential for an intertwiner. -/
theorem IsHermitian.smul_exp_mul_eq_mul_exp_iff (hA : A.IsHermitian) (hB : B.IsHermitian)
    (V : Matrix α δ ℂ) (t : ℝ) :
    Real.exp t • (NormedSpace.exp A * V) = V * NormedSpace.exp B ↔
      t • V + A * V = V * B := by
  have hs : (t • (1 : Matrix α α ℂ) + A).IsHermitian :=
    (isHermitian_one.smul (IsSelfAdjoint.all t)).add hA
  have he : NormedSpace.exp (t • (1 : Matrix α α ℂ) + A) = Real.exp t • NormedSpace.exp A := by
    simpa only [Algebra.algebraMap_eq_smul_one, Complex.coe_smul, ← Complex.ofReal_exp]
      using exp_algebraMap_add (t : ℂ) A
  simpa only [he, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
    using hs.exp_mul_eq_mul_exp_iff hB V

end Matrix
