/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Isometry.PolarUnitaryCorrection
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Averaging two unitaries

Polar decomposition reduces an arbitrary matrix contraction to a
positive one, which is the real part of a unitary. Thus a linear
functional attains its norm on a unitary, even in the singular case.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate

namespace Matrix.Grothendieck

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every square complex matrix is its operator norm times the
average of two unitaries. This also applies to the zero matrix. -/
theorem exists_unitary_average (A : Matrix n n ℂ) :
    ∃ U V : unitaryGroup n ℂ, A = (‖A‖ / 2) • (U.val + V.val) := by
  let X := ‖A‖⁻¹ • A
  have hx : ‖X‖ ≤ 1 := by
    by_cases ha : A = 0
    · simp [X, ha]
    rw [show X = ‖A‖⁻¹ • A from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  obtain ⟨W, hw, -⟩ := exists_unitary_polar_correction X
  let P : selfAdjoint (Matrix n n ℂ) :=
    ⟨CFC.sqrt (Xᴴ * X), (CFC.sqrt_nonneg _).isSelfAdjoint⟩
  have hp : ‖P‖ ≤ 1 := by
    change ‖P.val‖ ≤ 1
    rw [← CStarRing.norm_coe_unitary_mul W]
    exact (congrArg norm hw.symm).le.trans hx
  let U := selfAdjoint.unitarySelfAddISMul P hp
  refine ⟨W * U, W * star U, ?_⟩
  calc
    A = ‖A‖ • X := (NormedSpace.norm_smul_normalize A).symm
    _ = ‖A‖ • (W.val * (realPart U.val).val) := by
      rw [show realPart U.val = P from selfAdjoint.realPart_unitarySelfAddISMul P hp, ← hw]
    _ = _ := by
      rw [realPart_apply_coe, Matrix.mul_smul, Matrix.mul_add, smul_smul, div_eq_mul_inv]
      rfl

/-- Testing a linear functional on unitaries suffices to bound it
on all matrices. -/
theorem norm_map_of_unitaries {F : Matrix n n ℂ →ₗ[ℂ] ℂ} {a : ℝ}
    (hF : ∀ U : unitaryGroup n ℂ, ‖F U.val‖ ≤ a) (X : Matrix n n ℂ) :
    ‖F X‖ ≤ a * ‖X‖ := by
  obtain ⟨U, V, he⟩ := exists_unitary_average X
  calc
    ‖F X‖ = ‖F ((‖X‖ / 2) • (U.val + V.val))‖ := congrArg (fun Z ↦ ‖F Z‖) he
    _ = (‖X‖ / 2) * ‖F U.val + F V.val‖ := by
      rw [← Complex.coe_smul, map_smul, map_add, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    _ ≤ (‖X‖ / 2) * (a + a) := mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (hF _) (hF _))) (by positivity)
    _ = a * ‖X‖ := by ring

end Matrix.Grothendieck
