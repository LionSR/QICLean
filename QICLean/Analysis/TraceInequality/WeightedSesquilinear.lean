/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Sesquilinear forms weighted by a positive semidefinite matrix

For a positive semidefinite matrix `R` the form `(P, Q) ↦ tr (R (Pᴴ Q))` on rectangular matrices is
positive semidefinite, so it satisfies the Cauchy–Schwarz inequality. Two matrices that are close in
this form give close values of `T ↦ tr (R (Tᴴ Z T))`, for every `Z`.

## Main results

* `Matrix.PosSemidef.norm_trace_mul_conjTranspose_mul_le`: the Cauchy–Schwarz inequality.
* `Matrix.PosSemidef.re_trace_mul_conjTranspose_mul_self_mul_le`: left multiplication by `Z`
  increases the form by at most `‖Z‖²`.
* `Matrix.PosSemidef.norm_trace_conj_sub_conj_le`: continuity of `T ↦ tr (R (Tᴴ Z T))`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] {R : Matrix n n ℂ}

/-- The weighted form is nonnegative on the diagonal. -/
theorem PosSemidef.re_trace_mul_conjTranspose_mul_self_nonneg (hR : R.PosSemidef)
    (P : Matrix m n ℂ) : 0 ≤ (R * (Pᴴ * P)).trace.re :=
  (Complex.nonneg_iff.mp (hR.trace_mul_nonneg (posSemidef_conjTranspose_mul_self P))).1

/-- **The Cauchy–Schwarz inequality** for the form `(P, Q) ↦ tr (R (Pᴴ Q))` on rectangular
matrices, with `R` positive semidefinite. -/
theorem PosSemidef.norm_trace_mul_conjTranspose_mul_le (hR : R.PosSemidef) (P Q : Matrix m n ℂ) :
    ‖(R * (Pᴴ * Q)).trace‖ ≤
      √(R * (Pᴴ * P)).trace.re * √(R * (Qᴴ * Q)).trace.re := by
  let _ := toMatrixSeminormedAddCommGroup m R hR
  let _ := toMatrixInnerProductSpace m R hR
  have hinner (X Y : Matrix m n ℂ) : inner ℂ X Y = (R * (Xᴴ * Y)).trace := by
    change (Y * R * Xᴴ).trace = _
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have hnorm (X : Matrix m n ℂ) : ‖X‖ = √(R * (Xᴴ * X)).trace.re := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]
    rfl
  rw [← hnorm, ← hnorm, ← hinner]
  exact norm_inner_le_norm _ _

/-- Left multiplication by `Z` increases the weighted form by at most the factor `‖Z‖²`. -/
theorem PosSemidef.re_trace_mul_conjTranspose_mul_self_mul_le [DecidableEq m]
    (hR : R.PosSemidef) {l : Type*} [Fintype l] [DecidableEq l]
    (Z : Matrix l m ℂ) (P : Matrix m n ℂ) :
    (R * ((Z * P)ᴴ * (Z * P))).trace.re ≤ ‖Z‖ ^ 2 * (R * (Pᴴ * P)).trace.re := by
  have h1 : (((‖Z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ) - Zᴴ * Z).PosSemidef := by
    have h := IsSelfAdjoint.le_algebraMap_norm_self
      (a := Zᴴ * Z) (isHermitian_conjTranspose_mul_self Z)
    rw [l2_opNorm_conjTranspose_mul_self, ← sq, Algebra.algebraMap_eq_smul_one] at h
    simpa only [Complex.coe_smul] using Matrix.le_iff.mp h
  have h2 := (Complex.nonneg_iff.mp (hR.trace_mul_nonneg (h1.conjTranspose_mul_mul_same P))).1
  have h3 : Pᴴ * (((‖Z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ) - Zᴴ * Z) * P =
      ((‖Z‖ ^ 2 : ℝ) : ℂ) • (Pᴴ * P) - (Z * P)ᴴ * (Z * P) := by
    simp only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [h3, Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul] at h2
  linarith

/-- If `S` and `T` have weighted square norm at most one and `S - T` has weighted square norm at
most `ε²`, then `tr (R (Sᴴ Z S))` and `tr (R (Tᴴ Z T))` differ by at most `2 ε ‖Z‖`. -/
theorem PosSemidef.norm_trace_conj_sub_conj_le [DecidableEq m] (hR : R.PosSemidef)
    {S T : Matrix m n ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hS : (R * (Sᴴ * S)).trace.re ≤ 1)
    (hT : (R * (Tᴴ * T)).trace.re ≤ 1)
    (hST : (R * ((S - T)ᴴ * (S - T))).trace.re ≤ ε ^ 2) (Z : Matrix m m ℂ) :
    ‖(R * (Sᴴ * Z * S)).trace - (R * (Tᴴ * Z * T)).trace‖ ≤ 2 * ε * ‖Z‖ := by
  have e : (R * (Sᴴ * Z * S)).trace - (R * (Tᴴ * Z * T)).trace =
      (R * ((S - T)ᴴ * (Z * S))).trace + (R * (Tᴴ * (Z * (S - T)))).trace := by
    rw [← trace_sub, ← trace_add, ← Matrix.mul_sub, ← Matrix.mul_add]
    congr 2
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hs : √(R * ((S - T)ᴴ * (S - T))).trace.re ≤ ε := Real.sqrt_le_iff.mpr ⟨hε, hST⟩
  have hZ {P : Matrix m n ℂ} {x : ℝ} (hx : 0 ≤ x) (hP : (R * (Pᴴ * P)).trace.re ≤ x ^ 2) :
      √(R * ((Z * P)ᴴ * (Z * P))).trace.re ≤ ‖Z‖ * x := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow]
    exact (hR.re_trace_mul_conjTranspose_mul_self_mul_le Z P).trans (by gcongr)
  have ht : √(R * (Tᴴ * T)).trace.re ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hT⟩
  rw [e]
  calc _ ≤ ε * (‖Z‖ * 1) + 1 * (‖Z‖ * ε) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (hR.norm_trace_mul_conjTranspose_mul_le _ _).trans ?_
          gcongr
          exact hZ zero_le_one (by simpa using hS)
        · refine (hR.norm_trace_mul_conjTranspose_mul_le _ _).trans ?_
          gcongr
          exact hZ hε hST
    _ = 2 * ε * ‖Z‖ := by ring

end Matrix
