/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A fixed spectral gap with unbounded Frobenius Sylvester amplification

Bhatia and Rosenthal, *How and Why to Solve the Operator Equation AX − XB = Y*,
§10, DOI: 10.1112/S0024609396001828, give a square-zero right coefficient
for which the inverse grows without bound at fixed spectral separation.
The datum is the identity and the solution is the identity plus a
single off-diagonal entry. We check the spectra and norms exactly.

The square-zero inverse used by the example extends to rectangular data
and arbitrary distinct scalar shifts on the two coefficients.

## Main results

* `Matrix.existsUnique_sylvester_scalar_right_square_zero`: explicit solution at degree one.
* `Matrix.RightJordanSylvester.unbounded_frobenius_amplification`: no uniform bound at gap one.
-/

open scoped Matrix Matrix.Norms.Frobenius BigOperators

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem scalarRightSquareZero_sylvester_eq
    (a b : ℂ) (N : Matrix n n ℂ) (X : Matrix m n ℂ) :
    (a • (1 : Matrix m m ℂ)) * X - X * (b • (1 : Matrix n n ℂ) + N) =
      (a-b) • X - X * N := by
  rw [Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_smul]
  abel

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
private theorem scalarRightSquareZero_solve
    {d : ℂ} (hd : d ≠ 0) {N : Matrix n n ℂ} (hN : N * N = 0)
    (Y : Matrix m n ℂ) :
    d • (d⁻¹ • Y + d⁻¹ ^ 2 • (Y * N)) -
      (d⁻¹ • Y + d⁻¹ ^ 2 • (Y * N)) * N = Y := by
  have hc : d * d⁻¹ ^ 2 = d⁻¹ := by
    rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hd, one_smul, hc,
    Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hN,
    Matrix.mul_zero, smul_zero, add_zero, add_sub_cancel_right]

/-- The equation itself determines the two-term formula, without a
formula assumption in the uniqueness claim. -/
theorem eq_sylvester_scalar_right_square_zero_solution
    {a b : ℂ} (hab : a ≠ b) {N : Matrix n n ℂ} (hN : N * N = 0)
    {X Y : Matrix m n ℂ}
    (hX : (a • (1 : Matrix m m ℂ)) * X - X * (b • (1 : Matrix n n ℂ) + N) = Y) :
    X = (a-b)⁻¹ • Y + (a-b)⁻¹ ^ 2 • (Y * N) := by
  rw [scalarRightSquareZero_sylvester_eq] at hX
  rw [← hX, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hN,
    Matrix.mul_zero, sub_zero, smul_sub, smul_smul, smul_smul]
  have hd : a-b ≠ 0 := sub_ne_zero.mpr hab
  have hc : (a-b) * (a-b)⁻¹ ^ 2 = (a-b)⁻¹ := by
    rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  rw [inv_mul_cancel₀ hd, one_smul, mul_comm ((a-b)⁻¹ ^ 2) (a-b), hc, sub_add_cancel]

/-- A square-zero right coefficient gives a unique solution with just two terms,
for arbitrary rectangular data and distinct scalar shifts. -/
theorem existsUnique_sylvester_scalar_right_square_zero
    {a b : ℂ} (hab : a ≠ b) {N : Matrix n n ℂ} (hN : N * N = 0)
    (Y : Matrix m n ℂ) :
    ∃! X : Matrix m n ℂ,
      (a • (1 : Matrix m m ℂ)) * X - X * (b • (1 : Matrix n n ℂ) + N) = Y := by
  let d := a-b
  let X := d⁻¹ • Y + d⁻¹ ^ 2 • (Y * N)
  have he : (a • (1 : Matrix m m ℂ)) * X - X * (b • (1 : Matrix n n ℂ) + N) = Y :=
    (scalarRightSquareZero_sylvester_eq a b N X).trans
      (scalarRightSquareZero_solve (sub_ne_zero.mpr hab) hN Y)
  exact ⟨X, he, fun _ h ↦ eq_sylvester_scalar_right_square_zero_solution hab hN h⟩

namespace RightJordanSylvester

/-- Lower Jordan block with a possibly large subdiagonal. -/
def block (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; t, 0]

/-- The lower Jordan block squares to zero for every subdiagonal value. -/
theorem block_mul_self (t : ℂ) : block t * block t = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, Matrix.mul_apply, Fin.sum_univ_two]

/-- A nonzero subdiagonal makes the block nonnormal. -/
theorem not_isStarNormal_block {t : ℂ} (ht : t ≠ 0) : ¬IsStarNormal (block t) := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h.star_comm_self.eq
  change ((block t)ᴴ * block t) 0 0 = (block t * (block t)ᴴ) 0 0 at he
  apply ht
  simpa [block, Matrix.mul_apply, Fin.sum_univ_two] using he

/-- The right spectrum stays equal to the singleton zero. -/
theorem spectrum_block (t : ℂ) : spectrum ℂ (block t) = {0} := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two]
  simp [Polynomial.IsRoot, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two, block]

/-- The left coefficient has singleton spectrum one, so every cross distance is one. -/
theorem unit_cross_distance (t : ℂ) :
    IsLeast {d : ℝ | ∃ u ∈ spectrum ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ),
      ∃ v ∈ spectrum ℂ (block t), d = ‖u-v‖} 1 := by
  have hI : spectrum ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ) = {1} := by
    simpa only [map_one] using (spectrum.scalar_eq (A := Matrix (Fin 2) (Fin 2) ℂ) (1 : ℂ))
  simp [hI, spectrum_block]

/-- The identity datum gives solution (I+N) when the left coefficient is (I). -/
theorem solves_identity (t : ℂ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) * (1 + block t) - (1 + block t) * block t = 1 := by
  rw [Matrix.one_mul, Matrix.add_mul, Matrix.one_mul, block_mul_self, add_zero,
    add_sub_cancel_right]

/-- The explicit identity solution is unique. -/
theorem eq_identity_solution (t : ℂ) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : (1 : Matrix (Fin 2) (Fin 2) ℂ) * X - X * block t = 1) :
    X = 1 + block t := by
  have h : ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * X -
      X * ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + block t) = 1 := by
    simpa only [one_smul, zero_smul, zero_add] using hX
  simpa only [sub_zero, inv_one, one_pow, one_smul, Matrix.one_mul] using
    (eq_sylvester_scalar_right_square_zero_solution (by norm_num : (1 : ℂ) ≠ 0)
      (block_mul_self t) h)

private theorem norm_sq_fin_two (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖X‖ ^ 2 = ‖X 0 0‖ ^ 2 + ‖X 0 1‖ ^ 2 + (‖X 1 0‖ ^ 2 + ‖X 1 1‖ ^ 2) := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Fin.sum_univ_two]
  exact Real.sq_sqrt (by positivity)

/-- The squared Frobenius norm of the witness equals two plus the squared subdiagonal size. -/
theorem norm_sq_identity_add_block (t : ℂ) :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) + block t‖ ^ 2 = 2 + ‖t‖ ^ 2 := by
  rw [norm_sq_fin_two]
  simp [block]
  ring

/-- The computed norm of the fixed right-hand side. -/
theorem norm_identity : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = Real.sqrt 2 := by
  have h : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 = 2 := by
    rw [norm_sq_fin_two]
    norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2,
    norm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℂ)]

/-- At fixed datum and distance one, the solution norm exceeds any prescribed multiple
of the datum norm. In particular no gap-only Frobenius estimate extends to nonnormal inputs. -/
theorem unbounded_frobenius_amplification (C : ℝ) :
    ∃ t : ℂ, ¬IsStarNormal (block t) ∧
      IsLeast {d : ℝ | ∃ u ∈ spectrum ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ),
        ∃ v ∈ spectrum ℂ (block t), d = ‖u-v‖} 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) * (1 + block t) - (1 + block t) * block t = 1 ∧
      C * ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ < ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) + block t‖ := by
  let r := |C| * Real.sqrt 2
  have hr : 0 ≤ r := mul_nonneg (abs_nonneg C) (Real.sqrt_nonneg _)
  let t : ℂ := ((r+1 : ℝ) : ℂ)
  have ht : ‖t‖ = r+1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htne : t ≠ 0 := by
    intro he
    rw [he, norm_zero] at ht
    linarith
  refine ⟨t, not_isStarNormal_block htne, unit_cross_distance t, solves_identity t, ?_⟩
  have hs := norm_sq_identity_add_block t
  rw [ht] at hs
  have hsmall : r+1 ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) + block t‖ := by
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  rw [norm_identity]
  calc
    C * Real.sqrt 2 ≤ r := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
    _ < r + 1 := by linarith
    _ ≤ _ := hsmall

end RightJordanSylvester
end Matrix
