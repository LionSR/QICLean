/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import QICLean.Spectral.Gap.ScalarShiftSylvester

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

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius BigOperators

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The equation itself determines the two-term formula, specialized from
`shiftedNilpotentSylvesterEquiv` at `L = 0` (`p = 1`) and `R = N` (`q = 2`). -/
theorem eq_sylvester_scalar_right_square_zero_solution
    {a b : ℂ} (hab : a ≠ b) {N : Matrix n n ℂ} (hN : N * N = 0)
    {X Y : Matrix m n ℂ}
    (hX : (a • (1 : Matrix m m ℂ)) * X - X * (b • (1 : Matrix n n ℂ) + N) = Y) :
    X = (a-b)⁻¹ • Y + (a-b)⁻¹ ^ 2 • (Y * N) := by
  have hL : (0 : Matrix m m ℂ) ^ 1 = 0 := pow_one _
  have hR : N ^ 2 = 0 := by rw [pow_two, hN]
  let E := shiftedNilpotentSylvesterEquiv hab hL hR
  have hEX : E X = Y := by
    rw [shiftedNilpotentSylvesterEquiv_apply, add_zero]
    exact hX
  have hXeq : X = E.symm Y := by
    apply E.injective
    rw [hEX, E.apply_symm_apply]
  rw [hXeq, shiftedNilpotentSylvesterEquiv_symm_apply]
  change (a-b)⁻¹ • (∑ j ∈ Finset.range 2, ((a-b)⁻¹ • sylvesterNilpotentPart 0 N) ^ j) Y = _
  rw [Finset.sum_range_succ, Finset.sum_range_one, LinearMap.add_apply, pow_zero, pow_one,
    one_apply_eq_self, LinearMap.smul_apply, sylvesterNilpotentPart_apply, Matrix.zero_mul,
    sub_zero, smul_add, smul_smul, pow_two]

/-- A square-zero right coefficient gives a unique solution with just two terms,
for arbitrary rectangular data and distinct scalar shifts. -/
theorem existsUnique_sylvester_scalar_right_square_zero
    {a b : ℂ} (hab : a ≠ b) {N : Matrix n n ℂ} (hN : N * N = 0)
    (Y : Matrix m n ℂ) :
    ∃! X : Matrix m n ℂ,
      (a • (1 : Matrix m m ℂ)) * X - X * (b • (1 : Matrix n n ℂ) + N) = Y := by
  have hL : (0 : Matrix m m ℂ) ^ 1 = 0 := pow_one _
  have hR : N ^ 2 = 0 := by rw [pow_two, hN]
  simpa only [add_zero] using existsUnique_shiftedNilpotent_sylvester hab hL hR Y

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
