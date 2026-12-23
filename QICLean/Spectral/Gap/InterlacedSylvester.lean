/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# An interlaced Sylvester counterexample in the operator norm

Bhatia and Rosenthal, *How and Why to Solve the Operator Equation AX − XB = Y*,
§10, DOI: 10.1112/S0024609396001828, give two diagonal Hermitian matrices
with interlaced spectra and separation two for which the Sylvester lower
bound with constant one fails in operator norm. We check the equation,
cross-spectrum separation and both operator norms exactly.

## Main result

* `Matrix.InterlacedSylvester.counterexample`: exact failure at separation two.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix.InterlacedSylvester

/-- The number `√15`. -/
noncomputable def s : ℂ := (Real.sqrt 15 : ℝ)

private theorem s_sq : s ^ 2 = 15 := by
  rw [s, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
  norm_num

private theorem star_s : (starRingEnd ℂ) s = s := Complex.conj_ofReal _

/-- Left coefficient spectrum, in descending order. -/
def leftSpectrum : Fin 2 → ℂ := ![3, -1]

/-- Right coefficient spectrum, in ascending order. -/
def rightSpectrum : Fin 2 → ℂ := ![-3, 1]

/-- The witness used in the operator-norm counterexample. -/
noncomputable def witness : Matrix (Fin 2) (Fin 2) ℂ := !![1, s; s, 3]

/-- The right-hand side obtained from the witness. -/
noncomputable def data : Matrix (Fin 2) (Fin 2) ℂ := !![6, 2 * s; 2 * s, -6]

/-- The four cross distances are bounded below by two, and this value is attained. -/
theorem cross_distance :
    IsLeast (Set.range fun ij : Fin 2 × Fin 2 ↦
      ‖leftSpectrum ij.1 - rightSpectrum ij.2‖) 2 := by
  constructor
  · exact ⟨(0, 1), by
      change ‖(3 : ℂ) - 1‖ = 2
      norm_num [show (3 : ℂ) - 1 = 2 by norm_num]⟩
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    fin_cases i <;> fin_cases j <;> norm_num [leftSpectrum, rightSpectrum, Complex.norm_def]

/-- With the two diagonal coefficients the Sylvester map sends the witness to the stated data. -/
theorem sylvester_witness :
    diagonal leftSpectrum * witness - witness * diagonal rightSpectrum = data := by
  ext i j
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [leftSpectrum, rightSpectrum, witness, data] <;> ring

private theorem data_gram : dataᴴ * data = (96 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [data, Matrix.mul_apply, Fin.sum_univ_two, star_s, map_ofNat] <;>
    ring_nf <;> norm_num [s_sq]

/-- The right-hand side has operator norm exactly the square root of ninety-six. -/
theorem norm_data : ‖data‖ = 4 * Real.sqrt 6 := by
  have h := l2_opNorm_conjTranspose_mul_self data
  rw [data_gram, norm_smul, norm_one, mul_one] at h
  norm_num at h
  nlinarith [norm_nonneg data, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
    Real.sqrt_nonneg 6, mul_nonneg (norm_nonneg data) (Real.sqrt_nonneg 6)]

private noncomputable def centered : Matrix (Fin 2) (Fin 2) ℂ := !![-1, s; s, 1]

private theorem centered_gram :
    centeredᴴ * centered = (16 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [centered, Matrix.mul_apply, Fin.sum_univ_two, star_s] <;>
    ring_nf <;> norm_num [s_sq]

private theorem norm_centered : ‖centered‖ = 4 := by
  have h := l2_opNorm_conjTranspose_mul_self centered
  rw [centered_gram, norm_smul, norm_one, mul_one] at h
  norm_num at h
  nlinarith [norm_nonneg centered]

/-- The witness has operator norm exactly six; a right eigenvector gives the lower bound. -/
theorem norm_witness : ‖witness‖ = 6 := by
  apply le_antisymm
  · have h : witness = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + centered := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [witness, centered]
    refine le_trans (h ▸ norm_add_le _ _) ?_
    rw [norm_smul, norm_one, mul_one, norm_centered]
    norm_num
  · let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 : ℂ), s]
    have hv : v ≠ 0 := by
      intro h
      have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h
      norm_num [v] at h0
    have he : WithLp.toLp 2 (witness *ᵥ WithLp.ofLp v) = (6 : ℂ) • v := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [v, witness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      all_goals ring_nf
      norm_num [s_sq]
    have h := l2_opNorm_mulVec witness v
    change ‖WithLp.toLp 2 (witness *ᵥ WithLp.ofLp v)‖ ≤ _ at h
    rw [he, norm_smul] at h
    norm_num at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hv)

/-- The operator-norm lower bound by the minimum spectral distance fails for
diagonal Hermitian coefficients with interlaced, disjoint spectra. -/
theorem counterexample :
    diagonal leftSpectrum * witness - witness * diagonal rightSpectrum = data ∧
    IsLeast (Set.range fun ij : Fin 2 × Fin 2 ↦
      ‖leftSpectrum ij.1 - rightSpectrum ij.2‖) 2 ∧
    ‖data‖ < 2 * ‖witness‖ := by
  refine ⟨sylvester_witness, cross_distance, ?_⟩
  rw [norm_data, norm_witness]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_nonneg 6]

end Matrix.InterlacedSylvester
