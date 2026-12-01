/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Positive.AntisymmetricTransposeDepolarizing
import QICLean.Channel.Positive.ProjectiveTraceContraction
import QICLean.Channel.Positive.TransposeDepolarizing

/-!
# Projective diameters of the transpose-depolarizing endpoints

For the endpoint channels of Datta, Holevo and Suhov, arXiv:quant-ph/0412034,
Eq. (5), the symmetric diameter is exactly `log 4`, whereas the antisymmetric
diameter is infinite. The symmetric output order bounds give the upper
bound, and two distinct coordinate states give sharp opposite diagonal
ratios. For the antisymmetric endpoint, one of these diagonal ratios
vanishes, preventing a finite diameter even over positive-definite inputs.
-/

open scoped ComplexOrder ENNReal MatrixOrder

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "q" => ((d : ℝ) + 1)⁻¹
local notation "r" => ((d : ℝ) - 1)⁻¹

private theorem density_transpose_le_one {A : Mat} (hA : A ∈ densityMatrices d) :
    Aᵀ ≤ 1 := by
  have hs := hA.1.transpose
  have hsum : ∑ i, hs.isHermitian.eigenvalues i = 1 := by
    have h := congrArg Complex.re hs.isHermitian.trace_eq_sum_eigenvalues
    simpa [trace_transpose, hA.2, Complex.re_sum] using h.symm
  have ho : Aᵀ ≤ algebraMap ℝ Mat 1 := by
    apply (le_algebraMap_iff_spectrum_le hs.isHermitian.isSelfAdjoint).2
    intro x hx
    rw [hs.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ hs.eigenvalues_nonneg j) (Finset.mem_univ _)
  simpa only [map_one] using ho

/-- All symmetric-endpoint images of density matrices lie between
`I/(d+1)` and `2I/(d+1)` in positive-semidefinite order. -/
theorem symmetricTransposeDepolarizing_density_order {A : Mat}
    (hA : A ∈ densityMatrices d) :
    q • (1 : Mat) ≤ symmetricTransposeDepolarizing d A ∧
      symmetricTransposeDepolarizing d A ≤ (2 * q) • (1 : Mat) := by
  have hzero : (0 : Mat) ≤ Aᵀ := Matrix.nonneg_iff_posSemidef.mpr hA.1.transpose
  have htwo : (1 : Mat) + Aᵀ ≤ (2 : ℝ) • (1 : Mat) := by
    rw [two_smul]
    exact add_le_add_right (density_transpose_le_one hA) _
  have hlo : (1 : Mat) ≤ 1 + Aᵀ := le_add_of_nonneg_right hzero
  have he : symmetricTransposeDepolarizing d A = q • ((1 : Mat) + Aᵀ) := by
    rw [symmetricTransposeDepolarizing_apply, hA.2, one_smul]
    rfl
  rw [he, mul_comm, ← smul_smul]
  exact ⟨smul_le_smul_of_nonneg_left hlo (by positivity),
    smul_le_smul_of_nonneg_left htwo (by positivity)⟩

private theorem symmetric_single_diagonal (i j : Fin d) :
    (symmetricTransposeDepolarizing d (Matrix.single i i 1) j j).re =
      q * (1 + if i = j then 1 else 0) := by
  rw [symmetricTransposeDepolarizing_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.re_ofReal_mul]
  by_cases h : i = j
  · subst j
    simp [transpose_single]
  · simp [transpose_single, h]

/-- At the symmetric endpoint, the logarithm of four is the exact diameter
in every dimension at least two. -/
theorem positiveMapProjectiveDiameter_symmetricTransposeDepolarizing (hd : 2 ≤ d)
    (hT : ∀ A : Mat, A.PosSemidef → (symmetricTransposeDepolarizing d A).PosSemidef) :
    positiveMapProjectiveDiameter (symmetricTransposeDepolarizing d) hT =
      ENNReal.ofReal (Real.log 4) := by
  let : NeZero d := ⟨by omega⟩
  have hlog : -Real.log ((1 / 2 : ℝ) * (1 / 2)) = Real.log 4 := by
    rw [← Real.log_inv]
    norm_num
  have hub := positiveMapProjectiveDiameter_le_of_uniform_output_order hT
    trace_symmetricTransposeDepolarizing (c := 1 / 2) (by norm_num)
    (fun A hA B hB ↦ by
      apply Matrix.le_iff.mp
      refine (smul_le_smul_of_nonneg_left
        (symmetricTransposeDepolarizing_density_order hB).2 (by norm_num)).trans ?_
      rw [smul_smul, show (1 / 2 : ℝ) * (2 * q) = q by ring]
      exact (symmetricTransposeDepolarizing_density_order hA).1)
  rw [hlog] at hub
  refine le_antisymm hub ?_
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hub
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have h := one_le_exp_diameter_mul_sq_of_output_diagonals hT
    trace_symmetricTransposeDepolarizing hfin
    (single_mem_densityMatrices i) (single_mem_densityMatrices j)
    (i := j) (j := i) (c := 1 / 2) (by norm_num)
    (by rw [symmetric_single_diagonal, ite_eq_left rfl]; positivity)
    (by rw [symmetric_single_diagonal, ite_eq_left rfl]; positivity)
    (by rw [symmetric_single_diagonal, symmetric_single_diagonal,
      ite_eq_right hij, ite_eq_left rfl]; ring_nf; rfl)
    (by rw [symmetric_single_diagonal, symmetric_single_diagonal,
      ite_eq_right hij.symm, ite_eq_left rfl]; ring_nf; rfl)
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
  linarith

private theorem antisymmetric_single_off_diagonal_value (i j : Fin d) (h : i ≠ j) :
    (antisymmetricTransposeDepolarizing d (Matrix.single i i 1) j j).re = r := by
  rw [antisymmetricTransposeDepolarizing_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.re_ofReal_mul]
  simp [transpose_single, h]

/-- At the antisymmetric endpoint the interior projective diameter is
infinite, even in dimensions where trace memory strictly contracts. -/
theorem positiveMapProjectiveDiameter_antisymmetricTransposeDepolarizing (hd : 2 ≤ d)
    (hT : ∀ A : Mat, A.PosSemidef → (antisymmetricTransposeDepolarizing d A).PosSemidef) :
    positiveMapProjectiveDiameter (antisymmetricTransposeDepolarizing d) hT = ⊤ := by
  let : NeZero d := ⟨by omega⟩
  by_contra hfin
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hr : 0 < r := by
    apply inv_pos.mpr
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h := one_le_exp_diameter_mul_sq_of_output_diagonals hT
    (trace_antisymmetricTransposeDepolarizing hd) hfin
    (single_mem_densityMatrices i) (single_mem_densityMatrices j)
    (i := i) (j := j) (c := 0) le_rfl
    (by rwa [antisymmetric_single_off_diagonal_value _ _ hij.symm])
    (by rwa [antisymmetric_single_off_diagonal_value _ _ hij])
    (by simp [antisymmetricTransposeDepolarizing_single_apply_diag])
    (by simp [antisymmetricTransposeDepolarizing_single_apply_diag])
  norm_num at h

/-- The projective trace-distance estimate has coefficient `1/3` at
the symmetric endpoint. Its exact trace contraction is smaller when `d > 2`. -/
theorem projectiveContractionFactor_symmetricTransposeDepolarizing (hd : 2 ≤ d)
    (hT : ∀ A : Mat, A.PosSemidef → (symmetricTransposeDepolarizing d A).PosSemidef) :
    (ProperCone.projectiveContractionFactor
      (positiveMapProjectiveDiameter (symmetricTransposeDepolarizing d) hT)).toReal
        = 1 / 3 := by
  rw [positiveMapProjectiveDiameter_symmetricTransposeDepolarizing hd hT,
    ProperCone.projectiveContractionFactor, ite_eq_right ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have h := Real.birkhoff_sqrt_ratio_eq_tanh (α := 1) (β := 4) (by norm_num) (by norm_num)
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [div_one, Real.sqrt_one, hs] at h
  rw [← h, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

end Matrix
