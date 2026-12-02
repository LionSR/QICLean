/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Positive.AntisymmetricTransposeDepolarizing
import QICLean.Channel.Positive.DepolarizingProjective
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

The square of the antisymmetric endpoint has an ordinary affine
(isotropic-depolarizing) action on density matrices. For `d ≥ 3` this gives
finite interior Hilbert projective diameter `2 log((d - 1) / (d - 2))` and
Birkhoff contraction coefficient `1 / (2d - 3)`, whereas at `d = 2` the
square acts as the identity on density matrices and its diameter remains
infinite.
-/

open scoped ComplexOrder ENNReal MatrixOrder

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "q" => ((d : ℝ) + 1)⁻¹
local notation "r" => ((d : ℝ) - 1)⁻¹

/-- All symmetric-endpoint images of density matrices lie between
`I/(d+1)` and `2I/(d+1)` in positive-semidefinite order. -/
theorem symmetricTransposeDepolarizing_density_order {A : Mat}
    (hA : A ∈ densityMatrices d) :
    q • (1 : Mat) ≤ symmetricTransposeDepolarizing d A ∧
      symmetricTransposeDepolarizing d A ≤ (2 * q) • (1 : Mat) := by
  have hzero : (0 : Mat) ≤ Aᵀ := Matrix.nonneg_iff_posSemidef.mpr hA.1.transpose
  have htwo : (1 : Mat) + Aᵀ ≤ (2 : ℝ) • (1 : Mat) := by
    rw [two_smul]
    exact add_le_add_right (densityMatrix_le_one ⟨hA.1.transpose, by simpa using hA.2⟩) _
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
  rw [symmetricTransposeDepolarizing_apply, (single_mem_densityMatrices i).2, one_smul,
    transpose_single, smul_add]
  change ((q • (1 : Mat) + q • Matrix.single i i 1 : Mat) j j).re = _
  rw [affine_single_diagonal]
  split_ifs <;> ring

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
  have h := one_le_exp_diameter_mul_of_output_diagonals hT
    trace_symmetricTransposeDepolarizing hfin
    (single_mem_densityMatrices i) (single_mem_densityMatrices j)
    (i := j) (j := i) (c₁ := 1 / 2) (c₂ := 1 / 2) (by norm_num)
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
  have h := one_le_exp_diameter_mul_of_output_diagonals hT
    (trace_antisymmetricTransposeDepolarizing hd) hfin
    (single_mem_densityMatrices i) (single_mem_densityMatrices j)
    (i := i) (j := j) (c₁ := 0) (c₂ := 0) le_rfl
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

private theorem trace_antisymmetric_sq (hd : 2 ≤ d) (A : Mat) :
    (((antisymmetricTransposeDepolarizing d) ^ 2) A).trace = A.trace := by
  rw [pow_two]
  change (antisymmetricTransposeDepolarizing d (antisymmetricTransposeDepolarizing d A)).trace = _
  rw [trace_antisymmetricTransposeDepolarizing hd, trace_antisymmetricTransposeDepolarizing hd]

private theorem antisymmetric_sq_density_affine (hd : 2 ≤ d) {A : Mat}
    (hA : A ∈ densityMatrices d) :
    ((antisymmetricTransposeDepolarizing d) ^ 2) A =
      (r - r ^ 2) • (1 : Mat) + r ^ 2 • A := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₀ : (d : ℝ) ≠ 0 := by linarith
  have h₁ : (d : ℝ) - 1 ≠ 0 := by linarith
  have hs : (1 - r ^ 2) * (d : ℝ)⁻¹ = r - r ^ 2 := by
    field_simp
    ring
  rw [antisymmetricTransposeDepolarizing_sq_apply hd, hA.2, one_smul,
    maximallyMixedOn, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, smul_smul,
    ← Complex.ofReal_mul, hs, add_comm]
  rfl

private theorem antisymmetric_sq_density_coefficients (hd : 3 ≤ d) :
    0 < r - r ^ 2 ∧ 0 < r := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have hr₁ : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨?_, hr⟩
  have h := mul_pos hr (sub_pos.mpr hr₁)
  linarith only [h, show r * (1 - r) = r - r ^ 2 by ring]

/-- Two steps of the antisymmetric endpoint have finite interior diameter
in every dimension at least three. -/
theorem positiveMapProjectiveDiameter_antisymmetricTransposeDepolarizing_sq (hd : 3 ≤ d)
    (hT : ∀ A : Mat, A.PosSemidef → (((antisymmetricTransposeDepolarizing d) ^ 2) A).PosSemidef) :
    positiveMapProjectiveDiameter (antisymmetricTransposeDepolarizing d ^ 2) hT =
      ENNReal.ofReal (2 * Real.log (((d : ℝ) - 1) / ((d : ℝ) - 2))) := by
  have ha := (antisymmetric_sq_density_coefficients hd).1
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : (d : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : (d : ℝ) - 2 ≠ 0 := by linarith
  have h := positiveMapProjectiveDiameter_eq_of_affine_density_outputs (by omega) hT
    (trace_antisymmetric_sq (by omega)) ha (sq_nonneg r)
    (fun _ hA ↦ antisymmetric_sq_density_affine (by omega) hA)
  have he : (r - r ^ 2 + r ^ 2) / (r - r ^ 2) = ((d : ℝ) - 1) / ((d : ℝ) - 2) := by
    apply (div_eq_div_iff ha.ne' h₂).2
    field_simp
    ring
  rw [he] at h
  exact h

/-- At dimension two the antisymmetric square leaves each density matrix
unchanged, so its diameter stays infinite. -/
theorem positiveMapProjectiveDiameter_antisymmetricTransposeDepolarizing_sq_two
    (hT : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.PosSemidef →
      (((antisymmetricTransposeDepolarizing 2) ^ 2) A).PosSemidef) :
    positiveMapProjectiveDiameter (antisymmetricTransposeDepolarizing 2 ^ 2) hT = ⊤ := by
  refine positiveMapProjectiveDiameter_eq_top_of_scaled_density_outputs (by decide)
    hT (trace_antisymmetric_sq (by decide)) (t := 1) zero_lt_one ?_
  intro A hA
  convert antisymmetric_sq_density_affine (d := 2) (by decide) hA using 1
  norm_num

/-- The projective contraction factor of the antisymmetric square is
`1/(2d-3)` when the dimension is at least three. -/
theorem projectiveContractionFactor_antisymmetricTransposeDepolarizing_sq (hd : 3 ≤ d)
    (hT : ∀ A : Mat, A.PosSemidef → (((antisymmetricTransposeDepolarizing d) ^ 2) A).PosSemidef) :
    (ProperCone.projectiveContractionFactor
      (positiveMapProjectiveDiameter (antisymmetricTransposeDepolarizing d ^ 2) hT)).toReal
        = 1 / (2 * (d : ℝ) - 3) := by
  have ha := (antisymmetric_sq_density_coefficients hd).1
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : (d : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : 2 * (d : ℝ) - 3 ≠ 0 := by linarith
  have h₃ : 2 * (r - r ^ 2) + r ^ 2 ≠ 0 := by positivity
  have h := projectiveContractionFactor_eq_of_affine_density_outputs (by omega) hT
    (trace_antisymmetric_sq (by omega)) ha (sq_nonneg r)
    (fun _ hA ↦ antisymmetric_sq_density_affine (by omega) hA)
  refine h.trans ?_
  field_simp
  ring

end Matrix
