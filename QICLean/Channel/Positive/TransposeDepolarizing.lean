/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QICLean.Algebra.Hermitian.MaximallyMixed
import QICLean.Channel.KrausMap.ChoiResidual
import QICLean.Channel.Positive.StateMinorization

/-!
# State-level and completely positive minorization differ

The symmetric endpoint of the transpose-depolarizing family has a
positive state-level minorant of mass `d / (d + 1)`, but subtracting
any nonzero positive trace-and-prepare map destroys complete positivity.
The antisymmetric swap sector is an exact certificate of this obstruction.

The channel is the positive endpoint in Datta, Holevo and Suhov,
*Additivity for transpose depolarizing channels*, equations (5) and (6).
-/

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "q" => (((d : ℝ) + 1)⁻¹)

/-- The symmetric transpose-depolarizing endpoint:
`A ↦ (tr(A) I + Aᵀ)/(d + 1)`. -/
def symmetricTransposeDepolarizing (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  ((((d : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
    (tracePrepareMap (α := Fin d) 1 + transposeLinearMapComplex (Fin d))

/-- Entry-free action of the symmetric endpoint. -/
theorem symmetricTransposeDepolarizing_apply (A : Mat) :
    symmetricTransposeDepolarizing d A = ((q : ℝ) : ℂ) • (A.trace • (1 : Mat) + Aᵀ) := by
  simp [symmetricTransposeDepolarizing, transposeLinearMapComplex]

/-- The normalization preserves the trace on all complex matrices. -/
theorem trace_symmetricTransposeDepolarizing (A : Mat) :
    (symmetricTransposeDepolarizing d A).trace = A.trace := by
  rw [symmetricTransposeDepolarizing_apply, trace_smul, trace_add, trace_smul,
    trace_one, trace_transpose]
  simp only [Fintype.card_fin, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one]
  have h : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  field_simp

/-- The normalized Choi matrix of the endpoint is a positive scalar
multiple of the sum of the identity and the swap matrix. -/
theorem choiMatrix_symmetricTransposeDepolarizing [NeZero d] :
    ChoiRectangular.choiMatrix (symmetricTransposeDepolarizing d) =
      (((q : ℝ) : ℂ) * (d : ℂ)⁻¹) • (1 + swapMatrix d) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [ChoiRectangular.choiMatrix_apply, MaximallyEntangled.omegaSlice_eq_single,
    MaximallyEntangled.omegaCoeff_eq_inv (Nat.pos_of_ne_zero (NeZero.ne d))]
  rw [one_div, show Matrix.single k l ((d : ℂ)⁻¹) =
    (d : ℂ)⁻¹ • Matrix.single k l 1 by simp, map_smul]
  have ht : (Matrix.single k l (1 : ℂ)).trace = if k = l then 1 else 0 := by
    split_ifs with h
    · subst l
      simp
    · simp [trace_single_eq_of_ne, h]
  rw [symmetricTransposeDepolarizing_apply, ht]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, swapMatrix_apply,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul, Matrix.single_apply]
  have hs : (k = j ∧ l = i) ↔ (i = l ∧ k = j) :=
    ⟨fun ⟨h₁, h₂⟩ => ⟨h₂.symm, h₁⟩,
      fun ⟨h₁, h₂⟩ => ⟨h₂, h₁.symm⟩⟩
  have he : (if k = l then (1 : ℂ) else 0) * (if i = j then 1 else 0) =
      if i = j ∧ k = l then 1 else 0 := by
    by_cases hk : k = l <;> by_cases hi : i = j <;> simp [hi, hk]
  simp only [hs, he]
  ring

private theorem one_add_swapMatrix_posSemidef (d : ℕ) :
    ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapMatrix d).PosSemidef := by
  have hp := posSemidef_conjTranspose_mul_self
    ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapMatrix d)
  have he : (1 + swapMatrix d)ᴴ * (1 + swapMatrix d) =
      (2 : ℂ) • (1 + swapMatrix d) := by
    rw [conjTranspose_add, conjTranspose_one, swapMatrix_conjTranspose]
    simp only [add_mul, mul_add, one_mul, mul_one, swapMatrix_mul_self]
    module
  rw [he] at hp
  have h := hp.smul (show (0 : ℂ) ≤ (2 : ℂ)⁻¹ by positivity)
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] using h

/-- The normalized symmetric endpoint is a quantum channel. -/
theorem symmetricTransposeDepolarizing_isKrausCPTP [NeZero d] :
    IsKrausCPTP (symmetricTransposeDepolarizing d) := by
  apply isKrausCPTP_of_isKrausCP_trace_preserving
  · apply (ChoiRectangular.isKrausCP_iff_choiMatrix_posSemidef _).2
    rw [choiMatrix_symmetricTransposeDepolarizing]
    exact (one_add_swapMatrix_posSemidef d).smul (by positivity)
  · exact trace_symmetricTransposeDepolarizing

/-- The multiple of the identity furnishing the optimal state minorant. -/
def symmetricTransposeMinorant (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  ((((d : ℝ) + 1)⁻¹ : ℝ) : ℂ) • 1

/-- The residual after subtracting the identity minorant is scaled
transposition, hence is positive. -/
theorem symmetricTransposeMinorant_mem_stateMinorants :
    symmetricTransposeMinorant d ∈ stateMinorants (symmetricTransposeDepolarizing d) := by
  apply mem_stateMinorants_iff_positive_residual.2
  refine ⟨PosSemidef.one.smul (by positivity), ?_⟩
  intro A hA
  have he : (symmetricTransposeDepolarizing d -
      tracePrepareMap (α := Fin d) (symmetricTransposeMinorant d)) A =
      ((q : ℝ) : ℂ) • Aᵀ := by
    rw [LinearMap.sub_apply, symmetricTransposeDepolarizing_apply,
      tracePrepareMap_apply, symmetricTransposeMinorant, smul_add,
      smul_comm (A.trace), add_sub_cancel_left]
  rw [he]
  exact hA.transpose.smul (by positivity)

/-- The trace of the state minorant is the dimension divided by one
more than the dimension. -/
theorem trace_symmetricTransposeMinorant :
    (symmetricTransposeMinorant d).trace.re = (d : ℝ) * q := by
  rw [symmetricTransposeMinorant, trace_smul, trace_one]
  simp only [Fintype.card_fin, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re, mul_comm]

private theorem matrixUnit_mem_density (i : Fin d) :
    Matrix.single i i (1 : ℂ) ∈ densityMatrices d := by
  refine ⟨?_, by simp⟩
  rw [← diagonal_single, posSemidef_diagonal_iff]
  intro j
  by_cases hj : j = i <;> simp [hj]

private theorem traceMemoryCoefficient_symmetricTransposeDepolarizing_ge (hd : 2 ≤ d) :
    q ≤ traceMemoryCoefficient (symmetricTransposeDepolarizing d) := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  let P : Mat := Matrix.single i i 1
  let Q : Mat := Matrix.single j j 1
  have hPQ : P ≠ Q := by
    intro he
    have hne : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
    have hc := congrArg (fun A : Mat => A i i) he
    simp [P, Q, hne.symm] at hc
  have hdiff : symmetricTransposeDepolarizing d P - symmetricTransposeDepolarizing d Q =
      ((q : ℝ) : ℂ) • (P - Q) := by
    rw [symmetricTransposeDepolarizing_apply, symmetricTransposeDepolarizing_apply, ← smul_sub]
    congr 1
    simp [P, Q, transpose_single]
  have h := traceNorm_map_sub_le_traceMemoryCoefficient (symmetricTransposeDepolarizing d)
    (matrixUnit_mem_density i) (matrixUnit_mem_density j)
  change traceNorm (symmetricTransposeDepolarizing d P - symmetricTransposeDepolarizing d Q) ≤
    traceMemoryCoefficient (symmetricTransposeDepolarizing d) * traceNorm (P - Q) at h
  rw [hdiff, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at h
  exact le_of_mul_le_mul_right h ((traceNorm_pos_iff _).2 (sub_ne_zero.mpr hPQ))

private theorem one_sub_dimension_mul_inv :
    1 - (d : ℝ) * q = q := by
  have h : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The exact trace-memory coefficient is `1/(d+1)` in dimension at least two. -/
theorem traceMemoryCoefficient_symmetricTransposeDepolarizing (hd : 2 ≤ d) :
    traceMemoryCoefficient (symmetricTransposeDepolarizing d) = q := by
  have : NeZero d := ⟨by omega⟩
  have hτ : (maximallyMixedOn : Mat) ∈ densityMatrices d :=
    ⟨maximallyMixedOn_posSemidef, maximallyMixedOn_trace⟩
  have h := traceMemoryCoefficient_le_one_sub_minorant_trace
    trace_symmetricTransposeDepolarizing hτ symmetricTransposeMinorant_mem_stateMinorants
  rw [trace_symmetricTransposeMinorant, one_sub_dimension_mul_inv] at h
  exact le_antisymm h (traceMemoryCoefficient_symmetricTransposeDepolarizing_ge hd)

/-- The state-level minorization mass is exactly `d/(d+1)`. -/
theorem stateMinorizationMass_symmetricTransposeDepolarizing (hd : 2 ≤ d) :
    stateMinorizationMass (symmetricTransposeDepolarizing d) = (d : ℝ) * q := by
  have : NeZero d := ⟨by omega⟩
  have hτ : (maximallyMixedOn : Mat) ∈ densityMatrices d :=
    ⟨maximallyMixedOn_posSemidef, maximallyMixedOn_trace⟩
  have hle := trace_le_stateMinorizationMass trace_symmetricTransposeDepolarizing hτ
    symmetricTransposeMinorant_mem_stateMinorants
  rw [trace_symmetricTransposeMinorant] at hle
  have hup := traceMemoryCoefficient_le_one_sub_stateMinorizationMass
    (symmetricTransposeDepolarizing_isKrausCPTP (d := d)).isKrausCP.isPositiveMap
    trace_symmetricTransposeDepolarizing hτ
  rw [traceMemoryCoefficient_symmetricTransposeDepolarizing hd] at hup
  exact le_antisymm (by linarith [one_sub_dimension_mul_inv (d := d)]) hle

/-- Pairing the antisymmetric witness with a product of an output matrix and
the input identity reads out `(d - 1) tr(B)`. -/
theorem trace_one_sub_swapMatrix_mul_kronecker_one (B : Mat) :
    ((1 - swapMatrix d) * (B ⊗ₖ (1 : Mat))).trace = ((d : ℂ) - 1) * B.trace := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_swapMatrix_mul_kronecker,
    Matrix.mul_one, trace_kronecker, trace_one, Fintype.card_fin]
  ring

/-- No nonzero positive matrix can be subtracted as a completely positive
trace-and-prepare minorant. The antisymmetric witness annihilates the channel
Choi matrix, but detects every nonzero positive output matrix. -/
theorem eq_zero_of_symmetricTransposeDepolarizing_isKrausCP_residual
    (hd : 2 ≤ d) {B : Mat} (hB : B.PosSemidef)
    (hCP : IsKrausCP (symmetricTransposeDepolarizing d - tracePrepareMap (α := Fin d) B)) :
    B = 0 := by
  have : NeZero d := ⟨by omega⟩
  let F := swapMatrix d
  let C := ChoiRectangular.choiMatrix
    (symmetricTransposeDepolarizing d - tracePrepareMap (α := Fin d) B)
  have hc : C.PosSemidef := (ChoiRectangular.isKrausCP_iff_choiMatrix_posSemidef _).1 hCP
  have hC : C = (((q : ℝ) : ℂ) * (d : ℂ)⁻¹) • (1 + F) -
      (d : ℂ)⁻¹ • (B ⊗ₖ (1 : Mat)) := by
    change ChoiRectangular.choiMatrixLinearMap
      (symmetricTransposeDepolarizing d - tracePrepareMap (α := Fin d) B) = _
    rw [map_sub]
    change ChoiRectangular.choiMatrix (symmetricTransposeDepolarizing d) -
      ChoiRectangular.choiMatrix (tracePrepareMap (α := Fin d) B) = _
    rw [choiMatrix_symmetricTransposeDepolarizing, choiMatrix_tracePrepareMap, one_div]
  have hzero : (1 - F) * (1 + F) = 0 := by
    simp [F, Matrix.sub_mul, Matrix.mul_add, swapMatrix_mul_self,
      add_comm]
  have htest := (one_sub_swapMatrix_posSemidef d).trace_mul_nonneg hc
  change 0 ≤ ((1 - F) * C).trace at htest
  rw [hC, Matrix.mul_sub, Matrix.mul_smul, hzero, smul_zero, zero_sub, Matrix.mul_smul,
    Matrix.trace_neg, Matrix.trace_smul, trace_one_sub_swapMatrix_mul_kronecker_one] at htest
  have hreal := (Complex.nonneg_iff.mp htest).1
  have hcoef : 0 < (↑d : ℝ)⁻¹ * ((↑d : ℝ) - 1) := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact mul_pos (inv_pos.mpr (by linarith)) (by linarith)
  have htr : 0 ≤ B.trace.re := (Complex.nonneg_iff.mp hB.trace_nonneg).1
  have hrewrite :
      (-((d : ℂ)⁻¹ • (((d : ℂ) - 1) * B.trace))).re =
        -((↑d : ℝ)⁻¹ * ((↑d : ℝ) - 1) * B.trace.re) := by
    rw [hB.isHermitian.trace_eq_ofReal_re]
    simp [mul_assoc]
  rw [hrewrite] at hreal
  have hb₀ : B.trace.re = 0 := by
    by_contra hb
    have hpos : 0 < B.trace.re := lt_of_le_of_ne htr (Ne.symm hb)
    linarith [mul_pos hcoef hpos]
  apply hB.trace_eq_zero_iff.mp
  rw [hB.isHermitian.trace_eq_ofReal_re, hb₀, Complex.ofReal_zero]

/-- The state-level and CP-order conditions differ on the same explicit
channel: a strictly positive optimal state minorant is not CP-admissible. -/
theorem symmetricTransposeMinorant_not_isKrausCP_residual (hd : 2 ≤ d) :
    ¬ IsKrausCP (symmetricTransposeDepolarizing d -
      tracePrepareMap (α := Fin d) (symmetricTransposeMinorant d)) := by
  intro hCP
  have hB : (symmetricTransposeMinorant d).PosSemidef := PosSemidef.one.smul (by positivity)
  have hz :=
    eq_zero_of_symmetricTransposeDepolarizing_isKrausCP_residual hd hB hCP
  have ht := trace_symmetricTransposeMinorant (d := d)
  rw [hz, trace_zero, Complex.zero_re] at ht
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact (ne_of_gt (mul_pos hdpos (by positivity))) ht.symm

end Matrix
