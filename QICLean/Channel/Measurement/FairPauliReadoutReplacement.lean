/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QICLean.Algebra.SpinCover.Basic
import QICLean.Analysis.FunctionalCalculus.OrthogonalResolution
import QICLean.Channel.POVM.TraceMemory
import QICLean.Channel.Measurement.BinaryMeasurePrepareReference
import QICLean.Algebra.Kronecker.MaximallyEntangled
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Algebra.Kronecker.TensorMap
import QICLean.Algebra.Matrix.MatrixReindex

/-!
# Replacement error for the randomly chosen Pauli X or Z measurement

Record both the basis choice and the sign when measuring a qubit in one of
two equally likely Pauli bases. The best constant ordinary readout has
trace-norm error `1 / √2`. The two opposite diagonal Bloch directions
certify optimality even against arbitrary matrix centers. With a two-qubit
Bell input the error is at least one for every center, while the uniform
center bounds the error by one for every finite reference. This separates
ordinary and reference-assisted replacement for a noncommuting measurement.

The readout channel convention is that of Watrous, *The Theory of Quantum
Information*, Section 2.3. The trace-norm test is applied to this explicit
example, not to an arbitrary pair of POVMs.
-/

open Matrix SpinCover
open scoped BigOperators ComplexOrder Kronecker Matrix

noncomputable section

namespace POVM

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "X" => pauli 0
local notation "Z" => pauli 2

private def signedPauli : Fin 4 → M₂
  | 0 => X
  | 1 => -X
  | 2 => Z
  | 3 => -Z

private theorem signedPauli_hermitian (i : Fin 4) : (signedPauli i).IsHermitian := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [signedPauli, pauli]

private theorem signedPauli_square (i : Fin 4) : signedPauli i * signedPauli i = 1 := by
  have hx : X * X = 1 := pauli_mul_eq 0 0
  have hz : Z * Z = 1 := pauli_mul_eq 2 2
  fin_cases i
  · exact hx
  · change (-X) * (-X) = 1
    simpa only [neg_mul_neg] using hx
  · exact hz
  · change (-Z) * (-Z) = 1
    simpa only [neg_mul_neg] using hz

private theorem projector_isHermitian {A : M₂} (hA : A.IsHermitian) :
    ((2⁻¹ : ℂ) • (1 + A)).IsHermitian := by
  change ((2⁻¹ : ℂ) • (1 + A))ᴴ = _
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, hA.eq]
  simp

private theorem projector_square {A : M₂} (hA : A * A = 1) :
    ((2⁻¹ : ℂ) • (1 + A)) * ((2⁻¹ : ℂ) • (1 + A)) =
      (2⁻¹ : ℂ) • (1 + A) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, one_mul, mul_add, mul_one, hA]
  module

/-- Toss a fair coin to pick the Pauli X or Z basis, retaining the basis
label as well as the sign of the measured eigenvalue. -/
def randomXZ : POVM 2 4 where
  ops i := (4⁻¹ : ℂ) • (1 + signedPauli i)
  posSemidef i := by
    have hp := (projector_isHermitian (signedPauli_hermitian i)).posSemidef_of_mul_self
      (projector_square (signedPauli_square i))
    have hc : (0 : ℂ) ≤ (2⁻¹ : ℂ) := by
      exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
    convert hp.smul hc using 1
    rw [smul_smul]
    norm_num
  sum_eq_one := by
    rw [Fin.sum_univ_four]
    change (4⁻¹ : ℂ) • (1 + X) + (4⁻¹ : ℂ) • (1 + -X) +
      (4⁻¹ : ℂ) • (1 + Z) + (4⁻¹ : ℂ) • (1 + -Z) = 1
    module

/-- The uniform output state for the fair Pauli-basis choice. -/
def randomXZCenter : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal (fun _ ↦ (4⁻¹ : ℂ))

theorem randomXZCenter_mem_density : randomXZCenter ∈ densityMatrices 4 := by
  constructor
  · exact PosSemidef.diagonal fun _ ↦ Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  · norm_num [randomXZCenter, Matrix.trace, Fin.sum_univ_four]

private def expectation (A ρ : M₂) : ℝ := (A * ρ).trace.re

private theorem randomXZ_error {ρ : M₂} (hρ : ρ ∈ densityMatrices 2) :
    traceNorm (effectReadoutMap randomXZ.ops ρ - randomXZCenter) =
      (|expectation X ρ| + |expectation Z ρ|) / 2 := by
  have hn : (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) := by norm_num
  rw [randomXZ.effectReadoutMap_apply_density hρ, randomXZCenter, hn, diagonal_sub]
  simp only [← Complex.ofReal_sub, traceNorm_diagonal_ofReal]
  have h (i : Fin 4) : (randomXZ.ops i * ρ).trace.re - 4⁻¹ =
      (4⁻¹ : ℝ) * expectation (signedPauli i) ρ := by
    simp only [randomXZ, expectation, hn, Matrix.smul_mul, add_mul, one_mul, trace_smul,
      trace_add, hρ.2, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, Complex.one_re]
    norm_num
    ring
  simp only [h, Fin.sum_univ_four, signedPauli, expectation, neg_mul, trace_neg, Complex.neg_re,
    abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
  ring

private theorem pauli_sum_square (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    ((a : ℂ) • X + (b : ℂ) • Z) * ((a : ℂ) • X + (b : ℂ) • Z) =
      (2 : ℂ) • (1 : M₂) := by
  have hxz : X * Z = -(Z * X) := by
    rw [pauli_mul_eq, pauli_mul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hx : X * X = 1 := pauli_mul_eq 0 0
  have hz : Z * Z = 1 := pauli_mul_eq 2 2
  have ha' : (a : ℂ) * (a : ℂ) = 1 := by exact_mod_cast (show a * a = 1 by nlinarith)
  have hb' : (b : ℂ) * (b : ℂ) = 1 := by exact_mod_cast (show b * b = 1 by nlinarith)
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hx, hz, hxz, ha', hb']
  module

private def r : ℝ := Real.sqrt 2

private theorem r_pos : 0 < r := Real.sqrt_pos.2 (by norm_num)
private theorem r_sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private def direction (a b : ℝ) : M₂ :=
  ((r⁻¹ : ℝ) : ℂ) • ((a : ℂ) • X + (b : ℂ) • Z)

private theorem direction_square (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    direction a b * direction a b = 1 := by
  simp only [direction, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pauli_sum_square a b ha hb]
  have h : (r⁻¹ * r⁻¹ * 2 : ℝ) = 1 := by
    field_simp [r_pos.ne']
    nlinarith [r_sq]
  norm_cast
  rw [← mul_assoc, h, one_smul]

private theorem direction_isHermitian (a b : ℝ) : (direction a b).IsHermitian := by
  have hx : Xᴴ = X := signedPauli_hermitian 0
  have hz : Zᴴ = Z := signedPauli_hermitian 2
  change (direction a b)ᴴ = direction a b
  simp only [direction, conjTranspose_smul, conjTranspose_add, hx, hz,
    show ∀ x : ℝ, star (x : ℂ) = x from Complex.conj_ofReal]

private def directionalState (a b : ℝ) : M₂ := (2⁻¹ : ℂ) • (1 + direction a b)

private theorem directionalState_mem (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    directionalState a b ∈ densityMatrices 2 := by
  constructor
  · exact (projector_isHermitian (direction_isHermitian a b)).posSemidef_of_mul_self
      (projector_square (direction_square a b ha hb))
  · norm_num [directionalState, direction, trace_smul, trace_add, trace_pauli]

private theorem expectation_le (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    {ρ : M₂} (hρ : ρ ∈ densityMatrices 2) :
    a * expectation X ρ + b * expectation Z ρ ≤ r := by
  have hp := (directionalState_mem (-a) (-b) (by nlinarith) (by nlinarith)).1
  have hn := (Complex.nonneg_iff.mp (hp.trace_mul_nonneg hρ.1)).1
  have hn' : 0 ≤ (2⁻¹ : ℝ) * (1 - (r⁻¹ * (a * expectation X ρ + b * expectation Z ρ))) := by
    have eq : ((2⁻¹ : ℂ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
    simp only [directionalState, direction, eq, Matrix.smul_mul, add_mul, one_mul,
      trace_smul, trace_add, hρ.2, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.one_re,
      expectation] at hn ⊢
    convert hn using 1
    ring
  have hle : r⁻¹ * (a * expectation X ρ + b * expectation Z ρ) ≤ 1 := by linarith
  rwa [inv_mul_eq_div, div_le_iff₀ r_pos, one_mul] at hle

private theorem exists_abs_sign (x : ℝ) : ∃ a : ℝ, a ^ 2 = 1 ∧ a * x = |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by norm_num, by simp [abs_of_nonneg h]⟩
  · exact ⟨-1, by norm_num, by simp [abs_of_nonpos h]⟩

/-- Ordinary inputs have replacement error at most `1 / √2`. -/
theorem randomXZ_replacement_le {ρ : M₂} (hρ : ρ ∈ densityMatrices 2) :
    traceNorm (effectReadoutMap randomXZ.ops ρ - randomXZCenter) ≤ (Real.sqrt 2)⁻¹ := by
  obtain ⟨a, ha, hax⟩ := exists_abs_sign (expectation X ρ)
  obtain ⟨b, hb, hbz⟩ := exists_abs_sign (expectation Z ρ)
  have h := expectation_le a b ha hb hρ
  rw [hax, hbz] at h
  rw [randomXZ_error hρ]
  have he : r / 2 = r⁻¹ := by
    field_simp [r_pos.ne']
    nlinarith [r_sq]
  change _ ≤ r⁻¹
  linarith

private theorem expectation_directionalState (k : Fin 3) (a b : ℝ) :
    expectation (pauli k) (directionalState a b) =
      r⁻¹ * (if k = 0 then a else 0) + r⁻¹ * (if k = 2 then b else 0) := by
  have hc : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
  simp only [expectation, directionalState, direction, Matrix.mul_smul, mul_add, mul_one,
    trace_add, trace_smul, trace_pauli, pauli_mul_pauli_trace, hc, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
    Complex.zero_re]
  fin_cases k <;> norm_num <;> ring

private theorem directionalState_sum :
    directionalState 1 1 + directionalState (-1) (-1) = 1 := by
  unfold directionalState direction
  push_cast
  module

private theorem readout_one :
    effectReadoutMap randomXZ.ops (1 : M₂) = (2 : ℂ) • randomXZCenter := by
  rw [effectReadoutMap_apply]
  have h (i : Fin 4) : (signedPauli i).trace = 0 := by
    fin_cases i <;> simp [signedPauli]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [randomXZ, randomXZCenter, Matrix.trace_smul, Matrix.trace_add, h]
    norm_num
  · simp [randomXZCenter, hij]

/-- Every constant matrix replacement incurs at least the ordinary radius.
The center need not be positive, diagonal or trace one. -/
theorem randomXZ_replacement_lower (ζ : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ ρ ∈ densityMatrices 2,
      (Real.sqrt 2)⁻¹ ≤ traceNorm (effectReadoutMap randomXZ.ops ρ - ζ) := by
  let T := effectReadoutMap randomXZ.ops
  let P := directionalState 1 1
  let Q := directionalState (-1) (-1)
  have hP : P ∈ densityMatrices 2 := directionalState_mem 1 1 (by norm_num) (by norm_num)
  have hQ : Q ∈ densityMatrices 2 := directionalState_mem (-1) (-1) (by norm_num) (by norm_num)
  have hsum : T P + T Q = (2 : ℂ) • randomXZCenter := by
    rw [← map_add]
    change effectReadoutMap randomXZ.ops (directionalState 1 1 + directionalState (-1) (-1)) = _
    rw [directionalState_sum, readout_one]
  have hp : traceNorm (T P - randomXZCenter) = r⁻¹ := by
    rw [randomXZ_error hP]
    change (|expectation X (directionalState 1 1)| +
      |expectation Z (directionalState 1 1)|) / 2 = _
    rw [expectation_directionalState 0, expectation_directionalState 2]
    norm_num [abs_of_nonneg (inv_nonneg.mpr r_pos.le)]
  have he : T P - T Q = (2 : ℂ) • (T P - randomXZCenter) := by
    rw [smul_sub, ← hsum]
    module
  have hd : traceNorm (T P - T Q) = 2 * r⁻¹ := by
    rw [he, traceNorm_smul, hp]
    norm_num
  have ht := traceNorm_add_le (T P - ζ) (-(T Q - ζ))
  rw [show T P - ζ + -(T Q - ζ) = T P - T Q by abel,
    ← neg_one_smul ℂ (T Q - ζ), traceNorm_smul, norm_neg, norm_one, one_mul, hd] at ht
  by_cases hp' : r⁻¹ ≤ traceNorm (T P - ζ)
  · exact ⟨P, hP, hp'⟩
  · refine ⟨Q, hQ, ?_⟩
    change r⁻¹ ≤ traceNorm (T Q - ζ)
    linarith

/-- The uniform density center attains the best ordinary bound over all
complex matrix centers for the four-outcome Pauli measurement. -/
theorem randomXZ_isLeast_replacementBound :
    IsLeast {C : ℝ | ∃ ζ : Matrix (Fin 4) (Fin 4) ℂ,
      ∀ ρ ∈ densityMatrices 2, traceNorm (effectReadoutMap randomXZ.ops ρ - ζ) ≤ C}
      (Real.sqrt 2)⁻¹ := by
  refine ⟨⟨randomXZCenter, fun _ hρ ↦ randomXZ_replacement_le hρ⟩, ?_⟩
  rintro C ⟨ζ, hζ⟩
  obtain ⟨ρ, hρ, h⟩ := randomXZ_replacement_lower ζ
  exact h.trans (hζ ρ hρ)

private theorem signedPauli_trace (i : Fin 4) : (signedPauli i).trace = 0 := by
  fin_cases i <;> simp [signedPauli]

private theorem signedPauli_transpose (i : Fin 4) : (signedPauli i)ᵀ = signedPauli i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [signedPauli, pauli]

private theorem bell_slice (a b : Fin 2) :
    bipartiteSlice (omegaProj 2) a b = single a b (2⁻¹ : ℂ) := by
  ext i j
  have hc : ((1 : ℂ) / (r : ℂ)) * star ((1 : ℂ) / (r : ℂ)) = 2⁻¹ := by
    have hr : (0 : ℂ) ≠ (r : ℂ) := by exact_mod_cast r_pos.ne
    have hs : (r : ℂ) ^ 2 = 2 := by exact_mod_cast r_sq
    rw [star_div₀, star_one, show star (r : ℂ) = r from Complex.conj_ofReal r]
    field_simp [hr.symm]
    linear_combination -hs
  have hc' : (r : ℂ)⁻¹ * (r : ℂ)⁻¹ = 2⁻¹ := by
    simpa using hc
  by_cases hi : i = a <;> by_cases hj : j = b <;>
    simp [bipartiteSlice_apply, omegaProj, vecMulVec_apply, omegaVec_apply,
      Matrix.single, hi, hj, eq_comm (a := a), eq_comm (a := b), ← show r = √2 from rfl, hc']

private abbrev Joint := Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ

private def flipOutcome (A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ) : Joint :=
  reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) A

private def readoutDifference (ζ : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
  tensorMapId (effectReadoutMap randomXZ.ops) (omegaProj 2) -
    tensorMapId (tracePrepareMap (α := Fin 2) ζ) (omegaProj 2)

private def diagonalBlock (A : Joint) (i : Fin 4) : M₂ :=
  A.submatrix (fun a ↦ (a, i)) (fun b ↦ (b, i))

private theorem readoutDifference_block (ζ : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    diagonalBlock (flipOutcome (readoutDifference ζ)) i =
      (8⁻¹ : ℂ) • (1 + signedPauli i) - ((2⁻¹ : ℂ) * ζ i i) • 1 := by
  ext a b
  simp only [diagonalBlock, flipOutcome, reindex_apply, submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, readoutDifference, Matrix.sub_apply,
    tensorMapId_apply, bell_slice, effectReadoutMap_apply, diagonal_apply_eq,
    trace_mul_single, tracePrepareMap_apply, Matrix.smul_apply, smul_eq_mul]
  have hs : randomXZ.ops i b a = randomXZ.ops i a b := by
    have he : signedPauli i b a = signedPauli i a b :=
      congrArg (fun A : M₂ ↦ A a b) (signedPauli_transpose i)
    simp only [randomXZ, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, he]
    by_cases hab : a = b
    · subst b; rfl
    · simp [hab, Ne.symm hab]
  rw [hs]
  by_cases h : a = b
  · subst b
    simp [randomXZ]
    ring
  · simp [randomXZ, Matrix.trace_single_eq_of_ne _ _ _ h, h]
    ring

private theorem trace_mul_blockDiagonal (A : Joint) (B : Fin 4 → M₂) :
    (A * blockDiagonal B).trace = ∑ i, (diagonalBlock A i * B i).trace := by
  simp only [trace, diag, Fintype.sum_prod_type, Matrix.mul_apply, diagonalBlock,
    submatrix_apply, blockDiagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq']
  rw [Finset.sum_comm]
  simp

private def readoutSign : Joint := blockDiagonal signedPauli

private theorem readoutSign_unitary : readoutSign ∈ unitaryGroup (Fin 2 × Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, readoutSign, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul]
  simp only [(signedPauli_hermitian _).eq, signedPauli_square]
  exact blockDiagonal_one

private def jointIndex : (Fin 2 × Fin 4) ≃ Fin 8 := finProdFinEquiv

private theorem reindex_readoutSign_unitary :
    reindex jointIndex jointIndex readoutSign ∈ unitaryGroup (Fin 8) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have h := mem_unitaryGroup_iff.mp readoutSign_unitary
  rw [star_eq_conjTranspose] at h
  change reindex jointIndex jointIndex readoutSign *
    reindex jointIndex jointIndex readoutSignᴴ = 1
  rw [← reindex_mul, h]
  exact submatrix_one_equiv jointIndex.symm

private theorem readoutDifference_trace (ζ : Matrix (Fin 4) (Fin 4) ℂ) :
    ((flipOutcome (readoutDifference ζ))ᴴ * readoutSign).trace = 1 := by
  rw [readoutSign, trace_mul_blockDiagonal]
  have h (i : Fin 4) : (diagonalBlock (flipOutcome (readoutDifference ζ))ᴴ i *
      signedPauli i).trace = 4⁻¹ := by
    rw [show diagonalBlock (flipOutcome (readoutDifference ζ))ᴴ i =
        (diagonalBlock (flipOutcome (readoutDifference ζ)) i)ᴴ from rfl,
      readoutDifference_block, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_add, conjTranspose_one, (signedPauli_hermitian i).eq]
    simp [sub_mul, add_mul, signedPauli_square, trace_sub, trace_smul,
      trace_add, signedPauli_trace]
    norm_num
  rw [Finset.sum_congr rfl fun i _ ↦ h i]
  norm_num

/-- A maximally entangled two-qubit input incurs error at least one against
every replacement matrix. The block-diagonal signed-Pauli test cancels
the replacement term even for non-Hermitian centers. -/
theorem randomXZ_bell_replacement_lower (ζ : Matrix (Fin 4) (Fin 4) ℂ) :
    1 ≤ rectangularTraceNorm
      (tensorMapId (effectReadoutMap randomXZ.ops) (omegaProj 2) -
        tensorMapId (tracePrepareMap (α := Fin 2) ζ) (omegaProj 2)) := by
  change 1 ≤ rectangularTraceNorm (readoutDifference ζ)
  rw [← rectangularTraceNorm_reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)]
  change 1 ≤ rectangularTraceNorm (flipOutcome (readoutDifference ζ))
  rw [← rectangularTraceNorm_reindex jointIndex jointIndex, rectangularTraceNorm_square]
  have h := norm_trace_conjTranspose_mul_unitary_le (reindex jointIndex jointIndex
    (flipOutcome (readoutDifference ζ))) reindex_readoutSign_unitary
  change ‖(reindex jointIndex jointIndex (flipOutcome (readoutDifference ζ))ᴴ *
    reindex jointIndex jointIndex readoutSign).trace‖ ≤ _ at h
  rw [← reindex_mul, trace_reindex, readoutDifference_trace, norm_one] at h
  exact h

private theorem randomXZ_joint_sub_uniform {k : ℕ}
    (ρ : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) :
    tensorMapId (effectReadoutMap randomXZ.ops) ρ -
      tensorMapId (tracePrepareMap (α := Fin 2) randomXZCenter) ρ =
      ∑ i : Fin 4, (4⁻¹ : ℂ) •
        (single i i 1 ⊗ₖ conditionalSlice ρ (signedPauli i)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.sub_apply, tensorMapId_apply, effectReadoutMap_apply,
    tracePrepareMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    kroneckerMap_apply, conditionalSlice_eq_trace_mul_bipartiteSlice]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simp only [randomXZ, randomXZCenter, diagonal_apply_eq, Matrix.single_apply_same,
        one_mul, Matrix.smul_mul, add_mul, trace_smul, trace_add]
      ring
    · simp [randomXZCenter, h]
  · intro j' _ hj'
    simp [hj']
  · simp

private theorem one_add_posSemidef {A : M₂} (hA : A.IsHermitian) (hAA : A * A = 1) :
    (1 + A).PosSemidef := by
  have hp := (projector_isHermitian hA).posSemidef_of_mul_self (projector_square hAA)
  have hc : (0 : ℂ) ≤ (2 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  convert hp.smul hc using 1
  rw [smul_smul]
  norm_num

/-- The uniform center has error at most one with every finite reference. -/
theorem randomXZ_reference_uniform_le {k : ℕ}
    {ρ : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    rectangularTraceNorm (tensorMapId (effectReadoutMap randomXZ.ops) ρ -
      tensorMapId (tracePrepareMap (α := Fin 2) randomXZCenter) ρ) ≤ 1 := by
  rw [randomXZ_joint_sub_uniform]
  refine (rectangularTraceNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, (4⁻¹ : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have h := rectangularTraceNorm_conditionalSlice_le_of_order hρ (s := 1)
        (by simpa using one_add_posSemidef (signedPauli_hermitian i) (signedPauli_square i))
        (by
          rw [Complex.ofReal_one, one_smul, sub_eq_add_neg]
          exact one_add_posSemidef (signedPauli_hermitian i).neg
            (by rw [neg_mul_neg, signedPauli_square]))
      rw [ht, Complex.one_re, one_mul] at h
      rw [rectangularTraceNorm_square] at h
      rw [rectangularTraceNorm_smul, rectangularTraceNorm_single_kronecker]
      norm_num
      linarith
    _ = _ := by norm_num

/-- The Bell witness incurs error exactly one for the same uniform center
that minimizes ordinary replacement error. -/
theorem randomXZ_bell_uniform_error :
    rectangularTraceNorm
      (tensorMapId (effectReadoutMap randomXZ.ops) (omegaProj 2) -
        tensorMapId (tracePrepareMap (α := Fin 2) randomXZCenter) (omegaProj 2)) = 1 :=
  le_antisymm (randomXZ_reference_uniform_le
    (posSemidef_vecMulVec_self_star _) (trace_omegaProj (by decide)))
    (randomXZ_bell_replacement_lower randomXZCenter)

/-- The best constant replacement has exact error one when arbitrary finite
references are allowed, even if the optimization permits any complex center. -/
theorem randomXZ_isLeast_referenceReplacementBound :
    IsLeast {C : ℝ | ∃ ζ : Matrix (Fin 4) (Fin 4) ℂ,
      ∀ (k : ℕ) (ρ : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ),
        ρ.PosSemidef → ρ.trace = 1 →
          rectangularTraceNorm (tensorMapId (effectReadoutMap randomXZ.ops) ρ -
            tensorMapId (tracePrepareMap (α := Fin 2) ζ) ρ) ≤ C} 1 := by
  refine ⟨⟨randomXZCenter, fun _ _ hρ ht ↦ randomXZ_reference_uniform_le hρ ht⟩, ?_⟩
  rintro C ⟨ζ, hζ⟩
  exact (randomXZ_bell_replacement_lower ζ).trans
    (hζ 2 (omegaProj 2) (posSemidef_vecMulVec_self_star _) (trace_omegaProj (by decide)))

/-- The fair X/Z measurement has strictly larger replacement error with
a two-dimensional reference, regardless of the choice of replacement. -/
theorem randomXZ_reference_strict_gap (ζ : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ Ω : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      Ω.PosSemidef ∧ Ω.trace = 1 ∧ (Real.sqrt 2)⁻¹ < rectangularTraceNorm
        (tensorMapId (effectReadoutMap randomXZ.ops) Ω -
          tensorMapId (tracePrepareMap (α := Fin 2) ζ) Ω) := by
  refine ⟨omegaProj 2, posSemidef_vecMulVec_self_star _, trace_omegaProj (by decide), ?_⟩
  apply lt_of_lt_of_le _ (randomXZ_bell_replacement_lower ζ)
  change r⁻¹ < 1
  rw [inv_lt_one₀ r_pos]
  nlinarith [r_sq, r_pos]

end POVM
