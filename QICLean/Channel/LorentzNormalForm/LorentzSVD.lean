/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.LorentzNormalForm.LorentzFrame

/-!
# Lorentz singular value decomposition of qubit Pauli transfer matrices

This module establishes the Lorentz singular value decomposition (Verstraete--Dehaene--De Moor
Theorem 3; Verstraete--Verschelde Theorem 8) for the real Pauli transfer matrix `T̂` of a qubit
channel `T`.

Starting from the future-cone positivity of `T̂ M T̂ᵀ`,
`Matrix.exists_lorentz_gram_normal_form_of_cone_nonneg` reduces the Minkowski Gram matrix `A M Aᵀ`
(for `A = L₁⁻¹ T̂`, `L₁ ∈ SO⁺(1, 3)`) to either a diagonal form or the `(0, 3)` Jordan-2 block
`nonDiagonalGramBlock a d₂ d₃`.  Constructing the right Lorentz frame via
`Wolf.lorentz_frame_of_boost_and_spatial` then brings `T̂` under two-sided `SO⁺(1, 3)` action and
positive scaling into one of three exact real transfer matrices: diagonal, non-diagonal
`(2/3, 1/3)`, or singular `(1, 0)`.

## Main results

* `Wolf.pauliTransferMatrixReal_tp_row0` — first row of the real Pauli transfer matrix of any
  trace-preserving qubit map is `(1, 0, 0, 0)`
* `Wolf.lorentz_transfer_case_diagonal` — diagonal Gram reduction to a diagonal transfer matrix
* `Wolf.lorentz_transfer_case_singular` — zero-parameter `(0, 3)` Gram reduction to the singular
  transfer matrix
* `Wolf.lorentz_transfer_case_nondiagonal` — positive-parameter `(0, 3)` Gram reduction to the
  non-diagonal `(2/3, 1/3)` transfer matrix
* `Wolf.exists_lorentz_transfer_normal_form_of_isChannel` — Lorentz SVD reduction of the real Pauli
  transfer matrix of a qubit channel into the three Wolf Proposition 2.11 normal forms

## References

* Verstraete, Dehaene, De Moor, *Local filtering operations on two qubits*,
  arXiv:quant-ph/0011111v1, Theorem 3.
* Verstraete, Verschelde, *On Quantum Channels*, arXiv:quant-ph/0202124v2, Theorem 8.
* Wolf, *Quantum Channels & Operations: Guided Tour*, Section 2.4, Proposition 2.11.
-/

open scoped Matrix BigOperators ComplexOrder
open Matrix Finset

noncomputable section

namespace Wolf

private abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
private abbrev QubitMap := QubitMatrix →ₗ[ℂ] QubitMatrix

/-- The first row of the real Pauli transfer matrix of a trace-preserving qubit map is
`(1, 0, 0, 0)`. -/
theorem pauliTransferMatrixReal_tp_row0 {T : QubitMap} (hTP : IsTracePreservingMap T) :
    ∀ j : Fin 4, pauliTransferMatrixReal T 0 j = if j = 0 then 1 else 0 := by
  intro j
  simp only [pauliTransferMatrixReal, pauliTransferEntry, pauliMatrices_zero, Matrix.one_mul,
    hTP (pauliMatrices j)]
  fin_cases j <;> norm_num [pauliMatrices, Matrix.trace_fin_two]

private theorem lorentz_basis_minkowskiForm {L : Matrix (Fin 4) (Fin 4) ℝ}
    (hL : IsSpecialOrthochronousLorentz L) (a b : Fin 4) :
    Matrix.minkowskiForm (L *ᵥ Pi.single a 1) (L *ᵥ Pi.single b 1) =
      if a = b then (if a = 0 then 1 else -1) else 0 := by
  rw [lorentz_preserves_minkowskiForm hL]
  fin_cases a <;> fin_cases b <;> simp [Matrix.minkowskiForm_eq]

private theorem row_lorentz_mul_of_eq_smul {A L : Matrix (Fin 4) (Fin 4) ℝ}
    (hL : IsSpecialOrthochronousLorentz L) {i a : Fin 4} {c : ℝ}
    (hr : Aᵀ *ᵥ Pi.single i 1 = c • (L *ᵥ Pi.single a 1)) (j : Fin 4) :
    (A * (Matrix.minkowskiMetric * L * Matrix.minkowskiMetric)) i j =
      if j = a then c else 0 := by
  rw [row_lorentz_mul_apply A L i j, metric_mulVec_single j, Matrix.mulVec_smul,
    Matrix.minkowskiForm_smul_right, hr, Matrix.minkowskiForm_smul_left,
    lorentz_basis_minkowskiForm hL a j]
  fin_cases a <;> fin_cases j <;> simp

/-- Diagonal branch of the qubit channel Lorentz SVD: a diagonal Minkowski Gram matrix with
nonnegative leading entry reduces to a diagonal real Pauli transfer matrix `diag(1, s₁, s₂, s₃)`
under two-sided `SO⁺(1, 3)` action and positive scaling. -/
theorem lorentz_transfer_case_diagonal {T : QubitMap} (hT : IsChannel T)
    {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : IsSpecialOrthochronousLorentz L)
    {d₀ d₁ d₂ d₃ : ℝ} (hd₀ : 0 ≤ d₀) (hpos_nn : 0 < d₀ → 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 ≤ d₃)
    (hRe0 : InFutureCone (pauliTransferMatrixReal T *ᵥ Pi.single 0 1))
    (hRe0_0 : (pauliTransferMatrixReal T *ᵥ Pi.single 0 1) 0 = 1)
    (hgram : (L⁻¹ * pauliTransferMatrixReal T) * Matrix.minkowskiMetric *
      (L⁻¹ * pauliTransferMatrixReal T)ᵀ = Matrix.diagonal ![d₀, -d₁, -d₂, -d₃]) :
    ∃ (L₁ L₂ : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ),
      IsSpecialOrthochronousLorentz L₁ ∧ IsSpecialOrthochronousLorentz L₂ ∧ 0 < s ∧
      ∃ s₁ s₂ s₃ : ℝ,
        s⁻¹ • (L₁ * pauliTransferMatrixReal T * L₂) = Matrix.diagonal ![1, s₁, s₂, s₃] := by
  let R : Matrix (Fin 4) (Fin 4) ℝ := pauliTransferMatrixReal T
  let A : Matrix (Fin 4) (Fin 4) ℝ := L⁻¹ * R
  have hAgram : A * Matrix.minkowskiMetric * Aᵀ = Matrix.diagonal ![d₀, -d₁, -d₂, -d₃] := hgram
  have hLinv : IsSpecialOrthochronousLorentz L⁻¹ := hL.inv
  let r : Fin 4 → Fin 4 → ℝ := fun i ↦ Aᵀ *ᵥ Pi.single i 1
  have hr_gram : ∀ i j, Matrix.minkowskiForm (r i) (r j) =
      Matrix.diagonal ![d₀, -d₁, -d₂, -d₃] i j := fun i j ↦ by
    rw [row_minkowskiForm_eq_gram A i j, hAgram]
  have hr0_pos : 0 < r 0 0 := by
    have hr0_eq : r 0 0 = (L⁻¹ *ᵥ (R *ᵥ Pi.single 0 1)) 0 := by
      calc r 0 0 = A 0 0 := by simp [r]
        _ = (A *ᵥ Pi.single 0 1) 0 := by simp
        _ = (L⁻¹ *ᵥ (R *ᵥ Pi.single 0 1)) 0 := by rw [Matrix.mulVec_mulVec]
    rw [hr0_eq]
    exact strict_future_of_lorentz_mulVec hLinv hRe0 (by linarith)
  have hd₀_pos : 0 < d₀ := by
    rcases eq_or_lt_of_le hd₀ with h0 | hpos
    · exfalso
      let y : Fin 4 → ℝ := Matrix.minkowskiMetric *ᵥ r 0
      have hAy : A *ᵥ y = 0 := by
        have : A *ᵥ y = (A * Matrix.minkowskiMetric * Aᵀ) *ᵥ Pi.single 0 1 := by
          simp only [y, r, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [this, hAgram, ← h0]
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      have hRy : R *ᵥ y = 0 := by
        have hLu : IsUnit L.det := by rw [hL.1]; exact isUnit_one
        calc R *ᵥ y = (L * L⁻¹ * R) *ᵥ y := by
              rw [Matrix.mul_nonsing_inv L hLu, Matrix.one_mul]
          _ = L *ᵥ (A *ᵥ y) := by simp only [A, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [hAy, Matrix.mulVec_zero]
      have hrow0 : ∀ j : Fin 4, R 0 j = if j = 0 then 1 else 0 :=
        pauliTransferMatrixReal_tp_row0 hT.tp
      have hRy0 : (R *ᵥ y) 0 = y 0 := by simp [Matrix.mulVec, dotProduct, hrow0]
      have hy0 : y 0 = r 0 0 := by
        simp [y, Matrix.minkowskiMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hzero : (R *ᵥ y) 0 = 0 := congrFun hRy 0
      linarith
    · exact hpos
  obtain ⟨hd₁, hd₂, hd₃⟩ := hpos_nn hd₀_pos
  let s : ℝ := Real.sqrt d₀
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd₀_pos
  have hs_sq : s * s = d₀ := Real.mul_self_sqrt hd₀_pos.le
  let u₀ : Fin 4 → ℝ := s⁻¹ • r 0
  have hu₀ : Matrix.minkowskiForm u₀ u₀ = 1 := by
    rw [Matrix.minkowskiForm_smul_left, Matrix.minkowskiForm_smul_right, hr_gram 0 0]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    field_simp [hs_pos.ne']; linarith only [hs_sq]
  have hu₀_pos : 0 < u₀ 0 := mul_pos (inv_pos.mpr hs_pos) hr0_pos
  obtain ⟨L₂₀, σ₀, σ₁, hL₂₀, _, _, hL₂₀_0, hr1, hr2, hr3⟩ :=
    lorentz_frame_of_boost_and_spatial hu₀ hu₀_pos ![r 1, r 2, r 3] ![d₁, d₂, d₃]
      (fun k ↦ by fin_cases k <;> assumption)
      (fun k ↦ by
        fin_cases k
        · change Matrix.minkowskiForm u₀ (r 1) = 0
          simp [u₀, Matrix.minkowskiForm_smul_left, hr_gram]
        · change Matrix.minkowskiForm u₀ (r 2) = 0
          simp [u₀, Matrix.minkowskiForm_smul_left, hr_gram]
        · change Matrix.minkowskiForm u₀ (r 3) = 0
          simp [u₀, Matrix.minkowskiForm_smul_left, hr_gram])
      (fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [hr_gram])
  have hr1' : Aᵀ *ᵥ Pi.single 1 1 = (σ₀ * Real.sqrt d₁) • (L₂₀ *ᵥ Pi.single 1 1) := hr1
  have hr2' : Aᵀ *ᵥ Pi.single 2 1 = (σ₁ * Real.sqrt d₂) • (L₂₀ *ᵥ Pi.single 2 1) := hr2
  have hr3' : Aᵀ *ᵥ Pi.single 3 1 = Real.sqrt d₃ • (L₂₀ *ᵥ Pi.single 3 1) := hr3
  let L₂ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.minkowskiMetric * L₂₀ * Matrix.minkowskiMetric
  have hL₂ : IsSpecialOrthochronousLorentz L₂ :=
    lorentz_conj_metric_isSpecialOrthochronousLorentz hL₂₀
  have hr0_eq : Aᵀ *ᵥ Pi.single 0 1 = s • (L₂₀ *ᵥ Pi.single 0 1) := by
    change r 0 = _
    rw [hL₂₀_0, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  refine ⟨L⁻¹, L₂, s, hLinv, hL₂, hs_pos, σ₀ * Real.sqrt d₁ / s,
    σ₁ * Real.sqrt d₂ / s, Real.sqrt d₃ / s, ?_⟩
  ext i j
  fin_cases i
  · change s⁻¹ * (A * L₂) 0 j = _
    rw [row_lorentz_mul_of_eq_smul hL₂₀ hr0_eq j]
    fin_cases j <;> simp [hs_pos.ne']
  · change s⁻¹ * (A * L₂) 1 j = _
    rw [row_lorentz_mul_of_eq_smul hL₂₀ hr1' j]
    fin_cases j <;> simp [div_eq_inv_mul]
  · change s⁻¹ * (A * L₂) 2 j = _
    rw [row_lorentz_mul_of_eq_smul hL₂₀ hr2' j]
    fin_cases j <;> simp [div_eq_inv_mul]
  · change s⁻¹ * (A * L₂) 3 j = _
    rw [row_lorentz_mul_of_eq_smul hL₂₀ hr3' j]
    fin_cases j <;> simp [div_eq_inv_mul]

private theorem nonDiagonalGram_rPos_rNeg {A : Matrix (Fin 4) (Fin 4) ℝ} {a d₂ d₃ : ℝ}
    (hAgram : A * Matrix.minkowskiMetric * Aᵀ = Matrix.nonDiagonalGramBlock a d₂ d₃) :
    let r : Fin 4 → Fin 4 → ℝ := fun i ↦ Aᵀ *ᵥ Pi.single i 1
    Matrix.minkowskiForm (r 0 + r 3) (r 0 + r 3) = 0 ∧
    Matrix.minkowskiForm (r 0 - r 3) (r 0 - r 3) = 2 ∧
    Matrix.minkowskiForm (r 0 + r 3) (r 0 - r 3) = 2 * a := by
  intro r
  have hr_gram : ∀ i j, Matrix.minkowskiForm (r i) (r j) =
      Matrix.nonDiagonalGramBlock a d₂ d₃ i j := fun i j ↦ by
    rw [row_minkowskiForm_eq_gram A i j, hAgram]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.minkowskiForm_add_left, Matrix.minkowskiForm_add_right, hr_gram,
      Matrix.nonDiagonalGramBlock, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · simp only [Matrix.minkowskiForm_sub_left, Matrix.minkowskiForm_sub_right, hr_gram,
      Matrix.nonDiagonalGramBlock, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · simp only [Matrix.minkowskiForm_add_left, Matrix.minkowskiForm_sub_right, hr_gram,
      Matrix.nonDiagonalGramBlock, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring

private theorem timeComponent_pos_of_future_form_two (v : Fin 4 → ℝ)
    (hv : InFutureCone v) (hform : Matrix.minkowskiForm v v = 2) : 0 < v 0 := by
  refine lt_of_le_of_ne hv.1 ?_
  intro h0
  have hcalc := Matrix.minkowskiForm_eq v v
  rw [← h0, hform] at hcalc
  nlinarith only [hcalc, sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

private theorem flipYZ_scale_singular_rows {M : Matrix (Fin 4) (Fin 4) ℝ}
    {s : ℝ} (hs : s ≠ 0)
    (hM : ∀ i j : Fin 4, M i j =
      if j = 0 then (if i = 0 then s else if i = 3 then -s else 0) else 0) :
    s⁻¹ • (lorentzFlipYZ * M) =
      !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [lorentzFlipYZ, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four, hM, hs]

private theorem lorentz_singular_gram_reduction {A : Matrix (Fin 4) (Fin 4) ℝ}
    {d₂ d₃ : ℝ} (hd₂0 : 0 ≤ d₂) (hd₂le : d₂ ≤ 0) (hd₃0 : 0 ≤ d₃) (hd₃le : d₃ ≤ 0)
    (hAT_cone : ∀ v : Fin 4 → ℝ, InFutureCone v → InFutureCone (Aᵀ *ᵥ v))
    (hAgram : A * Matrix.minkowskiMetric * Aᵀ = Matrix.nonDiagonalGramBlock 0 d₂ d₃) :
    ∃ (L₂ : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ),
      IsSpecialOrthochronousLorentz L₂ ∧ 0 < s ∧
      s⁻¹ • (lorentzFlipYZ * (A * L₂)) =
        !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] := by
  let r : Fin 4 → Fin 4 → ℝ := fun i ↦ Aᵀ *ᵥ Pi.single i 1
  have hr_gram : ∀ i j, Matrix.minkowskiForm (r i) (r j) =
      Matrix.nonDiagonalGramBlock 0 d₂ d₃ i j := fun i j ↦ by
    rw [row_minkowskiForm_eq_gram A i j, hAgram]
  let rPos : Fin 4 → ℝ := r 0 + r 3
  let rNeg : Fin 4 → ℝ := r 0 - r 3
  obtain ⟨hpp, hmm, hpm0⟩ := nonDiagonalGram_rPos_rNeg hAgram
  have hpm : Matrix.minkowskiForm rNeg rPos = 0 := by
    rw [Matrix.minkowskiForm_symm]
    simpa only [mul_zero] using hpm0
  have hrm_cone : InFutureCone rNeg := by
    have hvec : rNeg = Aᵀ *ᵥ ![1, 0, 0, -1] := by
      ext k; simp [rNeg, r, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    rw [hvec]
    exact hAT_cone ![1, 0, 0, -1] ⟨by norm_num, by simp [minkowskiQuadratic]⟩
  have hrm0_pos : 0 < rNeg 0 := timeComponent_pos_of_future_form_two rNeg hrm_cone hmm
  have htl : 0 < Matrix.minkowskiForm rNeg rNeg := by
    rw [show Matrix.minkowskiForm rNeg rNeg = 2 from hmm]
    norm_num
  have hrp0 : rPos = 0 := by
    by_contra hne
    exact (ne_of_lt (Matrix.minkowskiForm_neg_of_orth_timelike htl hpm hne)) hpp
  have hd2 : d₂ = 0 := le_antisymm hd₂le hd₂0
  have hd3 : d₃ = 0 := le_antisymm hd₃le hd₃0
  have hr10 : r 1 = 0 := by
    by_contra hne
    have horth : Matrix.minkowskiForm rNeg (r 1) = 0 := by
      simp [rNeg, Matrix.minkowskiForm_sub_left, hr_gram, Matrix.nonDiagonalGramBlock]
    have h11 : Matrix.minkowskiForm (r 1) (r 1) = 0 := by
      simp [hr_gram, Matrix.nonDiagonalGramBlock, hd2]
    exact (ne_of_lt (Matrix.minkowskiForm_neg_of_orth_timelike htl horth hne)) h11
  have hr20 : r 2 = 0 := by
    by_contra hne
    have horth : Matrix.minkowskiForm rNeg (r 2) = 0 := by
      simp [rNeg, Matrix.minkowskiForm_sub_left, hr_gram, Matrix.nonDiagonalGramBlock]
    have h22 : Matrix.minkowskiForm (r 2) (r 2) = 0 := by
      simp [hr_gram, Matrix.nonDiagonalGramBlock, hd3]
    exact (ne_of_lt (Matrix.minkowskiForm_neg_of_orth_timelike htl horth hne)) h22
  have hr3_eq : r 3 = -r 0 := eq_neg_of_add_eq_zero_right hrp0
  have hr0_0_pos : 0 < r 0 0 := by
    have htime : rNeg 0 = 2 * r 0 0 := by simp [rNeg, hr3_eq]; ring
    linarith only [htime, hrm0_pos]
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  let u₀ : Fin 4 → ℝ := Real.sqrt 2 • r 0
  have hu₀ : Matrix.minkowskiForm u₀ u₀ = 1 := by
    rw [Matrix.minkowskiForm_smul_left, Matrix.minkowskiForm_smul_right, hr_gram 0 0]
    simp only [Matrix.nonDiagonalGramBlock, Matrix.of_apply, Matrix.cons_val_zero, zero_add]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith only [h2]
  have hu₀q : Wolf.minkowskiQuadratic u₀ = 1 := by rw [wolf_minkowskiQuadratic_eq]; exact hu₀
  have hu₀_pos : 0 < u₀ 0 := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hr0_0_pos
  let B : Matrix (Fin 4) (Fin 4) ℝ := lorentzBoost u₀
  have hB : IsSpecialOrthochronousLorentz B :=
    lorentzBoost_isSpecialOrthochronousLorentz u₀ hu₀q hu₀_pos
  let L₂ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.minkowskiMetric * B * Matrix.minkowskiMetric
  have hL₂ : IsSpecialOrthochronousLorentz L₂ :=
    lorentz_conj_metric_isSpecialOrthochronousLorentz hB
  refine ⟨L₂, s, hL₂, hs_pos, ?_⟩
  have hB0 : B *ᵥ Pi.single 0 1 = u₀ := lorentzBoost_mulVec_single_zero u₀
  have hr0_eq : Aᵀ *ᵥ Pi.single 0 1 = s • (B *ᵥ Pi.single 0 1) := by
    change r 0 = _
    rw [hB0, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', one_smul]
  have hr3_smul : Aᵀ *ᵥ Pi.single 3 1 = (-s) • (B *ᵥ Pi.single 0 1) := by
    change r 3 = _
    rw [hr3_eq, neg_smul]; exact congrArg Neg.neg hr0_eq
  have hAL₂ : ∀ i j : Fin 4, (A * L₂) i j =
      if j = 0 then (if i = 0 then s else if i = 3 then -s else 0) else 0 := by
    intro i j
    fin_cases i
    · change (A * L₂) 0 j = _
      rw [row_lorentz_mul_of_eq_smul hB hr0_eq j]; fin_cases j <;> simp
    · change (A * L₂) 1 j = _
      rw [row_lorentz_mul_of_eq_smul hB (a := 0) (c := 0) (by simpa [r] using hr10) j]
      fin_cases j <;> simp
    · change (A * L₂) 2 j = _
      rw [row_lorentz_mul_of_eq_smul hB (a := 0) (c := 0) (by simpa [r] using hr20) j]
      fin_cases j <;> simp
    · change (A * L₂) 3 j = _
      rw [row_lorentz_mul_of_eq_smul hB hr3_smul j]; fin_cases j <;> simp
  exact flipYZ_scale_singular_rows hs_pos.ne' hAL₂

/-- Singular branch of the qubit channel Lorentz SVD: a `(0, 3)` non-diagonal Gram block with
vanishing parameter `a = 0` reduces to the rank-1 singular transfer matrix. -/
theorem lorentz_transfer_case_singular {T : QubitMap}
    {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : IsSpecialOrthochronousLorentz L)
    {d₂ d₃ : ℝ} (hd₂0 : 0 ≤ d₂) (hd₂le : d₂ ≤ 0) (hd₃0 : 0 ≤ d₃) (hd₃le : d₃ ≤ 0)
    (hAT_cone : ∀ v : Fin 4 → ℝ, InFutureCone v →
      InFutureCone ((L⁻¹ * pauliTransferMatrixReal T)ᵀ *ᵥ v))
    (hgram : (L⁻¹ * pauliTransferMatrixReal T) * Matrix.minkowskiMetric *
      (L⁻¹ * pauliTransferMatrixReal T)ᵀ = Matrix.nonDiagonalGramBlock 0 d₂ d₃) :
    ∃ (L₁ L₂ : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ),
      IsSpecialOrthochronousLorentz L₁ ∧ IsSpecialOrthochronousLorentz L₂ ∧ 0 < s ∧
      s⁻¹ • (L₁ * pauliTransferMatrixReal T * L₂) =
        !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] := by
  obtain ⟨L₂, s, hL₂, hs, hform⟩ :=
    lorentz_singular_gram_reduction hd₂0 hd₂le hd₃0 hd₃le hAT_cone hgram
  refine ⟨lorentzFlipYZ * L⁻¹, L₂, s,
    lorentzFlipYZ_isSpecialOrthochronousLorentz.mul hL.inv, hL₂, hs, ?_⟩
  simpa only [Matrix.mul_assoc] using hform

private theorem orthogonal_to_normalized_boosted_rows (s t : ℝ)
    (r₀ r₃ q₀ q₃ v : Fin 4 → ℝ)
    (hq₀ : q₀ = (t / 2) • (r₀ + r₃) + (t⁻¹ / 2) • (r₀ - r₃))
    (hq₃ : q₃ = (-(t / 2)) • (r₀ + r₃) + (t⁻¹ / 2) • (r₀ - r₃))
    (h₀ : Matrix.minkowskiForm r₀ v = 0) (h₃ : Matrix.minkowskiForm r₃ v = 0) :
    Matrix.minkowskiForm (s⁻¹ • q₀) v = 0 ∧
      Matrix.minkowskiForm ((3 : ℝ) • (s⁻¹ • q₃ - (2 / 3 : ℝ) • (s⁻¹ • q₀))) v = 0 := by
  have hq₀v : Matrix.minkowskiForm q₀ v = 0 := by
    simp [hq₀, Matrix.minkowskiForm_add_left, Matrix.minkowskiForm_sub_left,
      Matrix.minkowskiForm_smul_left, h₀, h₃]
  have hq₃v : Matrix.minkowskiForm q₃ v = 0 := by
    rw [hq₃, Matrix.minkowskiForm_add_left, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_left, Matrix.minkowskiForm_add_left,
      Matrix.minkowskiForm_sub_left, h₀, h₃]
    ring
  simp [Matrix.minkowskiForm_sub_left, Matrix.minkowskiForm_smul_left, hq₀v, hq₃v]

private theorem lorentz_nondiagonal_gram_reduction {A : Matrix (Fin 4) (Fin 4) ℝ}
    {a d₂ d₃ : ℝ} (ha_pos : 0 < a) (hd₂0 : 0 ≤ d₂) (hd₃0 : 0 ≤ d₃)
    (hAT_cone : ∀ v : Fin 4 → ℝ, InFutureCone v → InFutureCone (Aᵀ *ᵥ v))
    (hAgram : A * Matrix.minkowskiMetric * Aᵀ = Matrix.nonDiagonalGramBlock a d₂ d₃) :
    let t : ℝ := (2 * Real.sqrt a)⁻¹
    ∃ (L₂ : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ),
      IsSpecialOrthochronousLorentz L₂ ∧ 0 < s ∧
      ∃ α β : ℝ, s⁻¹ • (lorentzFlipYZ * lorentzZBoost t * A * L₂) =
        !![1, 0, 0, 0; 0, α, 0, 0; 0, 0, β, 0; 2 / 3, 0, 0, 1 / 3] := by
  intro t
  let r : Fin 4 → Fin 4 → ℝ := fun i ↦ Aᵀ *ᵥ Pi.single i 1
  let rPos : Fin 4 → ℝ := r 0 + r 3
  let rNeg : Fin 4 → ℝ := r 0 - r 3
  obtain ⟨hpp, hmm, hpm⟩ := nonDiagonalGram_rPos_rNeg hAgram
  have hrp_cone : InFutureCone rPos := by
    have hvec : rPos = Aᵀ *ᵥ ![1, 0, 0, 1] := by
      ext k; simp [rPos, r, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hvec]
    exact hAT_cone ![1, 0, 0, 1] ⟨by norm_num, by simp [minkowskiQuadratic]⟩
  have hrm_cone : InFutureCone rNeg := by
    have hvec : rNeg = Aᵀ *ᵥ ![1, 0, 0, -1] := by
      ext k; simp [rNeg, r, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    rw [hvec]
    exact hAT_cone ![1, 0, 0, -1] ⟨by norm_num, by simp [minkowskiQuadratic]⟩
  have hrm0_pos : 0 < rNeg 0 := timeComponent_pos_of_future_form_two rNeg hrm_cone hmm
  have ht_pos : 0 < t := inv_pos.mpr (by positivity)
  have htinv_sq : t⁻¹ ^ 2 = 4 * a := by
    simp only [t, inv_inv, mul_pow, Real.sq_sqrt ha_pos.le]
    ring
  let A' : Matrix (Fin 4) (Fin 4) ℝ := lorentzFlipYZ * lorentzZBoost t * A
  let r' : Fin 4 → Fin 4 → ℝ := fun i ↦ A'ᵀ *ᵥ Pi.single i 1
  have hr'0 : r' 0 = (t / 2) • rPos + (t⁻¹ / 2) • rNeg := by
    ext k
    simp only [r', A', rPos, rNeg, r, lorentzFlipYZ, lorentzZBoost, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Pi.single_apply, Fin.sum_univ_four, Fin.isValue, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.of_apply, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
      one_mul, mul_one]
    ring
  have hr'3 : r' 3 = (-(t / 2)) • rPos + (t⁻¹ / 2) • rNeg := by
    ext k
    simp only [r', A', rPos, rNeg, r, lorentzFlipYZ, lorentzZBoost, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Pi.single_apply, Fin.sum_univ_four, Fin.isValue, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.of_apply, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
      one_mul, mul_one, neg_mul]
    ring
  have hr'1 : r' 1 = r 1 := by
    ext k
    simp [r', A', r, lorentzFlipYZ, lorentzZBoost, Matrix.mul_apply, Fin.sum_univ_four]
  have hr'2 : r' 2 = -r 2 := by
    ext k
    simp [r', A', r, lorentzFlipYZ, lorentzZBoost, Matrix.mul_apply, Fin.sum_univ_four]
  have h00' : Matrix.minkowskiForm (r' 0) (r' 0) = 3 * a := by
    rw [hr'0, Matrix.minkowskiForm_add_left, Matrix.minkowskiForm_add_right,
      Matrix.minkowskiForm_add_right, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_right, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_right, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_right, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_right, Matrix.minkowskiForm_symm rNeg rPos, hpp, hmm, hpm]
    field_simp [ht_pos.ne'] at htinv_sq ⊢; nlinarith only [htinv_sq]
  have h03' : Matrix.minkowskiForm (r' 0) (r' 3) = 2 * a := by
    rw [hr'0, hr'3, Matrix.minkowskiForm_add_left, Matrix.minkowskiForm_add_right,
      Matrix.minkowskiForm_add_right, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_right, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_right, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_right, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_right, Matrix.minkowskiForm_symm rNeg rPos, hpp, hmm, hpm]
    field_simp [ht_pos.ne'] at htinv_sq ⊢; nlinarith only [htinv_sq]
  have h33' : Matrix.minkowskiForm (r' 3) (r' 3) = a := by
    rw [hr'3, Matrix.minkowskiForm_add_left, Matrix.minkowskiForm_add_right,
      Matrix.minkowskiForm_add_right, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_right, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_right, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_right, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_right, Matrix.minkowskiForm_symm rNeg rPos, hpp, hmm, hpm]
    field_simp [ht_pos.ne'] at htinv_sq ⊢; nlinarith only [htinv_sq]
  let s : ℝ := Real.sqrt (3 * a)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s * s = 3 * a := Real.mul_self_sqrt (by positivity)
  let u₀ : Fin 4 → ℝ := s⁻¹ • r' 0
  let u₃ : Fin 4 → ℝ := (3 : ℝ) • (s⁻¹ • r' 3 - (2 / 3 : ℝ) • u₀)
  have hu₀ : Matrix.minkowskiForm u₀ u₀ = 1 := by
    rw [Matrix.minkowskiForm_smul_left, Matrix.minkowskiForm_smul_right, h00']
    field_simp [hs_pos.ne']; linarith only [hs_sq]
  have hu₀_pos : 0 < u₀ 0 := by
    have hr'0_pos : 0 < r' 0 0 := by
      rw [hr'0]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : 0 ≤ t / 2 * rPos 0 :=
        mul_nonneg (div_nonneg ht_pos.le two_pos.le) hrp_cone.1
      have h2 : 0 < t⁻¹ / 2 * rNeg 0 :=
        mul_pos (div_pos (inv_pos.mpr ht_pos) two_pos) hrm0_pos
      exact add_pos_of_nonneg_of_pos h1 h2
    exact mul_pos (inv_pos.mpr hs_pos) hr'0_pos
  have hu03 : Matrix.minkowskiForm u₀ u₃ = 0 := by
    simp only [u₃, u₀, Matrix.minkowskiForm_smul_right, Matrix.minkowskiForm_sub_right,
      Matrix.minkowskiForm_smul_left, h00', h03']
    field_simp [hs_pos.ne']; nlinarith only [hs_sq]
  have hu33 : Matrix.minkowskiForm u₃ u₃ = -1 := by
    simp only [u₃, u₀, Matrix.minkowskiForm_smul_left, Matrix.minkowskiForm_smul_right,
      Matrix.minkowskiForm_sub_left, Matrix.minkowskiForm_sub_right,
      Matrix.minkowskiForm_symm (r' 3) (r' 0), h00', h03', h33']
    field_simp [hs_pos.ne']; nlinarith only [hs_sq]
  have horth_12 (v : Fin 4 → ℝ)
      (hv0 : Matrix.minkowskiForm (r 0) v = 0) (hv3 : Matrix.minkowskiForm (r 3) v = 0) :
      Matrix.minkowskiForm u₀ v = 0 ∧ Matrix.minkowskiForm u₃ v = 0 :=
    orthogonal_to_normalized_boosted_rows s t (r 0) (r 3) (r' 0) (r' 3) v hr'0 hr'3 hv0 hv3
  have hr'1_orth := horth_12 (r' 1)
    (by rw [hr'1, row_minkowskiForm_eq_gram A, hAgram]; simp [Matrix.nonDiagonalGramBlock])
    (by rw [hr'1, row_minkowskiForm_eq_gram A, hAgram]; simp [Matrix.nonDiagonalGramBlock])
  have hr'2_orth := horth_12 (r' 2)
    (by rw [hr'2, show -r 2 = (-1 : ℝ) • r 2 by simp, Matrix.minkowskiForm_smul_right,
          row_minkowskiForm_eq_gram A, hAgram]; simp [Matrix.nonDiagonalGramBlock])
    (by rw [hr'2, show -r 2 = (-1 : ℝ) • r 2 by simp, Matrix.minkowskiForm_smul_right,
          row_minkowskiForm_eq_gram A, hAgram]; simp [Matrix.nonDiagonalGramBlock])
  have hr'11 : Matrix.minkowskiForm (r' 1) (r' 1) = -d₂ := by
    rw [hr'1, row_minkowskiForm_eq_gram A, hAgram]; simp [Matrix.nonDiagonalGramBlock]
  have hr'22 : Matrix.minkowskiForm (r' 2) (r' 2) = -d₃ := by
    rw [hr'2, show -r 2 = (-1 : ℝ) • r 2 by simp, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_right, row_minkowskiForm_eq_gram A, hAgram]
    simp [Matrix.nonDiagonalGramBlock]
  have hr'12 : Matrix.minkowskiForm (r' 1) (r' 2) = 0 := by
    rw [hr'1, hr'2, show -r 2 = (-1 : ℝ) • r 2 by simp, Matrix.minkowskiForm_smul_right,
      row_minkowskiForm_eq_gram A, hAgram]
    simp [Matrix.nonDiagonalGramBlock]
  obtain ⟨L₂₀, σ₀, σ₁, hL₂₀, _, _, hL₂₀_0, hv1, hv2, hv3⟩ :=
    lorentz_frame_of_boost_and_spatial hu₀ hu₀_pos ![r' 1, r' 2, u₃] ![d₂, d₃, 1]
      (fun k ↦ by
        fin_cases k
        · exact hd₂0
        · exact hd₃0
        · norm_num)
      (fun k ↦ by
        fin_cases k
        · exact hr'1_orth.1
        · exact hr'2_orth.1
        · exact hu03)
      (fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [hr'11, hr'22, hr'12, hu33, hr'1_orth.2, hr'2_orth.2,
            Matrix.minkowskiForm_symm (r' 1) _, Matrix.minkowskiForm_symm (r' 2) _])
  have hv1' : A'ᵀ *ᵥ Pi.single 1 1 = (σ₀ * Real.sqrt d₂) • (L₂₀ *ᵥ Pi.single 1 1) := hv1
  have hv2' : A'ᵀ *ᵥ Pi.single 2 1 = (σ₁ * Real.sqrt d₃) • (L₂₀ *ᵥ Pi.single 2 1) := hv2
  have hu3_eq : u₃ = L₂₀ *ᵥ Pi.single 3 1 := by simpa using hv3
  let L₂ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.minkowskiMetric * L₂₀ * Matrix.minkowskiMetric
  have hL₂ : IsSpecialOrthochronousLorentz L₂ :=
    lorentz_conj_metric_isSpecialOrthochronousLorentz hL₂₀
  have hr'0_eq : A'ᵀ *ᵥ Pi.single 0 1 = s • (L₂₀ *ᵥ Pi.single 0 1) := by
    change r' 0 = _
    rw [hL₂₀_0, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  have hr'3_eq : r' 3 = (2 / 3 * s) • (L₂₀ *ᵥ Pi.single 0 1) +
      (1 / 3 * s) • (L₂₀ *ᵥ Pi.single 3 1) := by
    ext k
    have hk0 : u₀ k = s⁻¹ * r' 0 k := rfl
    have hk3 : u₃ k = 3 * (s⁻¹ * r' 3 k - 2 / 3 * u₀ k) := rfl
    have hL0k : (L₂₀ *ᵥ Pi.single 0 1) k = u₀ k := congrFun hL₂₀_0 k
    have hL3k : (L₂₀ *ᵥ Pi.single 3 1) k = u₃ k := (congrFun hu3_eq k).symm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL0k, hL3k, hk3, hk0]
    field_simp [hs_pos.ne']; ring
  refine ⟨L₂, s, hL₂, hs_pos, σ₀ * Real.sqrt d₂ / s, σ₁ * Real.sqrt d₃ / s, ?_⟩
  ext i j
  fin_cases i
  · change s⁻¹ * (A' * L₂) 0 j = _
    rw [row_lorentz_mul_of_eq_smul hL₂₀ hr'0_eq j]
    fin_cases j <;> simp [hs_pos.ne']
  · change s⁻¹ * (A' * L₂) 1 j = _
    rw [row_lorentz_mul_of_eq_smul hL₂₀ hv1' j]
    fin_cases j <;> simp [div_eq_inv_mul]
  · change s⁻¹ * (A' * L₂) 2 j = _
    rw [row_lorentz_mul_of_eq_smul hL₂₀ hv2' j]
    fin_cases j <;> simp [div_eq_inv_mul]
  · change s⁻¹ * (A' * L₂) 3 j = _
    rw [row_lorentz_mul_apply A' L₂₀ 3 j, metric_mulVec_single j, Matrix.mulVec_smul,
      Matrix.minkowskiForm_smul_right, show A'ᵀ *ᵥ Pi.single 3 1 = r' 3 from rfl,
      hr'3_eq, Matrix.minkowskiForm_add_left, Matrix.minkowskiForm_smul_left,
      Matrix.minkowskiForm_smul_left, lorentz_basis_minkowskiForm hL₂₀ 0 j,
      lorentz_basis_minkowskiForm hL₂₀ 3 j]
    fin_cases j
    · simp; field_simp [hs_pos.ne']
    · simp
    · simp
    · simp; field_simp [hs_pos.ne']

/-- Non-diagonal branch of the qubit channel Lorentz SVD: a `(0, 3)` non-diagonal Gram block with
positive parameter `a > 0` reduces to the `(2/3, 1/3)` non-diagonal transfer matrix. -/
theorem lorentz_transfer_case_nondiagonal {T : QubitMap}
    {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : IsSpecialOrthochronousLorentz L)
    {a d₂ d₃ : ℝ} (ha_pos : 0 < a) (hd₂0 : 0 ≤ d₂) (hd₃0 : 0 ≤ d₃)
    (hAT_cone : ∀ v : Fin 4 → ℝ, InFutureCone v →
      InFutureCone ((L⁻¹ * pauliTransferMatrixReal T)ᵀ *ᵥ v))
    (hgram : (L⁻¹ * pauliTransferMatrixReal T) * Matrix.minkowskiMetric *
      (L⁻¹ * pauliTransferMatrixReal T)ᵀ = Matrix.nonDiagonalGramBlock a d₂ d₃) :
    ∃ (L₁ L₂ : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ),
      IsSpecialOrthochronousLorentz L₁ ∧ IsSpecialOrthochronousLorentz L₂ ∧ 0 < s ∧
      ∃ α β : ℝ,
        s⁻¹ • (L₁ * pauliTransferMatrixReal T * L₂) =
          !![1, 0, 0, 0; 0, α, 0, 0; 0, 0, β, 0; 2 / 3, 0, 0, 1 / 3] := by
  let t : ℝ := (2 * Real.sqrt a)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by positivity)
  obtain ⟨L₂, s, hL₂, hs_pos, α, β, hform⟩ :=
    lorentz_nondiagonal_gram_reduction ha_pos hd₂0 hd₃0 hAT_cone hgram
  let L₁ : Matrix (Fin 4) (Fin 4) ℝ := lorentzFlipYZ * lorentzZBoost t * L⁻¹
  have hL₁ : IsSpecialOrthochronousLorentz L₁ :=
    (lorentzFlipYZ_isSpecialOrthochronousLorentz.mul
      (lorentzZBoost_isSpecialOrthochronousLorentz ht_pos)).mul hL.inv
  refine ⟨L₁, L₂, s, hL₁, hL₂, hs_pos, α, β, ?_⟩
  simpa only [L₁, Matrix.mul_assoc] using hform

/-- **Lorentz singular value decomposition of a qubit channel's Pauli transfer matrix
(Verstraete--Dehaene--De Moor Theorem 3 / Verstraete--Verschelde Theorem 8).**
For every qubit channel `T`, there exist special orthochronous Lorentz transformations
`L₁, L₂ ∈ SO⁺(1, 3)` and a positive real scalar `s > 0` such that
`s⁻¹ • (L₁ * pauliTransferMatrixReal T * L₂)` is either:
1. diagonal `diagonal ![1, s₁, s₂, s₃]`,
2. non-diagonal `!![1, 0, 0, 0; 0, α, 0, 0; 0, 0, β, 0; 2 / 3, 0, 0, 1 / 3]`, or
3. singular `!![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]`. -/
theorem exists_lorentz_transfer_normal_form_of_isChannel {T : QubitMap} (hT : IsChannel T) :
    ∃ (L₁ L₂ : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ),
      IsSpecialOrthochronousLorentz L₁ ∧ IsSpecialOrthochronousLorentz L₂ ∧ 0 < s ∧
      ((∃ s₁ s₂ s₃ : ℝ,
          s⁻¹ • (L₁ * pauliTransferMatrixReal T * L₂) = Matrix.diagonal ![1, s₁, s₂, s₃]) ∨
       (∃ α β : ℝ,
          s⁻¹ • (L₁ * pauliTransferMatrixReal T * L₂) =
            !![1, 0, 0, 0; 0, α, 0, 0; 0, 0, β, 0; 2 / 3, 0, 0, 1 / 3]) ∨
       s⁻¹ • (L₁ * pauliTransferMatrixReal T * L₂) =
         !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]) := by
  have hPos : IsPositiveMap T := isPositiveMap_of_isCPMap hT.cp
  obtain ⟨L, hLdet, hLM, hL00, hcases⟩ :=
    Matrix.exists_lorentz_gram_normal_form_of_cone_nonneg
      (pauliTransferMatrixReal_gram_cone_nonneg hPos)
  have hL : IsSpecialOrthochronousLorentz L :=
    isSpecialOrthochronousLorentz_iff_matrix.mpr ⟨hLdet, hLM, hL00⟩
  have hLinv : IsSpecialOrthochronousLorentz L⁻¹ := hL.inv
  have hRe0 : InFutureCone (pauliTransferMatrixReal T *ᵥ Pi.single 0 1) := by
    have hHerm : ∀ M : QubitMatrix, M.IsHermitian → (T M).IsHermitian :=
      fun M hM ↦ hPos.map_isHermitian hM
    rw [← posSemidef_pauliMatrixOfMinkowski_iff,
      pauliMatrixOfMinkowski_pauliTransferMatrixReal_mulVec hHerm, pauliMatrixOfMinkowski_single,
      pauliMatrices_zero]
    exact hPos 1 Matrix.PosSemidef.one
  have hRe0_0 : (pauliTransferMatrixReal T *ᵥ Pi.single 0 1) 0 = 1 := by
    have := pauliTransferMatrixReal_tp_row0 hT.tp 0
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hAT_cone : ∀ v : Fin 4 → ℝ, InFutureCone v →
      InFutureCone ((L⁻¹ * pauliTransferMatrixReal T)ᵀ *ᵥ v) := by
    intro v hv
    have hLv : InFutureCone ((L⁻¹)ᵀ *ᵥ v) := by
      have hLinvT : IsSpecialOrthochronousLorentz (L⁻¹)ᵀ := by
        rw [isSpecialOrthochronousLorentz_iff_matrix]
        refine ⟨by rw [Matrix.det_transpose, hLinv.1], ?_, hLinv.2.2⟩
        simpa [wolf_minkowskiMetric_eq] using hLinv.transpose_mul_metric_mul
      obtain ⟨X, hX⟩ := exists_sl2_spinorMatrix_eq hLinvT
      rw [← hX]
      exact (spinorMatrix_mem_futureCone_iff X v).mpr hv
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    exact inFutureCone_pauliTransferMatrixReal_transpose_mulVec hPos hLv
  rcases hcases with ⟨d₀, d₁, d₂, d₃, hd₀, _, _, _, hpos_nn, hgram⟩ |
      ⟨a, d₂, d₃, ha, hd₂0, hd₂a, hd₃0, hd₃a, hgram⟩
  · obtain ⟨L₁, L₂, s, hL₁, hL₂, hs, hdiag⟩ :=
      lorentz_transfer_case_diagonal hT hL hd₀ hpos_nn hRe0 hRe0_0 hgram
    exact ⟨L₁, L₂, s, hL₁, hL₂, hs, Or.inl hdiag⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain ⟨L₁, L₂, s, hL₁, hL₂, hs, hsing⟩ :=
        lorentz_transfer_case_singular hL hd₂0 hd₂a hd₃0 hd₃a hAT_cone hgram
      exact ⟨L₁, L₂, s, hL₁, hL₂, hs, Or.inr (Or.inr hsing)⟩
    · obtain ⟨L₁, L₂, s, hL₁, hL₂, hs, hnond⟩ :=
        lorentz_transfer_case_nondiagonal hL ha_pos hd₂0 hd₃0 hAT_cone hgram
      exact ⟨L₁, L₂, s, hL₁, hL₂, hs, Or.inr (Or.inl hnond)⟩

end Wolf
