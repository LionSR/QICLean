/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.LorentzNormalForm.CanonicalQubitChannels
import QICLean.Channel.LorentzNormalForm.InvertibleFilter
import QICLean.Channel.LorentzNormalForm.LorentzSVD

/-!
# Classification of qubit channels up to invertible Kraus-rank-one filtering

This module proves **Wolf Proposition 2.11** (`Notes/WolfNoteTexSource/ch02_representations.tex`,
Section 2.4, lines 1021--1081) and **Verstraete--Verschelde Theorem 8**
(`arXiv:quant-ph/0202124v2`, Equations (17)--(19)): every qubit quantum channel `T` can be
brought, by pre- and postcomposition with invertible Kraus-rank-one filtering operations
`Φ₁, Φ₂ : Wolf.InvertibleFilter 2`, to a channel `T' = InvertibleFilter.filteredMap Φ₂ T Φ₁` in
one of the three canonical Lorentz normal forms:

1. **Diagonal (bistochastic):** `T' = diagonalMap s₁ s₂ s₃` with nonnegative Bell-diagonal weights
   (`∀ i, 0 ≤ diagonalBellWeight s₁ s₂ s₃ i`), satisfying `IsLorentzDiagonal T'` and
   `Channel.choiRank T' = Fintype.card (diagonalBellSupport s₁ s₂ s₃)`.
2. **Non-diagonal:** `T' = nonDiagonalMap x` with `0 ≤ x ≤ 1`, satisfying
   `IsLorentzNonDiagonal T'` and `Channel.choiRank T' = if x < 1 then 3 else 2`.
3. **Singular:** `T' = singularMap`, satisfying `IsLorentzSingular T'` and
   `Channel.choiRank T' = 2`.

## Main results

* `Wolf.pauliTransferMatrix_injective` — a qubit linear map is uniquely determined by its Pauli
  transfer matrix
* `Wolf.exists_lorentzNormalForm_qubit_canonical` — full classification of qubit channels into the
  three explicit canonical representatives with complete-positivity bounds and exact Choi/Kraus
  ranks (Verstraete--Verschelde Theorem 8; Wolf Proposition 2.11)
* `Wolf.exists_lorentzNormalForm_qubit` — classification in terms of the three predicates
  `IsLorentzDiagonal`, `IsLorentzNonDiagonal`, `IsLorentzSingular` (Wolf Proposition 2.11)

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 2.4, Proposition 2.11]
  [Wolf2012QChannels]
* F. Verstraete and H. Verschelde, *On Quantum Channels*, arXiv:quant-ph/0202124v2, Theorem 8.
* M. M. Wolf and J. I. Cirac, *Dividing Quantum Channels*, arXiv:math-ph/0611057v3, Theorem 18.
-/

open scoped Matrix MatrixGroups BigOperators ComplexOrder
open Matrix Finset

noncomputable section

namespace Wolf

private abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
private abbrev QubitMap := QubitMatrix →ₗ[ℂ] QubitMatrix

/-! ### Pauli transfer injectivity -/

/-- A linear map on `M₂(ℂ)` is uniquely determined by its Pauli-basis transfer matrix. -/
theorem pauliTransferMatrix_injective {T₁ T₂ : QubitMap}
    (h : pauliTransferMatrix T₁ = pauliTransferMatrix T₂) : T₁ = T₂ := by
  have hpauli : ∀ j : Fin 4, T₁ (pauliMatrices j) = T₂ (pauliMatrices j) := by
    intro j
    rw [pauli_expansion_four (T₁ (pauliMatrices j)), pauli_expansion_four (T₂ (pauliMatrices j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hij := congrFun (congrFun h i) j
    simp only [pauliTransferMatrix, pauliTransferEntry] at hij
    have htr : Matrix.trace (pauliMatrices i * T₁ (pauliMatrices j)) =
        Matrix.trace (pauliMatrices i * T₂ (pauliMatrices j)) := by
      have := congrArg (fun z : ℂ ↦ (2 : ℂ) * z) hij
      simpa [← mul_assoc] using this
    rw [htr]
  apply LinearMap.ext
  intro X
  rw [pauli_expansion_four X]
  simp only [map_sum, LinearMap.map_smul, hpauli]

/-! ### Lifting `(L₁, L₂, s)` to invertible Kraus-rank-one filters -/

private theorem exists_invertibleFilter_of_lorentz_scale
    {L₁ L₂ : Matrix (Fin 4) (Fin 4) ℝ} {s : ℝ}
    (hL₁ : IsSpecialOrthochronousLorentz L₁)
    (hL₂ : IsSpecialOrthochronousLorentz L₂) (hs : 0 < s) :
    ∃ Φ₁ Φ₂ : InvertibleFilter 2,
      ∀ T : QubitMap,
        pauliTransferMatrixReal (InvertibleFilter.filteredMap Φ₂ T Φ₁) =
          s⁻¹ • (L₁ * pauliTransferMatrixReal T * L₂) := by
  obtain ⟨X₂, hX₂⟩ := exists_sl2_spinorMatrix_eq hL₁
  obtain ⟨X₁, hX₁⟩ := exists_sl2_spinorMatrix_eq hL₂
  let r : ℝ := (Real.sqrt s)⁻¹
  have hr_ne : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hs).ne'
  have hr_sq : r * r = s⁻¹ := by
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
    have hne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    simp only [r]; field_simp [hne]; linarith
  let c : ℂ := (r : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  have hnormSq : Complex.normSq c = s⁻¹ := by
    simpa [c, Complex.normSq_ofReal] using hr_sq
  let Φ₁ : InvertibleFilter 2 :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero X₁.val (by rw [X₁.property]; exact one_ne_zero)⟩
  let Φ₂ : InvertibleFilter 2 :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (c • X₂.val)
      (by rw [Matrix.det_smul, Fintype.card_fin, X₂.property, mul_one]; exact pow_ne_zero 2 hc_ne)⟩
  refine ⟨Φ₁, Φ₂, fun T ↦ ?_⟩
  have hΦ₁_map : Φ₁.map = unitaryConjLM X₁.val := by
    rw [Φ₁.map_eq_unitaryConjLM]; rfl
  have hΦ₂_map : Φ₂.map = ((s⁻¹ : ℝ) : ℂ) • unitaryConjLM X₂.val := by
    change singleKrausMap (c • X₂.val) = _
    rw [InvertibleFilter.singleKrausMap_smul, hnormSq]
    rfl
  have hfilt : InvertibleFilter.filteredMap Φ₂ T Φ₁ =
      ((s⁻¹ : ℝ) : ℂ) • ((unitaryConjLM X₂.val).comp (T.comp (unitaryConjLM X₁.val))) := by
    ext A a b
    simp [InvertibleFilter.filteredMap, hΦ₁_map, hΦ₂_map]
  ext i j
  rw [hfilt]
  have htwo := congrFun (congrFun (pauliTransferMatrixReal_two_sided_filtering X₂ T X₁) i) j
  rw [hX₂, hX₁] at htwo
  simp only [pauliTransferMatrixReal, pauliTransferEntry, LinearMap.smul_apply, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Matrix.smul_apply] at htwo ⊢
  rw [← htwo]
  have hre : (((1 : ℂ) / 2) * (((s⁻¹ : ℝ) : ℂ) *
      Matrix.trace (pauliMatrices i *
        ((unitaryConjLM X₂.val).comp (T.comp (unitaryConjLM X₁.val))) (pauliMatrices j)))).re =
      s⁻¹ * (((1 : ℂ) / 2) *
        Matrix.trace (pauliMatrices i *
          ((unitaryConjLM X₂.val).comp (T.comp (unitaryConjLM X₁.val))) (pauliMatrices j))).re := by
    have : ((1 : ℂ) / 2) * (((s⁻¹ : ℝ) : ℂ) *
        Matrix.trace (pauliMatrices i *
          ((unitaryConjLM X₂.val).comp (T.comp (unitaryConjLM X₁.val))) (pauliMatrices j))) =
        ((s⁻¹ : ℝ) : ℂ) * (((1 : ℂ) / 2) *
          Matrix.trace (pauliMatrices i *
            ((unitaryConjLM X₂.val).comp (T.comp (unitaryConjLM X₁.val))) (pauliMatrices j))) := by
      ring
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact hre

/-! ### Complete-positivity parameter constraints from the Choi matrix -/

private theorem pauli_action_of_transferMatrixReal {T : QubitMap}
    (hHerm : ∀ M : QubitMatrix, M.IsHermitian → (T M).IsHermitian) (j : Fin 4) :
    T (pauliMatrices j) =
      ∑ i : Fin 4, (pauliTransferMatrixReal T i j : ℂ) • pauliMatrices i := by
  have h := pauliMatrixOfMinkowski_pauliTransferMatrixReal_mulVec hHerm (Pi.single j 1)
  rw [pauliMatrixOfMinkowski_single] at h
  rw [← h, pauliMatrixOfMinkowski]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem choiMatrix_apply_of_pauli {T : QubitMap} (i₁ i₂ j₁ j₂ : Fin 2) :
    ChoiJamiolkowski.choiMatrix T (i₁, i₂) (j₁, j₂) =
      ((1 : ℂ) / 2) * (T (Matrix.single i₂ j₂ (1 : ℂ))) i₁ j₁ := by
  rw [ChoiJamiolkowski.choiMatrix_apply, MaximallyEntangled.omegaSlice_eq_single,
    MaximallyEntangled.omegaCoeff_eq_inv (by norm_num : 0 < 2)]
  have hsingle : Matrix.single i₂ j₂ (1 / ((2 : ℕ) : ℂ)) =
      ((1 : ℂ) / 2) • Matrix.single i₂ j₂ (1 : ℂ) := by
    ext a b; simp [Matrix.single_apply]
  rw [hsingle, LinearMap.map_smul, Matrix.smul_apply, smul_eq_mul]

private theorem matrix_single_pauli_decomp :
    Matrix.single (0 : Fin 2) 0 (1 : ℂ) = ((1 : ℂ) / 2) • (pauliMatrices 0 + pauliMatrices 3) ∧
    Matrix.single (1 : Fin 2) 1 (1 : ℂ) = ((1 : ℂ) / 2) • (pauliMatrices 0 - pauliMatrices 3) ∧
    Matrix.single (0 : Fin 2) 1 (1 : ℂ) =
      ((1 : ℂ) / 2) • (pauliMatrices 1 + Complex.I • pauliMatrices 2) ∧
    Matrix.single (1 : Fin 2) 0 (1 : ℂ) =
      ((1 : ℂ) / 2) • (pauliMatrices 1 - Complex.I • pauliMatrices 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext a b; fin_cases a <;> fin_cases b <;> norm_num [pauliMatrices, Matrix.single])

private theorem quad_choi_nonneg {T : QubitMap} (hCP : IsCPMap T)
    (v : Fin 2 × Fin 2 → ℂ) :
    0 ≤ (star v ⬝ᵥ (ChoiJamiolkowski.choiMatrix T *ᵥ v)).re := by
  have hpsd : (ChoiJamiolkowski.choiMatrix T).PosSemidef :=
    (ChoiRectangular.isKrausCP_iff_choiMatrix_posSemidef T).mp hCP
  exact (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1

private theorem diagonalBellWeight_nonneg_of_isCPMap {T : QubitMap} (hCP : IsCPMap T)
    {s₁ s₂ s₃ : ℝ}
    (hT : pauliTransferMatrixReal T = Matrix.diagonal ![1, s₁, s₂, s₃]) :
    ∀ i : Fin 4, 0 ≤ diagonalBellWeight s₁ s₂ s₃ i := by
  have hHerm : ∀ M : QubitMatrix, M.IsHermitian → (T M).IsHermitian :=
    fun M hM ↦ (isPositiveMap_of_isCPMap hCP).map_isHermitian hM
  have hp0 : T (pauliMatrices 0) = pauliMatrices 0 := by
    rw [pauli_action_of_transferMatrixReal hHerm 0, hT]; simp [Fin.sum_univ_four]
  have hp1 : T (pauliMatrices 1) = (s₁ : ℂ) • pauliMatrices 1 := by
    rw [pauli_action_of_transferMatrixReal hHerm 1, hT]; simp [Fin.sum_univ_four]
  have hp2 : T (pauliMatrices 2) = (s₂ : ℂ) • pauliMatrices 2 := by
    rw [pauli_action_of_transferMatrixReal hHerm 2, hT]; simp [Fin.sum_univ_four]
  have hp3 : T (pauliMatrices 3) = (s₃ : ℂ) • pauliMatrices 3 := by
    rw [pauli_action_of_transferMatrixReal hHerm 3, hT]; simp [Fin.sum_univ_four]
  obtain ⟨hE00, hE11, hE01, hE10⟩ := matrix_single_pauli_decomp
  have hC : ∀ p q : Fin 2 × Fin 2,
      ChoiJamiolkowski.choiMatrix T p q =
        match p, q with
        | (0, 0), (0, 0) => ((1 + s₃ : ℝ) : ℂ) / 4
        | (1, 1), (1, 1) => ((1 + s₃ : ℝ) : ℂ) / 4
        | (0, 0), (1, 1) => ((s₁ + s₂ : ℝ) : ℂ) / 4
        | (1, 1), (0, 0) => ((s₁ + s₂ : ℝ) : ℂ) / 4
        | (0, 1), (0, 1) => ((1 - s₃ : ℝ) : ℂ) / 4
        | (1, 0), (1, 0) => ((1 - s₃ : ℝ) : ℂ) / 4
        | (0, 1), (1, 0) => ((s₁ - s₂ : ℝ) : ℂ) / 4
        | (1, 0), (0, 1) => ((s₁ - s₂ : ℝ) : ℂ) / 4
        | _, _ => 0 := by
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [choiMatrix_apply_of_pauli]
    match i₂, j₂ with
    | 0, 0 =>
      rw [hE00, LinearMap.map_smul, map_add, hp0, hp3]
      fin_cases i₁ <;> fin_cases j₁ <;> norm_num [pauliMatrices] <;> ring
    | 0, 1 =>
      rw [hE01, LinearMap.map_smul, map_add, LinearMap.map_smul, hp1, hp2]
      fin_cases i₁ <;> fin_cases j₁ <;>
        simp only [pauliMatrices, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
          Complex.ofReal_add, Complex.ofReal_sub] <;>
        ring_nf <;> simp only [Complex.I_sq] <;> ring
    | 1, 0 =>
      rw [hE10, LinearMap.map_smul, map_sub, LinearMap.map_smul, hp1, hp2]
      fin_cases i₁ <;> fin_cases j₁ <;>
        simp only [pauliMatrices, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
          Complex.ofReal_add, Complex.ofReal_sub] <;>
        ring_nf <;> simp only [Complex.I_sq] <;> ring
    | 1, 1 =>
      rw [hE11, LinearMap.map_smul, map_sub, hp0, hp3]
      fin_cases i₁ <;> fin_cases j₁ <;> norm_num [pauliMatrices] <;> ring
  have hbell : ∀ (v : Fin 2 × Fin 2 → ℂ),
      0 ≤ (∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
        star (v p) * ChoiJamiolkowski.choiMatrix T p q * v q).re := by
    intro v
    have hq := quad_choi_nonneg hCP v
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hq
  intro i
  fin_cases i
  · have h := hbell (fun p ↦ if p = (0, 0) ∨ p = (1, 1) then 1 else 0)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hC] at h
    norm_num [diagonalBellWeight] at h ⊢; linarith
  · have h := hbell (fun p ↦ if p = (0, 1) ∨ p = (1, 0) then 1 else 0)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hC] at h
    norm_num [diagonalBellWeight] at h ⊢; linarith
  · have h := hbell (fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hC] at h
    norm_num [diagonalBellWeight] at h ⊢; linarith
  · have h := hbell (fun p ↦ if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hC] at h
    norm_num [diagonalBellWeight] at h ⊢; linarith

private theorem nonDiagonal_params_of_isCPMap {T : QubitMap} (hCP : IsCPMap T)
    {α β : ℝ}
    (hT : pauliTransferMatrixReal T =
      !![1, 0, 0, 0; 0, α, 0, 0; 0, 0, β, 0; 2 / 3, 0, 0, 1 / 3]) :
    α = β ∧ |α| ≤ 1 / Real.sqrt 3 := by
  have hHerm : ∀ M : QubitMatrix, M.IsHermitian → (T M).IsHermitian :=
    fun M hM ↦ (isPositiveMap_of_isCPMap hCP).map_isHermitian hM
  have hp0 : T (pauliMatrices 0) = pauliMatrices 0 + ((2 : ℂ) / 3) • pauliMatrices 3 := by
    rw [pauli_action_of_transferMatrixReal hHerm 0, hT]
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [pauliMatrices, Fin.sum_univ_four]
  have hp1 : T (pauliMatrices 1) = (α : ℂ) • pauliMatrices 1 := by
    rw [pauli_action_of_transferMatrixReal hHerm 1, hT]; simp [Fin.sum_univ_four]
  have hp2 : T (pauliMatrices 2) = (β : ℂ) • pauliMatrices 2 := by
    rw [pauli_action_of_transferMatrixReal hHerm 2, hT]; simp [Fin.sum_univ_four]
  have hp3 : T (pauliMatrices 3) = ((1 : ℂ) / 3) • pauliMatrices 3 := by
    rw [pauli_action_of_transferMatrixReal hHerm 3, hT]
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [pauliMatrices, Fin.sum_univ_four]
  obtain ⟨hE00, hE11, hE01, hE10⟩ := matrix_single_pauli_decomp
  have hC : ∀ p q : Fin 2 × Fin 2,
      ChoiJamiolkowski.choiMatrix T p q =
        match p, q with
        | (0, 0), (0, 0) => (1 : ℂ) / 2
        | (1, 1), (1, 1) => (1 : ℂ) / 6
        | (0, 0), (1, 1) => ((α + β : ℝ) : ℂ) / 4
        | (1, 1), (0, 0) => ((α + β : ℝ) : ℂ) / 4
        | (0, 1), (0, 1) => (1 : ℂ) / 3
        | (0, 1), (1, 0) => ((α - β : ℝ) : ℂ) / 4
        | (1, 0), (0, 1) => ((α - β : ℝ) : ℂ) / 4
        | _, _ => 0 := by
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [choiMatrix_apply_of_pauli]
    match i₂, j₂ with
    | 0, 0 =>
      rw [hE00, LinearMap.map_smul, map_add, hp0, hp3]
      fin_cases i₁ <;> fin_cases j₁ <;> norm_num [pauliMatrices]
    | 0, 1 =>
      rw [hE01, LinearMap.map_smul, map_add, LinearMap.map_smul, hp1, hp2]
      fin_cases i₁ <;> fin_cases j₁ <;>
        simp only [pauliMatrices, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
          Complex.ofReal_add, Complex.ofReal_sub] <;>
        ring_nf <;> simp only [Complex.I_sq] <;> ring
    | 1, 0 =>
      rw [hE10, LinearMap.map_smul, map_sub, LinearMap.map_smul, hp1, hp2]
      fin_cases i₁ <;> fin_cases j₁ <;>
        simp only [pauliMatrices, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
          Complex.ofReal_add, Complex.ofReal_sub] <;>
        ring_nf <;> simp only [Complex.I_sq] <;> ring
    | 1, 1 =>
      rw [hE11, LinearMap.map_smul, map_sub, hp0, hp3]
      fin_cases i₁ <;> fin_cases j₁ <;> norm_num [pauliMatrices]
  have hquad : ∀ (v : Fin 2 × Fin 2 → ℂ),
      0 ≤ (∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
        star (v p) * ChoiJamiolkowski.choiMatrix T p q * v q).re := by
    intro v
    have hq := quad_choi_nonneg hCP v
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hq
  have hαβ : α = β := by
    by_contra hne
    let t : ℝ := -(1 : ℝ) / (α - β)
    have h := hquad (fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then (t : ℂ) else 0)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hC] at h
    norm_num at h
    have hcancel : (α - β) * t = -1 := mul_div_cancel₀ (-1) (sub_ne_zero.mpr hne)
    nlinarith
  refine ⟨hαβ, ?_⟩
  have hminor := hquad (fun p ↦ if p = (0, 0) then (-α : ℂ) else if p = (1, 1) then 1 else 0)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hC, hαβ] at hminor
  norm_num at hminor
  have hsq : α ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), hαβ]
    nlinarith
  have hnonneg : 0 ≤ 1 / Real.sqrt 3 := by positivity
  rw [← abs_of_nonneg hnonneg]
  exact sq_le_sq.mp hsq

/-! ### Wolf Proposition 2.11 and Verstraete--Verschelde Theorem 8 -/

/-- **Lorentz normal form for qubit channels (Wolf Proposition 2.11 / Verstraete--Verschelde
Theorem 8), canonical-representative form.** Every qubit quantum channel `T` admits invertible
Kraus-rank-one filtering operations `Φ₁, Φ₂ : InvertibleFilter 2` such that
`T' := InvertibleFilter.filteredMap Φ₂ T Φ₁` is a qubit channel equal to one of the three
canonical representatives in `CanonicalQubitChannels`, with its complete-positivity parameter
constraints and exact Choi/Kraus rank:

1. **Diagonal:** `T' = diagonalMap s₁ s₂ s₃` with `∀ i, 0 ≤ diagonalBellWeight s₁ s₂ s₃ i`,
   `IsLorentzDiagonal T'`, and `Channel.choiRank T' = Fintype.card (diagonalBellSupport s₁ s₂ s₃)`.
2. **Non-diagonal:** `T' = nonDiagonalMap x` with `0 ≤ x ≤ 1`, `IsLorentzNonDiagonal T'`, and
   `Channel.choiRank T' = if x < 1 then 3 else 2`.
3. **Singular:** `T' = singularMap`, `IsLorentzSingular T'`, and `Channel.choiRank T' = 2`.

Source: `Notes/WolfNoteTexSource/ch02_representations.tex`, Section 2.4, Proposition 2.11,
lines 1021--1081; Verstraete--Verschelde, arXiv:quant-ph/0202124v2, Theorem 8. -/
theorem exists_lorentzNormalForm_qubit_canonical {T : QubitMap} (hT : IsChannel T) :
    ∃ Φ₁ Φ₂ : InvertibleFilter 2,
      let T' := InvertibleFilter.filteredMap Φ₂ T Φ₁
      (∃ s₁ s₂ s₃ : ℝ,
        (∀ i, 0 ≤ diagonalBellWeight s₁ s₂ s₃ i) ∧
        T' = diagonalMap s₁ s₂ s₃ ∧
        IsLorentzDiagonal T' ∧
        Channel.choiRank T' = Fintype.card (diagonalBellSupport s₁ s₂ s₃)) ∨
      (∃ x : ℝ,
        0 ≤ x ∧ x ≤ 1 ∧
        T' = nonDiagonalMap x ∧
        IsLorentzNonDiagonal T' ∧
        Channel.choiRank T' = if x < 1 then 3 else 2) ∨
      (T' = singularMap ∧
        IsLorentzSingular T' ∧
        Channel.choiRank T' = 2) := by
  obtain ⟨L₁, L₂, s, hL₁, hL₂, hs, hcases⟩ :=
    exists_lorentz_transfer_normal_form_of_isChannel hT
  rcases hcases with ⟨s₁, s₂, s₃, hdiag⟩ | ⟨α, β, hnond⟩ | hsing
  · -- Case 1: Diagonal normal form
    obtain ⟨Φ₁, Φ₂, hfilt⟩ := exists_invertibleFilter_of_lorentz_scale hL₁ hL₂ hs
    let T' : QubitMap := InvertibleFilter.filteredMap Φ₂ T Φ₁
    have hT'_cp : IsCPMap T' := Φ₂.cp.comp (hT.cp.comp Φ₁.cp)
    have hT'_herm : ∀ M : QubitMatrix, M.IsHermitian → (T' M).IsHermitian :=
      fun M hM ↦ (isPositiveMap_of_isCPMap hT'_cp).map_isHermitian hM
    have hT'_real : pauliTransferMatrixReal T' = Matrix.diagonal ![1, s₁, s₂, s₃] := by
      rw [hfilt T, hdiag]
    have hweight : ∀ i, 0 ≤ diagonalBellWeight s₁ s₂ s₃ i :=
      diagonalBellWeight_nonneg_of_isCPMap hT'_cp hT'_real
    have hT'_eq : T' = diagonalMap s₁ s₂ s₃ := by
      apply pauliTransferMatrix_injective
      rw [pauliTransferMatrix_diagonalMap hweight]
      ext i j
      rw [← coe_pauliTransferMatrixReal_of_preservesHermiticity T' hT'_herm i j, hT'_real]
      fin_cases i <;> fin_cases j <;> simp [diagonalPauliEigenvalue]
    refine ⟨Φ₁, Φ₂, Or.inl ⟨s₁, s₂, s₃, hweight, hT'_eq, ?_, ?_⟩⟩
    · change IsLorentzDiagonal T'; rw [hT'_eq]; exact isLorentzDiagonal_diagonalMap hweight
    · change Channel.choiRank T' = _; rw [hT'_eq]; exact choiRank_diagonalMap hweight
  · -- Case 2: Non-diagonal normal form
    obtain ⟨Φ₁₀, Φ₂₀, hfilt₀⟩ := exists_invertibleFilter_of_lorentz_scale hL₁ hL₂ hs
    let T₀ : QubitMap := InvertibleFilter.filteredMap Φ₂₀ T Φ₁₀
    have hT₀_cp : IsCPMap T₀ := Φ₂₀.cp.comp (hT.cp.comp Φ₁₀.cp)
    have hT₀_real : pauliTransferMatrixReal T₀ =
        !![1, 0, 0, 0; 0, α, 0, 0; 0, 0, β, 0; 2 / 3, 0, 0, 1 / 3] := by
      rw [hfilt₀ T, hnond]
    obtain ⟨rfl, hα_le⟩ := nonDiagonal_params_of_isCPMap hT₀_cp hT₀_real
    let L₂' : Matrix (Fin 4) (Fin 4) ℝ := if 0 ≤ α then L₂ else L₂ * lorentzFlipXY
    have hL₂' : IsSpecialOrthochronousLorentz L₂' := by
      by_cases hα : 0 ≤ α
      · simpa [L₂', hα] using hL₂
      · simpa [L₂', hα] using hL₂.mul lorentzFlipXY_isSpecialOrthochronousLorentz
    obtain ⟨Φ₁, Φ₂, hfilt⟩ := exists_invertibleFilter_of_lorentz_scale hL₁ hL₂' hs
    let T' : QubitMap := InvertibleFilter.filteredMap Φ₂ T Φ₁
    have hT'_cp : IsCPMap T' := Φ₂.cp.comp (hT.cp.comp Φ₁.cp)
    have hT'_herm : ∀ M : QubitMatrix, M.IsHermitian → (T' M).IsHermitian :=
      fun M hM ↦ (isPositiveMap_of_isCPMap hT'_cp).map_isHermitian hM
    let x : ℝ := Real.sqrt 3 * |α|
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      calc x = Real.sqrt 3 * |α| := rfl
        _ ≤ Real.sqrt 3 * (1 / Real.sqrt 3) :=
            mul_le_mul_of_nonneg_left hα_le hsqrt_pos.le
        _ = 1 := by field_simp [hsqrt_pos.ne']
    have hx_div : x / Real.sqrt 3 = |α| := by
      have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      simp only [x]; field_simp [hne]
    have hT'_real : pauliTransferMatrixReal T' =
        !![1, 0, 0, 0; 0, x / Real.sqrt 3, 0, 0; 0, 0, x / Real.sqrt 3, 0; 2 / 3, 0, 0, 1 / 3] := by
      rw [hfilt T, hx_div]
      by_cases hα : 0 ≤ α
      · simp only [L₂', hα, ↓reduceIte, hnond, abs_of_nonneg hα]
      · simp only [L₂', hα, ↓reduceIte, abs_of_neg (lt_of_not_ge hα)]
        rw [← Matrix.mul_assoc, ← smul_mul_assoc, hnond]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [lorentzFlipXY, Matrix.mul_apply, Matrix.diagonal_apply]
    have hT'_eq : T' = nonDiagonalMap x := by
      apply pauliTransferMatrix_injective
      rw [pauliTransferMatrix_nonDiagonalMap hx0 hx1]
      ext i j
      rw [← coe_pauliTransferMatrixReal_of_preservesHermiticity T' hT'_herm i j, hT'_real]
      fin_cases i <;> fin_cases j <;> simp
    refine ⟨Φ₁, Φ₂, Or.inr (Or.inl ⟨x, hx0, hx1, hT'_eq, ?_, ?_⟩)⟩
    · change IsLorentzNonDiagonal T'; rw [hT'_eq]; exact isLorentzNonDiagonal_nonDiagonalMap hx0 hx1
    · change Channel.choiRank T' = _; rw [hT'_eq]
      split_ifs with hlt
      · exact choiRank_nonDiagonalMap_eq_three hx0 hlt
      · have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hlt)
        rw [hx_eq]; exact choiRank_nonDiagonalMap_one
  · -- Case 3: Singular normal form
    obtain ⟨Φ₁, Φ₂, hfilt⟩ := exists_invertibleFilter_of_lorentz_scale hL₁ hL₂ hs
    let T' : QubitMap := InvertibleFilter.filteredMap Φ₂ T Φ₁
    have hT'_cp : IsCPMap T' := Φ₂.cp.comp (hT.cp.comp Φ₁.cp)
    have hT'_herm : ∀ M : QubitMatrix, M.IsHermitian → (T' M).IsHermitian :=
      fun M hM ↦ (isPositiveMap_of_isCPMap hT'_cp).map_isHermitian hM
    have hT'_real : pauliTransferMatrixReal T' =
        !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] := by
      rw [hfilt T, hsing]
    have hT'_eq : T' = singularMap := by
      apply pauliTransferMatrix_injective
      rw [pauliTransferMatrix_singularMap]
      ext i j
      rw [← coe_pauliTransferMatrixReal_of_preservesHermiticity T' hT'_herm i j, hT'_real]
      fin_cases i <;> fin_cases j <;> simp
    refine ⟨Φ₁, Φ₂, Or.inr (Or.inr ⟨hT'_eq, ?_, ?_⟩)⟩
    · change IsLorentzSingular T'; rw [hT'_eq]; exact isLorentzSingular_singularMap
    · change Channel.choiRank T' = _; rw [hT'_eq]; exact choiRank_singularMap

/-- **Wolf Proposition 2.11: Lorentz normal form for qubit channels.** Every qubit quantum channel
`T` can be brought by pre- and postcomposition with invertible Kraus-rank-one filtering operations
`Φ₁, Φ₂ : InvertibleFilter 2` into one of the three canonical Lorentz normal forms:
`IsLorentzDiagonal`, `IsLorentzNonDiagonal`, or `IsLorentzSingular`.

Source: `Notes/WolfNoteTexSource/ch02_representations.tex`, Section 2.4, Proposition 2.11,
lines 1021--1035. -/
theorem exists_lorentzNormalForm_qubit {T : QubitMap} (hT : IsChannel T) :
    ∃ Φ₁ Φ₂ : InvertibleFilter 2,
      let T' := InvertibleFilter.filteredMap Φ₂ T Φ₁
      IsLorentzDiagonal T' ∨ IsLorentzNonDiagonal T' ∨ IsLorentzSingular T' := by
  obtain ⟨Φ₁, Φ₂, hcases⟩ := exists_lorentzNormalForm_qubit_canonical hT
  refine ⟨Φ₁, Φ₂, ?_⟩
  rcases hcases with ⟨_, _, _, _, _, hdiag, _⟩ | ⟨_, _, _, _, hnond, _⟩ | ⟨_, hsing, _⟩
  · exact Or.inl hdiag
  · exact Or.inr (Or.inl hnond)
  · exact Or.inr (Or.inr hsing)

end Wolf
