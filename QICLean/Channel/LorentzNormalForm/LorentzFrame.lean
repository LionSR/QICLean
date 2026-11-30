/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Algebra.Matrix.MinkowskiConeExclusion
import QICLean.Channel.LorentzNormalForm.SpinorCover

/-!
# Lorentz frames and future-cone positivity for qubit Pauli transfer matrices

This module provides the geometric and group-theoretic building blocks for the Lorentz singular
value decomposition of qubit Pauli transfer matrices
(`QICLean.Channel.LorentzNormalForm.LorentzSVD`):

1. Bridges between `Wolf.minkowskiMetric` / `Wolf.minkowskiBilinear` and `Matrix.minkowskiMetric` /
   `Matrix.minkowskiForm`.
2. Explicit elements of `SO⁺(1, 3)` (`lorentzFlipYZ`, `lorentzFlipXY`, `lorentzZBoost`, and metric
   conjugation `M * L * M`) together with strict future-cone preservation.
3. Future-cone positivity of the Minkowski Gram matrix `T̂ M T̂ᵀ` for any positive qubit map `T`.
4. Three-dimensional `SO(3)` completion of pairwise orthogonal vectors and four-dimensional
   `SO⁺(1, 3)` Lorentz frame assembly via `lorentzBoost` and `lorentzRotationBlock`.

## Main definitions

* `Wolf.lorentzFlipYZ` — spatial rotation by `π` around the `x`-axis in `SO⁺(1, 3)`
* `Wolf.lorentzFlipXY` — spatial rotation by `π` around the `z`-axis in `SO⁺(1, 3)`
* `Wolf.lorentzZBoost` — pure `z`-axis Lorentz boost in `SO⁺(1, 3)`

## Main results

* `Wolf.pauliTransferMatrixReal_gram_cone_nonneg` — future-cone positivity of `T̂ M T̂ᵀ` for any
  positive qubit map `T`
* `Wolf.lorentz_frame_of_boost_and_spatial` — constructs `L ∈ SO⁺(1, 3)` aligning `e₀` with a unit
  future timelike vector and spatial axes with three pairwise `M`-orthogonal spacelike vectors

## References

* Verstraete, Dehaene, De Moor, *Local filtering operations on two qubits*,
  arXiv:quant-ph/0011111v1, Theorem 3.
* Wolf, *Quantum Channels & Operations: Guided Tour*, Section 2.4, Proposition 2.11.
-/

open scoped Matrix BigOperators ComplexOrder
open Matrix Finset

noncomputable section

namespace Wolf

private abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
private abbrev QubitMap := QubitMatrix →ₗ[ℂ] QubitMatrix

/-! ### Metric bridges and explicit `SO⁺(1, 3)` elements -/

theorem wolf_minkowskiMetric_eq : Wolf.minkowskiMetric = Matrix.minkowskiMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Wolf.minkowskiMetric, Matrix.minkowskiMetric]

theorem wolf_minkowskiBilinear_eq (u v : Fin 4 → ℝ) :
    Wolf.minkowskiBilinear u v = Matrix.minkowskiForm u v := by
  rw [Wolf.minkowskiBilinear, Matrix.minkowskiForm_eq]

theorem wolf_minkowskiQuadratic_eq (u : Fin 4 → ℝ) :
    Wolf.minkowskiQuadratic u = Matrix.minkowskiForm u u := by
  rw [Wolf.minkowskiQuadratic_eq_bilinear_self, wolf_minkowskiBilinear_eq]

theorem isSpecialOrthochronousLorentz_iff_matrix {L : Matrix (Fin 4) (Fin 4) ℝ} :
    IsSpecialOrthochronousLorentz L ↔
      L.det = 1 ∧ L * Matrix.minkowskiMetric * Lᵀ = Matrix.minkowskiMetric ∧ 0 < L 0 0 := by
  simp only [IsSpecialOrthochronousLorentz, wolf_minkowskiMetric_eq]

theorem lorentz_conj_metric_isSpecialOrthochronousLorentz {L : Matrix (Fin 4) (Fin 4) ℝ}
    (hL : IsSpecialOrthochronousLorentz L) :
    IsSpecialOrthochronousLorentz (Matrix.minkowskiMetric * L * Matrix.minkowskiMetric) := by
  rw [isSpecialOrthochronousLorentz_iff_matrix] at hL ⊢
  obtain ⟨hdet, hM, h00⟩ := hL
  have hMdet : (Matrix.minkowskiMetric : Matrix (Fin 4) (Fin 4) ℝ).det = -1 := by
    simp [Matrix.minkowskiMetric, Matrix.det_diagonal, Fin.prod_univ_four]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, hMdet, hdet]; ring
  · calc (Matrix.minkowskiMetric * L * Matrix.minkowskiMetric) * Matrix.minkowskiMetric *
            (Matrix.minkowskiMetric * L * Matrix.minkowskiMetric)ᵀ
        = Matrix.minkowskiMetric * L * (Matrix.minkowskiMetric * Matrix.minkowskiMetric) *
            Matrix.minkowskiMetric * Lᵀ * Matrix.minkowskiMetric := by
            simp only [Matrix.transpose_mul, Matrix.minkowskiMetric_transpose, Matrix.mul_assoc]
      _ = Matrix.minkowskiMetric * (L * Matrix.minkowskiMetric * Lᵀ) * Matrix.minkowskiMetric := by
            rw [Matrix.minkowskiMetric_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.minkowskiMetric := by
            rw [hM, Matrix.mul_assoc, Matrix.minkowskiMetric_mul_self, Matrix.mul_one]
  · simpa [Matrix.minkowskiMetric, Matrix.mul_apply, Matrix.diagonal_apply] using h00

/-- Spatial rotation by `π` around the `x`-axis: `diag(1, 1, -1, -1) ∈ SO⁺(1, 3)`. -/
def lorentzFlipYZ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, -1, -1]

theorem lorentzFlipYZ_isSpecialOrthochronousLorentz :
    IsSpecialOrthochronousLorentz lorentzFlipYZ := by
  rw [isSpecialOrthochronousLorentz_iff_matrix]
  refine ⟨by simp [lorentzFlipYZ, Matrix.det_diagonal, Fin.prod_univ_four], ?_, by
    simp [lorentzFlipYZ]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lorentzFlipYZ, Matrix.minkowskiMetric, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Spatial rotation by `π` around the `z`-axis: `diag(1, -1, -1, 1) ∈ SO⁺(1, 3)`. -/
def lorentzFlipXY : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, 1]

theorem lorentzFlipXY_isSpecialOrthochronousLorentz :
    IsSpecialOrthochronousLorentz lorentzFlipXY := by
  rw [isSpecialOrthochronousLorentz_iff_matrix]
  refine ⟨by simp [lorentzFlipXY, Matrix.det_diagonal, Fin.prod_univ_four], ?_, by
    simp [lorentzFlipXY]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lorentzFlipXY, Matrix.minkowskiMetric, Matrix.mul_apply, Matrix.diagonal_apply]

/-- A pure Lorentz boost along the `z`-axis with rapidity parameter `t > 0`
(`cosh η = (t + t⁻¹)/2`, `sinh η = (t - t⁻¹)/2`). -/
def lorentzZBoost (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(t + t⁻¹) / 2, 0, 0, (t - t⁻¹) / 2;
     0, 1, 0, 0;
     0, 0, 1, 0;
     (t - t⁻¹) / 2, 0, 0, (t + t⁻¹) / 2]

theorem lorentzZBoost_isSpecialOrthochronousLorentz {t : ℝ} (ht : 0 < t) :
    IsSpecialOrthochronousLorentz (lorentzZBoost t) := by
  rw [isSpecialOrthochronousLorentz_iff_matrix]
  have hsq : ((t + t⁻¹) / 2) ^ 2 - ((t - t⁻¹) / 2) ^ 2 = 1 := by
    field_simp [ht.ne']; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [lorentzZBoost, Matrix.submatrix_apply, Matrix.det_fin_three,
      Fin.succAbove_zero, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.of_apply]
    norm_num [Fin.succAbove]
    nlinarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [lorentzZBoost, Matrix.minkowskiMetric, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons];
       nlinarith [hsq])
  · simp only [lorentzZBoost, Matrix.of_apply, Matrix.cons_val_zero]
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht
    linarith

theorem strict_future_of_lorentz_mulVec {L : Matrix (Fin 4) (Fin 4) ℝ}
    (hL : IsSpecialOrthochronousLorentz L) {u : Fin 4 → ℝ}
    (hu : InFutureCone u) (hu0 : 0 < u 0) : 0 < (L *ᵥ u) 0 := by
  have hrow := row_norm_of_lorentz hL.2.1
  rw [Fin.sum_univ_three] at hrow
  have hL00 : 1 ≤ L 0 0 := by
    have hsq : (1 : ℝ) ^ 2 ≤ L 0 0 ^ 2 := by
      nlinarith [sq_nonneg (L 0 1), sq_nonneg (L 0 2), sq_nonneg (L 0 3)]
    exact le_of_sq_le_sq hsq hL.2.2.le
  have hL_sp : L 0 1 ^ 2 + L 0 2 ^ 2 + L 0 3 ^ 2 = L 0 0 ^ 2 - 1 := by
    change L 0 0 ^ 2 - (L 0 1 ^ 2 + L 0 2 ^ 2 + L 0 3 ^ 2) = 1 at hrow
    linarith
  have hu_sp : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 ≤ u 0 ^ 2 := by
    have hq := hu.2; rw [minkowskiQuadratic] at hq; linarith
  have hcs : (L 0 1 * u 1 + L 0 2 * u 2 + L 0 3 * u 3) ^ 2 ≤
      (L 0 1 ^ 2 + L 0 2 ^ 2 + L 0 3 ^ 2) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
    nlinarith [sq_nonneg (L 0 1 * u 2 - L 0 2 * u 1), sq_nonneg (L 0 1 * u 3 - L 0 3 * u 1),
      sq_nonneg (L 0 2 * u 3 - L 0 3 * u 2)]
  have hlt : (L 0 1 * u 1 + L 0 2 * u 2 + L 0 3 * u 3) ^ 2 < (L 0 0 * u 0) ^ 2 := by
    have h1 : (L 0 1 ^ 2 + L 0 2 ^ 2 + L 0 3 ^ 2) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) ≤
        (L 0 0 ^ 2 - 1) * u 0 ^ 2 := by
      rw [hL_sp]
      exact mul_le_mul_of_nonneg_left hu_sp (by nlinarith)
    have h2 : (L 0 0 ^ 2 - 1) * u 0 ^ 2 < (L 0 0 * u 0) ^ 2 := by
      nlinarith [sq_pos_of_pos hu0]
    exact lt_of_le_of_lt (hcs.trans h1) h2
  have habs : |L 0 1 * u 1 + L 0 2 * u 2 + L 0 3 * u 3| < L 0 0 * u 0 := by
    rw [← abs_of_nonneg (mul_nonneg hL.2.2.le hu0.le)]
    exact sq_lt_sq.mp hlt
  have heq : (L *ᵥ u) 0 = L 0 0 * u 0 + (L 0 1 * u 1 + L 0 2 * u 2 + L 0 3 * u 3) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue]; ring
  rw [heq]
  linarith [neg_abs_le (L 0 1 * u 1 + L 0 2 * u 2 + L 0 3 * u 3)]

/-! ### Future-cone positivity of the Pauli transfer matrix -/

theorem isPositiveMap_of_isCPMap {T : QubitMap} (hCP : IsCPMap T) : IsPositiveMap T := by
  obtain ⟨r, K, hK⟩ := hCP
  intro X hX
  rw [hK X]
  refine Finset.sum_induction (fun i ↦ K i * X * (K i)ᴴ) Matrix.PosSemidef
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_
  exact hX.mul_mul_conjTranspose_same (K i)

theorem pauliMatrixOfMinkowski_pauliTransferMatrixReal_mulVec {T : QubitMap}
    (hHerm : ∀ M : QubitMatrix, M.IsHermitian → (T M).IsHermitian) (y : Fin 4 → ℝ) :
    pauliMatrixOfMinkowski (pauliTransferMatrixReal T *ᵥ y) = T (pauliMatrixOfMinkowski y) := by
  have hTy : (T (pauliMatrixOfMinkowski y)).IsHermitian :=
    hHerm _ (pauliMatrixOfMinkowski_isHermitian y)
  have hhalf : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hcoord : ∀ i : Fin 4,
      pauliMinkowskiCoordinate ⟨T (pauliMatrixOfMinkowski y), hTy⟩ i =
        (pauliTransferMatrixReal T *ᵥ y) i := by
    intro i
    simp only [pauliMinkowskiCoordinate, pauliMatrixOfMinkowski, map_sum, LinearMap.map_smul,
      Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Matrix.mulVec, dotProduct, pauliTransferMatrixReal, pauliTransferEntry, Finset.sum_div,
      hhalf]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hreassemble := pauliMatrixOfMinkowski_pauliMinkowskiCoordinate
    ⟨T (pauliMatrixOfMinkowski y), hTy⟩
  simpa [funext hcoord] using hreassemble

theorem dotProduct_pauliTransferMatrixReal_mulVec_nonneg {T : QubitMap}
    (hPos : IsPositiveMap T) {x y : Fin 4 → ℝ}
    (hx : InFutureCone x) (hy : InFutureCone y) :
    0 ≤ dotProduct x (pauliTransferMatrixReal T *ᵥ y) := by
  have hHerm : ∀ M : QubitMatrix, M.IsHermitian → (T M).IsHermitian :=
    fun M hM ↦ hPos.map_isHermitian hM
  have hMx : (pauliMatrixOfMinkowski x).PosSemidef :=
    (posSemidef_pauliMatrixOfMinkowski_iff x).mpr hx
  have hTMy : (T (pauliMatrixOfMinkowski y)).PosSemidef :=
    hPos _ ((posSemidef_pauliMatrixOfMinkowski_iff y).mpr hy)
  have htr : 0 ≤ (Matrix.trace (pauliMatrixOfMinkowski x * T (pauliMatrixOfMinkowski y))).re :=
    (Complex.nonneg_iff.mp (hMx.trace_mul_nonneg hTMy)).1
  have htr_eq : (Matrix.trace (pauliMatrixOfMinkowski x * T (pauliMatrixOfMinkowski y))).re =
      2 * dotProduct x (pauliTransferMatrixReal T *ᵥ y) := by
    rw [← pauliMatrixOfMinkowski_pauliTransferMatrixReal_mulVec hHerm y]
    let z : Fin 4 → ℝ := pauliTransferMatrixReal T *ᵥ y
    have hsum : Matrix.trace (pauliMatrixOfMinkowski x * pauliMatrixOfMinkowski z) =
        ∑ i : Fin 4, ((x i * z i * 2 : ℝ) : ℂ) := by
      simp only [pauliMatrixOfMinkowski, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
        trace_pauliMatrices_mul_pauliMatrices]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, Complex.re_sum]
    simp only [Complex.ofReal_re, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

theorem inFutureCone_of_forall_dotProduct_nonneg {u : Fin 4 → ℝ}
    (h : ∀ x : Fin 4 → ℝ, InFutureCone x → 0 ≤ dotProduct x u) : InFutureCone u := by
  have hu0 : 0 ≤ u 0 := by
    have h0 := h ![1, 0, 0, 0] ⟨by norm_num, by simp [minkowskiQuadratic]⟩
    simpa [dotProduct, Fin.sum_univ_four] using h0
  refine ⟨hu0, ?_⟩
  rw [minkowskiQuadratic]
  let r : ℝ := Real.sqrt (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)
  have hr_sq : r ^ 2 = u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr0 : r = 0
  · have hsum0 : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0 := by rw [← hr_sq, hr0]; norm_num
    nlinarith [sq_nonneg (u 0)]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    have hx : InFutureCone ![r, -u 1, -u 2, -u 3] := by
      refine ⟨hr_pos.le, ?_⟩
      simp only [minkowskiQuadratic, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linarith [hr_sq]
    have hdot := h ![r, -u 1, -u 2, -u 3] hx
    simp only [dotProduct, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons] at hdot
    have hr_le : r ≤ u 0 := by nlinarith [hr_sq]
    have hr_sq_le : r ^ 2 ≤ u 0 ^ 2 := by nlinarith
    linarith

theorem inFutureCone_pauliTransferMatrixReal_transpose_mulVec {T : QubitMap}
    (hPos : IsPositiveMap T) {v : Fin 4 → ℝ} (hv : InFutureCone v) :
    InFutureCone ((pauliTransferMatrixReal T)ᵀ *ᵥ v) := by
  refine inFutureCone_of_forall_dotProduct_nonneg fun y hy ↦ ?_
  have heq : dotProduct y ((pauliTransferMatrixReal T)ᵀ *ᵥ v) =
      dotProduct v (pauliTransferMatrixReal T *ᵥ y) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  rw [heq]
  exact dotProduct_pauliTransferMatrixReal_mulVec_nonneg hPos hv hy

/-- For any positive qubit map `T`, the Minkowski Gram matrix `T̂ M T̂ᵀ` of its real Pauli transfer
matrix `T̂` is nonnegative on the closed future light cone. -/
theorem pauliTransferMatrixReal_gram_cone_nonneg {T : QubitMap} (hPos : IsPositiveMap T) :
    ∀ v : Fin 4 → ℝ, 0 ≤ v 0 → 0 ≤ Matrix.minkowskiForm v v →
      0 ≤ dotProduct v ((pauliTransferMatrixReal T * Matrix.minkowskiMetric *
        (pauliTransferMatrixReal T)ᵀ) *ᵥ v) := by
  intro v hv0 hvq
  have hv : InFutureCone v := ⟨hv0, by rwa [wolf_minkowskiQuadratic_eq]⟩
  have hw : InFutureCone ((pauliTransferMatrixReal T)ᵀ *ᵥ v) :=
    inFutureCone_pauliTransferMatrixReal_transpose_mulVec hPos hv
  have hwq : 0 ≤ Matrix.minkowskiForm ((pauliTransferMatrixReal T)ᵀ *ᵥ v)
      ((pauliTransferMatrixReal T)ᵀ *ᵥ v) := by
    rw [← wolf_minkowskiQuadratic_eq]; exact hw.2
  have heq : Matrix.minkowskiForm ((pauliTransferMatrixReal T)ᵀ *ᵥ v)
      ((pauliTransferMatrixReal T)ᵀ *ᵥ v) =
      dotProduct v ((pauliTransferMatrixReal T * Matrix.minkowskiMetric *
        (pauliTransferMatrixReal T)ᵀ) *ᵥ v) := by
    unfold Matrix.minkowskiForm
    calc ((pauliTransferMatrixReal T)ᵀ *ᵥ v) ⬝ᵥ
            (Matrix.minkowskiMetric *ᵥ ((pauliTransferMatrixReal T)ᵀ *ᵥ v))
        = (Matrix.minkowskiMetric *ᵥ ((pauliTransferMatrixReal T)ᵀ *ᵥ v)) ⬝ᵥ
            ((pauliTransferMatrixReal T)ᵀ *ᵥ v) := dotProduct_comm _ _
      _ = ((Matrix.minkowskiMetric *ᵥ ((pauliTransferMatrixReal T)ᵀ *ᵥ v)) ᵥ*
            (pauliTransferMatrixReal T)ᵀ) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = ((pauliTransferMatrixReal T)ᵀᵀ *ᵥ
            (Matrix.minkowskiMetric *ᵥ ((pauliTransferMatrixReal T)ᵀ *ᵥ v))) ⬝ᵥ v := by
            rw [← Matrix.mulVec_transpose]
      _ = v ⬝ᵥ ((pauliTransferMatrixReal T * Matrix.minkowskiMetric *
            (pauliTransferMatrixReal T)ᵀ) *ᵥ v) := by
            rw [dotProduct_comm, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec, Matrix.mul_assoc]
  linarith

/-! ### Three-dimensional `SO(3)` completion and four-dimensional Lorentz frames -/

private def cross3 (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

private theorem dotProduct_cross3_left (x y : Fin 3 → ℝ) : dotProduct x (cross3 x y) = 0 := by
  simp [cross3, dotProduct, Fin.sum_univ_three]; ring

private theorem dotProduct_cross3_right (x y : Fin 3 → ℝ) : dotProduct y (cross3 x y) = 0 := by
  simp [cross3, dotProduct, Fin.sum_univ_three]; ring

private theorem dotProduct_cross3_self (x y : Fin 3 → ℝ) :
    dotProduct (cross3 x y) (cross3 x y) =
      dotProduct x x * dotProduct y y - dotProduct x y ^ 2 := by
  simp [cross3, dotProduct, Fin.sum_univ_three]; ring

private theorem vec3_eq_zero_of_dotProduct_self_eq_zero {v : Fin 3 → ℝ}
    (hv : dotProduct v v = 0) : v = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue] at hv
  ext i
  fin_cases i
  · change v 0 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · change v 1 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · change v 2 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private theorem exists_orthonormal_pair_of_unit (e : Fin 3 → ℝ) (he : dotProduct e e = 1) :
    ∃ f g : Fin 3 → ℝ,
      dotProduct f f = 1 ∧ dotProduct g g = 1 ∧
      dotProduct e f = 0 ∧ dotProduct e g = 0 ∧ dotProduct f g = 0 := by
  have he_sum : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue] at he; linarith
  let a : Fin 3 → ℝ := if e 0 ^ 2 < 1 / 2 then ![1, 0, 0] else ![0, 1, 0]
  have ha_sq : dotProduct a a = 1 := by
    by_cases h : e 0 ^ 2 < 1 / 2
    · simp only [a, h, ↓reduceIte, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; norm_num
    · simp only [a, h, ↓reduceIte, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; norm_num
  have hea_lt : dotProduct e a ^ 2 < 1 := by
    by_cases h : e 0 ^ 2 < 1 / 2
    · have : dotProduct e a = e 0 := by
        simp only [a, h, ↓reduceIte, dotProduct, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]; ring
      rw [this]; linarith
    · have : dotProduct e a = e 1 := by
        simp only [a, h, ↓reduceIte, dotProduct, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]; ring
      rw [this]; nlinarith [sq_nonneg (e 2)]
  let w : Fin 3 → ℝ := a - dotProduct e a • e
  have hew : dotProduct e w = 0 := by
    simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, he, mul_one, sub_self]
  have hww : dotProduct w w = 1 - dotProduct e a ^ 2 := by
    simp only [w, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      ha_sq, he, dotProduct_comm a e]; ring
  have hww_pos : 0 < dotProduct w w := by linarith
  let c : ℝ := (Real.sqrt (dotProduct w w))⁻¹
  let f : Fin 3 → ℝ := c • w
  have hff : dotProduct f f = 1 := by
    simp only [f, dotProduct_smul, smul_dotProduct, smul_eq_mul, c]
    have hsq := Real.sq_sqrt hww_pos.le
    have hne := (Real.sqrt_pos.mpr hww_pos).ne'
    field_simp [hne]; linarith
  have hef : dotProduct e f = 0 := by
    simp only [f, dotProduct_smul, smul_eq_mul, hew, mul_zero]
  let g : Fin 3 → ℝ := cross3 e f
  refine ⟨f, g, hff, ?_, hef, dotProduct_cross3_left e f, dotProduct_cross3_right e f⟩
  rw [dotProduct_cross3_self, he, hff, hef]; norm_num

private theorem orthonormal_of_triple {a b c : Fin 3 → ℝ}
    (ha : dotProduct a a = 1) (hb : dotProduct b b = 1) (hc : dotProduct c c = 1)
    (hab : dotProduct a b = 0) (hac : dotProduct a c = 0) (hbc : dotProduct b c = 0) :
    ∀ i j, dotProduct (![a, b, c] i) (![a, b, c] j) = if i = j then 1 else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [ha, hb, hc, hab, hac, hbc, dotProduct_comm b a, dotProduct_comm c a, dotProduct_comm c b]

private theorem exists_orthonormal_triple_of_pairwise_orth
    (v : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ) (hd : ∀ k, 0 ≤ d k)
    (horth : ∀ i j, dotProduct (v i) (v j) = if i = j then d i else 0) :
    ∃ q : Fin 3 → Fin 3 → ℝ,
      (∀ i j, dotProduct (q i) (q j) = if i = j then 1 else 0) ∧
      (∀ k, v k = Real.sqrt (d k) • q k) := by
  let u : Fin 3 → Fin 3 → ℝ := fun k ↦ (Real.sqrt (d k))⁻¹ • v k
  have hnorm : ∀ k, d k ≠ 0 → dotProduct (u k) (u k) = 1 ∧ v k = Real.sqrt (d k) • u k := by
    intro k hk
    have hpos : 0 < d k := lt_of_le_of_ne (hd k) (Ne.symm hk)
    have hne : Real.sqrt (d k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt (d k) ^ 2 = d k := Real.sq_sqrt hpos.le
    refine ⟨?_, ?_⟩
    · simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul, horth k k, ↓reduceIte]
      field_simp [hne]; linarith
    · simp only [u, smul_smul, mul_inv_cancel₀ hne, one_smul]
  have horth_u : ∀ i j, i ≠ j → dotProduct (u i) (u j) = 0 := fun i j hij ↦ by
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul, horth i j, hij, ↓reduceIte,
      mul_zero]
  have hzero : ∀ k, d k = 0 → ∀ w : Fin 3 → ℝ, v k = Real.sqrt (d k) • w := fun k hk w ↦ by
    rw [hk, Real.sqrt_zero, zero_smul]
    exact vec3_eq_zero_of_dotProduct_self_eq_zero (by simpa [hk] using horth k k)
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0 <;> by_cases h2 : d 2 = 0
  · refine ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], fun i j ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]
    · fin_cases k
      · exact hzero 0 h0 _
      · exact hzero 1 h1 _
      · exact hzero 2 h2 _
  · obtain ⟨h22, hv2⟩ := hnorm 2 h2
    obtain ⟨f, g, hff, hgg, h2f, h2g, hfg⟩ := exists_orthonormal_pair_of_unit _ h22
    refine ⟨![f, g, u 2],
      orthonormal_of_triple hff hgg h22 hfg (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm]),
      fun k ↦ by fin_cases k; exacts [hzero 0 h0 _, hzero 1 h1 _, hv2]⟩
  · obtain ⟨h11, hv1⟩ := hnorm 1 h1
    obtain ⟨f, g, hff, hgg, h1f, h1g, hfg⟩ := exists_orthonormal_pair_of_unit _ h11
    refine ⟨![f, u 1, g],
      orthonormal_of_triple hff h11 hgg (by rwa [dotProduct_comm]) hfg h1g,
      fun k ↦ by fin_cases k; exacts [hzero 0 h0 _, hv1, hzero 2 h2 _]⟩
  · obtain ⟨h11, hv1⟩ := hnorm 1 h1
    obtain ⟨h22, hv2⟩ := hnorm 2 h2
    have h12 := horth_u 1 2 (by decide)
    let f := cross3 (u 1) (u 2)
    have hff : dotProduct f f = 1 := by rw [dotProduct_cross3_self, h11, h22, h12]; norm_num
    refine ⟨![f, u 1, u 2],
      orthonormal_of_triple hff h11 h22
        (by rw [dotProduct_comm]; exact dotProduct_cross3_left _ _)
        (by rw [dotProduct_comm]; exact dotProduct_cross3_right _ _) h12,
      fun k ↦ by fin_cases k; exacts [hzero 0 h0 _, hv1, hv2]⟩
  · obtain ⟨h00, hv0⟩ := hnorm 0 h0
    obtain ⟨f, g, hff, hgg, h0f, h0g, hfg⟩ := exists_orthonormal_pair_of_unit _ h00
    refine ⟨![u 0, f, g], orthonormal_of_triple h00 hff hgg h0f h0g hfg,
      fun k ↦ by fin_cases k; exacts [hv0, hzero 1 h1 _, hzero 2 h2 _]⟩
  · obtain ⟨h00, hv0⟩ := hnorm 0 h0
    obtain ⟨h22, hv2⟩ := hnorm 2 h2
    have h02 := horth_u 0 2 (by decide)
    let f := cross3 (u 0) (u 2)
    have hff : dotProduct f f = 1 := by rw [dotProduct_cross3_self, h00, h22, h02]; norm_num
    refine ⟨![u 0, f, u 2],
      orthonormal_of_triple h00 hff h22 (dotProduct_cross3_left _ _) h02
        (by rw [dotProduct_comm]; exact dotProduct_cross3_right _ _),
      fun k ↦ by fin_cases k; exacts [hv0, hzero 1 h1 _, hv2]⟩
  · obtain ⟨h00, hv0⟩ := hnorm 0 h0
    obtain ⟨h11, hv1⟩ := hnorm 1 h1
    have h01 := horth_u 0 1 (by decide)
    let f := cross3 (u 0) (u 1)
    have hff : dotProduct f f = 1 := by rw [dotProduct_cross3_self, h00, h11, h01]; norm_num
    refine ⟨![u 0, u 1, f],
      orthonormal_of_triple h00 h11 hff h01 (dotProduct_cross3_left _ _)
        (dotProduct_cross3_right _ _),
      fun k ↦ by fin_cases k; exacts [hv0, hv1, hzero 2 h2 _]⟩
  · obtain ⟨h00, hv0⟩ := hnorm 0 h0
    obtain ⟨h11, hv1⟩ := hnorm 1 h1
    obtain ⟨h22, hv2⟩ := hnorm 2 h2
    refine ⟨![u 0, u 1, u 2],
      orthonormal_of_triple h00 h11 h22 (horth_u 0 1 (by decide)) (horth_u 0 2 (by decide))
        (horth_u 1 2 (by decide)),
      fun k ↦ by fin_cases k; exacts [hv0, hv1, hv2]⟩

private theorem exists_so3_of_pairwise_orth
    (v : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ) (hd : ∀ k, 0 ≤ d k)
    (horth : ∀ i j, dotProduct (v i) (v j) = if i = j then d i else 0) :
    ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (σ : Fin 3 → ℝ),
      Rᵀ * R = 1 ∧ R.det = 1 ∧ (∀ k, σ k = 1 ∨ σ k = -1) ∧
      ∀ k, v k = (σ k * Real.sqrt (d k)) • (R *ᵥ Pi.single k 1) := by
  obtain ⟨q, hq_orth, hq_eq⟩ := exists_orthonormal_triple_of_pairwise_orth v d hd horth
  let R₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ q j i
  have hR₀_orth : R₀ᵀ * R₀ = 1 := by
    ext i j
    have hij := hq_orth i j
    simpa [R₀, Matrix.mul_apply, dotProduct, Matrix.one_apply] using hij
  have hR₀_col : ∀ k, R₀ *ᵥ Pi.single k 1 = q k := fun k ↦ by
    ext i; simp [R₀, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hdet_sq : R₀.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hR₀_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith
  rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdetm1
  · refine ⟨R₀, ![1, 1, 1], hR₀_orth, hdet1, fun k ↦ by fin_cases k <;> simp, fun k ↦ ?_⟩
    rw [hR₀_col k]
    fin_cases k <;> simp [hq_eq]
  · let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
    have hD_orth : Dᵀ * D = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Matrix.diagonal_apply]
    have hD_det : D.det = -1 := by simp [D, Matrix.det_diagonal, Fin.prod_univ_three]
    refine ⟨R₀ * D, ![1, 1, -1], ?_, ?_, fun k ↦ by fin_cases k <;> simp, fun k ↦ ?_⟩
    · calc (R₀ * D)ᵀ * (R₀ * D)
          = Dᵀ * (R₀ᵀ * R₀) * D := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Dᵀ * D := by rw [hR₀_orth, Matrix.mul_one]
        _ = 1 := hD_orth
    · rw [Matrix.det_mul, hdetm1, hD_det]; ring
    · have hcol : (R₀ * D) *ᵥ Pi.single k 1 = (![1, 1, -1] k : ℝ) • q k := by
        rw [← Matrix.mulVec_mulVec, ← hR₀_col k]
        have hDmul : D *ᵥ Pi.single k 1 = (![1, 1, -1] k : ℝ) • Pi.single k 1 := by
          ext i; fin_cases k <;> fin_cases i <;>
            simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hDmul, Matrix.mulVec_smul]
      rw [hcol, smul_smul]
      fin_cases k <;> simp [hq_eq]

private theorem exists_so3_of_pairwise_orth_fix_last
    (v : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ) (hd : ∀ k, 0 ≤ d k)
    (horth : ∀ i j, dotProduct (v i) (v j) = if i = j then d i else 0) :
    ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (σ₀ σ₁ : ℝ),
      Rᵀ * R = 1 ∧ R.det = 1 ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ (σ₁ = 1 ∨ σ₁ = -1) ∧
      v 0 = (σ₀ * Real.sqrt (d 0)) • (R *ᵥ Pi.single 0 1) ∧
      v 1 = (σ₁ * Real.sqrt (d 1)) • (R *ᵥ Pi.single 1 1) ∧
      v 2 = Real.sqrt (d 2) • (R *ᵥ Pi.single 2 1) := by
  obtain ⟨R, σ, hRorth, hRdet, hσ, hv⟩ := exists_so3_of_pairwise_orth v d hd horth
  rcases hσ 2 with h2p | h2m
  · refine ⟨R, σ 0, σ 1, hRorth, hRdet, hσ 0, hσ 1, hv 0, hv 1, ?_⟩
    simpa [h2p] using hv 2
  · let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, -1]
    have hForth : Fᵀ * F = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Matrix.diagonal_apply]
    have hFdet : F.det = 1 := by simp [F, Matrix.det_diagonal, Fin.prod_univ_three]
    have hFcol : ∀ k : Fin 3,
        (R * F) *ᵥ Pi.single k 1 = (![-1, 1, -1] k : ℝ) • (R *ᵥ Pi.single k 1) :=
      fun k ↦ by
        rw [← Matrix.mulVec_mulVec]
        have : F *ᵥ Pi.single k 1 = (![-1, 1, -1] k : ℝ) • Pi.single k 1 := by
          ext i; fin_cases k <;> fin_cases i <;>
            simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [this, Matrix.mulVec_smul]
    refine ⟨R * F, -σ 0, σ 1, ?_, by rw [Matrix.det_mul, hRdet, hFdet, mul_one], ?_, hσ 1,
      ?_, ?_, ?_⟩
    · calc (R * F)ᵀ * (R * F)
          = Fᵀ * (Rᵀ * R) * F := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRorth, Matrix.mul_one, hForth]
    · rcases hσ 0 with h | h <;> simp [h]
    · rw [hFcol 0, smul_smul]; simpa [neg_mul] using hv 0
    · rw [hFcol 1]; simpa using hv 1
    · rw [hFcol 2, smul_smul]; simpa [h2m] using hv 2

theorem lorentzRotationBlock_isSpecialOrthochronousLorentz
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hRorth : Rᵀ * R = 1) (hRdet : R.det = 1) :
    IsSpecialOrthochronousLorentz (lorentzRotationBlock R) := by
  have hRRT : R * Rᵀ = 1 := by
    have hdetu : IsUnit R.det := by rw [hRdet]; exact isUnit_one
    have hinv : R⁻¹ = Rᵀ := Matrix.inv_eq_left_inv hRorth
    rw [← hinv, Matrix.mul_nonsing_inv R hdetu]
  refine ⟨by simp [hRdet], ?_, by simp⟩
  ext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [Wolf.minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_succ]
    | succ j =>
      simp [Wolf.minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.diagonal_apply_ne _ (Ne.symm (Fin.succ_ne_zero j))]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [Wolf.minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_succ]
    | succ j =>
      have hij := congrFun (congrFun hRRT i) j
      simp only [Wolf.minkowskiMetric, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ,
        Fin.succ_ne_zero, ↓reduceIte, lorentzRotationBlock_succ_zero,
        lorentzRotationBlock_succ_succ, zero_mul, mul_zero, zero_add, Matrix.transpose_apply,
        mul_neg, mul_one, Fin.succ_inj, Matrix.one_apply] at hij ⊢
      by_cases h : i = j <;> simp [h] at hij ⊢ <;> linarith

theorem lorentz_preserves_minkowskiForm {L : Matrix (Fin 4) (Fin 4) ℝ}
    (hL : IsSpecialOrthochronousLorentz L) (u v : Fin 4 → ℝ) :
    Matrix.minkowskiForm (L *ᵥ u) (L *ᵥ v) = Matrix.minkowskiForm u v := by
  have hTM : Lᵀ * Matrix.minkowskiMetric * L = Matrix.minkowskiMetric := by
    simpa [wolf_minkowskiMetric_eq] using hL.transpose_mul_metric_mul
  unfold Matrix.minkowskiForm
  calc (L *ᵥ u) ⬝ᵥ (Matrix.minkowskiMetric *ᵥ (L *ᵥ v))
      = (Matrix.minkowskiMetric *ᵥ (L *ᵥ v)) ⬝ᵥ (L *ᵥ u) := dotProduct_comm _ _
    _ = ((Matrix.minkowskiMetric *ᵥ (L *ᵥ v)) ᵥ* L) ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
    _ = u ⬝ᵥ (Lᵀ *ᵥ (Matrix.minkowskiMetric *ᵥ (L *ᵥ v))) := by
          rw [dotProduct_comm, Matrix.mulVec_transpose]
    _ = u ⬝ᵥ ((Lᵀ * Matrix.minkowskiMetric * L) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = u ⬝ᵥ (Matrix.minkowskiMetric *ᵥ v) := by rw [hTM]

theorem row_lorentz_mul_apply (A L : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (A * (Matrix.minkowskiMetric * L * Matrix.minkowskiMetric)) i j =
      Matrix.minkowskiForm (Aᵀ *ᵥ Pi.single i 1)
        (L *ᵥ (Matrix.minkowskiMetric *ᵥ Pi.single j 1)) := by
  have hrow : Aᵀ *ᵥ Pi.single i 1 = A i := by
    ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hcol : ∀ k, (Matrix.minkowskiMetric * L * Matrix.minkowskiMetric) k j =
      (Matrix.minkowskiMetric *ᵥ (L *ᵥ (Matrix.minkowskiMetric *ᵥ Pi.single j 1))) k := fun k ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact (congrFun (Matrix.mulVec_single_one
      (Matrix.minkowskiMetric * L * Matrix.minkowskiMetric) j) k).symm
  rw [Matrix.mul_apply, hrow, Matrix.minkowskiForm, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [hcol k]

theorem metric_mulVec_single (j : Fin 4) :
    Matrix.minkowskiMetric *ᵥ Pi.single j 1 =
      (if j = 0 then (1 : ℝ) else -1) • Pi.single j 1 := by
  ext k; fin_cases j <;> fin_cases k <;>
    simp [Matrix.minkowskiMetric, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

theorem row_minkowskiForm_eq_gram (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    Matrix.minkowskiForm (Aᵀ *ᵥ Pi.single i 1) (Aᵀ *ᵥ Pi.single j 1) =
      (A * Matrix.minkowskiMetric * Aᵀ) i j := by
  have h : Matrix.minkowskiForm (Aᵀ *ᵥ Pi.single i 1) (Aᵀ *ᵥ Pi.single j 1) =
      dotProduct (Pi.single i 1) ((A * Matrix.minkowskiMetric * Aᵀ) *ᵥ Pi.single j 1) := by
    unfold Matrix.minkowskiForm
    calc (Aᵀ *ᵥ Pi.single i 1) ⬝ᵥ (Matrix.minkowskiMetric *ᵥ (Aᵀ *ᵥ Pi.single j 1))
        = (Matrix.minkowskiMetric *ᵥ (Aᵀ *ᵥ Pi.single j 1)) ⬝ᵥ (Aᵀ *ᵥ Pi.single i 1) :=
            dotProduct_comm _ _
      _ = ((Matrix.minkowskiMetric *ᵥ (Aᵀ *ᵥ Pi.single j 1)) ᵥ* Aᵀ) ⬝ᵥ Pi.single i 1 :=
            Matrix.dotProduct_mulVec _ _ _
      _ = (Aᵀᵀ *ᵥ (Matrix.minkowskiMetric *ᵥ (Aᵀ *ᵥ Pi.single j 1))) ⬝ᵥ Pi.single i 1 := by
            rw [← Matrix.mulVec_transpose]
      _ = Pi.single i 1 ⬝ᵥ ((A * Matrix.minkowskiMetric * Aᵀ) *ᵥ Pi.single j 1) := by
            rw [dotProduct_comm, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h, Matrix.mulVec_single_one, single_dotProduct, one_mul]
  rfl

/-- Given a unit future timelike vector `u₀` and three pairwise `M`-orthogonal vectors
`v 0, v 1, v 2` in `u₀ᗮ` with Minkowski norms `-d 0, -d 1, -d 2` (`0 ≤ d k`), constructs
`L ∈ SO⁺(1, 3)` aligning `e₀` with `u₀` and the three spatial axes with `v 0, v 1, v 2` (with
positive sign on `v 2`). -/
theorem lorentz_frame_of_boost_and_spatial {u₀ : Fin 4 → ℝ}
    (hu₀ : Matrix.minkowskiForm u₀ u₀ = 1) (hu₀_pos : 0 < u₀ 0)
    (v : Fin 3 → Fin 4 → ℝ) (d : Fin 3 → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hv_orth0 : ∀ k, Matrix.minkowskiForm u₀ (v k) = 0)
    (hv_gram : ∀ i j, Matrix.minkowskiForm (v i) (v j) = if i = j then -d i else 0) :
    ∃ (L : Matrix (Fin 4) (Fin 4) ℝ) (σ₀ σ₁ : ℝ),
      IsSpecialOrthochronousLorentz L ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ (σ₁ = 1 ∨ σ₁ = -1) ∧
      L *ᵥ Pi.single 0 1 = u₀ ∧
      v 0 = (σ₀ * Real.sqrt (d 0)) • (L *ᵥ Pi.single 1 1) ∧
      v 1 = (σ₁ * Real.sqrt (d 1)) • (L *ᵥ Pi.single 2 1) ∧
      v 2 = Real.sqrt (d 2) • (L *ᵥ Pi.single 3 1) := by
  have hu₀q : Wolf.minkowskiQuadratic u₀ = 1 := by rw [wolf_minkowskiQuadratic_eq]; exact hu₀
  let B : Matrix (Fin 4) (Fin 4) ℝ := lorentzBoost u₀
  have hB : IsSpecialOrthochronousLorentz B :=
    lorentzBoost_isSpecialOrthochronousLorentz u₀ hu₀q hu₀_pos
  have hBdet : IsUnit B.det := by rw [hB.1]; exact isUnit_one
  have hB0 : B *ᵥ Pi.single 0 1 = u₀ := lorentzBoost_mulVec_single_zero u₀
  have hBinv0 : B⁻¹ *ᵥ u₀ = Pi.single 0 1 := by
    rw [← hB0, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hBdet, Matrix.one_mulVec]
  let w : Fin 3 → Fin 4 → ℝ := fun k ↦ B⁻¹ *ᵥ v k
  have hw0 : ∀ k, w k 0 = 0 := fun k ↦ by
    have h := lorentz_preserves_minkowskiForm hB.inv u₀ (v k)
    rw [hBinv0, hv_orth0 k] at h
    simpa [Matrix.minkowskiForm_eq] using h
  let w3 : Fin 3 → Fin 3 → ℝ := fun k i ↦ w k i.succ
  have hw3_orth : ∀ i j, dotProduct (w3 i) (w3 j) = if i = j then d i else 0 := by
    intro i j
    have h := lorentz_preserves_minkowskiForm hB.inv (v i) (v j)
    rw [hv_gram i j] at h
    have hform : Matrix.minkowskiForm (w i) (w j) = -dotProduct (w3 i) (w3 j) := by
      simp only [Matrix.minkowskiForm_eq, hw0 i, hw0 j, zero_mul, zero_sub, dotProduct,
        Fin.sum_univ_three, w3, Fin.succ_zero_eq_one', Fin.succ_one_eq_two',
        show Fin.succ (2 : Fin 3) = 3 from rfl]
      ring
    change Matrix.minkowskiForm (w i) (w j) = if i = j then -d i else 0 at h
    rw [hform] at h
    split_ifs at h ⊢ <;> linarith
  obtain ⟨R, σ₀, σ₁, hRorth, hRdet, hσ₀, hσ₁, hw3_0, hw3_1, hw3_2⟩ :=
    exists_so3_of_pairwise_orth_fix_last w3 d hd hw3_orth
  have hRlor : IsSpecialOrthochronousLorentz (lorentzRotationBlock R) :=
    lorentzRotationBlock_isSpecialOrthochronousLorentz hRorth hRdet
  let L : Matrix (Fin 4) (Fin 4) ℝ := B * lorentzRotationBlock R
  have hL : IsSpecialOrthochronousLorentz L := hB.mul hRlor
  have hL0 : L *ᵥ Pi.single 0 1 = u₀ := by
    rw [← Matrix.mulVec_mulVec, lorentzRotationBlock_mulVec_single_zero, hB0]
  have hlift : ∀ (k : Fin 3) (c : ℝ),
      w3 k = c • (R *ᵥ Pi.single k 1) → v k = c • (L *ᵥ Pi.single k.succ 1) := by
    intro k c hc
    have hw_eq : w k = c • (lorentzRotationBlock R *ᵥ Pi.single k.succ 1) := by
      ext i
      cases i using Fin.cases with
      | zero =>
        simp [hw0 k]
      | succ i =>
        have hi := congrFun hc i
        simpa [w3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply] using hi
    calc v k = (B * B⁻¹) *ᵥ v k := by rw [Matrix.mul_nonsing_inv B hBdet, Matrix.one_mulVec]
      _ = B *ᵥ w k := by rw [← Matrix.mulVec_mulVec]
      _ = c • (L *ᵥ Pi.single k.succ 1) := by
            rw [hw_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  exact ⟨L, σ₀, σ₁, hL, hσ₀, hσ₁, hL0, hlift 0 _ hw3_0, hlift 1 _ hw3_1,
    by simpa using hlift 2 (Real.sqrt (d 2)) (by simpa using hw3_2)⟩

end Wolf
