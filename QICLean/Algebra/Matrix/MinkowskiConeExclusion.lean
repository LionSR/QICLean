/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.MinkowskiForm
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Positivity.Finset
import QICLean.Algebra.Matrix.MinkowskiCanonicalPairExistence

/-!
# Cone-positivity exclusion for four-dimensional Minkowski Gram matrices

Given a real `4 × 4` matrix `R` whose Minkowski Gram matrix `G = R M Rᵀ` (`M = diag(1, -1, -1, -1)`)
is nonnegative on the closed future light cone (`v₀ ≥ 0`, `vᵀ M v ≥ 0`), this module applies
`Matrix.exists_minkowskiCanonicalPair` to the Minkowski-selfadjoint matrix `C = M R M Rᵀ` and rules
out every canonical pattern incompatible with future-cone positivity.

Only two normal forms survive under congruence by a special orthochronous Lorentz matrix
`L ∈ SO⁺(1, 3)`:

1. **Diagonal Gram form:** `(L⁻¹ R) M (L⁻¹ R)ᵀ = diag(d₀, -d₁, -d₂, -d₃)` with `0 ≤ d₀`,
   `dₖ ≤ d₀`, and `0 < d₀ → 0 ≤ dₖ` for `k = 1, 2, 3`.
2. **Non-diagonal `(0, 3)` Jordan-2 Gram form:**
   `(L⁻¹ R) M (L⁻¹ R)ᵀ = !![a + 1/2, 0, 0, -1/2; 0, -d₂, 0, 0; 0, 0, -d₃, 0; -1/2, 0, 0, -a + 1/2]`
   with `0 ≤ a` and `0 ≤ d₂, d₃ ≤ a`.

## Main definitions

* `Matrix.nonDiagonalGramBlock` — the canonical `(0, 3)` Jordan-2 Minkowski Gram matrix

## Main results

* `Matrix.exists_lorentz_gram_normal_form_of_cone_nonneg` — reduces `R M Rᵀ` by `L ∈ SO⁺(1, 3)` to
  either the diagonal or the `(0, 3)` non-diagonal Gram form

## References

* Verstraete, Dehaene, De Moor, *Local filtering operations on two qubits*,
  arXiv:quant-ph/0011111v1, Theorem 3.
* Verstraete, Verschelde, *On Quantum Channels*, arXiv:quant-ph/0202124v2, Theorem 8.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-- The canonical `(0, 3)` Jordan-2 Minkowski Gram matrix arising from a positive
sign-characteristic `2 × 2` real Jordan block rotated into coordinates `(0, 3)`. -/
noncomputable def nonDiagonalGramBlock (a d₂ d₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a + 1 / 2, 0, 0, -(1 / 2);
     0, -d₂, 0, 0;
     0, 0, -d₃, 0;
     -(1 / 2), 0, 0, -a + 1 / 2]

private theorem quad_transpose_mulVec (A G : Matrix (Fin 4) (Fin 4) ℝ)
    (x y : Fin 4 → ℝ) :
    dotProduct (A.transpose *ᵥ x) (G *ᵥ (A.transpose *ᵥ y)) =
      dotProduct x ((A * G * A.transpose) *ᵥ y) := by
  calc (A.transpose *ᵥ x) ⬝ᵥ (G *ᵥ (A.transpose *ᵥ y))
      = (G *ᵥ (A.transpose *ᵥ y)) ⬝ᵥ (A.transpose *ᵥ x) := dotProduct_comm _ _
    _ = ((G *ᵥ (A.transpose *ᵥ y)) ᵥ* A.transpose) ⬝ᵥ x := dotProduct_mulVec _ _ _
    _ = (A.transpose.transpose *ᵥ (G *ᵥ (A.transpose *ᵥ y))) ⬝ᵥ x := by rw [← mulVec_transpose]
    _ = x ⬝ᵥ ((A * G * A.transpose) *ᵥ y) := by
          rw [dotProduct_comm, transpose_transpose, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- If `A M Aᵀ = B` and two vectors `u, v ∈ ℝ⁴` satisfy `uᵀ B u > 0`, `vᵀ B v > 0`, and
`uᵀ B v = 0`, we obtain a contradiction with the `(1, 3)` Minkowski signature. -/
theorem not_exists_two_pos_of_gram_eq {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hAB : A * minkowskiMetric * A.transpose = B) {u v : Fin 4 → ℝ}
    (hu : 0 < dotProduct u (B *ᵥ u)) (hv : 0 < dotProduct v (B *ᵥ v))
    (huv : dotProduct u (B *ᵥ v) = 0) : False := by
  let u' : Fin 4 → ℝ := A.transpose *ᵥ u
  let v' : Fin 4 → ℝ := A.transpose *ᵥ v
  have hpair : ∀ x y : Fin 4 → ℝ,
      minkowskiForm (A.transpose *ᵥ x) (A.transpose *ᵥ y) = dotProduct x (B *ᵥ y) := fun x y ↦ by
    simpa only [minkowskiForm, hAB] using quad_transpose_mulVec A minkowskiMetric x y
  have huu' : 0 < minkowskiForm u' u' := by rwa [hpair]
  have hvv' : 0 < minkowskiForm v' v' := by rwa [hpair]
  have huv' : minkowskiForm u' v' = 0 := by rwa [hpair]
  have hli : ∀ α β : ℝ, α • u' + β • v' = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have h1 : minkowskiForm (α • u' + β • v') u' = 0 := by rw [h, minkowskiForm_zero_left]
    rw [minkowskiForm_add_left, minkowskiForm_smul_left, minkowskiForm_smul_left,
      minkowskiForm_symm v' u', huv'] at h1
    have h2 : minkowskiForm (α • u' + β • v') v' = 0 := by rw [h, minkowskiForm_zero_left]
    rw [minkowskiForm_add_left, minkowskiForm_smul_left, minkowskiForm_smul_left, huv'] at h2
    exact ⟨by nlinarith, by nlinarith⟩
  exact not_exists_two_dim_nonneg hli fun α β ↦ by
    rw [minkowskiForm_add_left, minkowskiForm_add_right, minkowskiForm_add_right,
      minkowskiForm_smul_left, minkowskiForm_smul_right, minkowskiForm_smul_left,
      minkowskiForm_smul_right, minkowskiForm_smul_left, minkowskiForm_smul_right,
      minkowskiForm_smul_left, minkowskiForm_smul_right, minkowskiForm_symm v' u', huv']
    nlinarith [sq_nonneg α, sq_nonneg β]

private theorem isMinkowskiSelfAdjoint_metric_mul_gram (R : Matrix (Fin 4) (Fin 4) ℝ) :
    IsMinkowskiSelfAdjoint (minkowskiMetric * (R * minkowskiMetric * R.transpose)) := by
  change (minkowskiMetric * (R * minkowskiMetric * R.transpose)).transpose * minkowskiMetric =
    minkowskiMetric * (minkowskiMetric * (R * minkowskiMetric * R.transpose))
  have hG : (R * minkowskiMetric * R.transpose).transpose = R * minkowskiMetric * R.transpose := by
    simp only [transpose_mul, transpose_transpose, minkowskiMetric_transpose, Matrix.mul_assoc]
  rw [transpose_mul, hG, minkowskiMetric_transpose]
  calc R * minkowskiMetric * R.transpose * minkowskiMetric * minkowskiMetric
      = R * minkowskiMetric * R.transpose * (minkowskiMetric * minkowskiMetric) := by
          simp only [Matrix.mul_assoc]
    _ = R * minkowskiMetric * R.transpose := by rw [minkowskiMetric_mul_self, mul_one]
    _ = (minkowskiMetric * minkowskiMetric) * (R * minkowskiMetric * R.transpose) := by
          rw [minkowskiMetric_mul_self, one_mul]
    _ = minkowskiMetric * (minkowskiMetric * (R * minkowskiMetric * R.transpose)) := by
          simp only [Matrix.mul_assoc]

private theorem lorentz_transpose_mul_metric_mul {K : Matrix (Fin 4) (Fin 4) ℝ}
    (hKM : K * minkowskiMetric * K.transpose = minkowskiMetric) :
    K.transpose * minkowskiMetric * K = minkowskiMetric := by
  have hKdet : IsUnit K.det := by
    have hdet := congrArg Matrix.det hKM
    rw [det_mul, det_mul, det_transpose] at hdet
    have hu : IsUnit (K.det * (minkowskiMetric.det * K.det)) := by
      rw [← mul_assoc, hdet]
      exact (isUnit_iff_isUnit_det _).mp
        ⟨⟨minkowskiMetric, minkowskiMetric, minkowskiMetric_mul_self, minkowskiMetric_mul_self⟩,
          rfl⟩
    exact isUnit_of_mul_isUnit_left hu
  have hKinv : K⁻¹ = minkowskiMetric * K.transpose * minkowskiMetric := by
    apply Matrix.inv_eq_right_inv
    calc K * (minkowskiMetric * K.transpose * minkowskiMetric)
        = (K * minkowskiMetric * K.transpose) * minkowskiMetric := by simp only [Matrix.mul_assoc]
      _ = minkowskiMetric * minkowskiMetric := by rw [hKM]
      _ = 1 := minkowskiMetric_mul_self
  have hT : K.transpose = minkowskiMetric * K⁻¹ * minkowskiMetric := by
    rw [hKinv]
    calc K.transpose
        = (minkowskiMetric * minkowskiMetric) * K.transpose *
            (minkowskiMetric * minkowskiMetric) := by
            rw [minkowskiMetric_mul_self, one_mul, mul_one]
      _ = minkowskiMetric * (minkowskiMetric * K.transpose * minkowskiMetric) *
            minkowskiMetric := by simp only [Matrix.mul_assoc]
  calc K.transpose * minkowskiMetric * K
      = (minkowskiMetric * K⁻¹ * minkowskiMetric) * minkowskiMetric * K := by rw [hT]
    _ = minkowskiMetric * K⁻¹ * (minkowskiMetric * minkowskiMetric) * K := by
          simp only [Matrix.mul_assoc]
    _ = minkowskiMetric * (K⁻¹ * K) := by
          rw [minkowskiMetric_mul_self, mul_one, Matrix.mul_assoc]
    _ = minkowskiMetric := by rw [nonsing_inv_mul K hKdet, mul_one]

private theorem lorentz_transpose_preserves_futureCone {K : Matrix (Fin 4) (Fin 4) ℝ}
    (hKM : K * minkowskiMetric * K.transpose = minkowskiMetric) (hK00 : 0 < K 0 0)
    {v : Fin 4 → ℝ} (hv0 : 0 ≤ v 0) (hvq : 0 ≤ minkowskiForm v v) :
    0 ≤ (K.transpose *ᵥ v) 0 ∧ 0 ≤ minkowskiForm (K.transpose *ᵥ v) (K.transpose *ᵥ v) := by
  have hKTMK := lorentz_transpose_mul_metric_mul hKM
  have hcol0 : K 0 0 ^ 2 - (K 1 0 ^ 2 + K 2 0 ^ 2 + K 3 0 ^ 2) = 1 := by
    have h00 := congrFun (congrFun hKTMK 0) 0
    simp only [Matrix.mul_apply, transpose_apply, minkowskiMetric, diagonal_apply,
      Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons] at h00
    linarith
  have hv_sp : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 ≤ v 0 ^ 2 := by
    rw [minkowskiForm_eq] at hvq; linarith
  have hK_sp : K 1 0 ^ 2 + K 2 0 ^ 2 + K 3 0 ^ 2 ≤ K 0 0 ^ 2 := by linarith
  have hcs : (K 1 0 * v 1 + K 2 0 * v 2 + K 3 0 * v 3) ^ 2 ≤
      (K 1 0 ^ 2 + K 2 0 ^ 2 + K 3 0 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    nlinarith [sq_nonneg (K 1 0 * v 2 - K 2 0 * v 1), sq_nonneg (K 1 0 * v 3 - K 3 0 * v 1),
      sq_nonneg (K 2 0 * v 3 - K 3 0 * v 2)]
  have hbound : (K 1 0 * v 1 + K 2 0 * v 2 + K 3 0 * v 3) ^ 2 ≤ (K 0 0 * v 0) ^ 2 := by
    calc (K 1 0 * v 1 + K 2 0 * v 2 + K 3 0 * v 3) ^ 2
        ≤ (K 1 0 ^ 2 + K 2 0 ^ 2 + K 3 0 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := hcs
      _ ≤ K 0 0 ^ 2 * v 0 ^ 2 :=
          mul_le_mul hK_sp hv_sp (by positivity) (sq_nonneg _)
      _ = (K 0 0 * v 0) ^ 2 := by ring
  have hw0 : 0 ≤ (K.transpose *ᵥ v) 0 := by
    have heq : (K.transpose *ᵥ v) 0 =
        K 0 0 * v 0 + (K 1 0 * v 1 + K 2 0 * v 2 + K 3 0 * v 3) := by
      simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_four, Fin.isValue]; ring
    rw [heq]
    have habs : |K 1 0 * v 1 + K 2 0 * v 2 + K 3 0 * v 3| ≤ K 0 0 * v 0 := by
      rw [← abs_of_nonneg (mul_nonneg hK00.le hv0)]
      exact sq_le_sq.mp hbound
    linarith [neg_abs_le (K 1 0 * v 1 + K 2 0 * v 2 + K 3 0 * v 3)]
  have hwq : minkowskiForm (K.transpose *ᵥ v) (K.transpose *ᵥ v) = minkowskiForm v v := by
    simpa only [minkowskiForm, hKM] using quad_transpose_mulVec K minkowskiMetric v v
  exact ⟨hw0, by linarith⟩

private theorem gram_congruence_of_canonical_pair {R X : Matrix (Fin 4) (Fin 4) ℝ}
    {data : MinkowskiCanonicalData} (hXu : IsUnit X)
    (hCX : minkowskiMetric * (R * minkowskiMetric * R.transpose) = X⁻¹ * data.jordan * X)
    (hXM : X * minkowskiMetric * X.transpose = data.metric)
    {O : Matrix (Fin 4) (Fin 4) ℝ} (hOM : O * data.metric * O.transpose = minkowskiMetric) :
    let K : Matrix (Fin 4) (Fin 4) ℝ := O * X⁻¹.transpose
    K * minkowskiMetric * K.transpose = minkowskiMetric ∧
    K * (R * minkowskiMetric * R.transpose) * K.transpose =
      O * (data.metric * data.jordan) * O.transpose := by
  intro K
  have hXdet : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hXu
  have hXinvM : X⁻¹.transpose * minkowskiMetric * X⁻¹ = data.metric := by
    have hprod : (X⁻¹.transpose * minkowskiMetric * X⁻¹) * (X * minkowskiMetric * X.transpose) =
        1 := by
      calc (X⁻¹.transpose * minkowskiMetric * X⁻¹) * (X * minkowskiMetric * X.transpose)
          = X⁻¹.transpose * minkowskiMetric * (X⁻¹ * X) * minkowskiMetric * X.transpose := by
              simp only [Matrix.mul_assoc]
        _ = X⁻¹.transpose * (minkowskiMetric * minkowskiMetric) * X.transpose := by
              rw [nonsing_inv_mul X hXdet, mul_one]; simp only [Matrix.mul_assoc]
        _ = (X * X⁻¹).transpose := by
              rw [minkowskiMetric_mul_self, mul_one, transpose_mul]
        _ = 1 := by rw [mul_nonsing_inv X hXdet, transpose_one]
    rw [hXM] at hprod
    calc X⁻¹.transpose * minkowskiMetric * X⁻¹
        = (X⁻¹.transpose * minkowskiMetric * X⁻¹) * (data.metric * data.metric) := by
            rw [data.metric_mul_self, mul_one]
      _ = ((X⁻¹.transpose * minkowskiMetric * X⁻¹) * data.metric) * data.metric := by
            simp only [Matrix.mul_assoc]
      _ = data.metric := by rw [hprod, one_mul]
  have hG : R * minkowskiMetric * R.transpose = minkowskiMetric * (X⁻¹ * data.jordan * X) := by
    calc R * minkowskiMetric * R.transpose
        = (minkowskiMetric * minkowskiMetric) * (R * minkowskiMetric * R.transpose) := by
            rw [minkowskiMetric_mul_self, one_mul]
      _ = minkowskiMetric * (minkowskiMetric * (R * minkowskiMetric * R.transpose)) := by
            simp only [Matrix.mul_assoc]
      _ = minkowskiMetric * (X⁻¹ * data.jordan * X) := by rw [hCX]
  have hXinvG : X⁻¹.transpose * (R * minkowskiMetric * R.transpose) * X⁻¹ =
      data.metric * data.jordan := by
    calc X⁻¹.transpose * (R * minkowskiMetric * R.transpose) * X⁻¹
        = X⁻¹.transpose * (minkowskiMetric * (X⁻¹ * data.jordan * X)) * X⁻¹ := by rw [hG]
      _ = (X⁻¹.transpose * minkowskiMetric * X⁻¹) * data.jordan * (X * X⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = data.metric * data.jordan := by
            rw [hXinvM, mul_nonsing_inv X hXdet, mul_one]
  refine ⟨?_, ?_⟩
  · calc K * minkowskiMetric * K.transpose
        = O * (X⁻¹.transpose * minkowskiMetric * X⁻¹) * O.transpose := by
            simp only [K, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = O * data.metric * O.transpose := by rw [hXinvM]
      _ = minkowskiMetric := hOM
  · calc K * (R * minkowskiMetric * R.transpose) * K.transpose
        = O * (X⁻¹.transpose * (R * minkowskiMetric * R.transpose) * X⁻¹) * O.transpose := by
            simp only [K, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = O * (data.metric * data.jordan) * O.transpose := by rw [hXinvG]

private theorem orthochronous_sign_choice {K : Matrix (Fin 4) (Fin 4) ℝ}
    (hKM : K * minkowskiMetric * K.transpose = minkowskiMetric) :
    ∃ K' : Matrix (Fin 4) (Fin 4) ℝ,
      K' * minkowskiMetric * K'.transpose = minkowskiMetric ∧
      0 < K' 0 0 ∧
      ∀ G : Matrix (Fin 4) (Fin 4) ℝ, K' * G * K'.transpose = K * G * K.transpose := by
  have h00_sq : 1 ≤ K 0 0 ^ 2 := by
    have h00 := congrFun (congrFun hKM 0) 0
    simp only [Matrix.mul_apply, transpose_apply, minkowskiMetric, diagonal_apply,
      Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons] at h00
    nlinarith [sq_nonneg (K 0 1), sq_nonneg (K 0 2), sq_nonneg (K 0 3)]
  have h00_ne : K 0 0 ≠ 0 := by intro h0; rw [h0] at h00_sq; norm_num at h00_sq
  rcases lt_or_gt_of_ne h00_ne with hneg | hpos
  · refine ⟨-K, ?_, ?_, fun G ↦ ?_⟩
    · simpa [transpose_neg] using hKM
    · simp; linarith
    · simp [transpose_neg]
  · exact ⟨K, hKM, hpos, fun _ ↦ rfl⟩

private theorem upgrade_to_special_orthochronous {K B : Matrix (Fin 4) (Fin 4) ℝ}
    (hKM : K * minkowskiMetric * K.transpose = minkowskiMetric) (hK00 : 0 < K 0 0)
    (hPinv : let P : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, 1, 1]
             P * B * P.transpose = B) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
      L.det = 1 ∧ L * minkowskiMetric * L.transpose = minkowskiMetric ∧ 0 < L 0 0 ∧
      ∀ G : Matrix (Fin 4) (Fin 4) ℝ, K * G * K.transpose = B →
        L⁻¹ * G * (L⁻¹).transpose = B := by
  have hKdet_sq : K.det ^ 2 = 1 := by
    have hdet := congrArg Matrix.det hKM
    rw [det_mul, det_mul, det_transpose] at hdet
    have hMdet : minkowskiMetric.det = -1 := by
      simp [minkowskiMetric, det_diagonal, Fin.prod_univ_four]
    rw [hMdet] at hdet
    linarith
  have hP_def : let P : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, 1, 1]
      P.det = -1 ∧ P * minkowskiMetric * P.transpose = minkowskiMetric ∧
      ∀ M : Matrix (Fin 4) (Fin 4) ℝ, (P * M) 0 0 = M 0 0 := by
    refine ⟨by simp [det_diagonal, Fin.prod_univ_four], ?_, fun M ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [minkowskiMetric, Matrix.mul_apply, diagonal_apply]
    · simp [Matrix.mul_apply, diagonal_apply]
  have hK' : ∃ K' : Matrix (Fin 4) (Fin 4) ℝ,
      K'.det = 1 ∧ K' * minkowskiMetric * K'.transpose = minkowskiMetric ∧ 0 < K' 0 0 ∧
      ∀ G : Matrix (Fin 4) (Fin 4) ℝ, K * G * K.transpose = B → K' * G * K'.transpose = B := by
    rcases sq_eq_one_iff.mp hKdet_sq with hdet1 | hdetm1
    · exact ⟨K, hdet1, hKM, hK00, fun _ h ↦ h⟩
    · let P : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, 1, 1]
      obtain ⟨hPdet, hPM, hP00⟩ := hP_def
      refine ⟨P * K, ?_, ?_, ?_, fun G hKG ↦ ?_⟩
      · rw [det_mul, hPdet, hdetm1]; ring
      · calc (P * K) * minkowskiMetric * (P * K).transpose
            = P * (K * minkowskiMetric * K.transpose) * P.transpose := by
                rw [transpose_mul]; simp only [Matrix.mul_assoc]
          _ = P * minkowskiMetric * P.transpose := by rw [hKM]
          _ = minkowskiMetric := hPM
      · rw [hP00]; exact hK00
      · calc (P * K) * G * (P * K).transpose
            = P * (K * G * K.transpose) * P.transpose := by
                rw [transpose_mul]; simp only [Matrix.mul_assoc]
          _ = P * B * P.transpose := by rw [hKG]
          _ = B := hPinv
  obtain ⟨K', hK'det, hK'M, hK'00, hK'G⟩ := hK'
  have hK'u : IsUnit K'.det := by rw [hK'det]; exact isUnit_one
  have hK'inv : K'⁻¹ = minkowskiMetric * K'.transpose * minkowskiMetric := by
    apply Matrix.inv_eq_right_inv
    calc K' * (minkowskiMetric * K'.transpose * minkowskiMetric)
        = (K' * minkowskiMetric * K'.transpose) * minkowskiMetric := by simp only [Matrix.mul_assoc]
      _ = minkowskiMetric * minkowskiMetric := by rw [hK'M]
      _ = 1 := minkowskiMetric_mul_self
  have hTM := lorentz_transpose_mul_metric_mul hK'M
  refine ⟨K'⁻¹, ?_, ?_, ?_, fun G hKG ↦ ?_⟩
  · have := det_nonsing_inv_mul_det K' hK'u
    rw [hK'det, mul_one] at this; exact this
  · have hT : (K'⁻¹).transpose = minkowskiMetric * K' * minkowskiMetric := by
      rw [hK'inv]
      simp only [transpose_mul, transpose_transpose, minkowskiMetric_transpose, Matrix.mul_assoc]
    have h1 : K'⁻¹ * minkowskiMetric = minkowskiMetric * K'.transpose := by
      rw [hK'inv, Matrix.mul_assoc, minkowskiMetric_mul_self, mul_one]
    calc K'⁻¹ * minkowskiMetric * (K'⁻¹).transpose
        = (minkowskiMetric * K'.transpose) * (minkowskiMetric * K' * minkowskiMetric) := by
            rw [h1, hT]
      _ = minkowskiMetric * (K'.transpose * minkowskiMetric * K') * minkowskiMetric := by
            simp only [Matrix.mul_assoc]
      _ = minkowskiMetric := by
            rw [hTM, Matrix.mul_assoc, minkowskiMetric_mul_self, mul_one]
  · rw [hK'inv]
    simpa [minkowskiMetric, Matrix.mul_apply, diagonal_apply] using hK'00
  · rw [nonsing_inv_nonsing_inv K' hK'u]
    exact hK'G G hKG

private theorem cone_nonneg_transport {K G B : Matrix (Fin 4) (Fin 4) ℝ}
    (hKM : K * minkowskiMetric * K.transpose = minkowskiMetric) (hK00 : 0 < K 0 0)
    (hB : K * G * K.transpose = B)
    (hcone : ∀ v : Fin 4 → ℝ, 0 ≤ v 0 → 0 ≤ minkowskiForm v v → 0 ≤ dotProduct v (G *ᵥ v)) :
    ∀ v : Fin 4 → ℝ, 0 ≤ v 0 → 0 ≤ minkowskiForm v v → 0 ≤ dotProduct v (B *ᵥ v) := by
  intro v hv0 hvq
  obtain ⟨hw0, hwq⟩ := lorentz_transpose_preserves_futureCone hKM hK00 hv0 hvq
  have h := hcone (K.transpose *ᵥ v) hw0 hwq
  rwa [quad_transpose_mulVec K G v v, hB] at h

private theorem inv_sqrt_two_sq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]; linarith

set_option linter.unusedTactic false in
private theorem gram_case_conjugatePair {R X : Matrix (Fin 4) (Fin 4) ℝ}
    {σ τ d₂ d₃ : ℝ} (hτ : τ ≠ 0) (hXu : IsUnit X)
    (hCX : minkowskiMetric * (R * minkowskiMetric * R.transpose) =
      X⁻¹ * (MinkowskiCanonicalData.conjugatePair σ τ d₂ d₃ hτ).jordan * X)
    (hXM : X * minkowskiMetric * X.transpose =
      (MinkowskiCanonicalData.conjugatePair σ τ d₂ d₃ hτ).metric)
    (hcone : ∀ v : Fin 4 → ℝ, 0 ≤ v 0 → 0 ≤ minkowskiForm v v →
      0 ≤ dotProduct v ((R * minkowskiMetric * R.transpose) *ᵥ v)) : False := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr : r * r = 1 / 2 := inv_sqrt_two_sq
  let N₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
  let NJ₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    !![-τ, σ, 0, 0; σ, τ, 0, 0; 0, 0, -d₂, 0; 0, 0, 0, -d₃]
  have hN_eq : (MinkowskiCanonicalData.conjugatePair σ τ d₂ d₃ hτ).metric = N₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N₀, MinkowskiCanonicalData.metric, blockDiag211, sipMatrix, finReversePerm, Fin.rev]
  have hNJ_eq : (MinkowskiCanonicalData.conjugatePair σ τ d₂ d₃ hτ).metric *
      (MinkowskiCanonicalData.conjugatePair σ τ d₂ d₃ hτ).jordan = NJ₀ := by
    rw [hN_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N₀, NJ₀, MinkowskiCanonicalData.jordan, blockDiag211, realConjugatePairBlock,
        Matrix.mul_apply, Fin.sum_univ_four]
  let O : Matrix (Fin 4) (Fin 4) ℝ :=
    !![r, r, 0, 0; r, -r, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  have hOM : O * (MinkowskiCanonicalData.conjugatePair σ τ d₂ d₃ hτ).metric * O.transpose =
      minkowskiMetric := by
    rw [hN_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [O, N₀, minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_four]; try linarith [hr])
  obtain ⟨hKM, hKG⟩ := gram_congruence_of_canonical_pair hXu hCX hXM hOM
  obtain ⟨K, hK_M, hK00, hK_eq⟩ := orthochronous_sign_choice hKM
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    !![σ, -τ, 0, 0; -τ, -σ, 0, 0; 0, 0, -d₂, 0; 0, 0, 0, -d₃]
  have hKB : K * (R * minkowskiMetric * R.transpose) * K.transpose = B := by
    rw [hK_eq, hKG, hNJ_eq]
    have hr2 : r ^ 2 = 1 / 2 := by simpa [sq] using hr
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [O, NJ₀, B, Matrix.mul_apply, transpose_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons];
       ring_nf; try simp only [hr2]; ring)
  have hBcone := cone_nonneg_transport hK_M hK00 hKB hcone
  have h1 := hBcone ![1, 1, 0, 0] (by norm_num) (by simp [minkowskiForm_eq])
  have h2 := hBcone ![1, -1, 0, 0] (by norm_num) (by simp [minkowskiForm_eq])
  simp [B, dotProduct, mulVec, Fin.sum_univ_four] at h1 h2
  exact hτ (by linarith)

set_option linter.unusedTactic false in
private theorem gram_case_realJordanThree {R X : Matrix (Fin 4) (Fin 4) ℝ}
    {a d₃ : ℝ} (hXu : IsUnit X)
    (hCX : minkowskiMetric * (R * minkowskiMetric * R.transpose) =
      X⁻¹ * (MinkowskiCanonicalData.realJordanThree a d₃).jordan * X)
    (hXM : X * minkowskiMetric * X.transpose =
      (MinkowskiCanonicalData.realJordanThree a d₃).metric)
    (hcone : ∀ v : Fin 4 → ℝ, 0 ≤ v 0 → 0 ≤ minkowskiForm v v →
      0 ≤ dotProduct v ((R * minkowskiMetric * R.transpose) *ᵥ v)) : False := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr : r * r = 1 / 2 := inv_sqrt_two_sq
  let N₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 0, -1, 0; 0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1]
  let NJ₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 0, -a, 0; 0, -a, -1, 0; -a, -1, 0, 0; 0, 0, 0, -d₃]
  have hN_eq : (MinkowskiCanonicalData.realJordanThree a d₃).metric = N₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N₀, MinkowskiCanonicalData.metric, blockDiag31, signedSipMatrix, sipMatrix,
        finReversePerm, Fin.rev]
  have hNJ_eq : (MinkowskiCanonicalData.realJordanThree a d₃).metric *
      (MinkowskiCanonicalData.realJordanThree a d₃).jordan = NJ₀ := by
    rw [hN_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N₀, NJ₀, MinkowskiCanonicalData.jordan, blockDiag31, realJordanBlock,
        Matrix.mul_apply, Fin.sum_univ_four]
  let O : Matrix (Fin 4) (Fin 4) ℝ :=
    !![r, 0, -r, 0; 0, 1, 0, 0; r, 0, r, 0; 0, 0, 0, 1]
  have hOM : O * (MinkowskiCanonicalData.realJordanThree a d₃).metric * O.transpose =
      minkowskiMetric := by
    rw [hN_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [O, N₀, minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_four]; try linarith [hr])
  obtain ⟨hKM, hKG⟩ := gram_congruence_of_canonical_pair hXu hCX hXM hOM
  obtain ⟨K, hK_M, hK00, hK_eq⟩ := orthochronous_sign_choice hKM
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    !![a, r, 0, 0; r, -a, -r, 0; 0, -r, -a, 0; 0, 0, 0, -d₃]
  have hKB : K * (R * minkowskiMetric * R.transpose) * K.transpose = B := by
    rw [hK_eq, hKG, hNJ_eq]
    have hr2 : r ^ 2 = 1 / 2 := by simpa [sq] using hr
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [O, NJ₀, B, Matrix.mul_apply, transpose_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons];
       ring_nf; try simp only [hr2]; ring)
  have hBcone := cone_nonneg_transport hK_M hK00 hKB hcone
  have h := hBcone ![1, -1, 0, 0] (by norm_num) (by simp [minkowskiForm_eq])
  simp [B, dotProduct, mulVec, Fin.sum_univ_four] at h
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  linarith

set_option linter.unusedTactic false in
private theorem jordan2_congruence_identities (ε : GLRSign) (a d₂ d₃ : ℝ) :
    let r : ℝ := (Real.sqrt 2)⁻¹
    let s : ℝ := ε.toReal
    let O : Matrix (Fin 4) (Fin 4) ℝ :=
      !![r, s * r, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; r, -(s * r), 0, 0]
    let B : Matrix (Fin 4) (Fin 4) ℝ :=
      !![a + s / 2, 0, 0, -(s / 2); 0, -d₂, 0, 0; 0, 0, -d₃, 0; -(s / 2), 0, 0, -a + s / 2]
    O * (MinkowskiCanonicalData.realJordanTwo ε a d₂ d₃).metric * O.transpose = minkowskiMetric ∧
    O * ((MinkowskiCanonicalData.realJordanTwo ε a d₂ d₃).metric *
      (MinkowskiCanonicalData.realJordanTwo ε a d₂ d₃).jordan) * O.transpose = B ∧
    (diagonal ![1, -1, 1, 1] : Matrix (Fin 4) (Fin 4) ℝ) * B *
      (diagonal ![1, -1, 1, 1]).transpose = B := by
  intro r s O B
  have hr2 : r ^ 2 = 1 / 2 := by simpa [sq] using inv_sqrt_two_sq
  have hs2 : s ^ 2 = 1 := ε.toReal_sq
  have hs3 : s ^ 3 = s := by rw [pow_succ, hs2, one_mul]
  let N₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, s, 0, 0; s, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
  let NJ₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, s * a, 0, 0; s * a, s, 0, 0; 0, 0, -d₂, 0; 0, 0, 0, -d₃]
  have hN_eq : (MinkowskiCanonicalData.realJordanTwo ε a d₂ d₃).metric = N₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N₀, s, MinkowskiCanonicalData.metric, blockDiag211, signedSipMatrix, sipMatrix,
        finReversePerm, Fin.rev]
  have hNJ_eq : (MinkowskiCanonicalData.realJordanTwo ε a d₂ d₃).metric *
      (MinkowskiCanonicalData.realJordanTwo ε a d₂ d₃).jordan = NJ₀ := by
    rw [hN_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N₀, NJ₀, MinkowskiCanonicalData.jordan, blockDiag211, realJordanBlock,
        Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_⟩
  · rw [hN_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [O, N₀, minkowskiMetric, Matrix.mul_apply, transpose_apply, diagonal_apply,
        Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons];
       ring_nf; try simp only [hr2, hs2]; ring)
  · rw [hNJ_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [O, NJ₀, B, Matrix.mul_apply, transpose_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons];
       ring_nf; try simp only [hr2, hs2, hs3]; ring)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, diagonal_apply]

private theorem gram_case_realJordanTwo {R X : Matrix (Fin 4) (Fin 4) ℝ}
    {ε : GLRSign} {a d₂ d₃ : ℝ} (hXu : IsUnit X)
    (hCX : minkowskiMetric * (R * minkowskiMetric * R.transpose) =
      X⁻¹ * (MinkowskiCanonicalData.realJordanTwo ε a d₂ d₃).jordan * X)
    (hXM : X * minkowskiMetric * X.transpose =
      (MinkowskiCanonicalData.realJordanTwo ε a d₂ d₃).metric)
    (hcone : ∀ v : Fin 4 → ℝ, 0 ≤ v 0 → 0 ≤ minkowskiForm v v →
      0 ≤ dotProduct v ((R * minkowskiMetric * R.transpose) *ᵥ v)) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
      L.det = 1 ∧ L * minkowskiMetric * L.transpose = minkowskiMetric ∧ 0 < L 0 0 ∧
      0 ≤ a ∧ 0 ≤ d₂ ∧ d₂ ≤ a ∧ 0 ≤ d₃ ∧ d₃ ≤ a ∧
      (L⁻¹ * R) * minkowskiMetric * (L⁻¹ * R).transpose = nonDiagonalGramBlock a d₂ d₃ := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  let s : ℝ := ε.toReal
  let O : Matrix (Fin 4) (Fin 4) ℝ :=
    !![r, s * r, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; r, -(s * r), 0, 0]
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    !![a + s / 2, 0, 0, -(s / 2); 0, -d₂, 0, 0; 0, 0, -d₃, 0; -(s / 2), 0, 0, -a + s / 2]
  obtain ⟨hOM, hOB, hPinv⟩ := jordan2_congruence_identities ε a d₂ d₃
  obtain ⟨hKM, hKG⟩ := gram_congruence_of_canonical_pair hXu hCX hXM hOM
  obtain ⟨K, hK_M, hK00, hK_eq⟩ := orthochronous_sign_choice hKM
  have hKB : K * (R * minkowskiMetric * R.transpose) * K.transpose = B := by
    rw [hK_eq, hKG, hOB]
  have hBcone := cone_nonneg_transport hK_M hK00 hKB hcone
  have hBquad : ∀ v : Fin 4 → ℝ,
      dotProduct v (B *ᵥ v) =
        (a + s / 2) * v 0 ^ 2 - s * v 0 * v 3 + (-a + s / 2) * v 3 ^ 2 -
          d₂ * v 1 ^ 2 - d₃ * v 2 ^ 2 := by
    intro v
    simp only [B, dotProduct, mulVec, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, of_apply]
    ring
  have hs_pos : s = 1 := by
    have h := hBcone ![1, 0, 0, -1] (by norm_num) (by simp [minkowskiForm_eq])
    rw [hBquad] at h
    have hs_nn : 0 ≤ 2 * s := by
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
      linarith
    cases ε with
    | positive => rfl
    | negative => simp [s] at hs_nn; norm_num at hs_nn
  have hB_eq : B = nonDiagonalGramBlock a d₂ d₃ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, nonDiagonalGramBlock, hs_pos]
  have ha_nonneg : 0 ≤ a := by
    by_contra hlt; push Not at hlt
    let t : ℝ := -1 / a
    have ht_pos : 0 < t := div_pos_of_neg_of_neg (by norm_num) hlt
    have h := hBcone ![t + 1, 0, 0, t - 1]
      (by simp only [Matrix.cons_val_zero]; linarith)
      (by
        rw [minkowskiForm_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        nlinarith)
    rw [hBquad, hs_pos] at h
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
    have hat : a * t = -1 := mul_div_cancel₀ (-1) hlt.ne
    nlinarith
  have hd₂_le : d₂ ≤ a := by
    by_contra hlt; push Not at hlt
    let t : ℝ := 1 / (d₂ - a) + 1
    have h := hBcone ![t ^ 2 + 1, 2 * t, 0, t ^ 2 - 1]
      (by simp only [Matrix.cons_val_zero]; positivity)
      (by
        rw [minkowskiForm_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linarith [show (t ^ 2 + 1) * (t ^ 2 + 1) - 2 * t * (2 * t) - 0 * 0 -
          (t ^ 2 - 1) * (t ^ 2 - 1) = 0 by ring])
    rw [hBquad, hs_pos] at h
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
    have hdt : (d₂ - a) * t = 1 + (d₂ - a) := by
      simp only [t]; field_simp [(sub_pos.mpr hlt).ne']
    have ht_gt : 1 < t := by
      have : 0 < 1 / (d₂ - a) := div_pos zero_lt_one (sub_pos.mpr hlt)
      linarith
    nlinarith
  have hd₃_le : d₃ ≤ a := by
    by_contra hlt; push Not at hlt
    let t : ℝ := 1 / (d₃ - a) + 1
    have h := hBcone ![t ^ 2 + 1, 0, 2 * t, t ^ 2 - 1]
      (by simp only [Matrix.cons_val_zero]; positivity)
      (by
        rw [minkowskiForm_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linarith [show (t ^ 2 + 1) * (t ^ 2 + 1) - 0 * 0 - 2 * t * (2 * t) -
          (t ^ 2 - 1) * (t ^ 2 - 1) = 0 by ring])
    rw [hBquad, hs_pos] at h
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
    have hdt : (d₃ - a) * t = 1 + (d₃ - a) := by
      simp only [t]; field_simp [(sub_pos.mpr hlt).ne']
    have ht_gt : 1 < t := by
      have : 0 < 1 / (d₃ - a) := div_pos zero_lt_one (sub_pos.mpr hlt)
      linarith
    nlinarith
  have hAB : (K * R) * minkowskiMetric * (K * R).transpose = B := by
    calc (K * R) * minkowskiMetric * (K * R).transpose
        = K * (R * minkowskiMetric * R.transpose) * K.transpose := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = B := hKB
  have hu_pos : 0 < dotProduct ![1, 0, 0, -1] (B *ᵥ ![1, 0, 0, -1]) := by
    rw [hBquad, hs_pos]; simp; linarith
  have hd₂_nonneg : 0 ≤ d₂ := by
    by_contra hlt; push Not at hlt
    exact not_exists_two_pos_of_gram_eq hAB hu_pos
      (v := ![0, 1, 0, 0]) (by rw [hBquad]; simp; linarith)
      (by simp [B, dotProduct, mulVec, Fin.sum_univ_four])
  have hd₃_nonneg : 0 ≤ d₃ := by
    by_contra hlt; push Not at hlt
    exact not_exists_two_pos_of_gram_eq hAB hu_pos
      (v := ![0, 0, 1, 0]) (by rw [hBquad]; simp; linarith)
      (by simp [B, dotProduct, mulVec, Fin.sum_univ_four])
  obtain ⟨L, hLdet, hLM, hL00, hLG⟩ := upgrade_to_special_orthochronous hK_M hK00 hPinv
  refine ⟨L, hLdet, hLM, hL00, ha_nonneg, hd₂_nonneg, hd₂_le, hd₃_nonneg, hd₃_le, ?_⟩
  calc (L⁻¹ * R) * minkowskiMetric * (L⁻¹ * R).transpose
      = L⁻¹ * (R * minkowskiMetric * R.transpose) * (L⁻¹).transpose := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = B := hLG _ hKB
    _ = nonDiagonalGramBlock a d₂ d₃ := hB_eq

/-- **Cone-positivity Gram normal form theorem (VDDM Theorem 3).** If `R : Matrix (Fin 4) (Fin 4) ℝ`
has future-cone-positive Minkowski Gram matrix `G = R M Rᵀ`, then there exists a special
orthochronous Lorentz matrix `L` (`det L = 1`, `L M Lᵀ = M`, `0 < L 0 0`) such that
`A := L⁻¹ * R` has Minkowski Gram matrix `A M Aᵀ` in one of two canonical forms:
1. diagonal `diag(d₀, -d₁, -d₂, -d₃)` with `0 ≤ d₀`, `dₖ ≤ d₀`, and `0 < d₀ → 0 ≤ dₖ`, or
2. the `(0, 3)` non-diagonal Jordan-2 block `nonDiagonalGramBlock a d₂ d₃` with `0 ≤ a` and
   `0 ≤ d₂, d₃ ≤ a`.

Source: Verstraete--Dehaene--De Moor, arXiv:quant-ph/0011111v1, Theorem 3. -/
theorem exists_lorentz_gram_normal_form_of_cone_nonneg {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hcone : ∀ v : Fin 4 → ℝ, 0 ≤ v 0 → 0 ≤ minkowskiForm v v →
      0 ≤ dotProduct v ((R * minkowskiMetric * R.transpose) *ᵥ v)) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
      L.det = 1 ∧ L * minkowskiMetric * L.transpose = minkowskiMetric ∧ 0 < L 0 0 ∧
      ((∃ d₀ d₁ d₂ d₃ : ℝ,
          0 ≤ d₀ ∧ d₁ ≤ d₀ ∧ d₂ ≤ d₀ ∧ d₃ ≤ d₀ ∧
          (0 < d₀ → 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 ≤ d₃) ∧
          (L⁻¹ * R) * minkowskiMetric * (L⁻¹ * R).transpose =
            diagonal ![d₀, -d₁, -d₂, -d₃]) ∨
       (∃ a d₂ d₃ : ℝ,
          0 ≤ a ∧ 0 ≤ d₂ ∧ d₂ ≤ a ∧ 0 ≤ d₃ ∧ d₃ ≤ a ∧
          (L⁻¹ * R) * minkowskiMetric * (L⁻¹ * R).transpose =
            nonDiagonalGramBlock a d₂ d₃)) := by
  let G : Matrix (Fin 4) (Fin 4) ℝ := R * minkowskiMetric * R.transpose
  have hC : IsMinkowskiSelfAdjoint (minkowskiMetric * G) :=
    isMinkowskiSelfAdjoint_metric_mul_gram R
  obtain ⟨data, X, hXu, hCX, hXM⟩ := exists_minkowskiCanonicalPair hC
  cases data with
  | fourReal d₀ d₁ d₂ d₃ =>
    have hOM : (1 : Matrix (Fin 4) (Fin 4) ℝ) *
        (MinkowskiCanonicalData.fourReal d₀ d₁ d₂ d₃).metric * 1ᵀ = minkowskiMetric := by
      simp [MinkowskiCanonicalData.metric]
    obtain ⟨hKM, hKG⟩ := gram_congruence_of_canonical_pair hXu hCX hXM hOM
    obtain ⟨K, hK_M, hK00, hK_eq⟩ := orthochronous_sign_choice hKM
    let B : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![d₀, -d₁, -d₂, -d₃]
    have hKB : K * G * K.transpose = B := by
      rw [hK_eq, hKG]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, MinkowskiCanonicalData.metric, MinkowskiCanonicalData.jordan, minkowskiMetric,
          Matrix.mul_apply, diagonal_apply]
    have hBcone := cone_nonneg_transport hK_M hK00 hKB hcone
    have hBquad : ∀ v : Fin 4 → ℝ,
        dotProduct v (B *ᵥ v) =
          d₀ * v 0 ^ 2 - d₁ * v 1 ^ 2 - d₂ * v 2 ^ 2 - d₃ * v 3 ^ 2 := by
      intro v
      simp only [B, dotProduct, mulVec, diagonal_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, zero_add]
      ring
    have hd₀ : 0 ≤ d₀ := by
      have h := hBcone ![1, 0, 0, 0] (by norm_num) (by simp [minkowskiForm_eq])
      rw [hBquad] at h; simpa using h
    have hd₁ : d₁ ≤ d₀ := by
      have h := hBcone ![1, 1, 0, 0] (by norm_num) (by simp [minkowskiForm_eq])
      rw [hBquad] at h; simp at h; linarith
    have hd₂ : d₂ ≤ d₀ := by
      have h := hBcone ![1, 0, 1, 0] (by norm_num) (by simp [minkowskiForm_eq])
      rw [hBquad] at h; simp at h; linarith
    have hd₃ : d₃ ≤ d₀ := by
      have h := hBcone ![1, 0, 0, 1] (by norm_num) (by simp [minkowskiForm_eq])
      rw [hBquad] at h; simp at h; linarith
    have hpos_nonneg : 0 < d₀ → 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 ≤ d₃ := by
      intro hd₀pos
      have hAB : (K * R) * minkowskiMetric * (K * R).transpose = B := by
        calc (K * R) * minkowskiMetric * (K * R).transpose
            = K * (R * minkowskiMetric * R.transpose) * K.transpose := by
                rw [transpose_mul]; simp only [Matrix.mul_assoc]
          _ = B := hKB
      have hu : 0 < dotProduct ![1, 0, 0, 0] (B *ᵥ ![1, 0, 0, 0]) := by
        rw [hBquad]; simpa using hd₀pos
      refine ⟨?_, ?_, ?_⟩
      · by_contra hlt; push Not at hlt
        exact not_exists_two_pos_of_gram_eq hAB hu (v := ![0, 1, 0, 0])
          (by rw [hBquad]; simp; linarith)
          (by simp [B, dotProduct, mulVec, diagonal_apply, Fin.sum_univ_four])
      · by_contra hlt; push Not at hlt
        exact not_exists_two_pos_of_gram_eq hAB hu (v := ![0, 0, 1, 0])
          (by rw [hBquad]; simp; linarith)
          (by simp [B, dotProduct, mulVec, diagonal_apply, Fin.sum_univ_four])
      · by_contra hlt; push Not at hlt
        exact not_exists_two_pos_of_gram_eq hAB hu (v := ![0, 0, 0, 1])
          (by rw [hBquad]; simp; linarith)
          (by simp [B, dotProduct, mulVec, diagonal_apply, Fin.sum_univ_four])
    have hPinv : (diagonal ![1, -1, 1, 1] : Matrix (Fin 4) (Fin 4) ℝ) * B *
        (diagonal ![1, -1, 1, 1]).transpose = B := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, diagonal_apply]
    obtain ⟨L, hLdet, hLM, hL00, hLG⟩ := upgrade_to_special_orthochronous hK_M hK00 hPinv
    refine ⟨L, hLdet, hLM, hL00, Or.inl ⟨d₀, d₁, d₂, d₃, hd₀, hd₁, hd₂, hd₃, hpos_nonneg, ?_⟩⟩
    calc (L⁻¹ * R) * minkowskiMetric * (L⁻¹ * R).transpose
        = L⁻¹ * G * (L⁻¹).transpose := by
            rw [transpose_mul]; simp only [G, Matrix.mul_assoc]
      _ = B := hLG G hKB
  | conjugatePair σ τ d₂ d₃ hτ =>
    exact False.elim (gram_case_conjugatePair hτ hXu hCX hXM hcone)
  | realJordanTwo ε a d₂ d₃ =>
    obtain ⟨L, hLdet, hLM, hL00, ha, hd₂0, hd₂a, hd₃0, hd₃a, hG⟩ :=
      gram_case_realJordanTwo hXu hCX hXM hcone
    exact ⟨L, hLdet, hLM, hL00, Or.inr ⟨a, d₂, d₃, ha, hd₂0, hd₂a, hd₃0, hd₃a, hG⟩⟩
  | realJordanThree a d₃ =>
    exact False.elim (gram_case_realJordanThree hXu hCX hXM hcone)

end Matrix
