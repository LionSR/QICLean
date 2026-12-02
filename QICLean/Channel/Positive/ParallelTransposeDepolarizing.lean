/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Algebra.Matrix.InvariantBlocks
import QICLean.Algebra.PartialTrace
import QICLean.Analysis.Order.FiniteKroneckerOrder
import QICLean.Channel.KrausMap.LocalizedKrausCPTP
import QICLean.Channel.Positive.TransposeDepolarizingProjective

/-!
# Parallel symmetric transpose-depolarizing maps

The tensor product of two symmetric transpose-depolarizing maps has an
order sandwich on all joint density inputs, not only product inputs.
The expansion uses the two transposed marginals and the full transpose.
-/

open scoped ComplexOrder ENNReal Kronecker MatrixOrder

namespace Matrix

variable {a b : ℕ}

local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ
local notation "qA" => (((a : ℝ) + 1)⁻¹)
local notation "qB" => (((b : ℝ) + 1)⁻¹)

/-- Two symmetric transpose-depolarizing maps on a joint input expand into
an identity term, the two transposed marginals, and the full transpose. -/
theorem symmetricTransposeDepolarizing_tensor_apply (X : Joint) :
    idTensorMap (symmetricTransposeDepolarizing b)
        (tensorMapId (symmetricTransposeDepolarizing a) X) =
      (qA * qB) • (X.trace • (1 : Joint) +
        (partialTraceRight X)ᵀ ⊗ₖ (1 : Mat[b]) +
        (1 : Mat[a]) ⊗ₖ (partialTraceLeft X)ᵀ + Xᵀ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [idTensorMap_apply, symmetricTransposeDepolarizing_apply, Matrix.smul_apply,
    Matrix.add_apply, transpose_apply, trace, diag, bipartiteBlock_apply,
    tensorMapId_apply, bipartiteSlice_apply, kroneckerMap_apply, partialTraceRight_apply,
    partialTraceLeft_apply, smul_eq_mul, ← Complex.coe_smul, Complex.ofReal_mul, one_apply,
    Prod.mk.injEq]
  by_cases h : i = j <;> by_cases g : k = l <;>
    simp [h, g, Fintype.sum_prod_type] <;> ring_nf
  all_goals simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  all_goals ring_nf
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (l : Fin b) (i : Fin a) ↦ X (i,l) (i,l))]
  ring

/-- For trace-one positive semidefinite joint inputs the output is bounded
below by the product of the one-copy floors and above by four times that
floor. No product or separability hypothesis on the input is needed. -/
theorem symmetricTransposeDepolarizing_tensor_order [NeZero a] [NeZero b]
    {X : Joint} (hX : X.PosSemidef) (ht : X.trace = 1) :
    let Y : Joint := idTensorMap (symmetricTransposeDepolarizing b)
          (tensorMapId (symmetricTransposeDepolarizing a) X)
    (qA * qB) • (1 : Joint) ≤ Y ∧ Y ≤ (4 * (qA * qB)) • (1 : Joint) := by
  let A : Joint := (partialTraceRight X)ᵀ ⊗ₖ (1 : Mat[b])
  let B : Joint := (1 : Mat[a]) ⊗ₖ (partialTraceLeft X)ᵀ
  have hpA := hX.partialTraceRight.transpose
  have hpB := hX.partialTraceLeft.transpose
  have hA : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr (hpA.kronecker PosSemidef.one)
  have hB : 0 ≤ B := Matrix.nonneg_iff_posSemidef.mpr (PosSemidef.one.kronecker hpB)
  have hXT : 0 ≤ Xᵀ := Matrix.nonneg_iff_posSemidef.mpr hX.transpose
  have hA' : (partialTraceRight X)ᵀ ≤ 1 :=
    densityMatrix_le_one ⟨hpA, by rw [trace_transpose, trace_partialTraceRight, ht]⟩
  have hB' : (partialTraceLeft X)ᵀ ≤ 1 :=
    densityMatrix_le_one ⟨hpB, by rw [trace_transpose, trace_partialTraceLeft, ht]⟩
  have hAl : A ≤ 1 := by
    rw [← one_kronecker_one]
    exact kronecker_mono_of_posSemidef hA' le_rfl PosSemidef.one PosSemidef.one
  have hBl : B ≤ 1 := by
    rw [← one_kronecker_one]
    exact kronecker_mono_of_posSemidef le_rfl hB' PosSemidef.one hpB
  have hXl : Xᵀ ≤ 1 := by
    apply Matrix.le_iff.mpr
    simpa [ht] using hX.transpose.trace_smul_one_sub_self_posSemidef
  have hlow : (1 : Joint) ≤ 1 + A + B + Xᵀ :=
    ((le_add_of_nonneg_right hA).trans (le_add_of_nonneg_right hB)).trans
      (le_add_of_nonneg_right hXT)
  have hupp : (1 : Joint) + A + B + Xᵀ ≤ (4 : ℝ) • (1 : Joint) := by
    have hfour : (4 : ℝ) = 1 + 1 + 1 + 1 := by norm_num
    rw [hfour, add_smul, add_smul, add_smul, one_smul]
    exact add_le_add (add_le_add (add_le_add (le_refl (1 : Joint)) hAl) hBl) hXl
  have hq : (0 : ℝ) ≤ qA * qB := by positivity
  have hL : (qA * qB) • (1 : Joint) ≤ (qA * qB) • (1 + A + B + Xᵀ) :=
    smul_le_smul_of_nonneg_left hlow hq
  have hU : (qA * qB) • (1 + A + B + Xᵀ) ≤
      (qA * qB) • ((4 : ℝ) • (1 : Joint)) :=
    smul_le_smul_of_nonneg_left hupp hq
  rw [smul_smul, mul_comm (qA * qB) 4] at hU
  dsimp only
  rw [symmetricTransposeDepolarizing_tensor_apply, ht, one_smul]
  exact ⟨hL, hU⟩

/-- Product of two symmetric transpose-depolarizing channels, with the
product basis enumerated by `Fin (a*b)`. This is parallel application,
not composition on one register. -/
noncomputable def parallelSymmetricTransposeDepolarizing (a b : ℕ) :
    Mat[a * b] →ₗ[ℂ] Mat[a * b] :=
  let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap ∘ₗ
    idTensorMapLM (symmetricTransposeDepolarizing b) ∘ₗ
    tensorMapIdLM (symmetricTransposeDepolarizing a) ∘ₗ
    (Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm).toLinearMap

local notation "P" => parallelSymmetricTransposeDepolarizing a b

private theorem parallel_apply (X : Joint) :
    P (reindex finProdFinEquiv finProdFinEquiv X) =
      reindex finProdFinEquiv finProdFinEquiv
        (idTensorMap (symmetricTransposeDepolarizing b)
          (tensorMapId (symmetricTransposeDepolarizing a) X)) := by
  let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  have he : equivReindexMap e.symm (equivReindexMap e X) = X := by
    change reindexLinearEquiv ℂ ℂ e.symm e.symm (reindexLinearEquiv ℂ ℂ e e X) = X
    rw [← symm_reindexLinearEquiv, LinearEquiv.symm_apply_apply]
  change equivReindexMap e (idTensorMapLM (symmetricTransposeDepolarizing b)
    (tensorMapIdLM (symmetricTransposeDepolarizing a)
      (equivReindexMap e.symm (equivReindexMap e X)))) = _
  rw [he]
  rfl

/-- The parallel product is a completely positive trace-preserving map. -/
theorem parallelSymmetricTransposeDepolarizing_isKrausCPTP [NeZero a] [NeZero b] :
    IsKrausCPTP P := by
  let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  exact isKrausCPTP_comp
    (isKrausCPTP_comp
      (isKrausCPTP_comp (equivReindexMap_isKrausCPTP e.symm)
        (tensorMapIdLM_isKrausCPTP symmetricTransposeDepolarizing_isKrausCPTP))
      (idTensorMapLM_isKrausCPTP symmetricTransposeDepolarizing_isKrausCPTP))
    (equivReindexMap_isKrausCPTP e)

private theorem parallel_single_diagonal (i j : Fin a) (k l : Fin b) :
    (P (single (finProdFinEquiv (i, k)) (finProdFinEquiv (i, k)) 1)
      (finProdFinEquiv (j, l)) (finProdFinEquiv (j, l))).re =
      (qA * qB) * ((1 + if i = j then 1 else 0) * (1 + if k = l then 1 else 0)) := by
  let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  have he : reindex e e (single (i, k) (i, k) (1 : ℂ)) = single (e (i, k)) (e (i, k)) 1 := by
    change (single (i, k) (i, k) (1 : ℂ)).submatrix e.symm e.symm = _
    simp only [submatrix_single_equiv, Equiv.symm_symm]
  change (P (single (e (i, k)) (e (i, k)) 1) (e (j, l)) (e (j, l))).re = _
  rw [← he, parallel_apply]
  change ((reindex e e (idTensorMap (symmetricTransposeDepolarizing b)
    (tensorMapId (symmetricTransposeDepolarizing a) (single (i, k) (i, k) 1))))
    (e (j, l)) (e (j, l))).re = _
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  have hsingle : (single i i 1 : Mat[a]) ⊗ₖ (single k k 1 : Mat[b]) =
      (single (i, k) (i, k) 1 : Joint) := by
    rw [single_kronecker_single, one_mul]
  rw [← hsingle, tensorMapId_kronecker, idTensorMap_kronecker]
  have hi := (single_mem_densityMatrices i).2
  have hk := (single_mem_densityMatrices k).2
  simp only [kroneckerMap_apply, symmetricTransposeDepolarizing_apply, hi, hk,
    Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul, one_apply_eq, one_mul]
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  by_cases h : i = j <;> by_cases g : k = l <;> simp [h, g, Complex.mul_re]

/-- The projective diameter of two parallel symmetric Werner--Holevo
channels is exactly `2 log 4`, allowing arbitrary joint input states. -/
theorem positiveMapProjectiveDiameter_parallelSymmetricTransposeDepolarizing
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    let _ : NeZero a := ⟨by omega⟩
    let _ : NeZero b := ⟨by omega⟩
    positiveMapProjectiveDiameter P
      ((parallelSymmetricTransposeDepolarizing_isKrausCPTP
        (a := a) (b := b)).isKrausCP.isPositiveMap) =
      ENNReal.ofReal (Real.log 16) := by
  let : NeZero a := ⟨by omega⟩
  let : NeZero b := ⟨by omega⟩
  let : NeZero (a * b) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  have hc := parallelSymmetricTransposeDepolarizing_isKrausCPTP (a := a) (b := b)
  have ht := hc.trace_map
  have hpos := hc.isKrausCP.isPositiveMap
  have horder (X : Joint) (hX : X.PosSemidef) (htr : X.trace = 1) :=
    symmetricTransposeDepolarizing_tensor_order hX htr
  have hub := positiveMapProjectiveDiameter_le_of_uniform_output_order hpos ht
    (c := 1 / 4) (by norm_num) (fun A hA B hB ↦ by
      obtain ⟨X, rfl⟩ := (reindexLinearEquiv ℂ ℂ e e).surjective A
      obtain ⟨Y, rfl⟩ := (reindexLinearEquiv ℂ ℂ e e).surjective B
      change (P (reindex e e X) - (1 / 4 : ℝ) • P (reindex e e Y)).PosSemidef
      change (reindex e e X).PosSemidef ∧ (reindex e e X).trace = 1 at hA
      change (reindex e e Y).PosSemidef ∧ (reindex e e Y).trace = 1 at hB
      have hX := horder X ((posSemidef_reindex_iff e X).mp hA.1)
        (by simpa only [trace_reindex] using hA.2)
      have hY := horder Y ((posSemidef_reindex_iff e Y).mp hB.1)
        (by simpa only [trace_reindex] using hB.2)
      have h := (smul_le_smul_of_nonneg_left hY.2 (by norm_num : (0 : ℝ) ≤ 1 / 4))
      rw [smul_smul, show (1 / 4 : ℝ) * (4 * (qA * qB)) = qA * qB by ring] at h
      rw [parallel_apply, parallel_apply]
      exact ((Matrix.le_iff.mp (h.trans hX.1)).submatrix e.symm))
  have hl : -Real.log ((1 / 4 : ℝ) * (1 / 4)) = Real.log 16 := by
    rw [← Real.log_inv]; norm_num
  rw [hl] at hub
  refine le_antisymm hub ?_
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hub
  let i : Fin a := ⟨0, by omega⟩
  let j : Fin a := ⟨1, by omega⟩
  let k : Fin b := ⟨0, by omega⟩
  let l : Fin b := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hkl : k ≠ l := by simp [k, l, Fin.ext_iff]
  have h := one_le_exp_diameter_mul_sq_of_output_diagonals hpos ht hfin
    (single_mem_densityMatrices (e (i, k))) (single_mem_densityMatrices (e (j, l)))
    (i := e (j, l)) (j := e (i, k)) (c := 1 / 4) (by norm_num)
    (by rw [parallel_single_diagonal]; positivity)
    (by rw [parallel_single_diagonal]; positivity)
    (by
      rw [parallel_single_diagonal, parallel_single_diagonal]
      simp only [hij, hkl, ite_false, ite_true]
      ring_nf
      exact le_rfl)
    (by
      rw [parallel_single_diagonal, parallel_single_diagonal]
      simp only [hij.symm, hkl.symm, ite_false, ite_true]
      ring_nf
      exact le_rfl)
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
  linarith

/-- For two parallel symmetric endpoints the Birkhoff contraction
coefficient is `3/5`, even though the one-copy coefficient is `1/3`. -/
theorem projectiveContractionFactor_parallelSymmetricTransposeDepolarizing
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    let _ : NeZero a := ⟨by omega⟩
    let _ : NeZero b := ⟨by omega⟩
    (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter P
      (parallelSymmetricTransposeDepolarizing_isKrausCPTP
        (a := a) (b := b)).isKrausCP.isPositiveMap)).toReal = 3 / 5 := by
  dsimp only
  rw [positiveMapProjectiveDiameter_parallelSymmetricTransposeDepolarizing ha hb,
    ProperCone.projectiveContractionFactor, ite_eq_right ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have h := Real.birkhoff_sqrt_ratio_eq_tanh (α := 1) (β := 16) (by norm_num) (by norm_num)
  have hs : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [div_one, Real.sqrt_one, hs] at h
  rw [← h, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

end Matrix
