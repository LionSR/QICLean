/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.QubitBellPreparation
public import QICLean.Channel.LorentzNormalForm.QubitClassification
public import QICLean.Channel.PartialTrace.MarginalSupportAbsorption
public import QICLean.Algebra.Matrix.MatrixRankBaseChange

/-!
# Preparation from a dephased pair at the optimal filtered fraction

Normalize one marginal of a two-qubit operator to obtain a qubit channel.
The Lorentz normal forms of Verstraete and Verschelde, Theorem 8,
reduce preparation to Bell mixing and a dephased component accompanied
by product noise on a single off-diagonal basis vector.

All operations here transfer Schmidt number. In particular, rescaling
an inverse filter does not require a deterministic physical inverse.
-/

@[expose] public section

noncomputable section

namespace Matrix.FullDimension.Qubit

open Finset QuantumInfo Wolf ChoiRectangular
open scoped Matrix Kronecker
open scoped ComplexOrder MatrixOrder

variable {A : Pair 2} {f x : ℝ}

private theorem weighted_pauli (p : Fin 4) {w : ℝ} (hw : 0 ≤ w)
    (i j k l : Fin 2) :
    let K := (Real.sqrt w : ℂ) • pauliMatrices p
    (2 : ℂ)⁻¹ * (K * single j l (1 : ℂ) * Kᴴ) i k = (w : ℂ) • bellProj (label p) (i, j) (k, l) := by
  let c (p : Fin 4) := if p = 2 then -Complex.I else 1
  have hh : pauliMatrices p = c p • bellPauli (label p) := by
    ext a b
    fin_cases p <;> fin_cases a <;> fin_cases b <;>
      norm_num [c, pauliMatrices, bellPauli, label]
  have hc : c p * star (c p) = 1 := by unfold c; split <;> simp
  have hs : (Real.sqrt w : ℂ) * Real.sqrt w = w := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw]
  have hm (M : QubitMatrix) :
      (M * single j l (1 : ℂ) * Mᴴ) i k = M i j * star (M k l) := by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  dsimp only
  rw [hm, bell_entry, hh]
  simp only [Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal] at *
  rw [← hs]
  linear_combination ((2 : ℂ)⁻¹ * (Real.sqrt w : ℂ) ^ 2 * bellPauli (label p) i j *
    (starRingEnd ℂ) (bellPauli (label p) k l)) * hc

/-- Choi normalization and Pauli order for the diagonal normal form. -/
theorem diagonal_choi {a b c : ℝ} (hw : ∀ i, 0 ≤ diagonalBellWeight a b c i) :
    choiMatrix (diagonalMap a b c) = mixture (diagonalBellWeight a b c) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [choiMatrix_apply_single, diagonalMap, Kraus.mapLM_apply, Kraus.map_apply,
    Matrix.sum_apply, Finset.mul_sum, mixture, Matrix.sum_apply, Nat.cast_ofNat]
  exact sum_congr rfl fun p _ ↦ weighted_pauli p (hw p) i j k l


private theorem filtered_diag (A : Pair 2) (u v : Fin 2 → ℂ) (i j k l : Fin 2) :
    filtered A (diagonal u) (diagonal v) (i, j) (k, l) =
      (u i * v j) * A (i, j) (k, l) * star (u k * v l) := by
  rw [filtered, diagonal_kronecker_diagonal, diagonal_conjTranspose, mul_diagonal,
    diagonal_mul, Pi.star_apply]

private def normalize : QubitMatrix := diagonal ![1, (Real.sqrt 3 : ℂ)]

private theorem normalize_unit : IsUnit normalize := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
  norm_num [normalize]

/-- The exceptional form consists, after invertible rescaling,
of a dephased pair and one unnormalized product term. -/
theorem exceptional_choi (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    filtered (choiMatrix (nonDiagonalMap x)) (diagonal ![1, (Real.sqrt 3 : ℂ)]) 1 =
      twinned 2 ((1 + x) / 2) + single (0, 1) (0, 1) (1 / 3) := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hp : (Real.sqrt 3 : ℂ) ≠ 0 := by norm_num
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [← diagonal_one (n := Fin 2) (α := ℂ), filtered_diag, choiMatrix_apply_single,
    nonDiagonalMap_apply hx.1 hx.2, Matrix.add_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [twinned, correlated, source, tailWeight, Matrix.single_apply,
      Matrix.one_apply] <;> field_simp <;> ring_nf
  norm_num [hs]

private theorem scaled (g : ℝ) {t : ℝ} (ht : 0 < t) :
    filtered (twinned 2 g + single (0, 1) (0, 1) (1 / 3))
      (diagonal ![(t : ℂ), 1]) (diagonal ![(t : ℂ)⁻¹, 1]) =
      twinned 2 g + single (0, 1) (0, 1) ((t ^ 2 / 3 : ℝ) : ℂ) := by
  have hp : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [filtered_diag]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [twinned, correlated, hp]
  ring

private theorem exceptional_cap {g : ℝ} (hf : f ≤ 1)
    (h : Bound (twinned 2 g + single (0, 1) (0, 1) (1 / 3)) f) : g ≤ f := by
  by_contra! he
  have ht := Real.sqrt_pos.mpr (sub_pos.mpr he)
  have hb := (h.filter (diagonal ![(Real.sqrt (g - f) : ℂ), 1])
    (diagonal ![(Real.sqrt (g - f) : ℂ)⁻¹, 1])).overlap
  rw [scaled g ht, Real.sq_sqrt (sub_nonneg.mpr he.le), maxEntangledOverlap_def, mul_add,
    trace_add, fraction_twinned (by decide), trace_mul_single, omegaProj_two_apply,
    trace_add, trace_twinned (by decide), trace_single_eq_same] at hb
  norm_num at hb
  nlinarith [mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr hf)]


private theorem point_separable (i j : Fin 2) {c : ℝ} (hc : 0 ≤ c) :
    IsSeparable (single (i, j) (i, j) (c : ℂ)) := by
  have hh (a : Fin 2) : (single a a (1 : ℂ)).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (single a a (1 : ℂ))
  simpa only [single_kronecker_single, smul_single, smul_eq_mul, mul_one] using
    (isSeparable_kronecker (hh i) (hh j)).smul hc

private theorem singular_separable : IsSeparable (choiMatrix singularMap) := by
  have he : choiMatrix singularMap =
      single (0, 0) (0, 0) ((1 / 2 : ℝ) : ℂ) +
      single (0, 1) (0, 1) ((1 / 2 : ℝ) : ℂ) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [choiMatrix_apply_single, singularMap_apply, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [trace_fin_two, Matrix.single_apply]
  rw [he]
  exact (point_separable _ _ (by norm_num)).add (point_separable _ _ (by norm_num))

/-- The filtered singlet cap controls the exceptional parameter even
though filtering away the extra product noise exactly can fail. -/
theorem Bound.exceptional (h : Bound (choiMatrix (nonDiagonalMap x)) f)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hf : f ≤ 1) : (1 + x) / 2 ≤ f := by
  apply exceptional_cap hf
  rw [← exceptional_choi hx]
  apply h.filter

theorem prepares_exceptional (hx : x ∈ Set.Icc (0 : ℝ) 1) (hf : f ≤ 1)
    (h : (1 + x) / 2 ≤ f) :
    Produces (twinned 2 f) (choiMatrix (nonDiagonalMap x)) := by
  have hh : 1 / 2 ≤ (1 + x) / 2 := by linarith [hx.1]
  refine Produces.unfilter ?_ normalize_unit isUnit_one
  unfold normalize
  rw [exceptional_choi hx]
  refine (produces_twinned ⟨hh.trans h, hf⟩ ⟨hh, h⟩).add
    (Produces.separable (trace_twinned (by decide) _) ?_)
  simpa using point_separable 0 1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)

private theorem choi_filtered (L R : InvertibleFilter 2) (T : QubitMap) :
    choiMatrix (InvertibleFilter.filteredMap L T R) =
      filtered (choiMatrix T) (L.X : QubitMatrix) (R.X : QubitMatrix)ᵀ := by
  rw [InvertibleFilter.filteredMap, InvertibleFilter.map, InvertibleFilter.map,
    choiMatrixRect_unitaryConj_comp, choiMatrixRect_comp_unitaryConj]
  change filtered (filtered _ 1 _) _ 1 = _
  rw [filtered_filtered, Matrix.mul_one, Matrix.one_mul]

/-- Lorentz classification and inverse Choi filters reduce all qubit
channels to the Bell, exceptional and product cases. -/
theorem prepares_choi {T : QubitMap} (hT : IsChannel T) (hf : f ≤ 1)
    (h : Bound (choiMatrix T) f) : Produces (twinned 2 f) (choiMatrix T) := by
  obtain ⟨R, L, hc⟩ := exists_lorentzNormalForm_qubit_canonical hT
  have hb := h.filter (L.X : QubitMatrix) (R.X : QubitMatrix)ᵀ
  refine Produces.unfilter ?_ L.X.isUnit ((isUnit_transpose _).mpr R.X.isUnit)
  rw [← choi_filtered] at hb ⊢
  rcases hc with ⟨a, b, c, hw, he, _⟩ | ⟨x, hl, hu, he, _⟩ | ⟨he, _⟩
  · rw [he, diagonal_choi hw] at hb ⊢
    exact produces_mixture ⟨h.1, hf⟩ hw (sum_diagonalBellWeight _ _ _)
      (hb.cap hw (sum_diagonalBellWeight _ _ _))
  · rw [he] at hb ⊢
    exact prepares_exceptional ⟨hl, hu⟩ hf (hb.exceptional ⟨hl, hu⟩ hf)
  rw [he]
  exact Produces.separable (trace_twinned (by decide) _) singular_separable


private theorem singular_marginal (ha : A.PosSemidef) (hu : ¬ IsUnit A.partialTraceLeft) :
    IsSeparable A := by
  let P := ha.partialTraceLeft.isHermitian.supportProj
  let L := (1 : QubitMatrix) ⊗ₖ P
  have hh : L * A * Lᴴ = A := by
    have he : Lᴴ = L := by
      rw [show L = (1 : QubitMatrix) ⊗ₖ P from rfl, conjTranspose_kronecker, conjTranspose_one,
        show Pᴴ = P from ha.partialTraceLeft.isHermitian.supportProj_isHermitian.eq]
    rw [he, show L * A = A from ha.rightKroneckerEmbed_supportProj_mul_self]
    exact ha.mul_rightKroneckerEmbed_supportProj_self
  have hr : Pᵀ.rank ≤ 1 := by
    rw [rank_transpose, show P.rank = A.partialTraceLeft.rank from
      ha.partialTraceLeft.isHermitian.supportProj_rank]
    have h := rank_le_card_height A.partialTraceLeft
    rw [isUnit_iff_rank_eq_card, Fintype.card_fin] at hu
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨n, a, h⟩ := posSemidef_iff_eq_sum_vecMulVec.mp ha
  apply HasSchmidtNumberLE.isSeparable
  refine ⟨Fin n, inferInstance, fun i ↦ L *ᵥ a i, fun i ↦ ?_, ?_⟩
  · change (schmidtCoeffMatrix (((1 : QubitMatrix) ⊗ₖ P) *ᵥ a i)).rank ≤ 1
    rw [schmidtCoeffMatrix_kronecker_mulVec]
    exact (rank_mul_le_right _ _).trans hr
  conv_lhs => rw [← hh, h]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_vecMulVec_mul_conjTranspose]

private theorem whiten (ha : A.PosSemidef) (hu : IsUnit A.partialTraceLeft) :
    ∃ (B : QubitMatrix) (T : QubitMap), IsUnit B ∧ IsChannel T ∧
      filtered A 1 B = choiMatrix T := by
  let M := (2 : ℂ) • A.partialTraceLeft
  have hm : M.PosSemidef := ha.partialTraceLeft.smul (by norm_num)
  let S := CFC.sqrt M
  have hsq : S * Sᴴ = M := by
    have hh : Sᴴ = S := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
    rw [hh]
    exact CFC.sqrt_mul_sqrt_self M hm.nonneg
  have hs : IsUnit S := by
    apply isUnit_of_mul_isUnit_left (y := Sᴴ)
    rw [hsq, isUnit_iff_isUnit_det, det_smul, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu))
  have hh : S⁻¹ * M * (S⁻¹)ᴴ = 1 := by
    rw [← hsq, ← Matrix.mul_assoc, nonsing_inv_mul S ((isUnit_iff_isUnit_det _).mp hs),
      Matrix.one_mul, ← conjTranspose_mul, nonsing_inv_mul S ((isUnit_iff_isUnit_det _).mp hs),
      conjTranspose_one]
  obtain ⟨T, hcp, he⟩ := exists_isCPMap_of_posSemidef
    (show (filtered A 1 S⁻¹).PosSemidef from ha.mul_mul_conjTranspose_same _)
  refine ⟨S⁻¹, T, isUnit_nonsing_inv_iff.mpr hs, ⟨hcp, ?_⟩, he.symm⟩
  rw [tracePreserving_iff_traceLeft_choiMatrix, he, filtered, traceLeft_one_kron_conj]
  unfold M at hh
  rw [Matrix.mul_smul, Matrix.smul_mul] at hh
  rw [Nat.cast_ofNat, ← hh, smul_smul, one_div, inv_mul_cancel₀ (by norm_num), one_smul]

/-- A dephased source at any upper bound on the filtered fraction
prepares the target exactly by a finite separable operation.
No rank or trace assumption on the target beyond positivity is needed. -/
theorem prepares_of_bound (ha : A.PosSemidef) (hf : f ≤ 1) (h : Bound A f) :
    Produces (twinned 2 f) A := by
  by_cases hu : IsUnit A.partialTraceLeft
  · obtain ⟨B, T, hb, ht, he⟩ := whiten ha hu
    have hh := h.filter 1 B
    rw [he] at hh
    exact Produces.unfilter (L := 1) (R := B) (he.symm ▸ prepares_choi ht hf hh) isUnit_one hb
  exact Produces.separable (trace_twinned (by decide) _) (singular_marginal ha hu)

/-- Exact preparation at the supremum. Attainment of the optimal filter
in the reverse direction is unnecessary. -/
theorem prepares_best (ha : A.PosSemidef) : Produces (twinned 2 (best A)) A :=
  prepares_of_bound ha (best_range ha).2 (bound_best ha)

end Matrix.FullDimension.Qubit
