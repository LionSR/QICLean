/-
Copyright (c) 2026 Sirui Lu and QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.CStarAlgebra.Classes
public import QICLean.Analysis.Norm.SchattenNorm
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Hölder's bound and low-rank truncation for the rectangular trace norm

For a finite rectangular complex matrix `M`, `Matrix.traceNorm M` is the sum of its
singular values, and the Hilbert--Schmidt norm is Mathlib's Frobenius norm `‖M‖` (under
`open scoped Matrix.Norms.Frobenius`). This file proves two dimension-free estimates:

* the Hölder bound `‖A Bᵀ‖₁ ≤ ‖A‖₂ ‖B‖₂`, for matrices of arbitrary and different shapes;
* if `s₀ ≥ s₁ ≥ ⋯` are the singular values, then projecting onto the first `k` right singular
  directions leaves a squared Hilbert--Schmidt error `∑_{j ≥ k} s_j² ≤ ‖M‖₁² / (k + 1)`.

The right singular basis is the decreasing eigenvector basis of `Mᴴ M`, so the singular values
are the lengths of its images under `M`.

## Main definitions

* `Matrix.rightSingularBasis`: the right singular basis of a rectangular matrix.
* `Matrix.orthonormalProjector`: the orthogonal projector onto the span of an orthonormal family.

## Main statements

* `Matrix.traceNorm_mul_transpose_le`: `‖A Bᵀ‖₁ ≤ ‖A‖₂ ‖B‖₂`.
* `Matrix.exists_orthonormal_truncation`: a rank-at-most-`k` right projection with squared
  Hilbert--Schmidt error at most `‖M‖₁² / (k + 1)`.

## References

* *Polynomial PEPS approximation of gapped square-grid ground states*, Lemma 6.2
  `lem:group-tensor`, proof: equation `eq:group-nuclear`, `05-frames.tex:157–164`, and the
  singular-value tail estimate, `05-frames.tex:166–174`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix.Norms.Frobenius
open Module

noncomputable section

namespace Matrix

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- The squared Frobenius (Hilbert--Schmidt) norm is the sum of the squared moduli of the
entries. -/
theorem frobenius_norm_sq_eq_sum (M : Matrix α β ℂ) : ‖M‖ ^ 2 = ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
  simp only [frobenius_norm_def, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

/-- Reindexing rows and columns by equivalences does not change the Frobenius norm. -/
theorem frobenius_norm_submatrix_equiv {α' β' : Type*} [Fintype α'] [Fintype β']
    (M : Matrix α β ℂ) (e₁ : α' ≃ α) (e₂ : β' ≃ β) : ‖M.submatrix e₁ e₂‖ = ‖M‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, ← e₁.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact e₂.sum_comp fun b ↦ ‖M (e₁ a) b‖ ^ 2

section Euclidean

variable [DecidableEq β]

omit [Fintype α] in
/-- The image of a Euclidean vector, row by row, is an inner product with the conjugated row. -/
theorem ofLp_toEuclideanLin_apply (X : Matrix α β ℂ) (x : EuclideanSpace ℂ β) (a : α) :
    (toEuclideanLin X x) a =
      ⟪(WithLp.toLp 2 fun b ↦ star (X a b) : EuclideanSpace ℂ β), x⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [toLpLin_apply, mulVec, dotProduct, mul_comm]

/-- The squared image of a Euclidean vector is the sum of its squared inner products with the
conjugated rows. -/
private theorem norm_sq_toEuclideanLin_eq_sum (X : Matrix α β ℂ) (x : EuclideanSpace ℂ β) :
    ‖toEuclideanLin X x‖ ^ 2 =
      ∑ a, ‖⟪x, (WithLp.toLp 2 fun b ↦ star (X a b) : EuclideanSpace ℂ β)⟫_ℂ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ofLp_toEuclideanLin_apply, norm_inner_symm]

/-- Bessel's inequality for the Hilbert--Schmidt norm: the squared images of an orthonormal family
have total size at most the squared Hilbert--Schmidt norm. -/
theorem sum_norm_sq_toEuclideanLin_le {ι : Type*} (s : Finset ι) (X : Matrix α β ℂ)
    {u : ι → EuclideanSpace ℂ β} (hu : Orthonormal ℂ u) :
    ∑ i ∈ s, ‖toEuclideanLin X (u i)‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  simp_rw [norm_sq_toEuclideanLin_eq_sum]
  rw [Finset.sum_comm, frobenius_norm_sq_eq_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  refine (hu.sum_inner_products_le _).trans_eq ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- Parseval's identity for the Hilbert--Schmidt norm in an orthonormal basis. -/
theorem sum_norm_sq_toEuclideanLin_basis {ι : Type*} [Fintype ι] (X : Matrix α β ℂ)
    (w : OrthonormalBasis ι ℂ (EuclideanSpace ℂ β)) :
    ∑ i, ‖toEuclideanLin X (w i)‖ ^ 2 = ‖X‖ ^ 2 := by
  simp_rw [norm_sq_toEuclideanLin_eq_sum]
  rw [Finset.sum_comm, frobenius_norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [w.sum_sq_norm_inner_right, EuclideanSpace.norm_sq_eq]
  simp

/-! ### The right singular basis -/

/-- The right singular basis: the eigenvector basis of `Mᴴ M`, with eigenvalues in decreasing
order. -/
def rightSingularBasis (M : Matrix α β ℂ) :
    OrthonormalBasis (Fin (Fintype.card β)) ℂ (EuclideanSpace ℂ β) :=
  (toEuclideanLin M).isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace

/-- The images of the right singular basis are orthogonal, with squared lengths the
eigenvalues of `Mᴴ M`. -/
theorem inner_toEuclideanLin_rightSingularBasis (M : Matrix α β ℂ)
    (i j : Fin (Fintype.card β)) :
    ⟪toEuclideanLin M (rightSingularBasis M i), toEuclideanLin M (rightSingularBasis M j)⟫_ℂ =
      if i = j then
        (((toEuclideanLin M).isSymmetric_adjoint_comp_self.eigenvalues
          finrank_euclideanSpace j : ℝ) : ℂ)
      else 0 := by
  rw [← LinearMap.adjoint_inner_right]
  have h := (toEuclideanLin M).isSymmetric_adjoint_comp_self.apply_eigenvectorBasis
    finrank_euclideanSpace j
  rw [LinearMap.comp_apply] at h
  rw [rightSingularBasis, h, inner_smul_right, OrthonormalBasis.inner_eq_ite]
  split_ifs <;> simp

theorem norm_sq_toEuclideanLin_rightSingularBasis (M : Matrix α β ℂ)
    (i : Fin (Fintype.card β)) :
    ‖toEuclideanLin M (rightSingularBasis M i)‖ ^ 2 =
      (toEuclideanLin M).isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace i := by
  have h := inner_toEuclideanLin_rightSingularBasis M i i
  simp only [↓reduceIte, inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)

/-- The singular values are the lengths of the images of the right singular basis. -/
theorem singularValues_toEuclideanLin_eq_norm (M : Matrix α β ℂ) (i : Fin (Fintype.card β)) :
    (toEuclideanLin M).singularValues i = ‖toEuclideanLin M (rightSingularBasis M i)‖ := by
  calc
    _ = Real.sqrt ((toEuclideanLin M).isSymmetric_adjoint_comp_self.eigenvalues
        finrank_euclideanSpace i) :=
      LinearMap.singularValues_fin (toEuclideanLin M) finrank_euclideanSpace i
    _ = Real.sqrt (‖toEuclideanLin M (rightSingularBasis M i)‖ ^ 2) :=
      congrArg Real.sqrt (norm_sq_toEuclideanLin_rightSingularBasis M i).symm
    _ = _ := Real.sqrt_sq (norm_nonneg _)

/-- The rectangular trace norm is the sum of the lengths of the images of the right singular
basis. -/
theorem traceNorm_eq_sum_norm (M : Matrix α β ℂ) :
    traceNorm M = ∑ i, ‖toEuclideanLin M (rightSingularBasis M i)‖ := by
  rw [traceNorm_eq_sum_fin]
  exact Finset.sum_congr rfl fun i _ ↦ singularValues_toEuclideanLin_eq_norm M i

/-! ### Hölder's bound -/

/-- Hölder's inequality `‖A Bᵀ‖₁ ≤ ‖A‖₂ ‖B‖₂` for rectangular matrices. No dimension enters.

*Polynomial PEPS approximation of gapped square-grid ground states*, Lemma 6.2
`lem:group-tensor`, equation `eq:group-nuclear`, `05-frames.tex:157–164`. -/
theorem traceNorm_mul_transpose_le (A : Matrix α γ ℂ) (B : Matrix β γ ℂ) :
    traceNorm (A * Bᵀ) ≤ ‖A‖ * ‖B‖ := by
  classical
  set M := A * Bᵀ with hM
  set T := toEuclideanLin M
  set w := rightSingularBasis M
  set t : Fin (Fintype.card β) → ℝ := fun i ↦ ‖T (w i)‖ with ht
  -- normalized images of the singular basis
  set u : Fin (Fintype.card β) → EuclideanSpace ℂ α := fun i ↦ ((t i)⁻¹ : ℂ) • T (w i) with hu
  have hTsplit : ∀ x, T x = toEuclideanLin A (toEuclideanLin Bᵀ x) := by
    intro x
    simp only [T, hM, toLpLin_mul_same, LinearMap.comp_apply]
  have hadj : ∀ y x, ⟪y, toEuclideanLin A x⟫_ℂ = ⟪toEuclideanLin Aᴴ y, x⟫_ℂ := by
    intro y x
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  -- the key pointwise estimate
  have hpt : ∀ i, t i ≤ ‖toEuclideanLin Aᴴ (u i)‖ * ‖toEuclideanLin Bᵀ (w i)‖ := by
    intro i
    rcases eq_or_lt_of_le (norm_nonneg (T (w i))) with h0 | hpos
    · rw [ht]
      dsimp only
      rw [← h0]
      positivity
    have hsq : t i ^ 2 ≤ ‖toEuclideanLin Aᴴ (T (w i))‖ * ‖toEuclideanLin Bᵀ (w i)‖ := by
      have h1 : (t i : ℂ) ^ 2 = ⟪toEuclideanLin Aᴴ (T (w i)), toEuclideanLin Bᵀ (w i)⟫_ℂ := by
        rw [← hadj, ← hTsplit, inner_self_eq_norm_sq_to_K]
        rfl
      have h2 : t i ^ 2 = ‖⟪toEuclideanLin Aᴴ (T (w i)), toEuclideanLin Bᵀ (w i)⟫_ℂ‖ := by
        rw [← h1]
        simp [norm_pow, Complex.norm_real, t]
      rw [h2]
      exact norm_inner_le_norm _ _
    have hu' : toEuclideanLin Aᴴ (u i) = ((t i)⁻¹ : ℂ) • toEuclideanLin Aᴴ (T (w i)) := by
      simp [hu]
    rw [hu', norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have htpos : 0 < t i := hpos
    rw [mul_assoc, le_inv_mul_iff₀ htpos, ← sq]
    exact hsq
  -- orthonormality of the normalized images on the nonzero indices
  set s := Finset.univ.filter fun i : Fin (Fintype.card β) ↦ t i ≠ 0 with hs
  have horth : Orthonormal ℂ fun i : s ↦ u i := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : t i ≠ 0 := (Finset.mem_filter.mp i.property).2
    change ⟪((t i)⁻¹ : ℂ) • T (w i), ((t j)⁻¹ : ℂ) • T (w j)⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, inner_toEuclideanLin_rightSingularBasis]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← norm_sq_toEuclideanLin_rightSingularBasis]
      change (starRingEnd ℂ) ((t i)⁻¹ : ℂ) * (((t i)⁻¹ : ℂ) * ((t i ^ 2 : ℝ) : ℂ)) = 1
      have : (t i : ℂ) ≠ 0 := by exact_mod_cast hi
      simp only [map_inv₀, Complex.conj_ofReal, Complex.ofReal_pow]
      field_simp
    · have hij' : (i : Fin (Fintype.card β)) ≠ j := fun h ↦ hij (Subtype.ext h)
      simp [hij, hij']
  have hsumA : ∑ i, ‖toEuclideanLin Aᴴ (u i)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have hzero : ∀ i ∉ s, ‖toEuclideanLin Aᴴ (u i)‖ ^ 2 = 0 := by
      intro i hi
      have : t i = 0 := by simpa [hs] using hi
      simp [hu, this]
    rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ hzero i hi,
      ← Finset.sum_coe_sort s, ← frobenius_norm_conjTranspose A]
    exact sum_norm_sq_toEuclideanLin_le Finset.univ Aᴴ (u := fun i : s ↦ u i) horth
  have hsumB : ∑ i, ‖toEuclideanLin Bᵀ (w i)‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [sum_norm_sq_toEuclideanLin_basis, frobenius_norm_transpose]
  rw [traceNorm_eq_sum_norm]
  calc ∑ i, t i ≤ ∑ i, ‖toEuclideanLin Aᴴ (u i)‖ * ‖toEuclideanLin Bᵀ (w i)‖ :=
        Finset.sum_le_sum fun i _ ↦ hpt i
    _ ≤ √(∑ i, ‖toEuclideanLin Aᴴ (u i)‖ ^ 2) * √(∑ i, ‖toEuclideanLin Bᵀ (w i)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ ‖A‖ * ‖B‖ := by
        rw [hsumB, Real.sqrt_sq (norm_nonneg B)]
        gcongr
        exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsumA⟩

/-! ### Truncation to the leading right singular directions -/

/-- The singular-value tail estimate: for a decreasing nonnegative sequence `s`,
`(k + 1) ∑_{i ≥ k} sᵢ² ≤ (∑ᵢ sᵢ)²`.

*Polynomial PEPS approximation of gapped square-grid ground states*, proof of Lemma 6.2
`lem:group-tensor`, `05-frames.tex:166–174`. -/
private theorem tail_sq_sum_le (s : ℕ → ℝ) (hs : Antitone s) (h0 : ∀ i, 0 ≤ s i) (n k : ℕ) :
    (k + 1) * ∑ i ∈ Finset.range n, (if k ≤ i then s i ^ 2 else 0) ≤
      (∑ i ∈ Finset.range n, s i) ^ 2 := by
  set C := ∑ i ∈ Finset.range n, s i with hCdef
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ h0 i
  by_cases hkn : n ≤ k
  · have hzero : ∑ i ∈ Finset.range n, (if k ≤ i then s i ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [hzero, mul_zero]
    positivity
  rw [not_le] at hkn
  have h1 : ∑ i ∈ Finset.range n, (if k ≤ i then s i ^ 2 else 0) ≤ s k * C := by
    calc ∑ i ∈ Finset.range n, (if k ≤ i then s i ^ 2 else 0)
        ≤ ∑ i ∈ Finset.range n, s k * s i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with h
          · rw [sq]
            exact mul_le_mul_of_nonneg_right (hs h) (h0 i)
          · exact mul_nonneg (h0 k) (h0 i)
      _ = s k * C := by rw [Finset.mul_sum]
  have h2 : (k + 1) * s k ≤ C := by
    calc ((k : ℝ) + 1) * s k = ∑ _i ∈ Finset.range (k + 1), s k := by simp
      _ ≤ ∑ i ∈ Finset.range (k + 1), s i :=
          Finset.sum_le_sum fun i hi ↦ hs (by rw [Finset.mem_range] at hi; omega)
      _ ≤ C := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (by omega)) fun i _ _ ↦ h0 i
  calc ((k : ℝ) + 1) * ∑ i ∈ Finset.range n, (if k ≤ i then s i ^ 2 else 0)
      ≤ (k + 1) * (s k * C) := by gcongr
    _ = ((k + 1) * s k) * C := by ring
    _ ≤ C * C := by gcongr
    _ = C ^ 2 := by ring

omit [Fintype α] [Fintype γ] in
/-- The orthogonal projector `∑ᵢ fᵢ fᵢ*` onto the span of a finite orthonormal family. -/
def orthonormalProjector {ι : Type*} [Fintype ι] (f : ι → EuclideanSpace ℂ β) :
    Matrix β β ℂ :=
  fun b b' ↦ ∑ i, f i b * star (f i b')

omit [Fintype α] [Fintype γ] in
theorem toEuclideanLin_orthonormalProjector {ι : Type*} [Fintype ι]
    (f : ι → EuclideanSpace ℂ β) (x : EuclideanSpace ℂ β) :
    toEuclideanLin (orthonormalProjector f) x = ∑ i, ⟪f i, x⟫_ℂ • f i := by
  ext b
  simp only [toLpLin_apply, PiLp.toLp_apply, mulVec, dotProduct, orthonormalProjector,
    EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.star_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring

omit [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β] in
/-- The projector onto the span of a finite family is self-adjoint. -/
theorem conjTranspose_orthonormalProjector {ι : Type*} [Fintype ι]
    (f : ι → EuclideanSpace ℂ β) : (orthonormalProjector f)ᴴ = orthonormalProjector f := by
  ext b b'
  simp [orthonormalProjector, conjTranspose_apply, mul_comm]

omit [Fintype α] [Fintype γ] [DecidableEq β] in
/-- The projector onto the span of a finite orthonormal family is idempotent. -/
theorem orthonormalProjector_mul_self {ι : Type*} [Fintype ι]
    {f : ι → EuclideanSpace ℂ β} (hf : Orthonormal ℂ f) :
    orthonormalProjector f * orthonormalProjector f = orthonormalProjector f := by
  classical
  apply (toEuclideanLin (𝕜 := ℂ) (m := β) (n := β)).injective
  rw [toLpLin_mul_same]
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, toEuclideanLin_orthonormalProjector,
    toEuclideanLin_orthonormalProjector]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1 i]
    simp
  · intro j _ hji
    rw [inner_smul_right, orthonormal_iff_ite.mp hf i j]
    simp [Ne.symm hji]
  · simp

omit [Fintype γ] in
/-- Truncation to the leading right singular directions. For every `k`, some orthonormal family
of at most `k` vectors has projector `P` with `(k + 1) ‖M - M P‖₂² ≤ ‖M‖₁²`; when the column
space has dimension at most `k`, the error vanishes. No dimension enters the estimate.

*Polynomial PEPS approximation of gapped square-grid ground states*, proof of Lemma 6.2
`lem:group-tensor`, `05-frames.tex:166–174`. -/
theorem exists_orthonormal_truncation (M : Matrix α β ℂ) (k : ℕ) :
    ∃ r ≤ k, ∃ f : Fin r → EuclideanSpace ℂ β, Orthonormal ℂ f ∧
      (k + 1) * ‖M - M * orthonormalProjector f‖ ^ 2 ≤ traceNorm M ^ 2 ∧
      (Fintype.card β ≤ k → M - M * orthonormalProjector f = 0) := by
  classical
  set n := Fintype.card β
  set w := rightSingularBasis M
  set T := toEuclideanLin M
  let emb : Fin (min k n) → Fin n := Fin.castLE (min_le_right k n)
  set f : Fin (min k n) → EuclideanSpace ℂ β := fun i ↦ w (emb i) with hf
  have hforth : Orthonormal ℂ f := w.orthonormal.comp emb (Fin.castLE_injective _)
  have hproj : ∀ j : Fin n, toEuclideanLin (orthonormalProjector f) (w j) =
      if (j : ℕ) < k then w j else 0 := by
    intro j
    rw [toEuclideanLin_orthonormalProjector]
    simp only [hf, w.inner_eq_ite]
    by_cases hj : (j : ℕ) < k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, Finset.sum_eq_single ⟨j, lt_min hj j.isLt⟩]
      · simp [emb]
      · intro i _ hi
        have : emb i ≠ j := fun h ↦ hi (Fin.ext (by simpa [emb] using congrArg Fin.val h))
        simp [this]
      · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have : emb i ≠ j := by
        intro h
        have h1 := congrArg Fin.val h
        simp only [emb, Fin.val_castLE] at h1
        have := i.isLt
        omega
      simp [this]
  have herr : ‖M - M * orthonormalProjector f‖ ^ 2 =
      ∑ i ∈ Finset.range n, (if k ≤ i then (T.singularValues i) ^ 2 else 0) := by
    rw [← sum_norm_sq_toEuclideanLin_basis _ w, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [singularValues_toEuclideanLin_eq_norm]
    have hsub : toEuclideanLin (M - M * orthonormalProjector f) (w j) =
        T (w j) - T (toEuclideanLin (orthonormalProjector f) (w j)) := by
      simp [T, toLpLin_mul_same]
    rw [hsub, hproj]
    by_cases hj : (j : ℕ) < k
    · simp [hj, Nat.not_le.mpr hj]
    · simp [hj, Nat.le_of_not_lt hj]
      rfl
  refine ⟨min k n, min_le_left k n, f, hforth, ?_, ?_⟩
  · rw [herr, traceNorm_eq_sum_fin, ← Finset.sum_range fun i ↦ T.singularValues i]
    exact tail_sq_sum_le _ (LinearMap.singularValues_antitone _)
      (LinearMap.singularValues_nonneg _) n k
  · intro hnk
    rw [← norm_eq_zero, ← sq_eq_zero_iff, herr]
    exact Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

end Euclidean

end Matrix

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Matrix

/-- The off-diagonal block of a positive block matrix obeys a dimension-free trace bound. -/
theorem traceNorm_le_sqrt_trace_of_fromBlocks_posSemidef
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix m n ℂ} {C : Matrix n n ℂ}
    (h : (fromBlocks A B Bᴴ C).PosSemidef) :
    traceNorm B ≤ Real.sqrt A.trace.re * Real.sqrt C.trace.re := by
  classical
  let M := fromBlocks A B Bᴴ C
  let S : Matrix (m ⊕ n) (m ⊕ n) ℂ := CFC.sqrt M
  have hS : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hM : S * Sᴴ = M := by
    rw [hS]
    exact CFC.sqrt_mul_sqrt_self M h.nonneg
  let L : Matrix m (m ⊕ n) ℂ := S.submatrix Sum.inl id
  let R : Matrix n (m ⊕ n) ℂ := S.submatrix Sum.inr id
  have hL : L * Lᴴ = A := by
    ext i j
    exact congrFun (congrFun hM (Sum.inl i)) (Sum.inl j)
  have hR : R * Rᴴ = C := by
    ext i j
    exact congrFun (congrFun hM (Sum.inr i)) (Sum.inr j)
  have hB : L * Rᴴ = B := by
    ext i j
    exact congrFun (congrFun hM (Sum.inl i)) (Sum.inr j)
  have hl : Real.sqrt A.trace.re = ‖L‖ := by
    rw [← hL, trace_mul_comm, trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hr : Real.sqrt C.trace.re = ‖R‖ := by
    rw [← hR, trace_mul_comm, trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hnorm := traceNorm_mul_transpose_le L (Rᴴ)ᵀ
  rw [Matrix.transpose_transpose, hB, frobenius_norm_transpose,
    frobenius_norm_conjTranspose] at hnorm
  simpa only [hl, hr] using hnorm

end Matrix
