/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors, QICLean contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.Matrix
public import QICLean.Analysis.Norm.MatrixKroneckerContraction
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# The operator norm of a principal submatrix

Restricting the rows and columns of a complex matrix along the same injective
index map is contractive for the Hilbert-space operator norm. The result is
independent of Jordan forms, positivity and spectral assumptions. Empty row
and column index spaces are included.

Also includes the merged declarations for: Minimum gain of rectangular Kronecker products.
-/

@[expose] public section

section PrincipalSubmatrixNormSection

open scoped Matrix.Norms.L2Operator

namespace Matrix

/-- Restriction to an injectively indexed principal submatrix is contractive. -/
theorem l2_opNorm_principal_submatrix_le {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix n n ℂ) (e : m → n) (he : Function.Injective e) :
    ‖A.submatrix e e‖ ≤ ‖A‖ := by
  let V : Matrix n m ℂ := (1 : Matrix n n ℂ).submatrix id e
  have hV : Vᴴ * V = 1 := by
    calc
      Vᴴ * V = V.submatrix e id := by
        simpa [V, conjTranspose_submatrix] using one_submatrix_mul e (Equiv.refl n) V
      _ = 1 := by simpa [V, submatrix_submatrix] using submatrix_one (α := ℂ) e he
  have hn : ‖V‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hV
  have hcompress : Vᴴ * A * V = A.submatrix e e := by
    calc
      Vᴴ * A * V = A.submatrix e id * V := by
        congr 1
        simpa [V, conjTranspose_submatrix] using one_submatrix_mul e (Equiv.refl n) A
      _ = A.submatrix e e := by
        simpa [V, submatrix_submatrix] using
          mul_submatrix_one (Equiv.refl n) e (A.submatrix e id)
  rw [← hcompress]
  calc
    ‖Vᴴ * A * V‖ ≤ ‖Vᴴ‖ * ‖A‖ * ‖V‖ :=
      (l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by rw [l2_opNorm_conjTranspose]; gcongr
    _ = ‖A‖ := by ring

end Matrix

end PrincipalSubmatrixNormSection

section MinimumGainSection

open scoped Kronecker Matrix.Norms.L2Operator

namespace Matrix

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq n] [DecidableEq q]

/-- The infimum of the output norms over the unit input sphere. For an empty
input index type, the infimum of the empty set is zero by convention. -/
noncomputable def l2MinGain (A : Matrix m n ℂ) : ℝ :=
  sInf ((fun x : EuclideanSpace ℂ n ↦ ‖toEuclideanLin A x‖) '' Metric.sphere 0 1)

/-- In nonzero input dimension the minimum gain is attained. -/
theorem exists_unit_toEuclideanLin_norm_eq_l2MinGain [Nonempty n] (A : Matrix m n ℂ) :
    ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ ‖toEuclideanLin A x‖ = l2MinGain A := by
  let T := toEuclideanLin.trans LinearMap.toContinuousLinearMap A
  have hs : (Metric.sphere (0 : EuclideanSpace ℂ n) 1).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact ⟨EuclideanSpace.single i 1, by simp⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hs
    (T.continuous.norm.continuousOn)
  refine ⟨x, by simpa only [Metric.mem_sphere, dist_zero_right] using hx, ?_⟩
  have hleast : IsLeast ((fun y : EuclideanSpace ℂ n ↦ ‖toEuclideanLin A y‖) ''
      Metric.sphere 0 1) ‖toEuclideanLin A x‖ := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmin hy
  exact hleast.csInf_eq.symm

/-- On a unit vector, the output norm is at least the minimum gain. -/
theorem l2MinGain_le_norm_toEuclideanLin_of_unit (A : Matrix m n ℂ)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) : l2MinGain A ≤ ‖toEuclideanLin A x‖ := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨y, -, rfl⟩; exact norm_nonneg _⟩
  · exact ⟨x, by simpa only [Metric.mem_sphere, dist_zero_right] using hx, rfl⟩

/-- The minimum gain is nonnegative, regardless of the output dimension. -/
theorem l2MinGain_nonneg [Nonempty n] (A : Matrix m n ℂ) : 0 ≤ l2MinGain A := by
  obtain ⟨x, -, hx⟩ := exists_unit_toEuclideanLin_norm_eq_l2MinGain A
  rw [← hx]
  exact norm_nonneg _

/-- The minimum gain is a lower Lipschitz bound on the action on all vectors. -/
theorem l2MinGain_mul_norm_le (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    l2MinGain A * ‖x‖ ≤ ‖toEuclideanLin A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h := l2MinGain_le_norm_toEuclideanLin_of_unit A (norm_smul_inv_norm (𝕜 := ℂ) hx)
  simp only [map_smul, norm_smul, norm_inv, RCLike.norm_coe_norm, ← div_eq_inv_mul] at h
  exact (le_div_iff₀ (norm_pos_iff.mpr hx)).mp h

/-- By convention the minimum gain of a matrix with zero input dimension
is zero: its unit sphere is empty. -/
theorem l2MinGain_of_isEmpty [IsEmpty n] (A : Matrix m n ℂ) : l2MinGain A = 0 := by
  have he : Metric.sphere (0 : EuclideanSpace ℂ n) 1 = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hzero : x = 0 := Subsingleton.elim _ _
    simp [hzero] at hx
  simp [l2MinGain, he]

/-- A lower bound on the action on all unit vectors bounds the minimum gain. -/
theorem le_l2MinGain_of_unit [Nonempty n] (A : Matrix m n ℂ) {a : ℝ}
    (h : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → a ≤ ‖toEuclideanLin A x‖) :
    a ≤ l2MinGain A := by
  obtain ⟨x, hx, he⟩ := exists_unit_toEuclideanLin_norm_eq_l2MinGain A
  exact (h x hx).trans_eq he

/-- Positive minimum gain is equivalent to injectivity of the matrix
as a linear map, not to invertibility of a square matrix. -/
theorem l2MinGain_pos_iff_injective [Nonempty n] (A : Matrix m n ℂ) :
    0 < l2MinGain A ↔ Function.Injective (toEuclideanLin A) := by
  constructor
  · intro hg
    apply (injective_iff_map_eq_zero (toEuclideanLin A)).mpr
    intro x hx
    by_contra hne
    have h := l2MinGain_mul_norm_le A x
    rw [hx, norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos hg (norm_pos_iff.mpr hne))
  · intro h
    obtain ⟨x, hx, he⟩ := exists_unit_toEuclideanLin_norm_eq_l2MinGain A
    rw [← he, norm_pos_iff]
    intro hzero
    have : x = 0 := h (hzero.trans (map_zero _).symm)
    simp [this] at hx

/-- Perturbing a matrix changes its minimum gain by at most the operator
norm of the perturbation, including near rank-deficient matrices. -/
theorem abs_l2MinGain_sub_le (A B : Matrix m n ℂ) :
    |l2MinGain A - l2MinGain B| ≤ ‖A - B‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [l2MinGain_of_isEmpty A, l2MinGain_of_isEmpty B, sub_zero, abs_zero]
    exact norm_nonneg _
  have bound (C D : Matrix m n ℂ) : l2MinGain C ≤ ‖C - D‖ + l2MinGain D := by
    obtain ⟨x, hx, hDx⟩ := exists_unit_toEuclideanLin_norm_eq_l2MinGain D
    have hsplit : toEuclideanLin C x = toEuclideanLin (C - D) x + toEuclideanLin D x := by
      rw [← LinearMap.add_apply, ← map_add, sub_add_cancel]
    calc
      l2MinGain C ≤ ‖toEuclideanLin C x‖ := l2MinGain_le_norm_toEuclideanLin_of_unit C hx
      _ ≤ ‖toEuclideanLin (C - D) x‖ + ‖toEuclideanLin D x‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      _ ≤ ‖C - D‖ + l2MinGain D := by
        rw [hDx]
        exact add_le_add
          (by simpa only [hx, mul_one] using norm_toEuclideanLin_apply_le (C - D) x) le_rfl
  apply abs_le.mpr
  have h₁ := bound A B
  have h₂ := bound B A
  rw [norm_sub_rev] at h₂
  exact ⟨by linarith, by linarith⟩

omit [DecidableEq n] [DecidableEq q] in
/-- Sum the squared norms of slices over the second index. -/
theorem norm_sq_eq_sum_snd_slices {i j : Type*} [Fintype i] [Fintype j]
    (x : EuclideanSpace ℂ (i × j)) :
    ‖x‖ ^ 2 = ∑ t : j, ‖(WithLp.toLp 2 (fun s : i ↦ x (s, t)) :
      EuclideanSpace ℂ i)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_prod_type_right _

omit [DecidableEq n] [DecidableEq q] in
/-- Sum the squared norms of slices over the first index. -/
theorem norm_sq_eq_sum_fst_slices {i j : Type*} [Fintype i] [Fintype j]
    (x : EuclideanSpace ℂ (i × j)) :
    ‖x‖ ^ 2 = ∑ s : i, ‖(WithLp.toLp 2 (fun t : j ↦ x (s, t)) :
      EuclideanSpace ℂ j)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_prod_type _

/-- Tensoring by an identity on the right preserves any nonnegative lower
bound on the action, on arbitrary (possibly non-product) vectors. -/
theorem mul_norm_le_toEuclideanLin_kronecker_one (A : Matrix m n ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ x : EuclideanSpace ℂ n, a * ‖x‖ ≤ ‖toEuclideanLin A x‖)
    (z : EuclideanSpace ℂ (n × q)) :
    a * ‖z‖ ≤ ‖toEuclideanLin (A ⊗ₖ (1 : Matrix q q ℂ)) z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, norm_sq_eq_sum_snd_slices z, norm_sq_eq_sum_snd_slices
    (toEuclideanLin _ z), Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 (fun s ↦ z (s, t))
  have hs : (WithLp.toLp 2 (fun i : m ↦ toEuclideanLin (A ⊗ₖ (1 : Matrix q q ℂ)) z (i, t)) :
      EuclideanSpace ℂ m) = toEuclideanLin A x := by
    ext i
    simp [x, toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]
  rw [hs, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ha (norm_nonneg _)) (hA x) 2

/-- Tensoring by an identity on the left preserves any nonnegative lower
bound on the action, on arbitrary (possibly non-product) vectors. -/
theorem mul_norm_le_toEuclideanLin_one_kronecker (B : Matrix p q ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hB : ∀ y : EuclideanSpace ℂ q, b * ‖y‖ ≤ ‖toEuclideanLin B y‖)
    (z : EuclideanSpace ℂ (n × q)) :
    b * ‖z‖ ≤ ‖toEuclideanLin ((1 : Matrix n n ℂ) ⊗ₖ B) z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, norm_sq_eq_sum_fst_slices z, norm_sq_eq_sum_fst_slices
    (toEuclideanLin _ z), Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  let y : EuclideanSpace ℂ q := WithLp.toLp 2 (fun t ↦ z (s, t))
  have hs : (WithLp.toLp 2 (fun j : p ↦ toEuclideanLin ((1 : Matrix n n ℂ) ⊗ₖ B) z (s, j)) :
      EuclideanSpace ℂ p) = toEuclideanLin B y := by
    ext j
    simp [y, toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]
  rw [hs, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hb (norm_nonneg _)) (hB y) 2

/-- Lower bounds on both factor maps multiply to give a lower bound on the
Kronecker product acting on arbitrary vectors. -/
theorem mul_norm_le_toEuclideanLin_kronecker (A : Matrix m n ℂ) (B : Matrix p q ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ x : EuclideanSpace ℂ n, a * ‖x‖ ≤ ‖toEuclideanLin A x‖)
    (hB : ∀ y : EuclideanSpace ℂ q, b * ‖y‖ ≤ ‖toEuclideanLin B y‖)
    (z : EuclideanSpace ℂ (n × q)) :
    (a * b) * ‖z‖ ≤ ‖toEuclideanLin (A ⊗ₖ B) z‖ := by
  classical
  have hf : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix p p ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hf, toEuclideanLin_mul_apply, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_norm_le_toEuclideanLin_one_kronecker B hb hB z) ha).trans
    (mul_norm_le_toEuclideanLin_kronecker_one A ha hA _)

/-- The minimum gain of a Kronecker product is the product of the minimum
gains of its factors. This includes singular matrices and empty outputs. -/
private theorem l2MinGain_kronecker_of_nonempty [Nonempty n] [Nonempty q]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    l2MinGain (A ⊗ₖ B) = l2MinGain A * l2MinGain B := by
  apply le_antisymm
  · obtain ⟨x, hx, hAx⟩ := exists_unit_toEuclideanLin_norm_eq_l2MinGain A
    obtain ⟨y, hy, hBy⟩ := exists_unit_toEuclideanLin_norm_eq_l2MinGain B
    have hxy : ‖EuclideanSpace.vecKron x y‖ = 1 := by
      rw [EuclideanSpace.norm_vecKron, hx, hy, mul_one]
    have h := l2MinGain_le_norm_toEuclideanLin_of_unit (A ⊗ₖ B) hxy
    rwa [toEuclideanLin_kronecker_vecKron, EuclideanSpace.norm_vecKron, hAx, hBy] at h
  · apply le_l2MinGain_of_unit
    intro z hz
    simpa only [hz, mul_one] using mul_norm_le_toEuclideanLin_kronecker A B
      (l2MinGain_nonneg A) (l2MinGain_nonneg B) (l2MinGain_mul_norm_le A)
      (l2MinGain_mul_norm_le B) z

/-- The minimum gain is multiplicative for rectangular Kronecker products,
including empty input dimensions with the zero convention. -/
theorem l2MinGain_kronecker (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    l2MinGain (A ⊗ₖ B) = l2MinGain A * l2MinGain B := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [l2MinGain_of_isEmpty (A ⊗ₖ B), l2MinGain_of_isEmpty A, zero_mul]
  rcases isEmpty_or_nonempty q with hq | hq
  · rw [l2MinGain_of_isEmpty (A ⊗ₖ B), l2MinGain_of_isEmpty B, mul_zero]
  exact l2MinGain_kronecker_of_nonempty A B

/-- The identity on a nonzero input space has minimum gain one. -/
theorem l2MinGain_one [Nonempty n] : l2MinGain (1 : Matrix n n ℂ) = 1 := by
  obtain ⟨x, hx, he⟩ := exists_unit_toEuclideanLin_norm_eq_l2MinGain (1 : Matrix n n ℂ)
  rwa [toEuclideanLin_one_apply, hx, eq_comm] at he

/-- Adding a nonzero identity reference on the right leaves the minimum
gain unchanged, even if the original matrix has a kernel. -/
theorem l2MinGain_kronecker_one [Nonempty q] (A : Matrix m n ℂ) :
    l2MinGain (A ⊗ₖ (1 : Matrix q q ℂ)) = l2MinGain A := by
  rw [l2MinGain_kronecker, l2MinGain_one, mul_one]

/-- Adding a nonzero identity reference on the left leaves the minimum
gain unchanged. -/
theorem l2MinGain_one_kronecker [Nonempty q] (A : Matrix m n ℂ) :
    l2MinGain ((1 : Matrix q q ℂ) ⊗ₖ A) = l2MinGain A := by
  rw [l2MinGain_kronecker, l2MinGain_one, one_mul]

/-- Product unit vectors that attain both factor minima also attain the
minimum gain of the Kronecker product. -/
theorem exists_product_unit_attains_l2MinGain_kronecker [Nonempty n] [Nonempty q]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    ∃ (x : EuclideanSpace ℂ n) (y : EuclideanSpace ℂ q), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ‖toEuclideanLin A x‖ = l2MinGain A ∧ ‖toEuclideanLin B y‖ = l2MinGain B ∧
      ‖toEuclideanLin (A ⊗ₖ B) (EuclideanSpace.vecKron x y)‖ = l2MinGain (A ⊗ₖ B) := by
  obtain ⟨x, hx, hAx⟩ := exists_unit_toEuclideanLin_norm_eq_l2MinGain A
  obtain ⟨y, hy, hBy⟩ := exists_unit_toEuclideanLin_norm_eq_l2MinGain B
  refine ⟨x, y, hx, hy, hAx, hBy, ?_⟩
  rw [toEuclideanLin_kronecker_vecKron, EuclideanSpace.norm_vecKron, l2MinGain_kronecker,
    hAx, hBy]

omit [Fintype m] [Fintype p] in
/-- For nonzero input sizes, the tensor product map is injective exactly
when both factor maps are injective. -/
theorem toEuclideanLin_kronecker_injective_iff [Finite m] [Finite p] [Nonempty n] [Nonempty q]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    Function.Injective (toEuclideanLin (A ⊗ₖ B)) ↔
      Function.Injective (toEuclideanLin A) ∧ Function.Injective (toEuclideanLin B) := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite p
  rw [← l2MinGain_pos_iff_injective, ← l2MinGain_pos_iff_injective,
    ← l2MinGain_pos_iff_injective, l2MinGain_kronecker]
  constructor
  · intro h
    rcases mul_pos_iff.mp h with hpos | hneg
    · exact hpos
    · exact False.elim ((not_lt_of_ge (l2MinGain_nonneg A)) hneg.1)
  · exact fun h ↦ mul_pos h.1 h.2

end Matrix

end MinimumGainSection
