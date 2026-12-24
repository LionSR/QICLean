/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Star.StarProjection

/-!
# Norm and order bounds with an orthogonal projection

A Hermitian matrix `W` with `W P = 0` for an orthogonal projection `P` is bounded in the Loewner
order by `‖W‖ (1 - P)`. If the compression of `O† O` to a projection is close to a multiple of
that projection, then the norm of `O` on the projection is controlled by its norm on any nonzero
smaller projection.

## Main results

* `Matrix.IsHermitian.le_smul_one_sub_of_mul_eq_zero` — `W ≤ w (1 - P)` for `‖W‖ ≤ w`.
* `Matrix.norm_mul_projection_sq_le_of_compression` — the comparison of `‖O P‖` and `‖O P₀‖`.
* `Matrix.IsHermitian.norm_compression_sub_compression_le` — the difference of the compressions to
  the complements of two nested projections.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Corollary `cor:local_tqo` and
  Proposition `prop:relative_bound`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Hermitian matrix that annihilates an orthogonal projection `P` is at most its norm times the
complement of `P`. -/
theorem IsHermitian.le_smul_one_sub_of_mul_eq_zero {W P : Matrix n n ℂ} (hW : W.IsHermitian)
    (hP : IsStarProjection P) (hWP : W * P = 0) {w : ℝ} (hw : ‖W‖ ≤ w) :
    W ≤ (w : ℂ) • (1 - P) := by
  have hQ := hP.one_sub
  have hPW : P * W = 0 := by
    simpa [star_mul, hP.isSelfAdjoint.star_eq, hW.isSelfAdjoint.star_eq] using
      congrArg star hWP
  have h1 : W ≤ (w : ℂ) • (1 : Matrix n n ℂ) := by
    refine (IsSelfAdjoint.le_algebraMap_norm_self W hW.isSelfAdjoint).trans ?_
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, ← sub_smul,
      ← Complex.ofReal_sub]
    exact PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hw))
  have h2 := hQ.isSelfAdjoint.conjugate_le_conjugate h1
  rwa [Matrix.sub_mul, hPW, Matrix.one_mul, sub_zero, Matrix.mul_sub, hWP, Matrix.mul_one,
    sub_zero, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    hQ.isIdempotentElem.eq] at h2

/-- **The norm on a projection from the norm on a smaller one.** Let `P₀ ≠ 0` be a projection below
the projection `P`, and let the compression of `O† O` to `P` be within `ε` of the multiple `c P`.
Then `‖O P‖² ≤ ‖O P₀‖² + 2 ε`. Michalakis and Zwolak, arXiv:1109.1588,
Corollary `cor:local_tqo`. -/
theorem norm_mul_projection_sq_le_of_compression {O P P₀ : Matrix n n ℂ}
    (hP : IsStarProjection P) (hP₀ : IsStarProjection P₀) (h0 : P₀ ≠ 0) (hle : P₀ * P = P₀)
    {c : ℂ} {ε : ℝ} (h : ‖P * (Oᴴ * O) * P - c • P‖ ≤ ε) :
    ‖O * P‖ ^ 2 ≤ ‖O * P₀‖ ^ 2 + 2 * ε := by
  have hle' : P * P₀ = P₀ := by
    simpa [star_mul, hP.isSelfAdjoint.star_eq, hP₀.isSelfAdjoint.star_eq] using
      congrArg star hle
  have hsq {Q : Matrix n n ℂ} (hQ : IsStarProjection Q) : ‖O * Q‖ ^ 2 = ‖Q * (Oᴴ * O) * Q‖ := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_mul,
      show Qᴴ = Q from hQ.isSelfAdjoint.star_eq]
    simp only [Matrix.mul_assoc]
  have hN : ‖P₀‖ = 1 := by
    have h1 := CStarRing.norm_star_mul_self (x := P₀)
    rw [hP₀.isSelfAdjoint.star_eq, hP₀.isIdempotentElem.eq] at h1
    have h2 : ‖P₀‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    exact mul_right_cancel₀ h2 (by rw [← h1, one_mul])
  have hP₀c : ‖P₀ * (Oᴴ * O) * P₀ - c • P₀‖ ≤ ε := by
    have h1 : P₀ * (Oᴴ * O) * P₀ - c • P₀ = P₀ * (P * (Oᴴ * O) * P - c • P) * P₀ := by
      calc P₀ * (Oᴴ * O) * P₀ - c • P₀
          = (P₀ * P) * (Oᴴ * O) * (P * P₀) - c • (P₀ * P * P₀) := by
            rw [hle, hle', hP₀.isIdempotentElem.eq]
        _ = _ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
            Matrix.mul_smul, Matrix.smul_mul]
    rw [h1]
    calc _ ≤ ‖P₀‖ * ‖P * (Oᴴ * O) * P - c • P‖ * ‖P₀‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ ε := by rwa [hN, one_mul, mul_one]
  have hc : ‖c‖ ≤ ‖O * P₀‖ ^ 2 + ε := by
    have h1 := norm_sub_norm_le (c • P₀) (P₀ * (Oᴴ * O) * P₀)
    rw [norm_sub_rev, norm_smul, hN, mul_one, ← hsq hP₀] at h1
    linarith
  have h3 := norm_sub_norm_le (P * (Oᴴ * O) * P) (c • P)
  rw [norm_smul, ← hsq hP] at h3
  have h4 : ‖c‖ * ‖P‖ ≤ ‖c‖ := mul_le_of_le_one_right (norm_nonneg _) hP.norm_le
  linarith

/-- Multiplication by an orthogonal projection does not increase the norm. -/
theorem norm_mul_projection_le (A : Matrix n n ℂ) {P : Matrix n n ℂ} (hP : IsStarProjection P) :
    ‖A * P‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP.norm_le)

/-- Multiplication by an orthogonal projection does not increase the norm. -/
theorem norm_projection_mul_le (A : Matrix n n ℂ) {P : Matrix n n ℂ} (hP : IsStarProjection P) :
    ‖P * A‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)

/-- For Hermitian `A` and an orthogonal projection `P`, `‖P A‖ = ‖A P‖`. -/
theorem IsHermitian.norm_projection_mul_eq {A P : Matrix n n ℂ} (hA : A.IsHermitian)
    (hP : IsStarProjection P) : ‖P * A‖ = ‖A * P‖ := by
  rw [← norm_star (P * A), star_mul, hA.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq]

/-- Cutting an orthogonal projection `P` out of a Hermitian matrix `A` costs at most
`2 ‖A P‖`. -/
theorem IsHermitian.norm_sub_compression_le {A P : Matrix n n ℂ} (hA : A.IsHermitian)
    (hP : IsStarProjection P) : ‖A - (1 - P) * A * (1 - P)‖ ≤ 2 * ‖A * P‖ := by
  have h1 : A - (1 - P) * A * (1 - P) = P * A + (1 - P) * (A * P) := by noncomm_ring
  rw [h1, two_mul]
  refine (norm_add_le _ _).trans (add_le_add (hA.norm_projection_mul_eq hP).le ?_)
  exact norm_projection_mul_le _ hP.one_sub

/-- **One step of a telescoping sum of compressions.** For projections `P' ≤ P` and Hermitian
matrices `A` and `A'`, the compressions of `A'` to `1 - P'` and of `A` to `1 - P` differ by at most
`‖A' - A‖ + 2 ‖A P‖`. -/
theorem IsHermitian.norm_compression_sub_compression_le {A P P' : Matrix n n ℂ}
    (A' : Matrix n n ℂ) (hA : A.IsHermitian) (hP : IsStarProjection P)
    (hP' : IsStarProjection P') (h : P * P' = P') (h' : P' * P = P') :
    ‖(1 - P') * A' * (1 - P') - (1 - P) * A * (1 - P)‖ ≤ ‖A' - A‖ + 2 * ‖A * P‖ := by
  have hE : P - P' = P * (1 - P') := by rw [Matrix.mul_sub, h, Matrix.mul_one]
  have hE' : P - P' = (1 - P') * P := by rw [Matrix.sub_mul, h', Matrix.one_mul]
  have h1 : (1 - P') * A' * (1 - P') - (1 - P) * A * (1 - P) =
      (1 - P') * ((A' - A) * (1 - P')) + ((1 - P') * ((P * A) * (1 - P')) +
        (1 - P) * ((A * P) * (1 - P'))) := by
    rw [show (1 - P') * ((P * A) * (1 - P')) = (P - P') * A * (1 - P') by
        rw [hE']; simp only [Matrix.mul_assoc],
      show (1 - P) * ((A * P) * (1 - P')) = (1 - P) * A * (P - P') by
        rw [hE]; simp only [Matrix.mul_assoc]]
    noncomm_ring
  rw [h1, two_mul]
  have hb (B : Matrix n n ℂ) {R : Matrix n n ℂ} (hR : IsStarProjection R) :
      ‖R * (B * (1 - P'))‖ ≤ ‖B‖ :=
    (norm_projection_mul_le _ hR).trans (norm_mul_projection_le _ hP'.one_sub)
  refine (norm_add_le _ _).trans (add_le_add (hb _ hP'.one_sub)
    ((norm_add_le _ _).trans (add_le_add ?_ (hb _ hP.one_sub))))
  exact (hb _ hP'.one_sub).trans (hA.norm_projection_mul_eq hP).le

end Matrix
