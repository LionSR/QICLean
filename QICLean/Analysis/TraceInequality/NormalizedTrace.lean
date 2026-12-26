/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
import QICLean.Analysis.FunctionalCalculus.SqrtHolder
import QICLean.Analysis.TraceInequality.TraceMulBound
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The normalized trace of a matrix

The normalized trace `τ(M) = Re Tr M / Tr 1` as a real number, with its monotonicity, its bounds by
the operator norm, and its behaviour under conjugations `M ↦ C M Cᴴ`.

## Main definitions

* `Matrix.normTr`: the normalized trace, as a real number.

## Main results

* `Matrix.abs_normTr_mul_le`, `Matrix.abs_normTr_conj_le`: `|τ(G M)| ≤ τ(G) ‖M‖` for `G ≥ 0`, and
  `|τ(C M Cᴴ)| ≤ ‖M‖ τ(C Cᴴ)`.
* `Matrix.normTr_conj_le`: `τ(C G Cᴴ) ≤ ‖C‖² τ(G)` for `G ≥ 0`.
* `Matrix.norm_le_of_abs_le`: a matrix between `-c` and `c` has norm at most `c`.
* `Matrix.norm_conj_sub_conj_le`: the change of `U G Uᴴ` when `U` and `G` change.
* `Matrix.inv_sq_smul_le_conj`: `u⁻² G ≤ W G Wᴴ` when `W` commutes with `G ≥ 0`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The normalized trace `Re Tr M / Tr 1`. -/
noncomputable def normTr (M : Matrix n n ℂ) : ℝ := M.trace.re / Fintype.card n

theorem normTr_add (M N : Matrix n n ℂ) : normTr (M + N) = normTr M + normTr N := by
  simp [normTr, add_div]

theorem normTr_sub (M N : Matrix n n ℂ) : normTr (M - N) = normTr M - normTr N := by
  simp [normTr, sub_div]

theorem normTr_smul (c : ℝ) (M : Matrix n n ℂ) : normTr (c • M) = c * normTr M := by
  simp [normTr, trace_smul, mul_div_assoc]

theorem normTr_mul_comm (M N : Matrix n n ℂ) : normTr (M * N) = normTr (N * M) := by
  rw [normTr, trace_mul_comm, normTr]

theorem normTr_nonneg {M : Matrix n n ℂ} (hM : 0 ≤ M) : 0 ≤ normTr M :=
  div_nonneg (Complex.le_def.1 (nonneg_iff_posSemidef.1 hM).trace_nonneg).1 (Nat.cast_nonneg _)

theorem normTr_mono {M N : Matrix n n ℂ} (h : M ≤ N) : normTr M ≤ normTr N := by
  rw [← sub_nonneg, ← normTr_sub]
  exact normTr_nonneg (sub_nonneg.2 h)

variable [DecidableEq n]

theorem normTr_one [Nonempty n] : normTr (1 : Matrix n n ℂ) = 1 := by
  simp [normTr, trace_one]

/-- `|τ(G M)| ≤ τ(G) ‖M‖` for `G ≥ 0`. -/
theorem abs_normTr_mul_le {G : Matrix n n ℂ} (hG : 0 ≤ G) (M : Matrix n n ℂ) :
    |normTr (G * M)| ≤ normTr G * ‖M‖ := by
  rw [normTr, normTr, abs_div, Nat.abs_cast, div_mul_eq_mul_div]
  gcongr
  exact (Complex.abs_re_le_norm _).trans ((nonneg_iff_posSemidef.1 hG).norm_trace_mul_le M)

theorem abs_normTr_le [Nonempty n] (M : Matrix n n ℂ) : |normTr M| ≤ ‖M‖ := by
  simpa [normTr_one] using abs_normTr_mul_le (G := (1 : Matrix n n ℂ)) zero_le_one M

/-- `|τ(C M Cᴴ)| ≤ ‖M‖ τ(C Cᴴ)`. -/
theorem abs_normTr_conj_le (C M : Matrix n n ℂ) :
    |normTr (C * M * Cᴴ)| ≤ ‖M‖ * normTr (C * Cᴴ) := by
  rw [mul_assoc, normTr_mul_comm, mul_assoc, normTr_mul_comm M, normTr_mul_comm C, mul_comm ‖M‖]
  exact abs_normTr_mul_le (star_mul_self_nonneg C) M

/-- `τ(C G Cᴴ) ≤ ‖C‖² τ(G)` for `G ≥ 0`. -/
theorem normTr_conj_le (C : Matrix n n ℂ) {G : Matrix n n ℂ} (hG : 0 ≤ G) :
    normTr (C * G * Cᴴ) ≤ ‖C‖ ^ 2 * normTr G := by
  rw [mul_assoc, normTr_mul_comm, mul_assoc, mul_comm]
  refine (le_abs_self _).trans ((abs_normTr_mul_le hG _).trans_eq ?_)
  rw [← star_eq_conjTranspose, CStarRing.norm_star_mul_self, sq]

theorem normTr_conj_le' (C : Matrix n n ℂ) {G : Matrix n n ℂ} (hG : 0 ≤ G) :
    normTr (Cᴴ * G * C) ≤ ‖C‖ ^ 2 * normTr G := by
  simpa [l2_opNorm_conjTranspose] using normTr_conj_le Cᴴ hG

/-- A Hermitian matrix is at least `-‖M‖`. -/
theorem IsHermitian.neg_norm_smul_one_le {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    -(‖M‖ • (1 : Matrix n n ℂ)) ≤ M := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact hM.isSelfAdjoint.neg_algebraMap_norm_le_self

/-- A Hermitian matrix between `-c` and `c` has norm at most `c`. -/
theorem norm_le_of_abs_le {M : Matrix n n ℂ} {c : ℝ}
    (hc : 0 ≤ c) (h1 : M ≤ c • (1 : Matrix n n ℂ)) (h2 : -(c • (1 : Matrix n n ℂ)) ≤ M) :
    ‖M‖ ≤ c :=
  CFC.norm_le_of_neg_algebraMap_le_of_le_algebraMap hc
    (by simpa [Algebra.algebraMap_eq_smul_one] using h2)
    (by simpa [Algebra.algebraMap_eq_smul_one] using h1)

/-- Replacing `U` by `W` and `G` by `G'` in `U G Uᴴ`. -/
theorem norm_conj_sub_conj_le {U W G G' : Matrix n n ℂ} {u ε : ℝ}
    (hU : ‖U‖ ≤ u) (hW : ‖W‖ ≤ u) (hUW : ‖U - W‖ ≤ ε) :
    ‖U * G * Uᴴ - W * G' * Wᴴ‖ ≤ 2 * u * ε * ‖G‖ + u ^ 2 * ‖G - G'‖ := by
  have h : U * G * Uᴴ - W * G' * Wᴴ =
      (U - W) * G * Uᴴ + W * G * (U - W)ᴴ + W * (G - G') * Wᴴ := by
    rw [conjTranspose_sub]
    noncomm_ring
  have hu : 0 ≤ u := (norm_nonneg _).trans hU
  have hε : 0 ≤ ε := (norm_nonneg _).trans hUW
  have hm (A M C : Matrix n n ℂ) : ‖A * M * C‖ ≤ ‖A‖ * ‖M‖ * ‖C‖ :=
    (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
  rw [h]
  calc _ ≤ ‖U - W‖ * ‖G‖ * ‖Uᴴ‖ + ‖W‖ * ‖G‖ * ‖(U - W)ᴴ‖ + ‖W‖ * ‖G - G'‖ * ‖Wᴴ‖ :=
        (norm_add₃_le).trans (add_le_add (add_le_add (hm _ _ _) (hm _ _ _)) (hm _ _ _))
    _ ≤ ε * ‖G‖ * u + u * ‖G‖ * ε + u * ‖G - G'‖ * u := by
        simp only [l2_opNorm_conjTranspose]
        gcongr
    _ = _ := by ring

/-- A matrix `W` with a right inverse of norm at most `u` that commutes with `G ≥ 0` satisfies
`u⁻² G ≤ W G Wᴴ`. -/
theorem inv_sq_smul_le_conj {W W' G : Matrix n n ℂ} {u : ℝ} (hG : 0 ≤ G) (hWG : Commute W G)
    (hWW : W * W' = 1) (hW' : ‖W'‖ ≤ u) (hu : 0 < u) : (u ^ 2)⁻¹ • G ≤ W * G * Wᴴ := by
  have hWG' : Commute Wᴴ G := by
    have h := hWG.star_star
    rwa [star_eq_conjTranspose, star_eq_conjTranspose,
      (nonneg_iff_posSemidef.1 hG).isHermitian.eq] at h
  have hWlow : (u ^ 2)⁻¹ • (1 : Matrix n n ℂ) ≤ W * Wᴴ := by
    have h3 : W' * W'ᴴ ≤ u ^ 2 • (1 : Matrix n n ℂ) := by
      have h := (isHermitian_mul_conjTranspose_self W').isSelfAdjoint.le_algebraMap_norm_self
      rw [Algebra.algebraMap_eq_smul_one] at h
      refine h.trans ?_
      refine smul_le_smul_of_nonneg_right ?_ zero_le_one
      rw [← star_eq_conjTranspose, CStarRing.norm_self_mul_star, ← sq]
      gcongr
    have h4 := star_right_conjugate_le_conjugate h3 W
    rw [star_eq_conjTranspose, show W * (W' * W'ᴴ) * Wᴴ = (W * W') * (W * W')ᴴ by
      rw [conjTranspose_mul]; simp only [mul_assoc], hWW, conjTranspose_one, mul_one,
      mul_smul_comm, mul_one, smul_mul_assoc] at h4
    have h5 := smul_le_smul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (u ^ 2)⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h5
  have h3 : Commute (W * Wᴴ - (u ^ 2)⁻¹ • 1) G :=
    (hWG.mul_left hWG').sub_left ((Commute.one_left G).smul_left _)
  have h4 := h3.mul_nonneg (sub_nonneg.2 hWlow) hG
  rw [sub_mul, smul_mul_assoc, one_mul, mul_assoc, hWG'.eq, ← mul_assoc] at h4
  exact sub_nonneg.1 h4

end Matrix
