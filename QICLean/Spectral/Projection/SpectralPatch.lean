/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Star.StarProjection
public import QICLean.Init.EmptyIndex
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Counting the eigenvalues of a separated patch of the spectrum

Let a projection `P` commute with a Hermitian matrix `H`, which is within `ε` of `e` on the range of
`P` and at least `e + δ` on its complement, with `ε < δ`. Then `H` has exactly `Tr P` eigenvalues
within `ε` of `e`, counted with multiplicity, and all others are at least `e + δ`.

## Main results

* `Matrix.IsHermitian.eigenvalues_of_patch` — the dichotomy.
* `Matrix.IsHermitian.card_eigenvalues_of_patch` — the count.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An eigenvector of `H` is in the range of `P` with eigenvalue near `e`, or in the kernel of `P`
with eigenvalue at least `e + δ`. -/
private theorem eigenvector_of_patch {H P : Matrix n n ℂ} (hP : IsStarProjection P)
    (hc : Commute H P) {e ε δ : ℝ} (h1 : ‖(H - (e : ℂ) • 1) * P‖ ≤ ε)
    (h2 : ((e + δ : ℝ) : ℂ) • (1 - P) ≤ H * (1 - P)) (hεδ : ε < δ) {v : n → ℂ} {t : ℝ}
    (hv : H *ᵥ v = (t : ℂ) • v) :
    (|t - e| ≤ ε ∧ P *ᵥ v = v) ∨ (e + δ ≤ t ∧ ε < |t - e| ∧ P *ᵥ v = 0) ∨ v = 0 := by
  have hu : H *ᵥ (P *ᵥ v) = (t : ℂ) • (P *ᵥ v) := by
    rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, hv, mulVec_smul]
  have hnear (h0 : P *ᵥ v ≠ 0) : |t - e| ≤ ε := by
    have h3 : ((H - (e : ℂ) • 1) * P) *ᵥ (P *ᵥ v) = ((t - e : ℝ) : ℂ) • (P *ᵥ v) := by
      rw [← mulVec_mulVec, mulVec_mulVec v P P, hP.isIdempotentElem.eq, sub_mulVec, smul_mulVec,
        one_mulVec, hu, ← sub_smul, Complex.ofReal_sub]
    have h4 := l2_opNorm_mulVec ((H - (e : ℂ) • 1) * P) (WithLp.toLp 2 (P *ᵥ v))
    rw [WithLp.ofLp_toLp, h3, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h4
    exact (le_of_mul_le_mul_right h4 (norm_pos_iff.mpr (by simpa using h0))).trans h1
  have hfar (h0 : v - P *ᵥ v ≠ 0) : e + δ ≤ t := by
    set w := v - P *ᵥ v with hw
    have hPw : P *ᵥ w = 0 := by rw [hw, mulVec_sub, mulVec_mulVec, hP.isIdempotentElem.eq, sub_self]
    have hHw : H *ᵥ w = (t : ℂ) • w := by rw [hw, mulVec_sub, hv, hu, smul_sub]
    have h3 := (Matrix.le_iff.mp h2).dotProduct_mulVec_nonneg w
    have h4 : (H * (1 - P) - ((e + δ : ℝ) : ℂ) • (1 - P)) *ᵥ w =
        ((t - (e + δ) : ℝ) : ℂ) • w := by
      rw [sub_mulVec, ← mulVec_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hPw, sub_zero, hHw,
        ← sub_smul, Complex.ofReal_sub]
    rw [h4, dotProduct_smul, smul_eq_mul] at h3
    have h5 : 0 < star w ⬝ᵥ w := dotProduct_star_self_pos_iff.mpr h0
    have h6 := (Complex.nonneg_iff.mp h3).1
    rw [Complex.re_ofReal_mul] at h6
    linarith [nonneg_of_mul_nonneg_left h6 (Complex.pos_iff.mp h5).1]
  have hlt (h : e + δ ≤ t) : ε < |t - e| := lt_of_lt_of_le (by linarith) (le_abs_self _)
  by_cases hu0 : P *ᵥ v = 0
  · by_cases hv0 : v = 0
    · exact .inr (.inr hv0)
    · have h := hfar (by rwa [hu0, sub_zero])
      exact .inr (.inl ⟨h, hlt h, hu0⟩)
  · refine .inl ⟨hnear hu0, ?_⟩
    by_contra h
    exact absurd (hnear hu0) (not_le.mpr (hlt (hfar (sub_ne_zero.mpr (Ne.symm h)))))

/-- **A separated patch of the spectrum.** Every eigenvalue is within `ε` of `e` or at least
`e + δ`. -/
theorem IsHermitian.eigenvalues_of_patch {H P : Matrix n n ℂ} (hH : H.IsHermitian)
    (hP : IsStarProjection P) (hc : Commute H P) {e ε δ : ℝ}
    (h1 : ‖(H - (e : ℂ) • 1) * P‖ ≤ ε) (h2 : ((e + δ : ℝ) : ℂ) • (1 - P) ≤ H * (1 - P))
    (hεδ : ε < δ) (i : n) : |hH.eigenvalues i - e| ≤ ε ∨ e + δ ≤ hH.eigenvalues i := by
  obtain h | h | h := eigenvector_of_patch hP hc h1 h2 hεδ (hH.mulVec_eigenvectorBasis i)
  · exact .inl h.1
  · exact .inr h.1
  · exact absurd ((WithLp.ofLp_eq_zero 2).mp h) (hH.eigenvectorBasis.orthonormal.ne_zero i)

/-- **The number of eigenvalues of a separated patch**, with multiplicity, is the trace of its
projection. -/
theorem IsHermitian.card_eigenvalues_of_patch {H P : Matrix n n ℂ} (hH : H.IsHermitian)
    (hP : IsStarProjection P) (hc : Commute H P) {e ε δ : ℝ}
    (h1 : ‖(H - (e : ℂ) • 1) * P‖ ≤ ε) (h2 : ((e + δ : ℝ) : ℂ) • (1 - P) ≤ H * (1 - P))
    (hεδ : ε < δ) :
    ((Finset.univ.filter fun i ↦ |hH.eigenvalues i - e| ≤ ε).card : ℂ) = P.trace := by
  set U := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have htr : P.trace = (star U * (P * U)).trace := by
    rw [trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hUU' : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hcol (i : n) : (fun j ↦ U j i) = WithLp.ofLp (hH.eigenvectorBasis i) := rfl
  have hdiag (i : n) : (star U * (P * U)) i i =
      if |hH.eigenvalues i - e| ≤ ε then 1 else 0 := by
    have h3 : (star U * (P * U)) i i = star (fun j ↦ U j i) ⬝ᵥ (P *ᵥ fun j ↦ U j i) := rfl
    have h4 : star (fun j ↦ U j i) ⬝ᵥ (fun j ↦ U j i) = 1 := by
      have := congrFun (congrFun hUU' i) i
      rwa [one_apply_eq] at this
    rw [h3, hcol]
    rw [hcol] at h4
    obtain h | h | h := eigenvector_of_patch hP hc h1 h2 hεδ (hH.mulVec_eigenvectorBasis i)
    · exact (by rw [h.2, h4] : _ = (1 : ℂ)).trans (ite_eq_left h.1).symm
    · exact (by rw [h.2.2, dotProduct_zero] : _ = (0 : ℂ)).trans
        (ite_eq_right (not_le.mpr h.2.1)).symm
    · exact absurd ((WithLp.ofLp_eq_zero 2).mp h) (hH.eigenvectorBasis.orthonormal.ne_zero i)
  rw [htr, trace, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [diag_apply, hdiag]; split_ifs <;> simp

end Matrix
