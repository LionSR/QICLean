/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.Projection.PosSemidefSupport
import QICLean.Spectral.Gap.EigenvalueGap

/-!
# The spectral gap above the kernel in matrix order

The quadratic-form gap on vectors orthogonal to the kernel gives a
Loewner lower bound by the support projection of a Hermitian matrix.
-/

open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace Matrix.IsHermitian

/-- A real lower bound on the nonzero spectrum is an operator lower bound on the support. -/
theorem smul_supportProj_le_of_spectral_gap {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {γ : ℝ}
    (hgap : ∀ e ∈ spectrum ℝ A, e = 0 ∨ γ ≤ e) :
    γ • hA.supportProj ≤ A := by
  let P := hA.supportProj
  have hP : P.IsHermitian := hA.supportProj_isHermitian
  have hPP : P * P = P := hA.supportProj_idem
  have hAP : A * P = A := hA.mul_supportProj_self
  have hPA : P * A = A := hA.supportProj_mul_self
  have hHerm : (A - γ • P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
    rw [hA.eq, hP.eq, star_trivial]
  apply Matrix.le_iff.mpr
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  let w : EuclideanSpace ℂ n := WithLp.toLp 2 (P.mulVec x)
  have horth (z : EuclideanSpace ℂ n) (hz : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A z = 0) :
      ⟪z, w⟫_ℂ = 0 := by
    have hAz : A.mulVec z.ofLp = 0 := by
      have h := congrArg WithLp.ofLp hz
      exact h
    have hPz : P.mulVec z.ofLp = 0 := hA.supportProj_mulVec_eq_zero_of_mulVec_eq_zero _ hAz
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star z.ofLp ⬝ᵥ P.mulVec x = 0
    rw [← hP.star_mulVec_dotProduct, hPz, star_zero, zero_dotProduct]
  have h := hA.mul_norm_sq_le_re_inner_of_spectral_gap hgap w horth
  have hAx : A.mulVec (P.mulVec x) = A.mulVec x := by rw [mulVec_mulVec, hAP]
  have hPx : P.mulVec (P.mulVec x) = P.mulVec x := by rw [mulVec_mulVec, hPP]
  have hform :
      ⟪w, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A w⟫_ℂ = star x ⬝ᵥ A.mulVec x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (P.mulVec x) ⬝ᵥ A.mulVec (P.mulVec x) = star x ⬝ᵥ A.mulVec x
    rw [hAx, hP.star_mulVec_dotProduct, mulVec_mulVec, hPA]
  have hpNorm : (star x ⬝ᵥ P.mulVec x).re = ‖w‖ ^ 2 := by
    have he : star (P.mulVec x) ⬝ᵥ P.mulVec x = star x ⬝ᵥ P.mulVec x := by
      rw [hP.star_mulVec_dotProduct, hPx]
    rw [← he]
    exact Matrix.re_star_dotProduct_self_eq_norm_sq _
  rw [hform] at h
  change (star x ⬝ᵥ hA.supportProj.mulVec x).re = ‖w‖ ^ 2 at hpNorm
  refine Complex.nonneg_iff.mpr ⟨?_, (hHerm.im_star_dotProduct_mulVec_self x).symm⟩
  simpa only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
    Complex.smul_re, smul_eq_mul, hpNorm, sub_nonneg] using h

end Matrix.IsHermitian
