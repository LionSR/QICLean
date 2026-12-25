/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Schwarz.WeightedHilbertSchmidt
import QICLean.Algebra.Hermitian.OrthogonalProjection
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Isometry.CoisometricCompression
import QICLean.Analysis.Support.Compression

/-!
# Weighted Hilbert--Schmidt contraction for singular input weights

`Matrix.supportedWeightedHilbertSchmidtMap_norm_le` bounds
`X ↦ τ⁻¹⁄⁴ Φ(σ¹⁄⁴ X σ¹⁄⁴) τ⁻¹⁄⁴`, `τ = Φ σ`, for a positive definite input weight `σ`. This file
removes the restriction on `σ` by compressing the input space to the support of `σ`.

## Main result

* `Matrix.supportedWeightedHilbertSchmidtMap_norm_le_of_posSemidef`: the contraction bound for
  every positive semidefinite `σ`.
* `Matrix.supportedWeightedHilbertSchmidtMap_isHilbertSchmidtContraction_of_posSemidef`: the same
  statement as a Hilbert--Schmidt contraction.

## References

* S. Beigi, *Sandwiched Rényi Divergence Satisfies Data Processing Inequality*, J. Math. Phys. 54
  (2013), 122202, arXiv:1306.5920, Theorem 6 and equation (18).
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Matrix

variable {r s p : ℕ}

/-- The adjoint of an isometry does not increase the Frobenius norm. -/
private theorem frobenius_norm_conjTranspose_isometry_mul_le {n : Type*} [Fintype n]
    {W : Matrix (Fin r) (Fin s) ℂ} (hW : Wᴴ * W = 1) (Y : Matrix (Fin r) n ℂ) :
    ‖Wᴴ * Y‖ ≤ ‖Y‖ := by
  classical
  have hP : ((1 : Matrix (Fin r) (Fin r) ℂ) - W * Wᴴ).PosSemidef := by
    have h : (1 - W * Wᴴ : Matrix (Fin r) (Fin r) ℂ) = (1 - W * Wᴴ)ᴴ * (1 - W * Wᴴ) := by
      have hWW : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
      simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, hWW, sub_self, sub_zero]
    rw [h]
    exact posSemidef_conjTranspose_mul_self _
  have h := (Complex.le_def.mp (hP.conjTranspose_mul_mul_same Y).trace_nonneg).1
  have hsplit : Yᴴ * (1 - W * Wᴴ) * Y = Yᴴ * Y - (Wᴴ * Y)ᴴ * (Wᴴ * Y) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.mul_assoc]
  rw [hsplit, trace_sub, Complex.sub_re, trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
    trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, Complex.zero_re] at h
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp (by linarith)

/-- The support-weighted `p = 2` case of Beigi, arXiv:1306.5920, Theorem 6 and equation (18), for
a channel `Φ` and an arbitrary positive semidefinite input weight `σ`:
`‖τ⁻¹⁄⁴ Φ(σ¹⁄⁴ X σ¹⁄⁴) τ⁻¹⁄⁴‖₂ ≤ ‖X‖₂` with `τ = Φ σ`, where the negative power vanishes on the
kernel of `τ`.

If `W` is an isometry onto the support of `σ`, then `σ' = Wᴴ σ W` is positive definite,
`A ↦ Φ (W A Wᴴ)` is a channel with the same output weight, and `σ¹⁄⁴ = W σ'¹⁄⁴ Wᴴ`. The bound for
`σ'` and `Wᴴ X W` gives the claim. -/
theorem supportedWeightedHilbertSchmidtMap_norm_le_of_posSemidef
    {Φ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ}
    {σ : Matrix (Fin r) (Fin r) ℂ} (hΦ : IsChannel Φ) (hσ : σ.PosSemidef)
    (X : Matrix (Fin r) (Fin r) ℂ) :
    ‖supportedWeightedHilbertSchmidtMap Φ σ (hΦ.map_posSemidef hσ) X‖ ≤ ‖X‖ := by
  obtain ⟨s, W, hW, hWr⟩ := hσ.isOrthogonalProjection_supportProj.exists_range_isometry
  have hσ' : (Wᴴ * σ * W).PosDef := by
    simpa only [conjTranspose_conjTranspose] using
      hσ.compression_on_support_posDef (V := Wᴴ)
        (by simpa only [conjTranspose_conjTranspose] using hW)
        (by simpa only [conjTranspose_conjTranspose] using hWr)
  have hq := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hWq : W * Wᴴ = hq.supportProj := hWr.trans hσ.supportProj_cfc_sqrt.symm
  have hroot : CFC.sqrt (CFC.sqrt (Wᴴ * σ * W)) = Wᴴ * CFC.sqrt (CFC.sqrt σ) * W := by
    rw [hσ.cfc_sqrt_compression W hWr, hq.cfc_sqrt_compression W hWq]
  have hWqW : W * (Wᴴ * CFC.sqrt (CFC.sqrt σ) * W) * Wᴴ = CFC.sqrt (CFC.sqrt σ) := by
    calc _ = W * Wᴴ * CFC.sqrt (CFC.sqrt σ) * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWq, hq.supportProj_mul_sqrt, hq.sqrt_mul_supportProj]
  have hσW : W * (Wᴴ * σ * W) * Wᴴ = σ := by
    calc _ = W * Wᴴ * σ * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWr, hσ.supportProj_mul_self, hσ.mul_supportProj_self]
  have hΨ := isChannel_comp (singleKrausMap_isChannel W hW) hΦ
  have hτ : (Φ ∘ₗ singleKrausMap W) (Wᴴ * σ * W) = Φ σ := by
    rw [LinearMap.comp_apply, singleKrausMap_apply, hσW]
  have key := supportedWeightedHilbertSchmidtMap_norm_le hΨ hσ' (Wᴴ * X * W)
  have heq : supportedWeightedHilbertSchmidtMap (Φ ∘ₗ singleKrausMap W) (Wᴴ * σ * W)
      (hΨ.map_posSemidef hσ'.posSemidef) (Wᴴ * X * W) =
        supportedWeightedHilbertSchmidtMap Φ σ (hΦ.map_posSemidef hσ) X := by
    have hinner : W * (CFC.sqrt (CFC.sqrt (Wᴴ * σ * W)) * (Wᴴ * X * W) *
        (CFC.sqrt (CFC.sqrt (Wᴴ * σ * W)))ᴴ) * Wᴴ =
        CFC.sqrt (CFC.sqrt σ) * X * (CFC.sqrt (CFC.sqrt σ))ᴴ := by
      have hstar : W * (Wᴴ * CFC.sqrt (CFC.sqrt σ) * W)ᴴ * Wᴴ = (CFC.sqrt (CFC.sqrt σ))ᴴ := by
        conv_rhs => rw [← hWqW]
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hroot]
      generalize Wᴴ * CFC.sqrt (CFC.sqrt σ) * W = A at hWqW hstar ⊢
      calc _ = W * A * Wᴴ * X * (W * Aᴴ * Wᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hWqW, hstar]
    have hfourth : ∀ {A B : Matrix (Fin p) (Fin p) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef),
        A = B → hA.supportInvFourthRoot = hB.supportInvFourthRoot := by
      rintro A B hA hB rfl; rfl
    unfold supportedWeightedHilbertSchmidtMap
    rw [hfourth _ (hΦ.map_posSemidef hσ) hτ]
    simp only [LinearMap.comp_apply, singleKrausMap_apply, hinner]
  rw [heq] at key
  refine key.trans ?_
  calc ‖Wᴴ * X * W‖ = ‖(Wᴴ * X * W)ᴴ‖ := (frobenius_norm_conjTranspose _).symm
    _ = ‖Wᴴ * (Wᴴ * X)ᴴ‖ := by rw [conjTranspose_mul]
    _ ≤ ‖(Wᴴ * X)ᴴ‖ := frobenius_norm_conjTranspose_isometry_mul_le hW _
    _ = ‖Wᴴ * X‖ := frobenius_norm_conjTranspose _
    _ ≤ ‖X‖ := frobenius_norm_conjTranspose_isometry_mul_le hW X

/-- For a positive semidefinite input weight `σ`, the support-weighted channel map is a
Hilbert--Schmidt contraction. -/
theorem supportedWeightedHilbertSchmidtMap_isHilbertSchmidtContraction_of_posSemidef
    {Φ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ}
    {σ : Matrix (Fin r) (Fin r) ℂ} (hΦ : IsChannel Φ) (hσ : σ.PosSemidef) :
    IsHilbertSchmidtContraction
      (supportedWeightedHilbertSchmidtMap Φ σ (hΦ.map_posSemidef hσ)) := fun X ↦ by
  rw [trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
    trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (supportedWeightedHilbertSchmidtMap_norm_le_of_posSemidef hΦ hσ X) 2

end Matrix
