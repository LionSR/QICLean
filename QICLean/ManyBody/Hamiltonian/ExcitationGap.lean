/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.Spectral.Projection.KernelCompletion
public import Mathlib.Analysis.Matrix.Order
import QICLean.Spectral.Projection.KernelProjection
import QICLean.Analysis.Norm.MatrixToEuclidean
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Excitation energy above a degenerate ground space

The spectral gap gives an operator inequality on the full orthogonal
complement. Testing on an arbitrary matrix bounds its excited part by
its energy and by the residual at any chosen reference energy.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.IsGapped

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {E δ : ℝ}
local notation "M" => Matrix n n ℂ

/-- The shifted spectrum consists of zero and energies at least the gap. -/
theorem shifted_spectrum (h : IsGapped H E δ) (hH : H.IsHermitian)
    {t : ℝ} (ht : t ∈ spectrum ℝ (H - (E : ℂ) • (1 : M))) : t = 0 ∨ δ ≤ t := by
  have hA := hH.sub_smul_one (Complex.conj_ofReal E)
  rw [hA.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i, rfl⟩ := ht
  simpa using ((isGapped_iff_eigenvalues hA).mp h.sub_smul_one_self).2 i

/-- Operator form of the gap without any choice of ground vector. -/
theorem smul_one_sub_kernel_le (h : IsGapped H E δ) (hH : H.IsHermitian) :
    δ • (1 - kernelProjection (H - (E : ℂ) • 1)) ≤ H - (E : ℂ) • 1 := by
  let A := H - (E : ℂ) • (1 : M)
  have hsa : IsSelfAdjoint A := (hH.sub_smul_one (Complex.conj_ofReal E)).isSelfAdjoint
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ A) := fun f ↦
    (finite_real_spectrum (A := A)).continuousOn f
  change δ • (1 - kernelProjection A) ≤ A
  rw [kernelProjection, ← cfc_one ℝ A (ha := hsa), ← cfc_sub _ _ A (hc _) (hc _),
    ← cfc_const_mul δ _ A (hc _)]
  conv_rhs => rw [← cfc_id' ℝ A (ha := hsa)]
  refine cfc_mono (fun t ht ↦ ?_) (hc _) (hc _)
  by_cases ht' : t = 0
  · simp [ht']
  simpa [ht'] using (h.shifted_spectrum hH ht).resolve_left ht'

/-- A positive lower bound on energy times the squared norm of the excited block. -/
theorem norm_excitation_sq_le (h : IsGapped H E δ) (hH : H.IsHermitian)
    (hδ : 0 ≤ δ) (X : M) :
    δ * ‖(1 - kernelProjection (H - (E : ℂ) • 1)) * X‖ ^ 2 ≤
      ‖Xᴴ * (H - (E : ℂ) • 1) * X‖ := by
  let Q := 1 - kernelProjection (H - (E : ℂ) • (1 : M))
  have hQ : IsStarProjection Q := (isStarProjection_kernelProjection _).one_sub
  have hc := star_left_conjugate_le_conjugate (h.smul_one_sub_kernel_le hH) X
  have he : star X * (δ • Q) * X = δ • (star (Q * X) * (Q * X)) := by
    rw [star_mul, hQ.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc _ Q Q,
      hQ.isIdempotentElem.eq, Matrix.mul_smul, Matrix.smul_mul]
  rw [he] at hc
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hc
    (smul_nonneg hδ (star_mul_self_nonneg _))
  rwa [norm_smul, Real.norm_of_nonneg hδ, CStarRing.norm_star_mul_self,
    ← sq, star_eq_conjTranspose] at hn

/-- **Residual estimate with arbitrary reference energy.** A downward shift
of the reference energy increases the available separation. -/
theorem norm_excitation_le_residual (h : IsGapped H E δ) (hH : H.IsHermitian)
    (F : ℝ) (X : M) :
    (δ + (E - F)) * ‖(1 - kernelProjection (H - (E : ℂ) • 1)) * X‖ ≤
      ‖(H - (F : ℂ) • 1) * X‖ := by
  let A := H - (E : ℂ) • (1 : M)
  let Q := 1 - kernelProjection A
  have hQ : IsStarProjection Q := (isStarProjection_kernelProjection _).one_sub
  let Y := Q * X
  have hA := hH.sub_smul_one (Complex.conj_ofReal E)
  have hy : star Y * Q = star Y := by
    unfold Y
    rw [star_mul, hQ.isSelfAdjoint.star_eq, mul_assoc, hQ.isIdempotentElem.eq]
  have he : star Y * (H - (F : ℂ) • 1) * X =
      star Y * A * Y + (E - F) • (star Y * Y) := by
    have hy' : star Y * X = star Y * Y := by
      change _ = star Y * (Q * X)
      rw [← mul_assoc, hy]
    have h₁ : A * Q = A := by
      unfold Q
      rw [mul_sub, mul_one, mul_kernelProjection_self hA, sub_zero]
    have h₂ : H - (F : ℂ) • (1 : M) = A + (E - F) • (1 : M) := by
      rw [← Complex.coe_smul, Complex.ofReal_sub, sub_smul]
      unfold A
      abel
    rw [h₂, mul_add, add_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, hy']
    congr 1
    change _ = _ * (Q * X)
    rw [← mul_assoc, mul_assoc _ A Q, h₁]
  change (δ + (E - F)) * ‖Y‖ ≤ _
  rcases le_or_gt (δ + (E - F)) 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 (norm_nonneg _)).trans (norm_nonneg _)
  by_cases hY : Y = 0
  · rw [hY, norm_zero, mul_zero]
    exact norm_nonneg _
  have hc := star_left_conjugate_le_conjugate (h.smul_one_sub_kernel_le hH) Y
  rw [Matrix.mul_smul, hy, Matrix.smul_mul] at hc
  have hd : (δ + (E - F)) • (star Y * Y) ≤ star Y * (H - (F : ℂ) • 1) * X := by
    rw [he, add_smul]
    exact add_le_add_left hc _
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hd
    (smul_nonneg h0.le (star_mul_self_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg h0.le, CStarRing.norm_star_mul_self, mul_assoc] at hn
  have hl := hn.trans (norm_mul_le _ _)
  rw [norm_star, ← mul_assoc] at hl
  exact le_of_mul_le_mul_right (hl.trans_eq (mul_comm ..)) (norm_pos_iff.mpr hY)

end ManyBody.IsGapped
