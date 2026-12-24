/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
public import QICLean.Spectral.Projection.KernelCompletion
import QICLean.Spectral.Projection.ProjectionBounds
import QICLean.Spectral.Projection.KernelProjection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Ground projections of gapped Hamiltonians

Let `H` and `K` be Hermitian matrices with ground energies `E` and `F` and gap at least `δ` above
them, with ground spaces of any dimension. The ground energies differ by at most `‖H - K‖` and the
projections onto the ground spaces by at most `4 ‖H - K‖ / δ`. Hence along a continuous path of
matrices with a uniform gap the ground projections form a continuous family of spectral patches with
separation `δ`, as the spectral flow requires. The projection onto the ground space of `H` is the
kernel projection of `H - E`.

## Main results

* `ManyBody.abs_sub_le_of_isGapped`: the ground energies.
* `ManyBody.norm_groundProjection_sub_le`: the ground projections.
* `ManyBody.isSpectralPatch_groundProjection`, `ManyBody.continuousOn_groundProjection`.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Assumption `Assump:Hbd`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {H K : Matrix n n ℂ} {E F δ : ℝ}

omit [Fintype n] in
private theorem isHermitian_sub_smul_one (hH : H.IsHermitian) (E : ℝ) :
    (H - (E : ℂ) • (1 : Matrix n n ℂ)).IsHermitian :=
  hH.sub (isHermitian_one.smul (Complex.conj_ofReal E))

private theorem sub_smul_one_mulVec_eq_zero_iff (E : ℝ) (v : n → ℂ) :
    (H - (E : ℂ) • (1 : Matrix n n ℂ)) *ᵥ v = 0 ↔ H *ᵥ v = (E : ℂ) • v := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

/-- The range of the ground projection is the ground space. -/
theorem groundProjection_mulVec_eq_self_iff (hH : H.IsHermitian) {v : n → ℂ} :
    kernelProjection (H - (E : ℂ) • 1) *ᵥ v = v ↔ WithLp.toLp 2 v ∈ groundSpace H E := by
  rw [kernelProjection_mulVec_eq_self_iff (isHermitian_sub_smul_one hH E),
    sub_smul_one_mulVec_eq_zero_iff, mem_groundSpace_iff_mulVec]

/-- An eigenvalue of a gapped Hermitian matrix is the ground energy or lies above the gap. -/
theorem IsGapped.eq_or_le_of_mulVec_eq (h : IsGapped H E δ) {b : ℝ} {w : n → ℂ} (hw : w ≠ 0)
    (hHw : H *ᵥ w = (b : ℂ) • w) : b = E ∨ E + δ ≤ b := by
  have h1 : Module.End.HasEigenvalue (toEuclideanLin H) (b : ℂ) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 w)
      (Module.End.hasEigenvector_iff.mpr ⟨?_, by simpa using hw⟩)
    exact mem_groundSpace_iff_mulVec.mpr hHw
  rcases h.2 _ h1 with h2 | h2
  · exact Or.inl (by exact_mod_cast h2)
  · exact Or.inr (by exact_mod_cast h2)

/-- **The ground projection is a spectral patch.** -/
theorem isSpectralPatch_groundProjection (hH : H.IsHermitian) (h : IsGapped H E δ) :
    IsSpectralPatch H (kernelProjection (H - (E : ℂ) • 1)) δ := by
  have hA := isHermitian_sub_smul_one hH E
  refine ⟨isStarProjection_kernelProjection _, ?_, fun a b v w hv hw hHv hPv hHw hPw ↦ ?_⟩
  · have h1 := mul_kernelProjection_self hA
    have h2 := kernelProjection_mul_self hA
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h1
    rw [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h2
    exact h1.trans h2.symm
  · have hEv := (sub_smul_one_mulVec_eq_zero_iff E v).mp
      ((kernelProjection_mulVec_eq_self_iff hA).mp hPv)
    have ha : a = E := by
      have := smul_left_injective ℂ hv (hHv.symm.trans hEv)
      exact_mod_cast this
    rcases h.eq_or_le_of_mulVec_eq hw hHw with rfl | hb
    · refine absurd ?_ hw
      rw [← hPw, (kernelProjection_mulVec_eq_self_iff hA).mpr
        ((sub_smul_one_mulVec_eq_zero_iff b w).mpr hHw)]
    · rw [ha, abs_sub_comm]
      exact (by linarith : δ ≤ b - E).trans (le_abs_self _)

private theorem sub_norm_le_of_isGapped (hH : H.IsHermitian) (hK : K.IsHermitian) (hδ : 0 ≤ δ)
    (hHg : IsGapped H E δ) (hKg : IsGapped K F δ) : E - ‖H - K‖ ≤ F := by
  have h1 : algebraMap ℝ (Matrix n n ℂ) E ≤ H := by
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one]
    simpa [Complex.coe_smul] using hHg.posSemidef_sub_ground hH hδ
  have h2 : H - K ≤ algebraMap ℝ (Matrix n n ℂ) ‖H - K‖ :=
    (hH.sub hK).isSelfAdjoint.le_algebraMap_norm_self
  have h3 : algebraMap ℝ (Matrix n n ℂ) (E - ‖H - K‖) ≤ K := by
    rw [map_sub, sub_le_iff_le_add]
    exact h1.trans (sub_le_iff_le_add'.mp h2)
  rw [algebraMap_le_iff_le_spectrum (a := K) hK.isSelfAdjoint] at h3
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKg.1
  refine h3 F ?_
  have h4 : (F : ℂ) ∈ spectrum ℂ K := by
    rw [← hasEigenvalue_toEuclideanLin_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨hψ, hψ0⟩)
  exact spectrum.of_algebraMap_mem (R := ℝ) (S := ℂ) (r := F) h4

/-- **Ground energies are Lipschitz.** -/
theorem abs_sub_le_of_isGapped (hH : H.IsHermitian) (hK : K.IsHermitian) (hδ : 0 ≤ δ)
    (hHg : IsGapped H E δ) (hKg : IsGapped K F δ) : |E - F| ≤ ‖H - K‖ := by
  have h1 := sub_norm_le_of_isGapped hH hK hδ hHg hKg
  have h2 := sub_norm_le_of_isGapped hK hH hδ hKg hHg
  rw [norm_sub_rev] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Off the ground space `H - E` is bounded below by the gap. -/
private theorem norm_one_sub_groundProjection_mul_le (hH : H.IsHermitian) (hδ : 0 < δ)
    (h : IsGapped H E δ) (X : Matrix n n ℂ) :
    ‖(1 - kernelProjection (H - (E : ℂ) • 1)) * X‖ ≤ ‖(H - (E : ℂ) • 1) * X‖ / δ := by
  have hA := isHermitian_sub_smul_one hH E
  have hinv : ‖cfc (fun t : ℝ ↦ t⁻¹) (H - (E : ℂ) • (1 : Matrix n n ℂ))‖ ≤ δ⁻¹ := by
    refine norm_cfc_le (by positivity) fun x hx ↦ ?_
    rw [hA.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    set v : n → ℂ := WithLp.ofLp (hA.eigenvectorBasis i) with hvdef
    have hv0 : v ≠ 0 := fun h0 ↦ (hA.eigenvectorBasis.orthonormal.ne_zero i)
      ((WithLp.ofLp_eq_zero 2).mp h0)
    have h1 := hA.mulVec_eigenvectorBasis i
    have h2 : H *ᵥ v = ((E + hA.eigenvalues i : ℝ) : ℂ) • v := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at h1
      rw [h1, Complex.ofReal_add, add_smul, add_comm]
      rfl
    rcases h.eq_or_le_of_mulVec_eq hv0 h2 with h3 | h3
    · have h0 : hA.eigenvalues i = 0 := by linarith
      rw [h0, _root_.inv_zero, norm_zero]
      positivity
    · have h0 : δ ≤ hA.eigenvalues i := by linarith
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hδ.le.trans h0))]
      exact inv_anti₀ hδ h0
  rw [one_sub_kernelProjection_eq hA, mul_assoc, div_eq_inv_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))

private theorem norm_one_sub_groundProjection_mul_groundProjection_le (hH : H.IsHermitian)
    (hK : K.IsHermitian) (hδ : 0 < δ) (hHg : IsGapped H E δ) (hKg : IsGapped K F δ) :
    ‖(1 - kernelProjection (H - (E : ℂ) • 1)) * kernelProjection (K - (F : ℂ) • 1)‖ ≤
      2 * ‖H - K‖ / δ := by
  refine (norm_one_sub_groundProjection_mul_le hH hδ hHg _).trans ?_
  gcongr
  set Q := kernelProjection (K - (F : ℂ) • 1)
  have h1 : (H - (E : ℂ) • 1) * Q = ((H - K) - ((E - F : ℝ) : ℂ) • 1) * Q := by
    have h2 : (K - (F : ℂ) • 1) * Q = 0 :=
      mul_kernelProjection_self (isHermitian_sub_smul_one hK F)
    rw [← sub_zero ((H - (E : ℂ) • 1) * Q), ← h2, ← sub_mul, Complex.ofReal_sub, sub_smul]
    congr 1
    abel
  rw [h1]
  refine (norm_mul_projection_le _ (isStarProjection_kernelProjection _)).trans ?_
  refine (norm_sub_le _ _).trans ?_
  have h3 : ‖((E - F : ℝ) : ℂ) • (1 : Matrix n n ℂ)‖ ≤ ‖H - K‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (IsStarProjection.one _).norm_le).trans
      (abs_sub_le_of_isGapped hH hK hδ.le hHg hKg)
  linarith

/-- **Ground projections are Lipschitz.** The projections onto the ground spaces of two Hermitian
matrices with gap at least `δ` above their ground energies differ by at most `4 ‖H - K‖ / δ`. -/
theorem norm_groundProjection_sub_le (hH : H.IsHermitian) (hK : K.IsHermitian) (hδ : 0 < δ)
    (hHg : IsGapped H E δ) (hKg : IsGapped K F δ) :
    ‖kernelProjection (H - (E : ℂ) • 1) - kernelProjection (K - (F : ℂ) • 1)‖ ≤
      4 * ‖H - K‖ / δ := by
  have h1 := norm_one_sub_groundProjection_mul_groundProjection_le hH hK hδ hHg hKg
  have h2 := norm_one_sub_groundProjection_mul_groundProjection_le hK hH hδ hKg hHg
  have hP := isStarProjection_kernelProjection (H - (E : ℂ) • (1 : Matrix n n ℂ))
  have hQ := isStarProjection_kernelProjection (K - (F : ℂ) • (1 : Matrix n n ℂ))
  set P := kernelProjection (H - (E : ℂ) • 1)
  set Q := kernelProjection (K - (F : ℂ) • 1)
  have h3 : ‖P * (1 - Q)‖ = ‖(1 - Q) * P‖ := by
    rw [← norm_star (P * (1 - Q)), star_mul, hP.isSelfAdjoint.star_eq,
      hQ.one_sub.isSelfAdjoint.star_eq]
  have h4 : P - Q = P * (1 - Q) - (1 - P) * Q := by noncomm_ring
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  rw [h3]
  rw [norm_sub_rev K H] at h2
  calc _ ≤ 2 * ‖H - K‖ / δ + 2 * ‖H - K‖ / δ := add_le_add h2 h1
    _ = _ := by ring

/-- **Ground projections along a gapped path are continuous.** Nothing is assumed about the ground
energies or about the dimension of the ground spaces. -/
theorem continuousOn_groundProjection {Y : Type*} [TopologicalSpace Y] {I : Set Y}
    {H : Y → Matrix n n ℂ} {E : Y → ℝ} (hδ : 0 < δ) (hH : ∀ s ∈ I, (H s).IsHermitian)
    (hc : ContinuousOn H I) (h : ∀ s ∈ I, IsGapped (H s) (E s) δ) :
    ContinuousOn (fun s ↦ kernelProjection (H s - (E s : ℂ) • 1)) I := by
  intro s hs
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Filter.Tendsto (fun r ↦ 4 * ‖H r - H s‖ / δ) (nhdsWithin s I) (nhds 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (hc s hs)).const_mul 4).div_const δ
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact norm_groundProjection_sub_le (hH r hr) (hH s hs) hδ (h r hr) (h s hs)

end ManyBody
