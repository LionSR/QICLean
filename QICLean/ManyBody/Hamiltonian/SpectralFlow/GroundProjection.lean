/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundRotation
import QICLean.Analysis.Projection.ProjectionAngle
public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
public import QICLean.Spectral.Projection.KernelCompletion
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Spectral.Projection.KernelProjection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Ground projections of gapped Hamiltonians

Let `H` and `K` be Hermitian matrices with ground energies `E` and `F` and gap at least `δ` above
them, with ground spaces of any dimension. The ground energies differ by at most `‖H - K‖` and the
projections onto the ground spaces by at most `2 ‖H - K‖ / δ`. Hence along a continuous path of
matrices with a uniform gap the ground projections form a continuous family of spectral patches with
separation `δ`, as the spectral flow requires. The projection onto the ground space of `H` is the
kernel projection of `H - E`.

## Main results

* `ManyBody.abs_sub_le_of_isGapped`: the ground energies.
* `ManyBody.norm_groundProjection_sub_le_two`: the sharp estimate for arbitrary ranks.
* `ManyBody.ground_rank_eq_of_norm_lt`: the equal-rank regime below half the gap.
* `ManyBody.isSpectralPatch_groundProjection`, `ManyBody.continuousOn_groundProjection`.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Assumption `Assump:Hbd`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {H K : Matrix n n ℂ} {E F δ : ℝ}

private theorem sub_smul_one_mulVec_eq_zero_iff (E : ℝ) (v : n → ℂ) :
    (H - (E : ℂ) • (1 : Matrix n n ℂ)) *ᵥ v = 0 ↔ H *ᵥ v = (E : ℂ) • v := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

/-- The range of the ground projection is the ground space. -/
theorem groundProjection_mulVec_eq_self_iff (hH : H.IsHermitian) {v : n → ℂ} :
    kernelProjection (H - (E : ℂ) • 1) *ᵥ v = v ↔ WithLp.toLp 2 v ∈ groundSpace H E := by
  rw [kernelProjection_mulVec_eq_self_iff (hH.sub_smul_one (Complex.conj_ofReal E)),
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
  have hA := hH.sub_smul_one (Complex.conj_ofReal E)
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

local notation "P₀" => kernelProjection (H - (E : ℂ) • 1)
local notation "Q₀" => kernelProjection (K - (F : ℂ) • 1)

/-- A jump in the dimension of the ground space requires perturbing by at
least half the gap. -/
theorem ground_rank_eq_of_norm_lt
    (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hHg : IsGapped H E δ) (hKg : IsGapped K F δ) (h : 2 * ‖H - K‖ < δ) :
    (P₀).rank = (Q₀).rank := by
  have hδ : 0 < δ := lt_of_le_of_lt (by positivity) h
  by_contra hn
  linarith [gap_le_norm_add_of_ground_rank_ne hH hK hHg hKg hn,
    abs_sub_le_of_isGapped hH hK hδ.le hHg hKg]

/-- **Sharp stability below half the gap.** The denominator even includes
the shift of the ground energy. -/
theorem norm_groundProjection_sub_le_of_norm_lt
    (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hHg : IsGapped H E δ) (hKg : IsGapped K F δ) (h : 2 * ‖H - K‖ < δ) :
    ‖P₀ - Q₀‖ ≤ ‖H - K‖ / (δ + |E - F|) :=
  norm_groundProjection_sub_le_of_rank_eq hH hK hHg hKg
    (lt_of_le_of_lt (by positivity) h) (ground_rank_eq_of_norm_lt hH hK hHg hKg h)

/-- **Sharp ground projection stability at arbitrary ranks.** At half the gap
or above, the distance of two projections is always at most one. -/
theorem norm_groundProjection_sub_le_two (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hδ : 0 < δ) (hHg : IsGapped H E δ) (hKg : IsGapped K F δ) :
    ‖P₀ - Q₀‖ ≤ 2 * ‖H - K‖ / δ := by
  rcases lt_or_ge (2 * ‖H - K‖) δ with h | h
  · refine (norm_groundProjection_sub_le_of_norm_lt hH hK hHg hKg h).trans ?_
    gcongr
    · linarith [norm_nonneg (H - K)]
    · exact le_add_of_nonneg_right (abs_nonneg _)
  exact (norm_projection_sub_le_one (isStarProjection_kernelProjection _)
    (isStarProjection_kernelProjection _)).trans ((one_le_div hδ).mpr h)

/-- The original Lipschitz bound follows from the sharp constant two. -/
theorem norm_groundProjection_sub_le (hH : H.IsHermitian) (hK : K.IsHermitian) (hδ : 0 < δ)
    (hHg : IsGapped H E δ) (hKg : IsGapped K F δ) :
    ‖kernelProjection (H - (E : ℂ) • 1) - kernelProjection (K - (F : ℂ) • 1)‖ ≤
      4 * ‖H - K‖ / δ :=
  (norm_groundProjection_sub_le_two hH hK hδ hHg hKg).trans (by gcongr; norm_num)

/-- **Ground projections along a gapped path are continuous.** Nothing is assumed about the ground
energies or about the dimension of the ground spaces. -/
theorem continuousOn_groundProjection {Y : Type*} [TopologicalSpace Y] {I : Set Y}
    {H : Y → Matrix n n ℂ} {E : Y → ℝ} (hδ : 0 < δ) (hH : ∀ s ∈ I, (H s).IsHermitian)
    (hc : ContinuousOn H I) (h : ∀ s ∈ I, IsGapped (H s) (E s) δ) :
    ContinuousOn (fun s ↦ kernelProjection (H s - (E s : ℂ) • 1)) I := by
  intro s hs
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Filter.Tendsto (fun r ↦ 2 * ‖H r - H s‖ / δ) (nhdsWithin s I) (nhds 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (hc s hs)).const_mul 2).div_const δ
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact norm_groundProjection_sub_le_two (hH r hr) (hH s hs) hδ (h r hr) (h s hs)

end ManyBody
