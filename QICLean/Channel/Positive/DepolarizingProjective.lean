/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Positive.ProjectiveTraceContraction
import QICLean.Channel.Positive.StateMinorization
import QICLean.Analysis.Real.BirkhoffContractionScalar

/-!
# Projective diameter for depolarization toward the maximally mixed state

For a trace-preserving positive map that sends each density matrix `A` to
`a I + t A`, the diameter is `2 log ((a+t)/a)` if `a>0` and `t≥0`.
Two coordinate states reach the bound over density inputs, including
the boundary. The interior diameter agrees by the boundary extension.
This is the maximally mixed case of Reeb, Kastoryano and Wolf,
arXiv:1102.5170, Appendix B, Equations (B2) and (B3).
-/

@[expose] public section

open scoped ComplexOrder ENNReal MatrixOrder

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- A rank-one coordinate term adds its weight to the real diagonal at its own index. -/
theorem affine_reference_coordinate_diag (S : Mat) (t : ℝ) (i j : Fin d) :
    ((S + t • Matrix.single i i 1 : Mat) j j).re = (S j j).re + if i = j then t else 0 := by
  by_cases hij : i = j
  · subst j
    simp [Complex.real_smul]
  · simp [Complex.real_smul, hij]

/-- A positive semidefinite matrix of trace one is bounded above by the identity. -/
theorem densityMatrix_le_one {A : Mat} (hA : A ∈ densityMatrices d) : A ≤ 1 := by
  have hs := hA.1
  have hsum : ∑ i, hs.isHermitian.eigenvalues i = 1 := by
    have h := congrArg Complex.re hs.isHermitian.trace_eq_sum_eigenvalues
    simpa [hA.2, Complex.re_sum] using h.symm
  have ho : A ≤ algebraMap ℝ Mat 1 := by
    apply (le_algebraMap_iff_spectrum_le hs.isHermitian.isSelfAdjoint).2
    intro x hx
    rw [hs.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ hs.eigenvalues_nonneg j) (Finset.mem_univ _)
  simpa only [map_one] using ho

/-- The order interval for the two terms in a maximally mixed depolarizing map. -/
theorem affine_density_output_order {A : Mat} (hA : A ∈ densityMatrices d)
    {a t : ℝ} (ht : 0 ≤ t) :
    a • (1 : Mat) ≤ a • (1 : Mat) + t • A ∧
      a • (1 : Mat) + t • A ≤ (a + t) • (1 : Mat) := by
  have hzero : (0 : Mat) ≤ t • A := by
    rw [← smul_zero t]
    exact smul_le_smul_of_nonneg_left (Matrix.nonneg_iff_posSemidef.mpr hA.1) ht
  refine ⟨le_add_of_nonneg_right hzero, ?_⟩
  rw [add_smul]
  exact add_le_add_right (smul_le_smul_of_nonneg_left (densityMatrix_le_one hA) ht) _

/-- A coordinate diagonal of an affine combination of the identity and a coordinate projector. -/
theorem affine_single_diagonal (a t : ℝ) (i j : Fin d) :
    ((a • (1 : Mat) + t • Matrix.single i i 1 : Mat) j j).re =
      a + if i = j then t else 0 := by
  rw [affine_reference_coordinate_diag]
  simp [Complex.real_smul]

/-- The exact interior Hilbert diameter for positive isotropic depolarization. -/
theorem positiveMapProjectiveDiameter_eq_of_affine_density_outputs (hd : 2 ≤ d)
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (htr : IsTracePreservingMap T) {a t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t)
    (hshape : ∀ A ∈ densityMatrices d, T A = a • (1 : Mat) + t • A) :
    positiveMapProjectiveDiameter T hT = ENNReal.ofReal (2 * Real.log ((a + t) / a)) := by
  let : NeZero d := ⟨by omega⟩
  have hb : 0 < a + t := by positivity
  let c : ℝ := a / (a + t)
  have hc : 0 < c := div_pos ha hb
  have hcb : c * (a + t) = a := div_mul_cancel₀ _ hb.ne'
  have hlog : -Real.log (c * c) = 2 * Real.log ((a + t) / a) := by
    rw [Real.log_mul hc.ne' hc.ne']
    have hi : c⁻¹ = (a + t) / a := inv_div _ _
    rw [← hi, Real.log_inv]
    ring
  have hup := positiveMapProjectiveDiameter_le_of_uniform_output_order hT htr hc
    (fun A hA B hB ↦ by
      apply Matrix.le_iff.mp
      rw [hshape A hA, hshape B hB]
      refine (smul_le_smul_of_nonneg_left (affine_density_output_order hB ht).2 hc.le).trans ?_
      rw [smul_smul, hcb]
      exact (affine_density_output_order hA ht).1)
  refine le_antisymm (hlog ▸ hup) ?_
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hi := single_mem_densityMatrices i
  have hj := single_mem_densityMatrices j
  have h := one_le_exp_diameter_mul_of_output_diagonals hT htr hfin hi hj
    (i := j) (j := i) (c₁ := c) (c₂ := c) hc.le
    (by rw [hshape _ hj, affine_single_diagonal, ite_eq_left rfl]; exact hb)
    (by rw [hshape _ hi, affine_single_diagonal, ite_eq_left rfl]; exact hb)
    (by
      rw [hshape _ hi, hshape _ hj, affine_single_diagonal, affine_single_diagonal,
        ite_eq_right hij, ite_eq_left rfl, add_zero, hcb])
    (by
      rw [hshape _ hj, hshape _ hi, affine_single_diagonal, affine_single_diagonal,
        ite_eq_right hij.symm, ite_eq_left rfl, add_zero, hcb])
  rw [← ENNReal.ofReal_toReal hfin, ← hlog]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_le_exp, Real.exp_neg, Real.exp_log (mul_pos hc hc)]
  exact (inv_le_iff_one_le_mul₀' (mul_pos hc hc)).2 (by simpa only [mul_comm] using h)

/-- If every density output is a positive scalar multiple of its input, with no admixture
of the maximally mixed term, coordinate outputs have incomparable supports and the diameter
is infinite. -/
theorem positiveMapProjectiveDiameter_eq_top_of_scaled_density_outputs (hd : 2 ≤ d)
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (htr : IsTracePreservingMap T) {t : ℝ} (ht : 0 < t)
    (hshape : ∀ A ∈ densityMatrices d, T A = t • A) :
    positiveMapProjectiveDiameter T hT = ⊤ := by
  let : NeZero d := ⟨by omega⟩
  by_contra hfin
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hi := single_mem_densityMatrices i
  have hj := single_mem_densityMatrices j
  have hdiag (k l : Fin d) :
      (T (Matrix.single k k 1) l l).re = if k = l then t else 0 := by
    rw [hshape _ (single_mem_densityMatrices k)]
    have h := affine_single_diagonal 0 t k l
    rw [zero_smul, zero_add, zero_add] at h
    exact h
  have h := one_le_exp_diameter_mul_of_output_diagonals hT htr hfin hi hj
    (i := j) (j := i) (c₁ := 0) (c₂ := 0) le_rfl
    (by rw [hdiag, ite_eq_left rfl]; exact ht)
    (by rw [hdiag, ite_eq_left rfl]; exact ht)
    (by simp [hdiag, hij])
    (by simp [hdiag, hij.symm])
  norm_num at h

/-- The Birkhoff factor for the maximally mixed depolarizing output formula. -/
theorem projectiveContractionFactor_eq_of_affine_density_outputs (hd : 2 ≤ d)
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (htr : IsTracePreservingMap T) {a t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t)
    (hshape : ∀ A ∈ densityMatrices d, T A = a • (1 : Mat) + t • A) :
    (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal =
      t / (2 * a + t) := by
  have hb : 0 < a + t := by positivity
  have hn : 0 ≤ 2 * Real.log ((a + t) / a) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((le_div_iff₀ ha).2 (by linarith)))
  have htanh := Real.birkhoff_sqrt_ratio_eq_tanh (α := a ^ 2) (β := (a + t) ^ 2)
    (by positivity) (by positivity)
  rw [Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, ← div_pow, Real.log_pow] at htanh
  norm_num only [Nat.cast_ofNat] at htanh
  rw [positiveMapProjectiveDiameter_eq_of_affine_density_outputs hd hT htr ha ht hshape,
    ProperCone.projectiveContractionFactor, ite_eq_right ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hn, ← htanh]
  have he : a + t - a = t := by ring
  have hd' : a + t + a = 2 * a + t := by ring
  rw [he, hd', ENNReal.toReal_ofReal (by positivity)]

end Matrix
