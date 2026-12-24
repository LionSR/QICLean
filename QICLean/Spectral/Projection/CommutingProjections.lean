/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Projection.KernelCompletion
public import Mathlib.Analysis.Matrix.Order
import QICLean.Analysis.Order.PosSemidefCommute

/-!
# The gap of a sum of commuting projections

A sum `H` of pairwise commuting orthogonal projections satisfies `H ≤ H²`, since the products of two
of them are positive. So its eigenvalues are zero or at least one, that is
`1 - Π_{ker H} ≤ H`.

## Main results

* `Matrix.sum_le_sum_mul_sum_of_commute` — `H ≤ H²`.
* `Matrix.one_sub_kernelProjection_le_of_le_mul_self` — a positive matrix with `H ≤ H²` has gap one.
* `Matrix.one_sub_kernelProjection_sum_le` — a sum of commuting projections has gap one.

## References

* Bravyi, Hastings and Michalakis, arXiv:1001.0344, Section `subs:ffc`.
-/

public section

open scoped Matrix MatrixOrder ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A sum `H` of pairwise commuting positive semidefinite matrices `hᵢ` with `hᵢ ≤ hᵢ²` satisfies
`H ≤ H²`. -/
theorem sum_le_sum_mul_sum_of_commute {ι : Type*} (s : Finset ι) {h : ι → Matrix n n ℂ}
    (hp : ∀ i ∈ s, (h i).PosSemidef) (hg : ∀ i ∈ s, h i ≤ h i * h i)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (h i) (h j)) :
    ∑ i ∈ s, h i ≤ (∑ i ∈ s, h i) * ∑ i ∈ s, h i := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact (hg i hi).trans (Finset.single_le_sum (f := fun j ↦ h i * h j)
    (fun j hj ↦ ((hp i hi).mul_of_commute (hp j hj) (hc i hi j hj)).nonneg) hi)

/-- A positive semidefinite matrix with `H ≤ H²` has no eigenvalue strictly between zero and one:
`1 - Π_{ker H} ≤ H`. Bravyi, Hastings and Michalakis, arXiv:1001.0344, Section `subs:ffc`, state the
unit gap in the form `G² ≥ G`. -/
theorem one_sub_kernelProjection_le_of_le_mul_self {H : Matrix n n ℂ} (hH : H.PosSemidef)
    (h : H ≤ H * H) : 1 - kernelProjection H ≤ H := by
  have hfin : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ H) := fun f ↦
    (finite_real_spectrum (A := H)).continuousOn f
  have hsa : IsSelfAdjoint H := hH.isHermitian.isSelfAdjoint
  have h0 : ∀ t ∈ spectrum ℝ H, 0 ≤ t := fun t ht ↦ spectrum_nonneg_of_nonneg hH.nonneg ht
  have h1 : ∀ t ∈ spectrum ℝ H, 0 ≤ t * t - t := by
    rw [← cfc_nonneg_iff (fun t : ℝ ↦ t * t - t) H (hfin _) hsa,
      cfc_sub (fun t : ℝ ↦ t * t) (fun t ↦ t) H (hfin _) (hfin _),
      cfc_mul (fun t : ℝ ↦ t) (fun t ↦ t) H (hfin _) (hfin _), cfc_id' ℝ H (ha := hsa)]
    exact sub_nonneg.mpr h
  rw [kernelProjection, ← cfc_one ℝ H (ha := hsa), ← cfc_sub _ _ H (hfin _) (hfin _)]
  conv_rhs => rw [← cfc_id' ℝ H (ha := hsa)]
  refine cfc_mono (fun t ht ↦ ?_) (hfin _) (hfin _)
  by_cases ht0 : t = 0
  · simp [ht0]
  · have h2 : 0 < t := lt_of_le_of_ne (h0 t ht) (Ne.symm ht0)
    simp only [Pi.one_apply, ht0, ite_false, sub_zero]
    nlinarith [h1 t ht]

/-- **A sum of commuting terms of gap one has gap one**: `1 - Π_{ker H} ≤ H` for `H = ∑ᵢ hᵢ` if the
`hᵢ` are pairwise commuting positive semidefinite matrices with `hᵢ ≤ hᵢ²`, for instance
projections. -/
theorem one_sub_kernelProjection_sum_le {ι : Type*} (s : Finset ι) {h : ι → Matrix n n ℂ}
    (hp : ∀ i ∈ s, (h i).PosSemidef) (hg : ∀ i ∈ s, h i ≤ h i * h i)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (h i) (h j)) :
    1 - kernelProjection (∑ i ∈ s, h i) ≤ ∑ i ∈ s, h i :=
  one_sub_kernelProjection_le_of_le_mul_self
    (nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i hi ↦ (hp i hi).nonneg))
    (sum_le_sum_mul_sum_of_commute s hp hg hc)

end Matrix
