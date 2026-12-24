/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.KernelGap
public import QICLean.Analysis.Order.PosSemidefCommute

/-!
# The gap from the square of a Hamiltonian

A positive semidefinite matrix `H` with a nonzero kernel and `δ H ≤ H²` has the gap `δ` above
its ground energy `0`. In particular a sum of commuting projections with a common zero vector
has the gap `1`.

## Main results

* `ManyBody.isGapped_zero_of_smul_le_mul_self`
* `ManyBody.smul_le_mul_self_of_forall_hasEigenvalue` — the converse.
* `ManyBody.isGapped_zero_sum_of_commute`
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.L2Operator

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `H ≥ 0` and `δ H ≤ H²`, then every eigenvalue of `H` other than `0` is at least `δ`. -/
theorem forall_hasEigenvalue_of_smul_le_mul_self {H : Matrix n n ℂ} (hH : H.PosSemidef) {δ : ℝ}
    (h : (δ : ℂ) • H ≤ H * H) {μ : ℂ} (hμ : Module.End.HasEigenvalue (toEuclideanLin H) μ) :
    μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨k, rfl⟩ := hH.isHermitian.hasEigenvalue_toEuclideanLin_iff.mp hμ
  set r := hH.isHermitian.eigenvalues k with hr
  have hr0 : 0 ≤ r := hH.eigenvalues_nonneg k
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hHv : H *ᵥ v.ofLp = (r : ℂ) • v.ofLp := congrArg WithLp.ofLp hv.apply_eq_smul
  have h1 := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v.ofLp
  have h2 : (H * H - (δ : ℂ) • H) *ᵥ v.ofLp = ((r * (r - δ) : ℝ) : ℂ) • v.ofLp := by
    rw [sub_mulVec, ← mulVec_mulVec, hHv, mulVec_smul, hHv, smul_mulVec, hHv]
    push_cast; module
  have h3 : 0 < star v.ofLp ⬝ᵥ v.ofLp :=
    dotProduct_star_self_pos_iff.mpr fun h4 ↦ hv.2 (WithLp.ofLp_injective 2 h4)
  rw [h2, dotProduct_smul, smul_eq_mul] at h1
  have h4 : (0 : ℂ) ≤ ((r * (r - δ) : ℝ) : ℂ) := le_of_mul_le_mul_right (by rwa [zero_mul]) h3
  have h5 : 0 ≤ r * (r - δ) := by exact_mod_cast h4
  rcases hr0.eq_or_lt with h6 | h6
  · left; exact_mod_cast h6.symm
  · right
    have h7 := (mul_nonneg_iff_of_pos_left h6).mp h5
    exact_mod_cast sub_nonneg.mp h7

/-- If every eigenvalue of `H ≥ 0` other than `0` is at least `δ`, then `δ H ≤ H²`. -/
theorem smul_le_mul_self_of_forall_hasEigenvalue {H : Matrix n n ℂ} (hH : H.PosSemidef) {δ : ℝ}
    (h : ∀ μ : ℂ, Module.End.HasEigenvalue (toEuclideanLin H) μ → μ = 0 ∨ (δ : ℂ) ≤ μ) :
    (δ : ℂ) • H ≤ H * H := by
  have hsa : IsSelfAdjoint H := hH.isHermitian.isSelfAdjoint
  have h1 : H * H - (δ : ℂ) • H = cfc (fun x : ℝ ↦ x * x - δ * x) H := by
    rw [cfc_sub (fun x : ℝ ↦ x * x) (fun x ↦ δ * x) H, cfc_mul (fun x : ℝ ↦ x) (fun x ↦ x) H,
      cfc_const_mul δ (fun x : ℝ ↦ x) H, cfc_id' ℝ H, Complex.coe_smul]
  rw [← sub_nonneg, h1]
  refine cfc_nonneg fun x hx ↦ ?_
  rw [hH.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨k, rfl⟩ := hx
  have h2 := h _ (hH.isHermitian.hasEigenvalue_toEuclideanLin_iff.mpr ⟨k, rfl⟩)
  have h3 : 0 ≤ hH.isHermitian.eigenvalues k := hH.eigenvalues_nonneg k
  rcases h2 with h2 | h2
  · have : hH.isHermitian.eigenvalues k = 0 := by exact_mod_cast h2
    simp [this]
  · have : δ ≤ hH.isHermitian.eigenvalues k := by exact_mod_cast h2
    nlinarith

/-- **The gap from the square.** If `H ≥ 0` has a nonzero kernel and `δ H ≤ H²`, then `H` has
the gap `δ` at `0`. -/
theorem isGapped_zero_of_smul_le_mul_self {H : Matrix n n ℂ} (hH : H.PosSemidef) {δ : ℝ}
    (h0 : groundSpace H 0 ≠ ⊥) (h : (δ : ℂ) • H ≤ H * H) : IsGapped H 0 δ :=
  isGapped_zero_iff.mpr ⟨h0, fun _ hμ ↦ forall_hasEigenvalue_of_smul_le_mul_self hH h hμ⟩

section Projections

variable {ι : Type*} {P : ι → Matrix n n ℂ} (hP : ∀ i, IsStarProjection (P i))
  (hc : ∀ i j, Commute (P i) (P j)) (s : Finset ι)

include hP hc

omit [DecidableEq n] in
/-- A sum of commuting projections is at most its square. -/
theorem sum_le_sum_mul_sum_of_commute :
    ∑ i ∈ s, P i ≤ (∑ i ∈ s, P i) * ∑ i ∈ s, P i := by
  classical
  have hpos : ∀ i, (P i).PosSemidef := fun i ↦ nonneg_iff_posSemidef.mp (hP i).nonneg
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hi, (hP i).isIdempotentElem.eq]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ ?_)
  exact (Matrix.PosSemidef.mul_of_commute (hpos i) (hpos j) (hc i j).eq).nonneg

/-- The nonzero eigenvalues of a sum of commuting projections are at least `1`. -/
theorem forall_hasEigenvalue_sum_of_commute {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (toEuclideanLin (∑ i ∈ s, P i)) μ) :
    μ = 0 ∨ ((1 : ℝ) : ℂ) ≤ μ :=
  forall_hasEigenvalue_of_smul_le_mul_self
    (posSemidef_sum _ fun i _ ↦ nonneg_iff_posSemidef.mp (hP i).nonneg)
    (by rw [Complex.ofReal_one, one_smul]; exact sum_le_sum_mul_sum_of_commute hP hc s) hμ

/-- A sum of commuting projections with a common zero vector has the gap `1`. -/
theorem isGapped_zero_sum_of_commute (h0 : groundSpace (∑ i ∈ s, P i) 0 ≠ ⊥) :
    IsGapped (∑ i ∈ s, P i) 0 1 :=
  isGapped_zero_iff.mpr ⟨h0, fun _ hμ ↦ forall_hasEigenvalue_sum_of_commute hP hc s hμ⟩

end Projections

end ManyBody
