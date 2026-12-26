/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Matrix.PosDef
import QICLean.Analysis.Order.DensityMatrix

/-!
# Uniqueness of a density matrix eigenvector above one half

For a positive semidefinite matrix of trace one, an eigenvalue larger than one half has
multiplicity one. Thus any two unit eigenvectors with eigenvalues larger than one half have
the same eigenvalue and differ by a complex scalar of norm one. This follows from a bound for any
eigenvalue `μ`: on the orthogonal complement of its eigenvector the matrix has norm at most `1 - μ`.

This is an auxiliary spectral fact for the choice of the leading eigenvector in Landau,
Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`, Lemma `l:leading`, lines 493–505.
It depends only on the density matrix, without a Hamiltonian or ground vector.

## Main results

* `Matrix.PosSemidef.exists_unit_eigenvector_max_eigenvalue`: A unit eigenvector for the largest
  eigenvalue of a density matrix.
-/

@[expose] public section

section DominantEigenvectorUniqueness

open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n]

/-- On the orthogonal complement of a unit eigenvector with eigenvalue `μ`, a trace-one positive
matrix contracts by at most the remaining spectral mass `1 - μ`: there it agrees with
`σ - μ |u⟩⟨u|`, which is positive semidefinite with trace `1 - μ`. -/
theorem PosSemidef.norm_toEuclideanLin_apply_le_one_sub_eigenvalue_of_orthogonal
    [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1)
    {u : EuclideanSpace ℂ n} {μ : ℝ} (hu : ‖u‖ = 1)
    (huσ : σ *ᵥ WithLp.ofLp u = (μ : ℂ) • WithLp.ofLp u)
    {w : EuclideanSpace ℂ n} (huw : ⟪u, w⟫_ℂ = 0) :
    ‖toEuclideanLin σ w‖ ≤ (1 - μ) * ‖w‖ := by
  set v := WithLp.ofLp u
  set p := vecMulVec v (star v)
  have hv : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hu]
    simp
  have hσp : σ * p = (μ : ℂ) • p := by rw [mul_vecMulVec, huσ, smul_vecMulVec]
  have hpσ : p * σ = (μ : ℂ) • p := by
    simpa [p, hσ.isHermitian.eq, conjTranspose_mul, conjTranspose_vecMulVec] using
      congrArg (·ᴴ) hσp
  have hpp : p * p = p := by simp [p, vecMulVec_mul_vecMulVec, hv]
  have hτ : (σ - (μ : ℂ) • p).PosSemidef := by
    have h := hσ.conjTranspose_mul_mul_same (1 - p)
    have hp : pᴴ = p := by simp [p, conjTranspose_vecMulVec]
    simpa [hp, sub_mul, mul_sub, hσp, hpσ, hpp] using h
  have hw : toEuclideanLin σ w = toEuclideanLin (σ - (μ : ℂ) • p) w := by
    have hpw : p *ᵥ WithLp.ofLp w = 0 := by
      rw [vecMulVec_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, huw]
      simp
    apply WithLp.ofLp_injective 2
    simp [toLpLin_apply, smul_mulVec, hpw]
  have htrace : (σ - (μ : ℂ) • p).trace.re = 1 - μ := by
    simp [trace_sub, htr, p, trace_vecMulVec, dotProduct_comm v, hv]
  rw [hw]
  refine ((σ - (μ : ℂ) • p).l2_opNorm_mulVec w).trans ?_
  rw [← htrace]
  gcongr
  exact hτ.l2_opNorm_le_trace_re

/-- For a trace-one positive matrix, an eigenvalue `μ` leaves at most
`1 - μ` on the orthogonal complement of its unit eigenvector.  This is the
spectral separation used to certify a numerical leading eigenvector in LVV13,
`algo53.tex`, Lemma `l:leading`, lines 493--505. -/
theorem PosSemidef.re_inner_le_one_sub_eigenvalue_of_orthogonal
    [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1)
    {u : EuclideanSpace ℂ n} {μ : ℝ} (hu : ‖u‖ = 1)
    (huσ : σ *ᵥ WithLp.ofLp u = (μ : ℂ) • WithLp.ofLp u)
    {w : EuclideanSpace ℂ n} (huw : ⟪u, w⟫_ℂ = 0) :
    (⟪w, toEuclideanLin σ w⟫_ℂ).re ≤ (1 - μ) * ‖w‖ ^ 2 := by
  rw [sq, mul_left_comm]
  exact ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left
      (hσ.norm_toEuclideanLin_apply_le_one_sub_eigenvalue_of_orthogonal
        htr hu huσ huw) (norm_nonneg w))

/-- Two unit eigenvectors of a density matrix with eigenvalues larger than one half have
identical eigenvalues and differ by a unit complex phase. Auxiliary spectral uniqueness
for LVV13, `algo53.tex`, Lemma `l:leading`, lines 493–505. -/
theorem PosSemidef.eigenvalue_eq_and_exists_unit_smul_of_gt_half
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1)
    {u v : EuclideanSpace ℂ n} {μ ν : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huσ : σ *ᵥ WithLp.ofLp u = (μ : ℂ) • WithLp.ofLp u)
    (hvσ : σ *ᵥ WithLp.ofLp v = (ν : ℂ) • WithLp.ofLp v)
    (hμ : 1 / 2 < μ) (hν : 1 / 2 < ν) :
    μ = ν ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ v = z • u := by
  classical
  have key {α β : ℝ} {a b : EuclideanSpace ℂ n} (hα : 1 / 2 < α) (hβ : 1 / 2 < β) (ha : ‖a‖ = 1)
      (haσ : toEuclideanLin σ a = (α : ℂ) • a) (hbσ : toEuclideanLin σ b = (β : ℂ) • b)
      (hab : ⟪a, b⟫_ℂ = 0) : b = 0 := by
    have h := hσ.norm_toEuclideanLin_apply_le_one_sub_eigenvalue_of_orthogonal
      htr ha (congrArg WithLp.ofLp haσ) hab
    rw [hbσ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
    exact norm_le_zero_iff.mp (by nlinarith only [h, hα, hβ, norm_nonneg b])
  have huL : toEuclideanLin σ u = (μ : ℂ) • u := WithLp.ofLp_injective 2 huσ
  have hvL : toEuclideanLin σ v = (ν : ℂ) • v := WithLp.ofLp_injective 2 hvσ
  have hμν : μ = ν := by
    by_contra hne
    have h := isSymmetric_toEuclideanLin_iff.mpr hσ.isHermitian u v
    rw [huL, hvL, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
    have hz := key hμ hν hu huL hvL
      ((mul_eq_mul_right_iff.mp h).resolve_left (by exact_mod_cast hne))
    simp [hz] at hv
  subst hμν
  have hz := key (b := v - ⟪u, v⟫_ℂ • u) hμ hμ hu huL
    (by rw [map_sub, map_smul, huL, hvL, smul_sub, smul_comm])
    (by simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu])
  have hvu := sub_eq_zero.mp hz
  exact ⟨rfl, ⟪u, v⟫_ℂ, by simpa [hv, norm_smul, hu] using (congrArg norm hvu).symm, hvu⟩
end Matrix

end DominantEigenvectorUniqueness

section DensityMaxEigenvector

/-!
## A unit eigenvector for the largest eigenvalue of a density matrix

A positive semidefinite matrix of trace one has a unit eigenvector with a positive eigenvalue
at least as large as every real eigenvalue. The first vector of the sorted orthonormal
eigenbasis gives a choice determined by the density matrix alone.

This is an auxiliary spectral selection fact for Landau, Vazirani and Vidick,
arXiv:1307.5143v1, `algo53.tex`, Lemma `l:leading`, lines 493–505.
-/

open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n]

/-- A density matrix has a unit eigenvector for its largest eigenvalue, which is positive.
The maximum bounds every supplied real eigenvalue with a nonzero eigenvector.
Auxiliary spectral selection for LVV13, `algo53.tex`, Lemma `l:leading`, lines 493–505. -/
theorem PosSemidef.exists_unit_eigenvector_max_eigenvalue
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    ∃ (u : EuclideanSpace ℂ n) (μ₀ : ℝ), ‖u‖ = 1 ∧
      σ *ᵥ WithLp.ofLp u = (μ₀ : ℂ) • WithLp.ofLp u ∧ 0 < μ₀ ∧
      ∀ (μ : ℝ) (w : EuclideanSpace ℂ n), w ≠ 0 →
        σ *ᵥ WithLp.ofLp w = (μ : ℂ) • WithLp.ofLp w → μ ≤ μ₀ := by
  classical
  let hS := hσ.isHermitian
  have hsum : ∑ i, hS.eigenvalues i = 1 := by
    simpa [hS.trace_eq_sum_eigenvalues] using congrArg Complex.re htr
  obtain ⟨i, hi⟩ : ∃ i, 0 < hS.eigenvalues i := by
    have hpos : 0 < ∑ i, hS.eigenvalues i := by rw [hsum]; norm_num
    simpa only [Finset.mem_univ, true_and] using
      (Finset.sum_pos_iff_of_nonneg (fun i _ ↦ hσ.eigenvalues_nonneg i)).mp hpos
  have hdim : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨i⟩
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let k : Fin (Fintype.card n) := ⟨0, hdim⟩
  let mu := hS.eigenvalues₀ k
  have hmax (j : Fin (Fintype.card n)) : hS.eigenvalues₀ j ≤ mu := by
    apply hS.eigenvalues₀_antitone
    change 0 ≤ j.val
    exact Nat.zero_le _
  have heig : hS.eigenvalues (e k) = mu := by
    change hS.eigenvalues₀ (e.symm (e k)) = hS.eigenvalues₀ k
    rw [e.symm_apply_apply]
  have hpos : 0 < mu := by
    have hh := hmax (e.symm i)
    change hS.eigenvalues i ≤ mu at hh
    exact hi.trans_le hh
  refine ⟨hS.eigenvectorBasis (e k), mu, hS.eigenvectorBasis.orthonormal.1 _, ?_, hpos, ?_⟩
  · rw [← heig]
    exact (hS.mulVec_eigenvectorBasis (e k)).trans (Complex.coe_smul _ _).symm
  intro μ w hw hwσ
  have hwlin : toEuclideanLin σ w = (μ : ℂ) • w := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using hwσ
  have hev : Module.End.HasEigenvalue (toEuclideanLin σ) (μ : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hwlin, hw⟩
  obtain ⟨j, hj⟩ := (isSymmetric_toEuclideanLin_iff.mpr hS).exists_eigenvalues_eq
    finrank_euclideanSpace hev
  have heq : μ = hS.eigenvalues₀ j := Complex.ofReal_injective hj.symm
  rw [heq]
  exact hmax j

end Matrix

end DensityMaxEigenvector
