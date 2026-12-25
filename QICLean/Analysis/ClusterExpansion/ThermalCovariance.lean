/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import QICLean.Analysis.ClusterExpansion.SetFunction
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import QICLean.Analysis.Exponential.KroneckerExponential
import QICLean.Analysis.Exponential.TraceExpAlternatingSum
import QICLean.Analysis.Exponential.TraceExponentialPerturbation
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Analysis.Norm.ContractionChain
import QICLean.Analysis.Norm.KroneckerOperatorNorm

/-!
# The cluster expansion of thermal correlations

Let `y_k`, `k ∈ κ`, be positive semidefinite matrices with `‖y_k‖ ≤ c`, and write
`Y_S = ∑_{k ∈ S} y_k` for a set `S` of terms. For matrices `A`, `B` and `p + q = 1`, the function

`g(S) = Tr(A e^{pY_S} B e^{qY_S}) Tr e^{Y_S} - Tr(A e^{Y_S}) Tr(B e^{Y_S})`

is `(Tr e^{Y_S})²` times the generalized covariance of `A` and `B` in the state proportional to
`e^{Y_S}`. It is half the trace `Tr(Â e^{pŶ_S} B̂ e^{qŶ_S})` on two copies of the system, with
`Â = A ⊗ 1 - 1 ⊗ A` and `Ŷ_S = Y_S ⊗ 1 + 1 ⊗ Y_S`. Hence its part at a cluster `C` is at most
`2 ‖A‖ ‖B‖ (e^{2c} - 1)^{|C|} (Tr e^Y)²`, and if `g` vanishes on the sets of terms that do not
connect `A` with `B`, the inclusion and exclusion over the connecting clusters bounds it.

The terms being positive, `Tr e^{Y_S} ≤ Tr e^Y` for every set `S`, so switching off the boundary
of a cluster costs nothing. A Hamiltonian with terms of norm at most `J` has this form after a
multiple of the identity is added to each term, with `c = 2 |β| J`.

## Main results

* `ClusterExpansion.norm_setPart_trace_mul_exp_mul_exp_le`: the part at one cluster of
  `Tr(O₁ e^{pY_S} O₂ e^{qY_S})`.
* `ClusterExpansion.norm_thermalCovarianceNumerator_le`: the bound by the connecting clusters.

## References

* M. Kliesch, C. Gogolin, M. J. Kastoryano, A. Riera, J. Eisert, *Locality of temperature*,
  arXiv:1309.0816, Theorem `clustering` and its proof.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace ClusterExpansion

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **One cluster between two thermal factors.** For positive semidefinite terms `y_k` with
`‖y_k‖ ≤ c`, `p, q ≥ 0` with `p + q = 1`, and disjoint `B`, `C`, the part at `C` with boundary `B`
of `S ↦ Tr(O₁ e^{pY_S} O₂ e^{qY_S})` is at most `‖O₁‖ ‖O₂‖ Tr e^Y (e^c - 1)^{|C|}`. The boundary
does not enter, since `Tr e^{Y_S} ≤ Tr e^Y`. -/
theorem norm_setPart_trace_mul_exp_mul_exp_le {y : κ → Matrix ι ι ℂ} (hy : ∀ k, 0 ≤ y k) {c : ℝ}
    (hc : ∀ k, ‖y k‖ ≤ c) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (O₁ O₂ : Matrix ι ι ℂ) {B C : Finset κ} (hBC : Disjoint B C) :
    ‖setPart (fun S ↦ (O₁ * NormedSpace.exp (p • ∑ k ∈ S, y k) *
        (O₂ * NormedSpace.exp (q • ∑ k ∈ S, y k))).trace) B C‖ ≤
      ‖O₁‖ * ‖O₂‖ * (NormedSpace.exp (∑ k, y k)).trace.re * (Real.exp c - 1) ^ #C := by
  have hherm : ∀ k, (y k).IsHermitian := fun k ↦ (Matrix.nonneg_iff_posSemidef.mp (hy k)).1
  have hsum : ∀ S : Finset κ, (∑ k ∈ S, y k).IsHermitian := fun S ↦
    (isSelfAdjoint_sum S fun k _ ↦ (hherm k).isSelfAdjoint).isHermitian
  have hYR := hsum (B ∪ C)ᶜ
  -- The part as an alternating sum over the retained terms.
  have heq : setPart (fun S ↦ (O₁ * NormedSpace.exp (p • ∑ k ∈ S, y k) *
        (O₂ * NormedSpace.exp (q • ∑ k ∈ S, y k))).trace) B C =
      (∑ E ∈ C.powerset, (-1 : ℂ) ^ (#C - #E) •
        (O₁ * NormedSpace.exp (p • -(-(∑ k ∈ (B ∪ C)ᶜ, y k) + ∑ i ∈ E, -y i)) *
          (O₂ * NormedSpace.exp (q • -(-(∑ k ∈ (B ∪ C)ᶜ, y k) + ∑ i ∈ E, -y i))))).trace := by
    rw [setPart, trace_sum]
    refine sum_nbij' (fun D ↦ C \ D) (fun E ↦ C \ E) (fun D _ ↦ mem_powerset.2 sdiff_subset)
      (fun E _ ↦ mem_powerset.2 sdiff_subset)
      (fun D hD ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.1 hD))
      (fun E hE ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.1 hE)) fun D hD ↦ ?_
    have hD := mem_powerset.1 hD
    have hS : ∑ k ∈ (B ∪ D)ᶜ, y k =
        -(-(∑ k ∈ (B ∪ C)ᶜ, y k) + ∑ i ∈ C \ D, -y i) := by
      rw [sum_neg_distrib, neg_add, neg_neg, neg_neg, ← sum_union]
      · refine sum_congr ?_ fun _ _ ↦ rfl
        ext k
        have := @hD k
        have : k ∈ B → k ∉ C := fun h ↦ Finset.disjoint_left.mp hBC h
        simp only [mem_compl, mem_union, mem_sdiff]
        tauto
      · exact Finset.disjoint_left.mpr fun k hk hkC ↦ Finset.mem_compl.mp hk
          (mem_union_right _ (mem_sdiff.mp hkC).1)
    rw [hS, card_sdiff_of_subset hD, Nat.sub_sub_self (card_le_card hD), trace_smul,
      ← Int.cast_smul_eq_zsmul ℂ]
    push_cast
    rfl
  have hle : ∑ k ∈ (B ∪ C)ᶜ, y k ≤ ∑ k, y k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ ↦ hy k
  have hmono := hYR.re_trace_exp_le (hsum univ) hle
  have hprod : ∏ i ∈ C, (Real.exp ‖-y i‖ - 1) ≤ (Real.exp c - 1) ^ #C := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun i _ ↦ sub_nonneg.2 (Real.one_le_exp (norm_nonneg _)))
      fun i _ ↦ by rw [norm_neg]; gcongr; exact hc i
  have h0 : 0 ≤ ∏ i ∈ C, (Real.exp ‖-y i‖ - 1) :=
    prod_nonneg fun i _ ↦ sub_nonneg.2 (Real.one_le_exp (norm_nonneg _))
  rw [heq]
  refine (norm_trace_sum_powerset_mul_exp_mul_mul_exp_le C hYR.neg (fun i ↦ -y i)
    (fun i _ ↦ (hherm i).neg) hp hq hpq O₁ O₂).trans ?_
  rw [neg_neg]
  calc _ ≤ ‖O₁‖ * ‖O₂‖ * (Real.exp c - 1) ^ #C * (NormedSpace.exp (∑ k, y k)).trace.re := by
        have := hYR.re_trace_exp_nonneg
        have := h0.trans hprod
        gcongr
    _ = _ := by ring

/-- `(Tr e^{Y_S})²` times the generalized covariance of `A` and `B` in the state proportional to
`e^{Y_S}`, where `Y_S = ∑_{k ∈ S} y_k`:
`Tr(A e^{pY_S} B e^{qY_S}) Tr e^{Y_S} - Tr(A e^{Y_S}) Tr(B e^{Y_S})`, used for `p + q = 1`. -/
noncomputable def thermalCovarianceNumerator (y : κ → Matrix ι ι ℂ) (p q : ℝ)
    (A B : Matrix ι ι ℂ) (S : Finset κ) : ℂ :=
  (A * NormedSpace.exp (p • ∑ k ∈ S, y k) * (B * NormedSpace.exp (q • ∑ k ∈ S, y k))).trace *
      (NormedSpace.exp (∑ k ∈ S, y k)).trace -
    (A * NormedSpace.exp (∑ k ∈ S, y k)).trace * (B * NormedSpace.exp (∑ k ∈ S, y k)).trace

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
private theorem sum_doubled (y : κ → Matrix ι ι ℂ) (S : Finset κ) :
    ∑ k ∈ S, (y k ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ y k) =
      (∑ k ∈ S, y k) ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ ∑ k ∈ S, y k := by
  rw [sum_add_distrib]
  congr 1
  · ext i j; simp [Matrix.sum_apply, sum_mul]
  · ext i j; simp [Matrix.sum_apply, mul_sum]

omit [Fintype κ] [DecidableEq κ] in
/-- **The covariance on two copies** (Hastings' doubling, used in arXiv:1309.0816 for the
generalized covariance). With `Â = A ⊗ 1 - 1 ⊗ A` and `ŷ_k = y_k ⊗ 1 + 1 ⊗ y_k`,
`Tr(Â e^{pŶ_S} B̂ e^{qŶ_S})` is twice `thermalCovarianceNumerator`. -/
theorem trace_doubled_eq (y : κ → Matrix ι ι ℂ) {p q : ℝ} (hpq : p + q = 1)
    (A B : Matrix ι ι ℂ) (S : Finset κ) :
    ((A ⊗ₖ (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ A) *
        NormedSpace.exp (p • ∑ k ∈ S, (y k ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ y k)) *
      ((B ⊗ₖ (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ B) *
        NormedSpace.exp
          (q • ∑ k ∈ S, (y k ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ y k)))).trace =
      2 * thermalCovarianceNumerator y p q A B S := by
  set Y := ∑ k ∈ S, y k with hY
  have hexp : ∀ r : ℝ, NormedSpace.exp
      (r • (Y ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ Y)) =
        NormedSpace.exp (r • Y) ⊗ₖ NormedSpace.exp (r • Y) := fun r ↦ by
    rw [smul_add, ← smul_kronecker, ← kronecker_smul, exp_kronecker_sum]
  have hPQ : NormedSpace.exp (p • Y) * NormedSpace.exp (q • Y) = NormedSpace.exp Y := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Y).smul_left p).smul_right q), ← add_smul,
      hpq, one_smul]
  have hQP : NormedSpace.exp (q • Y) * NormedSpace.exp (p • Y) = NormedSpace.exp Y := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Y).smul_left q).smul_right p), ← add_smul,
      add_comm q, hpq, one_smul]
  rw [thermalCovarianceNumerator, sum_doubled, ← hY, hexp, hexp]
  set P := NormedSpace.exp (p • Y)
  set Q := NormedSpace.exp (q • Y)
  have h1 : (P * (B * Q)).trace = (B * NormedSpace.exp Y).trace := by
    rw [trace_mul_comm, Matrix.mul_assoc, hQP]
  have h2 : A * P * Q = A * NormedSpace.exp Y := by rw [Matrix.mul_assoc, hPQ]
  simp only [Matrix.sub_mul, Matrix.mul_sub, ← mul_kronecker_mul, Matrix.one_mul, trace_sub,
    trace_kronecker, h1, h2, hPQ]
  ring

/-- **Decay of thermal correlations by the connecting clusters.** Let `y_k` be positive
semidefinite with `‖y_k‖ ≤ c`, let `p, q ≥ 0` with `p + q = 1`, and let largeness of a set of terms
pass to larger sets. If `thermalCovarianceNumerator` vanishes on every set of terms without a large
cluster, then on the set of all terms it is at most
`2 ‖A‖ ‖B‖ (Tr e^Y)² (exp(∑_C (e^{2c} - 1)^{|C|}) - 1)`, with `C` over the large connected sets. -/
theorem norm_thermalCovarianceNumerator_le (G : SimpleGraph κ) [DecidableRel G.Adj]
    {large : Finset κ → Prop} (hlarge : ∀ C C', C ⊆ C' → large C → large C')
    {y : κ → Matrix ι ι ℂ} (hy : ∀ k, 0 ≤ y k) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ k, ‖y k‖ ≤ c)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (A B : Matrix ι ι ℂ)
    (hvan : ∀ D, NoLargeCluster G large D → thermalCovarianceNumerator y p q A B D = 0) :
    ‖thermalCovarianceNumerator y p q A B univ‖ ≤
      2 * ‖A‖ * ‖B‖ * (NormedSpace.exp (∑ k, y k)).trace.re ^ 2 *
        (Real.exp (∑ C ∈ largeConnected G large, (Real.exp (2 * c) - 1) ^ #C) - 1) := by
  have h2 : ∀ M : Matrix ι ι ℂ, ‖M ⊗ₖ (1 : Matrix ι ι ℂ)‖ ≤ ‖M‖ ∧
      ‖(1 : Matrix ι ι ℂ) ⊗ₖ M‖ ≤ ‖M‖ := fun M ↦ by
    have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := (IsStarProjection.one _).norm_le
    rw [l2_opNorm_kronecker, l2_opNorm_kronecker]
    exact ⟨mul_le_of_le_one_right (norm_nonneg _) h1, mul_le_of_le_one_left (norm_nonneg _) h1⟩
  have hdiff : ∀ M : Matrix ι ι ℂ,
      ‖M ⊗ₖ (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ M‖ ≤ 2 * ‖M‖ := fun M ↦
    (norm_sub_le _ _).trans (by linarith [(h2 M).1, (h2 M).2])
  let z : κ → Matrix (ι × ι) (ι × ι) ℂ := fun k ↦
    y k ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ y k
  have hz : ∀ k, 0 ≤ z k := fun k ↦ by
    have := Matrix.nonneg_iff_posSemidef.mp (hy k)
    exact add_nonneg (this.kronecker PosSemidef.one).nonneg (PosSemidef.one.kronecker this).nonneg
  have hzc : ∀ k, ‖z k‖ ≤ 2 * c := fun k ↦
    (norm_add_le _ _).trans (by linarith [(h2 (y k)).1, (h2 (y k)).2, hc k])
  have hw : 0 ≤ Real.exp (2 * c) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
  -- The trace of the exponential of the doubled terms.
  have hY : (∑ k, y k).IsHermitian :=
    (isSelfAdjoint_sum _ fun k _ ↦ (Matrix.nonneg_iff_posSemidef.mp (hy k)).1.isSelfAdjoint)
  have hZ : (NormedSpace.exp (∑ k, z k)).trace.re = (NormedSpace.exp (∑ k, y k)).trace.re ^ 2 := by
    have him : (NormedSpace.exp (∑ k, y k)).trace.im = 0 := by
      have h := congrArg trace hY.exp.eq
      rw [trace_conjTranspose] at h
      exact Complex.conj_eq_iff_im.mp h
    rw [sum_doubled, exp_kronecker_sum, trace_kronecker, Complex.mul_re, him]
    ring
  have hg := norm_le_exp_sum_largeConnected_sub_one G hlarge
    (g := fun S ↦ ((A ⊗ₖ (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ A) *
        NormedSpace.exp (p • ∑ k ∈ S, z k) *
      ((B ⊗ₖ (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ B) *
        NormedSpace.exp (q • ∑ k ∈ S, z k))).trace)
    (fun D hD ↦ by rw [trace_doubled_eq y hpq, hvan D hD, mul_zero])
    (K := 2 * ‖A‖ * (2 * ‖B‖) * (NormedSpace.exp (∑ k, y k)).trace.re ^ 2)
    (by positivity) hw fun B' C hBC ↦ by
      refine (norm_setPart_trace_mul_exp_mul_exp_le hz hzc hp hq hpq _ _ hBC).trans ?_
      rw [hZ]
      gcongr
      exacts [hdiff A, hdiff B]
  rw [trace_doubled_eq y hpq, norm_mul, Complex.norm_ofNat] at hg
  linarith

end ClusterExpansion
