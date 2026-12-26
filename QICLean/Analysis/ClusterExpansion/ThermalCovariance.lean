/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import QICLean.Analysis.ClusterExpansion.ClusterPart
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

Let `y_k`, `k ∈ κ`, be Hermitian matrices with `‖y_k‖ ≤ c` and `y_k ≥ -m`, `m ≥ 0`, and write
`Y_S = ∑_{k ∈ S} y_k` for a set `S` of terms. For matrices `A`, `B` and `p + q = 1`, the function

`g(S) = Tr(A e^{pY_S} B e^{qY_S}) Tr e^{Y_S} - Tr(A e^{Y_S}) Tr(B e^{Y_S})`

is `(Tr e^{Y_S})²` times the generalized covariance of `A` and `B` in the state proportional to
`e^{Y_S}`. It is half the trace `Tr(Â e^{pŶ_S} B̂ e^{qŶ_S})` on two copies of the system, with
`Â = A ⊗ 1 - 1 ⊗ A` and `Ŷ_S = Y_S ⊗ 1 + 1 ⊗ Y_S`. Hence its part at a cluster `C` with boundary
`∂C` is at most `2 ‖A‖ ‖B‖ (e^{2c} - 1)^{|C|} e^{2m |C ∪ ∂C|} (Tr e^Y)²`, and if `g`
vanishes on the sets of terms that do not connect `A` with `B`, the inclusion and exclusion over the
connecting clusters bounds it.

Switching off the terms of a cluster and of its boundary costs a factor `e^m` for each term, where
`y_k ≥ -m`. For positive terms the boundary costs nothing. The terms `-β h_k` of a Hamiltonian with
`‖h_k‖ ≤ J` have `m = c = |β| J`; after `|β| J` times the identity is added to each of them,
`m = 0` and `c = 2 |β| J`.

## Main results

* `ClusterExpansion.re_trace_exp_sum_le`: the cost of removing terms.
* `ClusterExpansion.norm_setPart_trace_mul_exp_mul_exp_le`: the part at one cluster of
  `Tr(O₁ e^{pY_S} O₂ e^{qY_S})`.
* `ClusterExpansion.norm_trace_mul_clusterPart_neg_one_le`: the cluster part of `e^Y`.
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

/-- **Removing terms bounded below.** For Hermitian terms `y_k ≥ -m`, removing the terms outside
`S` costs at most a factor `e^m` for each:
`Tr e^{Y_S} ≤ e^{m |Sᶜ|} Tr e^Y`. -/
theorem re_trace_exp_sum_le {y : κ → Matrix ι ι ℂ} (hherm : ∀ k, (y k).IsHermitian) {m : ℝ}
    (hy : ∀ k, 0 ≤ y k + m • 1) (S : Finset κ) :
    (NormedSpace.exp (∑ k ∈ S, y k)).trace.re ≤
      Real.exp (m * #Sᶜ) * (NormedSpace.exp (∑ k, y k)).trace.re := by
  have hsum : ∀ S : Finset κ, (∑ k ∈ S, y k).IsHermitian := fun S ↦
    (isSelfAdjoint_sum S fun k _ ↦ (hherm k).isSelfAdjoint).isHermitian
  set t : ℝ := m * #Sᶜ
  have hle : ∑ k ∈ S, y k ≤ ∑ k, y k + t • 1 := by
    have h : 0 ≤ ∑ k ∈ Sᶜ, (y k + m • 1) := sum_nonneg fun k _ ↦ hy k
    rw [sum_add_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm] at h
    rw [← sum_add_sum_compl S y, add_assoc]
    exact le_add_of_nonneg_right h
  have ht : (t • (1 : Matrix ι ι ℂ)).IsHermitian :=
    Matrix.isHermitian_one.smul (IsSelfAdjoint.all t)
  refine ((hsum S).re_trace_exp_le ((hsum univ).add ht) hle).trans_eq ?_
  rw [exp_add_smul_one, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

/-- **One cluster between two thermal factors.** For Hermitian terms `y_k ≥ -m` with
`‖y_k‖ ≤ c`, `p, q ≥ 0` with `p + q = 1`, and disjoint `B`, `C`, the part at `C` with boundary `B`
of `S ↦ Tr(O₁ e^{pY_S} O₂ e^{qY_S})` is at most
`‖O₁‖ ‖O₂‖ Tr e^Y (e^c - 1)^{|C|} e^{m |B ∪ C|}`. For positive semidefinite terms, `m = 0` and the
boundary does not enter. -/
theorem norm_setPart_trace_mul_exp_mul_exp_le {y : κ → Matrix ι ι ℂ}
    (hherm : ∀ k, (y k).IsHermitian) {m : ℝ} (hy : ∀ k, 0 ≤ y k + m • 1) {c : ℝ}
    (hc : ∀ k, ‖y k‖ ≤ c) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (O₁ O₂ : Matrix ι ι ℂ) {B C : Finset κ} (hBC : Disjoint B C) :
    ‖setPart (fun S ↦ (O₁ * NormedSpace.exp (p • ∑ k ∈ S, y k) *
        (O₂ * NormedSpace.exp (q • ∑ k ∈ S, y k))).trace) B C‖ ≤
      ‖O₁‖ * ‖O₂‖ * (NormedSpace.exp (∑ k, y k)).trace.re *
        ((Real.exp c - 1) ^ #C * Real.exp (m * #(B ∪ C))) := by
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
  have hmono := re_trace_exp_sum_le hherm hy (B ∪ C)ᶜ
  rw [compl_compl] at hmono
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
  calc _ ≤ ‖O₁‖ * ‖O₂‖ * (Real.exp c - 1) ^ #C *
          (Real.exp (m * #(B ∪ C)) * (NormedSpace.exp (∑ k, y k)).trace.re) := by
        have := hYR.re_trace_exp_nonneg
        have := h0.trans hprod
        gcongr
    _ = _ := by ring

/-- **The cluster part of an exponential.** For Hermitian terms `y_k ≥ -m` with `‖y_k‖ ≤ c`, and
disjoint `B`, `C`, the cluster part `ρ(C)` of `e^Y`, `Y = ∑_k y_k`, with boundary `B` satisfies
`|Tr(O ρ(C))| ≤ ‖O‖ Tr e^Y (e^c - 1)^{|C|} e^{m |B ∪ C|}`. -/
theorem norm_trace_mul_clusterPart_neg_one_le [Nonempty ι] {y : κ → Matrix ι ι ℂ}
    (hherm : ∀ k, (y k).IsHermitian) {m : ℝ} (hy : ∀ k, 0 ≤ y k + m • 1) {c : ℝ}
    (hc : ∀ k, ‖y k‖ ≤ c) (O : Matrix ι ι ℂ) {B C : Finset κ} (hBC : Disjoint B C) :
    ‖(O * clusterPart (∑ k, y k) y B C (-1)).trace‖ ≤
      ‖O‖ * (NormedSpace.exp (∑ k, y k)).trace.re *
        ((Real.exp c - 1) ^ #C * Real.exp (m * #(B ∪ C))) := by
  have h := norm_setPart_trace_mul_exp_mul_exp_le hherm hy hc zero_le_one le_rfl (add_zero 1) O 1
    hBC
  rw [norm_one, mul_one] at h
  refine (congrArg norm ?_).trans_le h
  rw [clusterPart, setPart, Matrix.mul_sum, trace_sum]
  refine sum_congr rfl fun D hD ↦ ?_
  have hsum : ∑ k, y k - ∑ k ∈ B, y k - ∑ k ∈ D, y k = ∑ k ∈ (B ∪ D)ᶜ, y k := by
    rw [sub_sub, ← sum_union (hBC.mono_right (mem_powerset.1 hD)), sub_eq_iff_eq_add,
      sum_compl_add_sum]
  rw [hsum, neg_one_smul, neg_neg, one_smul, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
    Matrix.mul_one, Matrix.mul_smul, trace_smul, zsmul_eq_mul, smul_eq_mul]
  push_cast
  rfl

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

omit [Fintype κ] [DecidableEq κ] in
private theorem norm_kronecker_one_le (M : Matrix ι ι ℂ) :
    ‖M ⊗ₖ (1 : Matrix ι ι ℂ)‖ ≤ ‖M‖ ∧ ‖(1 : Matrix ι ι ℂ) ⊗ₖ M‖ ≤ ‖M‖ := by
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := (IsStarProjection.one _).norm_le
  rw [l2_opNorm_kronecker, l2_opNorm_kronecker]
  exact ⟨mul_le_of_le_one_right (norm_nonneg _) h1, mul_le_of_le_one_left (norm_nonneg _) h1⟩

/-- `‖M ⊗ 1 - 1 ⊗ M‖ ≤ 2 ‖M‖`. -/
theorem norm_kronecker_one_sub_le (M : Matrix ι ι ℂ) :
    ‖M ⊗ₖ (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ M‖ ≤ 2 * ‖M‖ :=
  (norm_sub_le _ _).trans (by linarith [(norm_kronecker_one_le M).1, (norm_kronecker_one_le M).2])

/-- `‖M ⊗ 1 + 1 ⊗ M‖ ≤ 2 ‖M‖`. -/
theorem norm_doubled_le (M : Matrix ι ι ℂ) :
    ‖M ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ M‖ ≤ 2 * ‖M‖ :=
  (norm_add_le _ _).trans (by linarith [(norm_kronecker_one_le M).1, (norm_kronecker_one_le M).2])

omit [Fintype ι] in
theorem isHermitian_doubled {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (M ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ M).IsHermitian := by
  simp only [IsHermitian, conjTranspose_add, conjTranspose_kronecker, conjTranspose_one, hM.eq]

omit [DecidableEq κ] in
/-- On two copies of the system the trace of the exponential is `(Tr e^Y)²`. -/
theorem trace_re_exp_sum_doubled {y : κ → Matrix ι ι ℂ} (hherm : ∀ k, (y k).IsHermitian) :
    (NormedSpace.exp (∑ k, (y k ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ y k))).trace.re =
      (NormedSpace.exp (∑ k, y k)).trace.re ^ 2 := by
  have hY : (∑ k, y k).IsHermitian := isSelfAdjoint_sum _ fun k _ ↦ (hherm k).isSelfAdjoint
  have him : (NormedSpace.exp (∑ k, y k)).trace.im = 0 := by
    have h := congrArg trace hY.exp.eq
    rw [trace_conjTranspose] at h
    exact Complex.conj_eq_iff_im.mp h
  rw [sum_doubled, exp_kronecker_sum, trace_kronecker, Complex.mul_re, him]
  ring

/-- **The weight of a family of clusters.** The terms in or next to the clusters of an admissible
family are counted at most once for each cluster, so `w^{|C|} e^{m |C ∪ ∂C|}` for the union of the
family is at most the product over the family. -/
theorem prod_weight_le (G : SimpleGraph κ) [DecidableRel G.Adj] {w m : ℝ}
    (hw : 0 ≤ w) (hm : 0 ≤ m) {U : Finset (Finset κ)} (hU : IsAdmissible G U)
    (hconn : ∀ C ∈ U, (G.induce (C : Set κ)).Connected) :
    w ^ #(U.biUnion id) * Real.exp (m * #(U.biUnion (boundary G) ∪ U.biUnion id)) ≤
      ∏ C ∈ U, w ^ #C * Real.exp (m * #(C ∪ boundary G C)) := by
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, card_biUnion_of_admissible G hU hconn,
    ← Real.exp_sum, ← mul_sum]
  gcongr
  have h : U.biUnion (boundary G) ∪ U.biUnion id = U.biUnion fun C ↦ C ∪ boundary G C := by
    ext k
    simp only [mem_union, mem_biUnion, id_eq]
    grind
  rw [h]
  exact_mod_cast card_biUnion_le

/-- **Decay of thermal correlations by the connecting clusters.** Let `y_k ≥ -m`, `m ≥ 0`, be
Hermitian with `‖y_k‖ ≤ c`, let `p, q ≥ 0` with `p + q = 1`, and let largeness of a set of terms
pass to larger sets. If `thermalCovarianceNumerator` vanishes on every set of terms without a large
cluster, then on the set of all terms it is at most
`2 ‖A‖ ‖B‖ (Tr e^Y)² (exp(∑_C (e^{2c} - 1)^{|C|} e^{2m |C ∪ ∂C|}) - 1)`, with `C` over the large
connected sets and `∂C` the set of terms outside `C` adjacent to `C`. -/
theorem norm_thermalCovarianceNumerator_le (G : SimpleGraph κ) [DecidableRel G.Adj]
    {large : Finset κ → Prop} (hlarge : ∀ C C', C ⊆ C' → large C → large C')
    {y : κ → Matrix ι ι ℂ} (hherm : ∀ k, (y k).IsHermitian) {m : ℝ} (hm : 0 ≤ m)
    (hy : ∀ k, 0 ≤ y k + m • 1) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ k, ‖y k‖ ≤ c)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (A B : Matrix ι ι ℂ)
    (hvan : ∀ D, NoLargeCluster G large D → thermalCovarianceNumerator y p q A B D = 0) :
    ‖thermalCovarianceNumerator y p q A B univ‖ ≤
      2 * ‖A‖ * ‖B‖ * (NormedSpace.exp (∑ k, y k)).trace.re ^ 2 *
        (Real.exp (∑ C ∈ largeConnected G large,
          (Real.exp (2 * c) - 1) ^ #C * Real.exp (2 * m * #(C ∪ boundary G C))) - 1) := by
  let z : κ → Matrix (ι × ι) (ι × ι) ℂ := fun k ↦
    y k ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ y k
  have hzh : ∀ k, (z k).IsHermitian := fun k ↦ isHermitian_doubled (hherm k)
  have hz : ∀ k, 0 ≤ z k + (2 * m) • 1 := fun k ↦ by
    have := Matrix.nonneg_iff_posSemidef.mp (hy k)
    have h := add_nonneg (this.kronecker PosSemidef.one).nonneg
      (PosSemidef.one.kronecker this).nonneg
    convert h using 1
    simp only [z, add_kronecker, kronecker_add, smul_kronecker, kronecker_smul, one_kronecker_one,
      two_mul, add_smul]
    abel
  have hzc : ∀ k, ‖z k‖ ≤ 2 * c := fun k ↦
    (norm_doubled_le (y k)).trans (by linarith [hc k])
  have hw : 0 ≤ Real.exp (2 * c) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
  have hg := norm_le_exp_sum_largeConnected_sub_one G hlarge
    (g := fun S ↦ ((A ⊗ₖ (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ A) *
        NormedSpace.exp (p • ∑ k ∈ S, z k) *
      ((B ⊗ₖ (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ B) *
        NormedSpace.exp (q • ∑ k ∈ S, z k))).trace)
    (fun D hD ↦ by rw [trace_doubled_eq y hpq, hvan D hD, mul_zero])
    (K := 2 * ‖A‖ * (2 * ‖B‖) * (NormedSpace.exp (∑ k, y k)).trace.re ^ 2)
    (by positivity) (f := fun C ↦
      (Real.exp (2 * c) - 1) ^ #C * Real.exp (2 * m * #(C ∪ boundary G C)))
    (fun C ↦ by positivity) fun U hU hadm ↦ by
      refine (norm_setPart_trace_mul_exp_mul_exp_le hzh hz hzc hp hq hpq _ _ hadm).trans ?_
      rw [trace_re_exp_sum_doubled hherm]
      gcongr
      exacts [norm_kronecker_one_sub_le A, norm_kronecker_one_sub_le B,
        prod_weight_le G hw (by positivity) hadm fun C hC ↦
        ((mem_largeConnected G).1 (hU hC)).1]
  rw [trace_doubled_eq y hpq, norm_mul, Complex.norm_ofNat] at hg
  linarith

end ClusterExpansion
