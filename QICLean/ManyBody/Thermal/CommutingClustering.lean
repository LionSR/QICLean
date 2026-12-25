/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.Locality
import QICLean.Analysis.ClusterExpansion.CommutingTerms
import QICLean.Entropy.Relative.LiebTraceExponential

/-!
# Clustering of correlations for commuting terms

For an interaction with pairwise commuting terms the correlations of the Gibbs state decay
exponentially as soon as `α (1 - e^{-4|β|J}) < 1`, where `α` is the growth constant of the supports
and `J` bounds the norms of the terms. This range contains the range `α (e^{4|β|J} - 1) < 1` of
`ManyBody.Interaction.norm_generalizedCovariance_le`. Stabilizer Hamiltonians and classical
Hamiltonians are of this form.

## Main results

* `ManyBody.Interaction.norm_trace_gibbsState_mul_sub_le_of_commute`: the decay of the covariance.
* `ManyBody.Interaction.traceNorm_regionMatrix_gibbsState_sub_truncated_le_of_commute`: locality of
  temperature.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Finset ManyBody.GlobalMarkov _root_.ClusterExpansion SimpleGraph

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V}

/-- **Clustering of correlations for commuting terms.** Let the terms of an interaction be
Hermitian, pairwise commuting and of norm at most `J`, let its supports have growth constant at
most `α`, and let `r = α (1 - e^{-4|β|J}) < 1`.
For `A` and `B` on disjoint regions of distance at least `L`,
`|Tr(ρ A B) - Tr(ρ A) Tr(ρ B)| ≤ 2 ‖A‖ ‖B‖ a r^L / (1 - r)`,
where `a` is the smaller number of terms crossing the boundary of one of the two regions. -/
theorem Interaction.norm_trace_gibbsState_mul_sub_le_of_commute (Φ : Interaction X T)
    (hΦ : ∀ k, (Φ.term k).IsHermitian) (hcomm : ∀ j k, Commute (Φ.term j) (Φ.term k))
    {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ k, ‖Φ.term k‖ ≤ J) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : HasGrowthConstant T α) {β : ℝ} (hr : α * (1 - Real.exp (-(4 * |β| * J))) < 1)
    {SA SB : Finset V} (hAB : Disjoint SA SB) {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X SA) (hB : B ∈ supportedOperators X SB)
    {L : ℕ} (hL : (L : ℕ∞) ≤ connectingDist T SA SB) :
    ‖(gibbsState β Φ.hamiltonian * (A * B)).trace -
        (gibbsState β Φ.hamiltonian * A).trace * (gibbsState β Φ.hamiltonian * B).trace‖ ≤
      2 * ‖A‖ * ‖B‖ * ((min #(crossingTerms T SA) #(crossingTerms T SB) : ℕ) *
        ((α * (1 - Real.exp (-(4 * |β| * J)))) ^ L /
          (1 - α * (1 - Real.exp (-(4 * |β| * J)))))) := by
  classical
  have hH := Φ.isHermitian_hamiltonian hΦ
  let y : κ → Matrix (Config X) (Config X) ℂ := fun k ↦ -β • Φ.term k
  have hyh : ∀ k, (y k).IsHermitian := fun k ↦ (hΦ k).smul (IsSelfAdjoint.all (-β))
  have hsum : -β • Φ.hamiltonian + (0 : ℝ) • 1 = ∑ k, y k := by
    rw [zero_smul, add_zero]
    exact smul_sum
  have hZ : 0 < (NormedSpace.exp (∑ k, y k)).trace.re :=
    (Complex.pos_iff.mp (Matrix.IsHermitian.posDef_exp
      (isSelfAdjoint_sum _ fun k _ ↦ (hyh k).isSelfAdjoint)).trace_pos).1
  have hcov := norm_thermalCovarianceNumerator_le_of_commute (overlapGraph T)
    (large := fun C ↦ (∃ k ∈ C, (T k ∩ SA).Nonempty) ∧ ∃ k ∈ C, (T k ∩ SB).Nonempty)
    (fun C C' h ↦ And.imp (Exists.imp fun _ ↦ And.imp_left (@h _))
      (Exists.imp fun _ ↦ And.imp_left (@h _)))
    hyh (fun j k ↦ ((hcomm j k).smul_left (-β)).smul_right (-β)) (c := |β| * J) (by positivity)
    (fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_mul_of_nonneg_left (hJ k) (abs_nonneg β)) A B
    fun D hD ↦ thermalCovarianceNumerator_eq_zero_of_noLargeCluster hAB hA hB
      (fun k ↦ Submodule.smul_of_tower_mem (Subalgebra.toSubmodule
        (supportedOperators X (T k)).toSubalgebra) (-β) (Φ.mem k)) (zero_add 1) hD
  have hS := sum_connects_pow_le hα0 hα
    (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))) hr hAB hL
    (F := largeConnected (overlapGraph T)
      fun C ↦ (∃ k ∈ C, (T k ∩ SA).Nonempty) ∧ ∃ k ∈ C, (T k ∩ SB).Nonempty)
    fun C hC ↦ (mem_largeConnected _).1 hC
  rw [← mul_assoc 4] at hcov
  rw [thermalCovarianceNumerator] at hcov
  rw [← generalizedCovariance_one (gibbsState_posDef β hH),
    generalizedCovariance_gibbsState_eq β _ hH hsum, sub_self, norm_div,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_iff₀ (by positivity)]
  refine hcov.trans ?_
  rw [mul_right_comm]
  gcongr

/-- **Locality of temperature for commuting terms.** Let the terms of an interaction be Hermitian,
pairwise commuting and of norm at most `J`, let its supports have growth constant at most `α`, and
let `r = α (1 - e^{-4|β|J}) < 1`. Let `S ⊆ B` be regions, and let `L ≥ 1` be at most the distance of
`S` and the set `∂B` of terms crossing the boundary of `B`. Then the reductions to `S` of the Gibbs
states of the Hamiltonian and of its truncation to `B` satisfy
`‖ρ^S - ρ_B^S‖₁ ≤ 2 |∂S| |∂B| |β| J r^L / (1 - r)`. The deleted terms commute with all the
Hamiltonians between the two, so only ordinary covariances enter. -/
theorem Interaction.traceNorm_regionMatrix_gibbsState_sub_truncated_le_of_commute
    (Φ : Interaction X T) (hΦ : ∀ k, (Φ.term k).IsHermitian)
    (hcomm : ∀ j k, Commute (Φ.term j) (Φ.term k)) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ k, ‖Φ.term k‖ ≤ J) {α : ℝ} (hα0 : 0 ≤ α) (hα : HasGrowthConstant T α) {β : ℝ}
    (hr : α * (1 - Real.exp (-(4 * |β| * J))) < 1) {S B : Finset V} (hSB : S ⊆ B)
    {L : ℕ} (hL1 : 0 < L) (hL : (L : ℕ∞) ≤ termsDist T S (crossingTerms T B)) :
    Matrix.traceNorm (regionMatrix (gibbsState β (Φ.partialHamiltonian {k | T k ⊆ B})) S -
        regionMatrix (gibbsState β Φ.hamiltonian) S) ≤
      2 * #(crossingTerms T S) * #(crossingTerms T B) * |β| * J *
        ((α * (1 - Real.exp (-(4 * |β| * J)))) ^ L /
          (1 - α * (1 - Real.exp (-(4 * |β| * J))))) := by
  set r := α * (1 - Real.exp (-(4 * |β| * J)))
  have hr0 : 0 ≤ r := mul_nonneg hα0
    (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))
  have h1r : 0 < 1 - r := sub_pos.2 hr
  refine traceNorm_regionMatrix_gibbsState_sub_le
    (isSelfAdjoint_sum _ fun k _ ↦ (hΦ k).isSelfAdjoint) (isHermitian_hamiltonian hΦ)
    (by positivity) fun A hA ↦ ?_
  refine (Φ.norm_trace_gibbsState_sub_truncated_le_of_covariance_le hΦ hJ
    (supportedOperators_mono hSB hA) (C := 2 * J * ‖A‖ * (#(crossingTerms T S) * (r ^ L / (1 - r))))
    fun Ψ hΨh hΨJ hΨ τ _ _ k hk ↦ ?_).trans_eq (by ring)
  have hc : ∀ i j, Commute (Ψ.term i) (Φ.term j) := fun i j ↦ by
    obtain ⟨s, hs⟩ := hΨ i
    rw [hs]
    exact (hcomm i j).smul_left s
  have hH : Commute Ψ.hamiltonian (Φ.term k) := Commute.sum_left _ _ _ fun i _ ↦ hc i k
  have hρ : Commute (gibbsState β Ψ.hamiltonian) (Φ.term k) :=
    ((hH.smul_left (-β)).exp_left).smul_left _
  have hdist : (L : ℕ∞) ≤ connectingDist T S (T k) := hL.trans (termsDist_le hk)
  have hdisj : Disjoint S (T k) :=
    disjoint_of_connectingDist_pos (lt_of_lt_of_le (by exact_mod_cast hL1) hdist)
  have hmin : ((min #(crossingTerms T (T k)) #(crossingTerms T S) : ℕ) : ℝ) ≤
      #(crossingTerms T S) := by exact_mod_cast min_le_right _ _
  rw [generalizedCovariance_eq_of_commute
    (gibbsState_posDef β (isHermitian_hamiltonian hΨh)) hρ]
  refine (Ψ.norm_trace_gibbsState_mul_sub_le_of_commute hΨh (fun i j ↦ ?_) hJ0 hΨJ hα0 hα hr
    hdisj.symm (Φ.mem k) hA (connectingDist_comm (T := T) S (T k) ▸ hdist)).trans ?_
  · obtain ⟨s, hs⟩ := hΨ j
    rw [hs]
    exact (hc i j).smul_right s
  · have := hJ k
    gcongr

end ManyBody
