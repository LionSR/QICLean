/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.ClusterExpansion.ThermalCovariance
public import QICLean.ManyBody.Thermal.ClusterWeight
public import QICLean.ManyBody.Thermal.ConnectingDistance
public import QICLean.ManyBody.Thermal.GeneralizedCovariance
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import QICLean.Analysis.ClusterExpansion.Factorization
import QICLean.Entropy.Relative.LiebTraceExponential
import QICLean.ManyBody.Sites.Product.ProductOperatorTrace

/-!
# Clustering of correlations at high temperature

For the Gibbs state of an interaction whose terms have norm at most `J` and whose supports have
growth constant at most `α`, the generalized covariance of two observables decays exponentially in
the distance of their supports as soon as `|β| < β*(α, J)`. The inverse temperature `β*` and the
correlation length depend only on `α` and `J`, not on the number of sites.

The cluster expansion enters through the weight of a cluster (`ManyBody.HasClusterWeight`). The
decay is proved for every weight `w` with `α w < 1`; the statement with `β*(α, J)` is the case of
the weight `e^{4|β|J} - 1`, which needs no further information on the supports. For supports of
bounded size and bounded multiplicity, `ManyBody.hasClusterWeight_of_degree_le` gives another
weight.

## Main definitions and results

* `ManyBody.thermalCovarianceNumerator_eq_zero_of_noLargeCluster`: the covariance vanishes when the
  terms split into two groups on disjoint regions, one containing each observable.
* `ManyBody.clusteringRatio`: the ratio `r = α (e^{4|β|J} - 1)` of the decay.
* `ManyBody.criticalInverseTemperature`, `ManyBody.thermalCorrelationLength`: `β*` and `ξ(β)`.
* `ManyBody.Interaction.norm_generalizedCovariance_le_exp_sub_one_of_hasClusterWeight`,
  `ManyBody.Interaction.norm_generalizedCovariance_le_of_hasClusterWeight`: the decay for a given
  weight of the clusters.
* `ManyBody.Interaction.norm_generalizedCovariance_le_exp_sub_one`: the bound at every distance.
* `ManyBody.Interaction.norm_generalizedCovariance_le`: the exponential decay in the form of
  arXiv:1309.0816, Theorem `clustering`.

## References

* M. Kliesch, C. Gogolin, M. J. Kastoryano, A. Riera, J. Eisert, *Locality of temperature*,
  arXiv:1309.0816.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Finset ManyBody.GlobalMarkov _root_.ClusterExpansion SimpleGraph

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- On disjoint regions the normalized trace is multiplicative: `Tr(M N) Tr 1 = Tr M Tr N`. -/
theorem trace_mul_mul_trace_one_of_disjoint {R R' : Finset V} (hR : Disjoint R R')
    {M N : Matrix (Config X) (Config X) ℂ} (hM : M ∈ supportedOperators X R)
    (hN : N ∈ supportedOperators X R') :
    (M * N).trace * (1 : Matrix (Config X) (Config X) ℂ).trace = M.trace * N.trace := by
  have h := trace_piKronecker_mul_mul_mul_trace hR
    (fun v : V ↦ (1 : Matrix (X v) (X v) ℂ)) hM hN
  rwa [Matrix.piKronecker_one, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul] at h

/-- **The covariance of independent parts vanishes.** If `Y = Y₁ + Y₂`, where `A` and `Y₁` act on a
region `R` and `B` and `Y₂` act on a region `R'` disjoint from `R`, then
`Tr(A e^{pY} B e^{qY}) Tr e^Y = Tr(A e^Y) Tr(B e^Y)` for `p + q = 1`. -/
theorem trace_mul_exp_mul_trace_exp_eq_of_disjoint {R R' : Finset V} (hR : Disjoint R R')
    {A B Y₁ Y₂ : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X R)
    (hB : B ∈ supportedOperators X R') (h₁ : Y₁ ∈ supportedOperators X R)
    (h₂ : Y₂ ∈ supportedOperators X R') {p q : ℝ} (hpq : p + q = 1) :
    (A * NormedSpace.exp (p • (Y₁ + Y₂)) * (B * NormedSpace.exp (q • (Y₁ + Y₂)))).trace *
        (NormedSpace.exp (Y₁ + Y₂)).trace =
      (A * NormedSpace.exp (Y₁ + Y₂)).trace * (B * NormedSpace.exp (Y₁ + Y₂)).trace := by
  rcases isEmpty_or_nonempty (Config X) with he | hne
  · simp [Matrix.trace]
  have hd : (1 : Matrix (Config X) (Config X) ℂ).trace ≠ 0 := by
    rw [Matrix.trace_one]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : Commute Y₁ Y₂ := commute_of_mem_supportedOperators_of_disjoint h₁ h₂ hR
  have hs : ∀ (r : ℝ) {R : Finset V} {Y : Matrix (Config X) (Config X) ℂ},
      Y ∈ supportedOperators X R → NormedSpace.exp (r • Y) ∈ supportedOperators X R :=
    fun r R Y hY ↦ exp_mem_supportedOperators (Submodule.smul_of_tower_mem
      (Subalgebra.toSubmodule (supportedOperators X R).toSubalgebra) r hY)
  have he : ∀ r : ℝ, NormedSpace.exp (r • (Y₁ + Y₂)) =
      NormedSpace.exp (r • Y₁) * NormedSpace.exp (r • Y₂) := fun r ↦ by
    rw [smul_add, Matrix.exp_add_of_commute _ _ ((hc.smul_left r).smul_right r)]
  have he1 : NormedSpace.exp (Y₁ + Y₂) = NormedSpace.exp Y₁ * NormedSpace.exp Y₂ :=
    Matrix.exp_add_of_commute _ _ hc
  have hadd : ∀ Y : Matrix (Config X) (Config X) ℂ,
      NormedSpace.exp (p • Y) * NormedSpace.exp (q • Y) = NormedSpace.exp Y := fun Y ↦ by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Y).smul_left p).smul_right q), ← add_smul,
      hpq, one_smul]
  have hadd' : ∀ Y : Matrix (Config X) (Config X) ℂ,
      NormedSpace.exp (q • Y) * NormedSpace.exp (p • Y) = NormedSpace.exp Y := fun Y ↦ by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Y).smul_left q).smul_right p), ← add_smul,
      add_comm q, hpq, one_smul]
  have hE₁ : NormedSpace.exp Y₁ ∈ supportedOperators X R := exp_mem_supportedOperators h₁
  have hE₂ : NormedSpace.exp Y₂ ∈ supportedOperators X R' := exp_mem_supportedOperators h₂
  -- The four traces, as products of traces over the two regions.
  have t1 := trace_mul_mul_trace_one_of_disjoint hR (mul_mem hA hE₁)
    (mul_mem (mul_mem (hs p h₂) hB) (hs q h₂))
  have t2 := trace_mul_mul_trace_one_of_disjoint hR hE₁ hE₂
  have t3 := trace_mul_mul_trace_one_of_disjoint hR (mul_mem hA hE₁) hE₂
  have t4 := trace_mul_mul_trace_one_of_disjoint hR hE₁ (mul_mem hB hE₂)
  have c1 : Commute (NormedSpace.exp (q • Y₁)) (NormedSpace.exp (p • Y₂) * B) :=
    commute_of_mem_supportedOperators_of_disjoint (hs q h₁) (mul_mem (hs p h₂) hB) hR
  have c2 : Commute (NormedSpace.exp Y₁) B :=
    commute_of_mem_supportedOperators_of_disjoint hE₁ hB hR
  have e1 : A * NormedSpace.exp (p • (Y₁ + Y₂)) * (B * NormedSpace.exp (q • (Y₁ + Y₂))) =
      A * NormedSpace.exp Y₁ * (NormedSpace.exp (p • Y₂) * B * NormedSpace.exp (q • Y₂)) := by
    calc _ = A * NormedSpace.exp (p • Y₁) * ((NormedSpace.exp (p • Y₂) * B) *
          NormedSpace.exp (q • Y₁)) * NormedSpace.exp (q • Y₂) := by
          rw [he, he]; simp only [Matrix.mul_assoc]
      _ = A * (NormedSpace.exp (p • Y₁) * NormedSpace.exp (q • Y₁)) *
          (NormedSpace.exp (p • Y₂) * B * NormedSpace.exp (q • Y₂)) := by
          rw [← c1.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hadd]
  have e2 : (NormedSpace.exp (p • Y₂) * B * NormedSpace.exp (q • Y₂)).trace =
      (B * NormedSpace.exp Y₂).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hadd']
  have e3 : B * NormedSpace.exp (Y₁ + Y₂) = NormedSpace.exp Y₁ * (B * NormedSpace.exp Y₂) := by
    rw [he1, ← Matrix.mul_assoc, ← c2.eq, Matrix.mul_assoc]
  rw [e1, e3, he1, ← Matrix.mul_assoc A]
  rw [e2] at t1
  refine mul_right_cancel₀ (mul_ne_zero hd hd) ?_
  calc _ = ((A * NormedSpace.exp Y₁ * (NormedSpace.exp (p • Y₂) * B *
            NormedSpace.exp (q • Y₂))).trace * (1 : Matrix (Config X) (Config X) ℂ).trace) *
          ((NormedSpace.exp Y₁ * NormedSpace.exp Y₂).trace *
            (1 : Matrix (Config X) (Config X) ℂ).trace) := by ring
    _ = ((A * NormedSpace.exp Y₁ * NormedSpace.exp Y₂).trace *
            (1 : Matrix (Config X) (Config X) ℂ).trace) *
          ((NormedSpace.exp Y₁ * (B * NormedSpace.exp Y₂)).trace *
            (1 : Matrix (Config X) (Config X) ℂ).trace) := by rw [t1, t2, t3, t4]; ring
    _ = _ := by ring

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → Finset V}

/-- **Without a connecting cluster there is no covariance.** Let `A` and `B` act on disjoint
regions, and let `D` be a set of terms none of whose clusters meets both regions. Then the
covariance of `A` and `B` in the state proportional to `e^{∑_{k ∈ D} y_k}` vanishes. -/
theorem thermalCovarianceNumerator_eq_zero_of_noLargeCluster {SA SB : Finset V}
    (hAB : Disjoint SA SB) {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X SA) (hB : B ∈ supportedOperators X SB)
    {y : κ → Matrix (Config X) (Config X) ℂ} (hy : ∀ k, y k ∈ supportedOperators X (T k))
    {p q : ℝ} (hpq : p + q = 1) {D : Finset κ}
    (hD : NoLargeCluster (overlapGraph T)
      (fun C ↦ (∃ k ∈ C, (T k ∩ SA).Nonempty) ∧ ∃ k ∈ C, (T k ∩ SB).Nonempty) D) :
    thermalCovarianceNumerator y p q A B D = 0 := by
  classical
  -- The terms in the clusters that meet the support of `A`.
  set D₁ : Finset κ := {k ∈ D | ∃ C, IsCluster (overlapGraph T) D C ∧ k ∈ C ∧
    ∃ j ∈ C, (T j ∩ SA).Nonempty} with hD₁
  have hmem : ∀ k, k ∈ D₁ ↔ k ∈ D ∧ ∃ C, IsCluster (overlapGraph T) D C ∧ k ∈ C ∧
      ∃ j ∈ C, (T j ∩ SA).Nonempty := fun k ↦ by rw [hD₁, mem_filter]
  have hdisj : Disjoint (SA ∪ D₁.biUnion T) (SB ∪ (D \ D₁).biUnion T) := by
    simp only [disjoint_union_left, disjoint_union_right, disjoint_biUnion_left,
      disjoint_biUnion_right]
    refine ⟨⟨hAB, fun k hk ↦ ?_⟩, fun l hl ↦ ⟨?_, fun k hk ↦ ?_⟩⟩
    · obtain ⟨-, C, hC, hkC, hCA⟩ := (hmem k).1 hk
      by_contra hne
      rw [Finset.disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty, not_not] at hne
      exact hD C hC ⟨hCA, k, hkC, hne⟩
    · rw [mem_sdiff] at hl
      by_contra hne
      obtain ⟨C, hC, hlC⟩ := exists_isCluster_mem (overlapGraph T) hl.1
      rw [Finset.disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty, not_not,
        inter_comm] at hne
      exact hl.2 ((hmem l).2 ⟨hl.1, C, hC, hlC, l, hlC, hne⟩)
    · rw [mem_sdiff] at hl
      obtain ⟨-, C, hC, hkC, hCA⟩ := (hmem k).1 hk
      by_contra hne
      rw [Finset.disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty, not_not,
        inter_comm] at hne
      have hlC : l ∉ C := fun h ↦ hl.2 ((hmem l).2 ⟨hl.1, C, hC, h, hCA⟩)
      exact Finset.disjoint_left.1 hC.2.2 hl.1 ((mem_boundary _).2
        ⟨hlC, k, hkC, fun h ↦ hlC (h ▸ hkC), hne⟩)
  have hsum : ∀ E : Finset κ, ∑ k ∈ E, y k ∈ supportedOperators X (E.biUnion T) := fun E ↦
    sum_mem fun k hk ↦ supportedOperators_mono (subset_biUnion_of_mem T hk) (hy k)
  have hsplit : ∑ k ∈ D, y k = ∑ k ∈ D₁, y k + ∑ k ∈ D \ D₁, y k := by
    rw [add_comm, sum_sdiff (filter_subset _ _)]
  rw [thermalCovarianceNumerator, hsplit, sub_eq_zero]
  exact trace_mul_exp_mul_trace_exp_eq_of_disjoint hdisj
    (supportedOperators_mono subset_union_left hA) (supportedOperators_mono subset_union_left hB)
    (supportedOperators_mono subset_union_right (hsum _))
    (supportedOperators_mono subset_union_right (hsum _)) hpq

/-- The ratio `r = α (e^{4|β|J} - 1)` governing the decay of correlations at inverse temperature
`β`, for growth constant `α` and interaction strength `J`. -/
noncomputable def clusteringRatio (α β J : ℝ) : ℝ := α * (Real.exp (4 * |β| * J) - 1)

/-- The inverse temperature `β* = ln(1 + 1/α) / (4J)` below which correlations decay. -/
noncomputable def criticalInverseTemperature (α J : ℝ) : ℝ := Real.log (1 + 1 / α) / (4 * J)

/-- The correlation length `ξ(β) = |ln(α (e^{4|β|J} - 1))|⁻¹`. -/
noncomputable def thermalCorrelationLength (α β J : ℝ) : ℝ :=
  |Real.log (clusteringRatio α β J)|⁻¹

theorem clusteringRatio_nonneg {α β J : ℝ} (hα : 0 ≤ α) (hJ : 0 ≤ J) :
    0 ≤ clusteringRatio α β J :=
  mul_nonneg hα (sub_nonneg.2 (Real.one_le_exp (by positivity)))

/-- `r < 1` exactly below the critical inverse temperature. -/
theorem clusteringRatio_lt_one_iff {α β J : ℝ} (hα : 0 < α) (hJ : 0 < J) :
    clusteringRatio α β J < 1 ↔ |β| < criticalInverseTemperature α J := by
  have h : 0 < 1 + 1 / α := by positivity
  rw [clusteringRatio, criticalInverseTemperature, lt_div_iff₀ (by positivity),
    Real.lt_log_iff_exp_lt h,
    ← lt_div_iff₀' hα, sub_lt_iff_lt_add', show |β| * (4 * J) = 4 * |β| * J by ring]

theorem exp_neg_one_div_thermalCorrelationLength {α β J : ℝ} (h0 : 0 < clusteringRatio α β J)
    (h1 : clusteringRatio α β J < 1) :
    Real.exp (-(1 / thermalCorrelationLength α β J)) = clusteringRatio α β J := by
  rw [thermalCorrelationLength, one_div, inv_inv, abs_of_neg (Real.log_neg h0 h1), neg_neg,
    Real.exp_log h0]

theorem exp_neg_div_thermalCorrelationLength {α β J : ℝ} (h0 : 0 < clusteringRatio α β J)
    (h1 : clusteringRatio α β J < 1) (L : ℕ) :
    Real.exp (-(L / thermalCorrelationLength α β J)) = clusteringRatio α β J ^ L := by
  rw [← exp_neg_one_div_thermalCorrelationLength h0 h1, ← Real.exp_natCast_mul]
  congr 1
  ring

omit [Fintype V] in
/-- For two copies of the system, the shift that makes the terms positive gives the weight
`e^{4|β|J} - 1` of `clusteringRatio`. -/
theorem hasClusterWeight_two_copies {β J : ℝ} (hJ : 0 ≤ J) :
    HasClusterWeight T (2 * |β| * J) 1 (Real.exp (4 * |β| * J) - 1) := by
  convert hasClusterWeight_shifted T (b := 2 * |β| * J) (by positivity) using 3
  ring

variable [∀ v, Nonempty (X v)]

/-- **Decay of the generalized covariance for a given weight of the clusters.** Let the terms of a
Hermitian interaction have norm at most `J`, let its supports have growth constant at most `α`, and
let terms of norm at most `2|β|J` with these supports have cluster weight `w` with constant `K`,
where `r = α w < 1`. For `A` and `B` on disjoint regions of distance at least `L` and every
`τ ∈ [0, 1]`,
`|cov_ρ^τ(A, B)| ≤ 2 ‖A‖ ‖B‖ (exp(K a r^L / (1 - r)) - 1)`,
where `a` is the smaller number of terms crossing the boundary of one of the two regions. -/
theorem Interaction.norm_generalizedCovariance_le_exp_sub_one_of_hasClusterWeight
    (Φ : Interaction X T) (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ k, ‖Φ.term k‖ ≤ J) {α : ℝ} (hα0 : 0 ≤ α) (hα : HasGrowthConstant T α) {β K w : ℝ}
    (hw : HasClusterWeight T (2 * |β| * J) K w) (hr : α * w < 1)
    {SA SB : Finset V} (hAB : Disjoint SA SB) {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X SA) (hB : B ∈ supportedOperators X SB)
    {L : ℕ} (hL : (L : ℕ∞) ≤ connectingDist T SA SB) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖generalizedCovariance (gibbsState β Φ.hamiltonian) τ A B‖ ≤
      2 * ‖A‖ * ‖B‖ *
        (Real.exp (K * ((min #(crossingTerms T SA) #(crossingTerms T SB) : ℕ) *
          ((α * w) ^ L / (1 - α * w)))) - 1) := by
  classical
  obtain ⟨hK0, hw0, s, hs0, hsb, hweight⟩ := hw
  set b := |β| * J with hb
  have hb0 : 0 ≤ b := by positivity
  have hbs : s ≤ 2 * b := by rw [hb, ← mul_assoc]; exact hsb
  -- The terms `-β h_k + s/2`, at least `-(|β| J - s/2)` and of norm at most `|β| J + s/2`.
  let y : κ → Matrix (Config X) (Config X) ℂ := fun k ↦ -β • Φ.term k + (s / 2) • 1
  have hnorm : ∀ k, ‖-β • Φ.term k‖ ≤ b := fun k ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul_of_nonneg_left (hJ k) (abs_nonneg β)
  have hyh : ∀ k, (y k).IsHermitian := fun k ↦ ((hΦ k).smul (IsSelfAdjoint.all (-β))).add
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (s / 2)))
  have hy0 : ∀ k, 0 ≤ y k + (b - s / 2) • 1 := fun k ↦ by
    rw [add_assoc, ← add_smul, add_sub_cancel]
    exact nonneg_add_smul_one_of_norm_le ((hΦ k).smul (IsSelfAdjoint.all (-β))) (hnorm k)
  have hyn : ∀ k, ‖y k‖ ≤ b + s / 2 := fun k ↦ by
    refine (norm_add_le _ _).trans (add_le_add (hnorm k) ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_one, mul_one]
  have hymem : ∀ k, y k ∈ supportedOperators X (T k) := fun k ↦
    add_mem (Submodule.smul_of_tower_mem (Subalgebra.toSubmodule
      (supportedOperators X (T k)).toSubalgebra) (-β) (Φ.mem k))
      (Submodule.smul_of_tower_mem (Subalgebra.toSubmodule
        (supportedOperators X (T k)).toSubalgebra) (s / 2) (one_mem (supportedOperators X (T k))))
  have hsum : -β • Φ.hamiltonian + (Fintype.card κ * (s / 2)) • 1 = ∑ k, y k := by
    rw [sum_add_distrib, ← smul_sum, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rfl
  have hY : (∑ k, y k).IsHermitian :=
    isSelfAdjoint_sum _ fun k _ ↦ (hyh k).isSelfAdjoint
  have hZ : 0 < (NormedSpace.exp (∑ k, y k)).trace.re :=
    (Complex.pos_iff.mp hY.posDef_exp.trace_pos).1
  have hcov := norm_thermalCovarianceNumerator_le (overlapGraph T)
    (large := fun C ↦ (∃ k ∈ C, (T k ∩ SA).Nonempty) ∧ ∃ k ∈ C, (T k ∩ SB).Nonempty)
    (fun C C' h ↦ And.imp (Exists.imp fun _ ↦ And.imp_left (@h _))
      (Exists.imp fun _ ↦ And.imp_left (@h _)))
    hyh (by linarith) hy0 (by positivity) hyn (sub_nonneg.2 hτ1) hτ0 (sub_add_cancel 1 τ) A B
    fun D hD ↦ thermalCovarianceNumerator_eq_zero_of_noLargeCluster hAB hA hB hymem
      (sub_add_cancel 1 τ) hD
  have hS := sum_connects_pow_le hα0 hα hw0 hr hAB hL (F := largeConnected (overlapGraph T)
      fun C ↦ (∃ k ∈ C, (T k ∩ SA).Nonempty) ∧ ∃ k ∈ C, (T k ∩ SB).Nonempty)
    fun C hC ↦ (mem_largeConnected _).1 hC
  have hsumw := (sum_le_sum (s := largeConnected (overlapGraph T)
    fun C ↦ (∃ k ∈ C, (T k ∩ SA).Nonempty) ∧ ∃ k ∈ C, (T k ∩ SB).Nonempty)
      fun C hC ↦ hweight C ((mem_largeConnected _).1 hC).1).trans_eq
    (mul_sum _ _ _).symm
  rw [show 2 * |β| * J + s = 2 * (b + s / 2) by rw [hb]; ring,
    show 2 * |β| * J - s = 2 * (b - s / 2) by rw [hb]; ring] at hsumw
  have hbound := hsumw.trans (mul_le_mul_of_nonneg_left hS hK0)
  rw [thermalCovarianceNumerator] at hcov
  rw [generalizedCovariance_gibbsState_eq β _ (Φ.isHermitian_hamiltonian hΦ) hsum, norm_div,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_iff₀ (by positivity)]
  refine hcov.trans ?_
  rw [mul_right_comm]
  gcongr

omit [DecidableEq κ] in
/-- **Decay of the generalized covariance, before the exponential is expanded.** Let the terms of a
Hermitian interaction have norm at most `J`, let its supports have growth constant at most `α`, and
let `r = α (e^{4|β|J} - 1) < 1`. For `A` and `B` on disjoint regions of distance at least `L` and
every `τ ∈ [0, 1]`,
`|cov_ρ^τ(A, B)| ≤ 2 ‖A‖ ‖B‖ (exp(a r^L / (1 - r)) - 1)`,
where `a` is the smaller number of terms crossing the boundary of one of the two regions. -/
theorem Interaction.norm_generalizedCovariance_le_exp_sub_one (Φ : Interaction X T)
    (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ k, ‖Φ.term k‖ ≤ J)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : HasGrowthConstant T α) {β : ℝ} (hr : clusteringRatio α β J < 1)
    {SA SB : Finset V} (hAB : Disjoint SA SB) {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X SA) (hB : B ∈ supportedOperators X SB)
    {L : ℕ} (hL : (L : ℕ∞) ≤ connectingDist T SA SB) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖generalizedCovariance (gibbsState β Φ.hamiltonian) τ A B‖ ≤
      2 * ‖A‖ * ‖B‖ *
        (Real.exp ((min #(crossingTerms T SA) #(crossingTerms T SB) : ℕ) *
          (clusteringRatio α β J ^ L / (1 - clusteringRatio α β J))) - 1) := by
  classical
  have h := Φ.norm_generalizedCovariance_le_exp_sub_one_of_hasClusterWeight hΦ hJ0 hJ hα0 hα
    (hasClusterWeight_two_copies hJ0) hr hAB hA hB hL hτ0 hτ1
  rwa [one_mul] at h

/-- `e^x - 1 ≤ (2 / ln 3) x` for `0 ≤ x ≤ ln 3`, by convexity. -/
private theorem exp_sub_one_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.log 3) :
    Real.exp x - 1 ≤ 2 / Real.log 3 * x := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ht : x / Real.log 3 ≤ 1 := (div_le_one hl).2 h1
  have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 3))
    (sub_nonneg.2 ht) (div_nonneg h0 hl.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, div_mul_cancel₀ _ hl.ne',
    Real.exp_log (show (0 : ℝ) < 3 by norm_num)] at this
  calc _ ≤ (1 - x / Real.log 3 + x / Real.log 3 * 3) - 1 := by linarith
    _ = _ := by ring

/-- **Clustering of correlations for a given weight of the clusters.** Under the hypotheses of
`Interaction.norm_generalizedCovariance_le_exp_sub_one_of_hasClusterWeight`, if moreover
`K a r^L ≤ ln 3 (1 - r)`, then `|cov_ρ^τ(A, B)| ≤ 4 K a ‖A‖ ‖B‖ / (ln 3 (1 - r)) r^L`. -/
theorem Interaction.norm_generalizedCovariance_le_of_hasClusterWeight (Φ : Interaction X T)
    (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ k, ‖Φ.term k‖ ≤ J)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : HasGrowthConstant T α) {β K w : ℝ}
    (hw : HasClusterWeight T (2 * |β| * J) K w) (hr : α * w < 1)
    {SA SB : Finset V} (hAB : Disjoint SA SB) {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X SA) (hB : B ∈ supportedOperators X SB)
    {L : ℕ} (hL : (L : ℕ∞) ≤ connectingDist T SA SB)
    (hL0 : K * (min #(crossingTerms T SA) #(crossingTerms T SB) : ℕ) * (α * w) ^ L ≤
      Real.log 3 * (1 - α * w))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖generalizedCovariance (gibbsState β Φ.hamiltonian) τ A B‖ ≤
      4 * K * (min #(crossingTerms T SA) #(crossingTerms T SB) : ℕ) * ‖A‖ * ‖B‖ /
          (Real.log 3 * (1 - α * w)) * (α * w) ^ L := by
  have h1r : 0 < 1 - α * w := sub_pos.2 hr
  have hK0 := hw.1
  have hr0 : 0 ≤ α * w := mul_nonneg hα0 hw.2.1
  refine (Φ.norm_generalizedCovariance_le_exp_sub_one_of_hasClusterWeight hΦ hJ0 hJ hα0 hα hw hr
    hAB hA hB hL hτ0 hτ1).trans ?_
  have hx := exp_sub_one_le (x := K * ((min #(crossingTerms T SA) #(crossingTerms T SB) : ℕ) *
    ((α * w) ^ L / (1 - α * w)))) (by positivity)
    (by rwa [← mul_assoc, ← mul_div_assoc, div_le_iff₀ h1r])
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_
  have hl : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

omit [DecidableEq κ] in
/-- **Clustering of correlations at high temperature** (arXiv:1309.0816, Theorem `clustering`).
Let the terms of a Hermitian interaction have norm at most `J > 0`, and let its supports have growth
constant at most `α > 0`. Let `0 < |β| < β* = ln(1 + 1/α) / (4J)`, and let
`ξ = |ln(α (e^{4|β|J} - 1))|⁻¹`. For observables `A` and `B` on disjoint regions, let `a` be the
smaller number of terms crossing the boundary of one of the regions, and let `L` be at most the
distance of the regions, with `a e^{-L/ξ} ≤ ln 3 (1 - e^{-1/ξ})`. Then for every `τ ∈ [0, 1]`,
`|cov_ρ^τ(A, B)| ≤ 4 a ‖A‖ ‖B‖ / (ln 3 (1 - e^{-1/ξ})) e^{-L/ξ}`.

**Scope restriction (constants):** the source states the theorem with the larger
`β* = ln((1 + √(1 + 4/α))/2) / (2J)` and with `ξ = |ln(α e^{2|β|J}(e^{2|β|J} - 1))|⁻¹`. Its proof
omits a factor for the terms on the boundary of each cluster, and the constants proved here pay for
it. `Interaction.norm_generalizedCovariance_le_of_hasClusterWeight` with
`hasClusterWeight_of_degree_le` has the printed ratio for two-site terms on a chain. See
`docs/paper-gaps/kgkre14_cluster_boundary_cost.tex`. -/
theorem Interaction.norm_generalizedCovariance_le (Φ : Interaction X T)
    (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 < J) (hJ : ∀ k, ‖Φ.term k‖ ≤ J)
    {α : ℝ} (hα0 : 0 < α) (hα : HasGrowthConstant T α) {β : ℝ} (hβ0 : β ≠ 0)
    (hβ : |β| < criticalInverseTemperature α J)
    {SA SB : Finset V} (hAB : Disjoint SA SB) {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X SA) (hB : B ∈ supportedOperators X SB)
    {L : ℕ} (hL : (L : ℕ∞) ≤ connectingDist T SA SB)
    (hL0 : (min #(crossingTerms T SA) #(crossingTerms T SB) : ℕ) *
        Real.exp (-(L / thermalCorrelationLength α β J)) ≤
      Real.log 3 * (1 - Real.exp (-(1 / thermalCorrelationLength α β J))))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖generalizedCovariance (gibbsState β Φ.hamiltonian) τ A B‖ ≤
      4 * (min #(crossingTerms T SA) #(crossingTerms T SB) : ℕ) * ‖A‖ * ‖B‖ /
          (Real.log 3 * (1 - Real.exp (-(1 / thermalCorrelationLength α β J)))) *
        Real.exp (-(L / thermalCorrelationLength α β J)) := by
  classical
  have hr1 : clusteringRatio α β J < 1 := (clusteringRatio_lt_one_iff hα0 hJ0).2 hβ
  have hr0 : 0 < clusteringRatio α β J :=
    mul_pos hα0 (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity)))
  rw [exp_neg_one_div_thermalCorrelationLength hr0 hr1,
    exp_neg_div_thermalCorrelationLength hr0 hr1] at *
  have h := Φ.norm_generalizedCovariance_le_of_hasClusterWeight hΦ hJ0.le hJ hα0.le hα
    (hasClusterWeight_two_copies hJ0.le) hr1 hAB hA hB hL (by rwa [one_mul]) hτ0 hτ1
  rwa [mul_one] at h

end ManyBody
