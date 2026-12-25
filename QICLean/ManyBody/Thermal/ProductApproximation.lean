/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.SchattenNorm
public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
public import QICLean.ManyBody.Sites.Product.ProductForm
public import QICLean.ManyBody.Thermal.ClusterWeight
public import QICLean.ManyBody.Thermal.ConnectingDistance
import QICLean.Analysis.ClusterExpansion.Temperature
import QICLean.Analysis.ClusterExpansion.ThermalCovariance
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Entropy.Relative.LiebTraceExponential
import QICLean.ManyBody.Hamiltonian.ClusterExpansion.IndexCount
import QICLean.ManyBody.Thermal.GeneralizedCovariance

/-!
# Approximation of thermal states by operators in product form

At high temperature the Gibbs state of an interaction is close in trace norm to an operator in
matrix product form, whose coefficient at a site depends only on the indices at sites of distance
less than `L`. The error decays exponentially in `L` for a fixed number of terms.

## Main results

* `ManyBody.sum_connected_pow_le`: the sum over the connected sets of at least `L` terms.
* `ManyBody.Interaction.exists_productForm_traceNorm_gibbsState_sub_le_of_hasClusterWeight`: the
  approximation for a given weight of the clusters.
* `ManyBody.Interaction.exists_productForm_traceNorm_gibbsState_sub_le`: the approximation at high
  temperature.

## References

* M. Kliesch, C. Gogolin, M. J. Kastoryano, A. Riera, J. Eisert, *Locality of temperature*,
  arXiv:1309.0816, Theorem `MPO_approx` and Lemma `hastings`.
* M. B. Hastings, *Solving gapped Hamiltonians locally*, arXiv:cond-mat/0508554v3.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Finset ManyBody.GlobalMarkov _root_.ClusterExpansion SimpleGraph ManyBody.ClusterExpansion

namespace ManyBody

universe u

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type u} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → Finset V}

omit [Fintype V] [DecidableEq κ] in
/-- **The sum over the connected sets of at least `L` terms.** For supports of growth constant at
most `α` and `0 ≤ w` with `α w < 1`, the sum of `w^{|C|}` over connected sets `C` of at least
`L ≥ 1` terms is at most `N (α w)^L / (1 - α w)`, where `N` is the number of terms. -/
theorem sum_connected_pow_le {α w : ℝ} (hα0 : 0 ≤ α) (hα : HasGrowthConstant T α) (hw : 0 ≤ w)
    (hαw : α * w < 1) {L : ℕ} (hL : 0 < L) {F : Finset (Finset κ)}
    (hF : ∀ C ∈ F, ((overlapGraph T).induce (C : Set κ)).Connected ∧ L ≤ #C) :
    ∑ C ∈ F, w ^ #C ≤ Fintype.card κ * ((α * w) ^ L / (1 - α * w)) := by
  classical
  have hcount : ∀ m, (#{C ∈ F | #C = m} : ℝ) ≤ Fintype.card κ * α ^ m := by
    intro m
    have hsub : {C ∈ F | #C = m} ⊆ univ.biUnion fun k ↦ {C ∈ F | #C = m ∧ k ∈ C} := fun C hC ↦ by
      rw [mem_filter] at hC
      obtain ⟨k⟩ := (hF C hC.1).1.nonempty
      exact mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨hC.1, hC.2, k.property⟩⟩
    calc (#{C ∈ F | #C = m} : ℝ) ≤ ∑ k : κ, (#{C ∈ F | #C = m ∧ k ∈ C} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _k : κ, α ^ m := sum_le_sum fun k _ ↦ hα k m _ fun C hC ↦ by
          rw [mem_filter] at hC
          exact ⟨hC.2.2, hC.2.1, (hF C hC.1).1⟩
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]
  have h := sum_pow_le_of_card_le (l := L - 1) (n := fun C : Finset κ ↦ #C)
    (fun C hC ↦ by have := (hF C hC).2; omega) hcount (Nat.cast_nonneg _) hα0 hw hαw
  rwa [Nat.sub_add_cancel hL] at h

omit [Fintype V] [Fintype κ] [DecidableEq κ] in
/-- A connected set of terms whose sites do not all have pairwise distance less than `L` has at
least `L` terms. -/
private theorem le_card_of_isLargeSupport {L : ℕ} {C : Finset κ}
    (hC : ((overlapGraph T).induce (C : Set κ)).Connected)
    (hl : IsLargeSupport (fun i j ↦ connectingDist T {i} {j} < L) T C) : L ≤ #C := by
  obtain ⟨a, ha, b, hb, hab⟩ := hl
  obtain ⟨k, hk, hak⟩ := mem_biUnion.1 ha
  obtain ⟨l, hl, hbl⟩ := mem_biUnion.1 hb
  have h : Connects T {a} {b} C :=
    ⟨hC, ⟨k, hk, a, by simpa using hak⟩, l, hl, b, by simpa using hbl⟩
  exact_mod_cast (not_lt.1 hab).trans h.connectingDist_le

variable [∀ v, Nonempty (X v)]

/-- **Approximation of thermal states by operators in product form, for a given weight of the
clusters.** Let the terms of a Hermitian interaction have norm at most `J`, let its supports have
growth constant at most `α`, and let terms of norm at most `|β|J` with these supports have cluster
weight `w` with constant `K`, where `r = α w < 1`. For every `L ≥ 1` there is a Hermitian operator
`ρ_L` with `‖ρ - ρ_L‖₁ ≤ exp(K N r^L / (1 - r)) - 1`, where `N` is the number of terms, in the
product form of `Interaction.exists_productForm_traceNorm_gibbsState_sub_le`. -/
theorem Interaction.exists_productForm_traceNorm_gibbsState_sub_le_of_hasClusterWeight
    [Nonempty V] (Φ : Interaction X T) (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ k, ‖Φ.term k‖ ≤ J) {α : ℝ} (hα0 : 0 ≤ α) (hα : HasGrowthConstant T α) {β K w : ℝ}
    (hweight : HasClusterWeight T (|β| * J) K w) (hr : α * w < 1) {L : ℕ} (hL : 0 < L) :
    ∃ ρL : Matrix (Config X) (Config X) ℂ, ρL.IsHermitian ∧
      Matrix.traceNorm (gibbsState β Φ.hamiltonian - ρL) ≤
        Real.exp (K * (Fintype.card κ * ((α * w) ^ L / (1 - α * w)))) - 1 ∧
      ∃ P : ProductForm X (fun i j ↦ connectingDist T {i} {j} < L) ρL, ∀ i,
        Fintype.card (P.Index i) ≤
          (2 ^ #{k | ∃ j ∈ T k, connectingDist T {i} {j} < L} + 1) *
            (Fintype.card (X i) * Fintype.card (X i)) := by
  classical
  set near : V → V → Prop := fun i j ↦ connectingDist T {i} {j} < L
  have hnear : ∀ i, near i i := fun i ↦ by
    change connectingDist T {i} {i} < L
    rw [connectingDist_eq_zero (by simp)]
    exact_mod_cast hL
  set b := |β| * J with hb
  obtain ⟨hK0, hw0, s, hs0, hsb, hweight⟩ := hweight
  have hb0 : 0 ≤ b := by positivity
  -- The terms `h_k + c`, where `-β c = s` is the shift of the terms `-β h_k`.
  let c : ℝ := -(β⁻¹ * s)
  have hc : -β * c = s := by
    rcases eq_or_ne β 0 with h | h
    · have : b = 0 := by rw [hb, h, abs_zero, zero_mul]
      rw [h, neg_zero, zero_mul]
      linarith
    · change -β * -(β⁻¹ * s) = s
      rw [neg_mul_neg, mul_inv_cancel_left₀ h]
  let Ψ : Interaction X T := ⟨fun k ↦ Φ.term k + c • 1, fun k ↦ add_mem (Φ.mem k)
    (Submodule.smul_of_tower_mem (Subalgebra.toSubmodule
      (supportedOperators X (T k)).toSubalgebra) c (one_mem (supportedOperators X (T k))))⟩
  have hΨh : ∀ k, (Ψ.term k).IsHermitian := fun k ↦
    (hΦ k).add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))
  have hy : ∀ k, -β • Ψ.term k = -β • Φ.term k + s • 1 := fun k ↦ by
    change -β • (Φ.term k + c • 1) = _
    rw [smul_add, smul_smul, hc]
  have hnorm : ∀ k, ‖-β • Φ.term k‖ ≤ b := fun k ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul_of_nonneg_left (hJ k) (abs_nonneg β)
  have hyh : ∀ k, (-β • Ψ.term k).IsHermitian := fun k ↦
    (hΨh k).smul (IsSelfAdjoint.all (-β))
  have hy0 : ∀ k, 0 ≤ -β • Ψ.term k + (b - s) • 1 := fun k ↦ by
    rw [hy, add_assoc, ← add_smul, add_sub_cancel]
    exact nonneg_add_smul_one_of_norm_le ((hΦ k).smul (IsSelfAdjoint.all (-β))) (hnorm k)
  have hyn : ∀ k, ‖-β • Ψ.term k‖ ≤ b + s := fun k ↦ by
    rw [hy]
    refine (norm_add_le _ _).trans (add_le_add (hnorm k) ?_)
    rw [norm_smul, Real.norm_of_nonneg hs0, norm_one, mul_one]
  set H := Ψ.hamiltonian with hH
  have hHh : H.IsHermitian := isHermitian_hamiltonian hΨh
  have hgibbs : gibbsState β Φ.hamiltonian = gibbsState β H := by
    have : H = Φ.hamiltonian + (Fintype.card κ * c) • 1 := by
      rw [hH, LocalInteraction.hamiltonian, sum_add_distrib, sum_const, card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rfl
    rw [this, gibbsState_add_smul_one]
  set Z := (NormedSpace.exp (-β • H)).trace.re with hZ
  have hZ0 : 0 < Z :=
    (Complex.pos_iff.mp (hHh.smul (IsSelfAdjoint.all (-β))).posDef_exp.trace_pos).1
  set ρ' := truncatedExp (overlapGraph T) (IsLargeSupport near T) Ψ.term β with hρ'
  have hherm : (Z⁻¹ • ρ').IsHermitian :=
    (isHermitian_truncatedExp _ _ hΨh β).smul (IsSelfAdjoint.all _)
  refine ⟨Z⁻¹ • ρ', hherm, ?_, ?_⟩
  · have hv0 : 0 ≤ Real.exp (b + s) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
    have hS := sum_connected_pow_le hα0 hα hw0 hr hL
      (F := largeConnected (overlapGraph T) (IsLargeSupport near T)) fun C hC ↦
        ⟨((mem_largeConnected _).1 hC).1, le_card_of_isLargeSupport
          ((mem_largeConnected _).1 hC).1 ((mem_largeConnected _).1 hC).2⟩
    refine Matrix.traceNorm_le_of_forall_contraction _ _ fun O hO ↦ ?_
    have hD : gibbsState β Φ.hamiltonian - Z⁻¹ • ρ' =
        Z⁻¹ • (NormedSpace.exp (-(β • H)) - ρ') := by
      rw [hgibbs, gibbsState, smul_sub, ← neg_smul]
    have hDh : (gibbsState β Φ.hamiltonian - Z⁻¹ • ρ').IsHermitian :=
      (gibbsState_posSemidef β (isHermitian_hamiltonian hΦ)).1.sub hherm
    have hsub : NormedSpace.exp (-(β • H)) - ρ' = _ :=
      exp_sub_truncatedExp (overlapGraph T) (IsLargeSupport near T) (h := Ψ.term) (hH := hH) β
    rw [hDh.eq, hD, hsub, Matrix.trace_mul_comm, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_neg, Matrix.trace_neg,
      Matrix.mul_sum, Matrix.trace_sum, norm_smul, norm_neg, Real.norm_of_nonneg (inv_pos.2 hZ0).le,
      inv_mul_le_iff₀ hZ0]
    refine (norm_sum_nonempty_admissible_le (overlapGraph T) (large := IsLargeSupport near T)
      hZ0.le (f := fun C ↦ (Real.exp (b + s) - 1) ^ #C *
        Real.exp ((b - s) * #(C ∪ boundary (overlapGraph T) C)))
      (fun C ↦ by positivity) fun U hUl hU ↦ ?_).trans ?_
    · have hdisj : Disjoint (U.biUnion (boundary (overlapGraph T))) (U.biUnion id) := hU
      set B := U.biUnion (boundary (overlapGraph T))
      set C := U.biUnion id
      have hpart : (O * ((-1 : ℂ) ^ #U • clusterPart H Ψ.term B C β)).trace =
          (-1 : ℂ) ^ #U * setPart (fun S ↦ (O *
            NormedSpace.exp ((1 : ℝ) • ∑ k ∈ S, -β • Ψ.term k) *
              (1 * NormedSpace.exp ((0 : ℝ) • ∑ k ∈ S, -β • Ψ.term k))).trace) B C := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, clusterPart, setPart, Matrix.mul_sum,
          Matrix.trace_sum]
        congr 1
        refine sum_congr rfl fun D hD ↦ ?_
        have hBD : Disjoint B D := hdisj.mono_right (mem_powerset.1 hD)
        have hsum : H - ∑ k ∈ B, Ψ.term k - ∑ k ∈ D, Ψ.term k =
            ∑ k ∈ (B ∪ D)ᶜ, Ψ.term k := by
          rw [sub_sub, ← sum_union hBD, sub_eq_iff_eq_add, sum_compl_add_sum]
          rfl
        rw [hsum, one_smul, zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_one,
          ← smul_sum, neg_smul, Matrix.mul_smul, Matrix.trace_smul, zsmul_eq_mul, smul_eq_mul]
        push_cast
        rfl
      rw [hpart, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine (norm_setPart_trace_mul_exp_mul_exp_le hyh hy0 hyn zero_le_one le_rfl (add_zero 1) O 1
        hdisj).trans ?_
      have hZ' : (NormedSpace.exp (∑ k, -β • Ψ.term k)).trace.re = Z := by
        rw [← smul_sum]; rfl
      rw [hZ', norm_one, mul_one]
      exact mul_le_mul (mul_le_of_le_one_left hZ0.le hO)
        (prod_weight_le (overlapGraph T) hv0 (sub_nonneg.2 hsb) hU fun C hC ↦
          ((mem_largeConnected _).1 (hUl hC)).1) (by positivity) hZ0.le
    · have hsumw := (sum_le_sum (s := largeConnected (overlapGraph T) (IsLargeSupport near T))
        fun C hC ↦ hweight C ((mem_largeConnected _).1 hC).1).trans_eq
        (mul_sum _ _ _).symm
      have hbound := hsumw.trans (mul_le_mul_of_nonneg_left hS hK0)
      gcongr
  · have h := exists_productForm_smul_truncatedExp_card_index T near hnear Ψ β
      ((Z⁻¹ : ℝ) : ℂ) (fun i ↦ {k | ∃ j ∈ T k, near i j}) fun i C hC hi k hk ↦ by
        obtain ⟨j, hj⟩ := hC.1 k hk
        exact mem_filter.2 ⟨mem_univ _, j, hj, hC.related hi (mem_biUnion.2 ⟨k, hk, hj⟩)⟩
    rwa [Complex.coe_smul] at h

omit [DecidableEq κ] in
/-- **Approximation of thermal states by operators in product form** (arXiv:1309.0816,
Theorem `MPO_approx`, after Hastings). Let the terms of a Hermitian interaction have norm at most
`J`, let its supports have growth constant at most `α`, and let `r = α (e^{2|β|J} - 1) < 1`. For
every `L ≥ 1` there is a Hermitian operator `ρ_L` with
`‖ρ - ρ_L‖₁ ≤ exp(N r^L / (1 - r)) - 1`, where `N` is the number of terms, which is in matrix
product form: its coefficient at a site `i` depends only on the indices at the sites `j` with
`dist(i, j) < L`. The index at `i` takes at most `(2^{M_i} + 1) d_i²` values, where `d_i` is the
dimension at `i` and `M_i` is the number of terms acting on a site of distance less than `L`
from `i`.

**Scope restriction (constants, index range):** the source states the theorem with
`α e^{|β|J}(e^{|β|J} - 1)` in place of `r` and with `d²` index values at each site. The first
omits the cost of the boundary of a cluster, and the second omits the label of the cluster
containing the site, which the coefficients need. See
`docs/paper-gaps/kgkre14_cluster_boundary_cost.tex`. -/
theorem Interaction.exists_productForm_traceNorm_gibbsState_sub_le [Nonempty V]
    (Φ : Interaction X T) (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ k, ‖Φ.term k‖ ≤ J) {α : ℝ} (hα0 : 0 ≤ α) (hα : HasGrowthConstant T α) {β : ℝ}
    (hr : α * (Real.exp (2 * |β| * J) - 1) < 1) {L : ℕ} (hL : 0 < L) :
    ∃ ρL : Matrix (Config X) (Config X) ℂ, ρL.IsHermitian ∧
      Matrix.traceNorm (gibbsState β Φ.hamiltonian - ρL) ≤
        Real.exp (Fintype.card κ * ((α * (Real.exp (2 * |β| * J) - 1)) ^ L /
          (1 - α * (Real.exp (2 * |β| * J) - 1)))) - 1 ∧
      ∃ P : ProductForm X (fun i j ↦ connectingDist T {i} {j} < L) ρL, ∀ i,
        Fintype.card (P.Index i) ≤
          (2 ^ #{k | ∃ j ∈ T k, connectingDist T {i} {j} < L} + 1) *
            (Fintype.card (X i) * Fintype.card (X i)) := by
  classical
  have hw : HasClusterWeight T (|β| * J) 1 (Real.exp (2 * |β| * J) - 1) := by
    rw [mul_assoc]
    exact hasClusterWeight_shifted T (by positivity)
  have h := Φ.exists_productForm_traceNorm_gibbsState_sub_le_of_hasClusterWeight hΦ hJ0 hJ hα0 hα
    hw hr hL
  rwa [one_mul] at h

end ManyBody
