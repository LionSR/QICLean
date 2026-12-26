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
* `ManyBody.Interaction.exists_productForm_traceNorm_gibbsState_sub_le_epsilon`: the size of the
  tensors for a given error, and the version `_chain`, which is polynomial.

## References

* M. Kliesch, C. Gogolin, M. J. Kastoryano, A. Riera, J. Eisert, *Locality of temperature*,
  arXiv:1309.0816, Theorem `MPO_approx`, Corollary `cor:tensor_size` and Lemma `hastings`.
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
  set large := IsLargeSupport near T
  set G := overlapGraph T
  set b := |β| * J
  obtain ⟨hK0, hw0, s, hs0, hsb, hweight⟩ := hweight
  have hb0 : 0 ≤ b := by positivity
  -- The terms `y_k = -β h_k + s`; the Gibbs state is proportional to `e^Y`, `Y = ∑_k y_k`.
  let Ψ : Interaction X T := ⟨fun k ↦ -β • Φ.term k + s • 1, fun k ↦
    have hsmul (c : ℝ) {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X (T k)) :
        c • A ∈ supportedOperators X (T k) := Submodule.smul_of_tower_mem
      (Subalgebra.toSubmodule (supportedOperators X (T k)).toSubalgebra) c hA
    add_mem (hsmul _ (Φ.mem k)) (hsmul _ (one_mem _))⟩
  have hβh : ∀ k, (-β • Φ.term k).IsHermitian := fun k ↦ (hΦ k).smul (IsSelfAdjoint.all (-β))
  have hyh : ∀ k, (Ψ.term k).IsHermitian := fun k ↦
    (hβh k).add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all s))
  have hnorm : ∀ k, ‖-β • Φ.term k‖ ≤ b := fun k ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul_of_nonneg_left (hJ k) (abs_nonneg β)
  have hy0 : ∀ k, 0 ≤ Ψ.term k + (b - s) • 1 := fun k ↦ by
    change 0 ≤ -β • Φ.term k + s • 1 + (b - s) • 1
    rw [add_assoc, ← add_smul, add_sub_cancel]
    exact nonneg_add_smul_one_of_norm_le (hβh k) (hnorm k)
  have hyn : ∀ k, ‖Ψ.term k‖ ≤ b + s := fun k ↦ by
    refine (norm_add_le _ _).trans (add_le_add (hnorm k) ?_)
    rw [norm_smul, Real.norm_of_nonneg hs0, norm_one, mul_one]
  have hgibbs : gibbsState β Φ.hamiltonian = gibbsState (-1) (∑ k, Ψ.term k) := by
    have : ∑ k, Ψ.term k = -β • Φ.hamiltonian + (Fintype.card κ * s) • 1 := by
      change ∑ k, (-β • Φ.term k + s • 1) = _
      rw [sum_add_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        ← smul_sum]
      rfl
    rw [this, gibbsState_add_smul_one, ← gibbsState_eq_neg_one]
  set Z := (NormedSpace.exp (∑ k, Ψ.term k)).trace.re
  have hZ0 : 0 < Z := (Complex.pos_iff.mp
    (isHermitian_hamiltonian (Φ := Ψ) hyh).posDef_exp.trace_pos).1
  set ρ' := truncatedExp G large Ψ.term (-1)
  have hherm : (Z⁻¹ • ρ').IsHermitian :=
    (isHermitian_truncatedExp _ _ hyh (-1)).smul (IsSelfAdjoint.all _)
  refine ⟨Z⁻¹ • ρ', hherm, ?_, ?_⟩
  · have hS := sum_connected_pow_le hα0 hα hw0 hr hL (F := largeConnected G large) fun C hC ↦
      have hC := (mem_largeConnected _).1 hC
      ⟨hC.1, le_card_of_isLargeSupport hC.1 hC.2⟩
    refine Matrix.traceNorm_le_of_forall_contraction _ _ fun O hO ↦ ?_
    have hD : gibbsState β Φ.hamiltonian - Z⁻¹ • ρ' =
        Z⁻¹ • (NormedSpace.exp (-((-1 : ℝ) • ∑ k, Ψ.term k)) - ρ') := by
      rw [hgibbs, gibbsState, smul_sub, ← neg_smul, neg_neg, one_smul]
    rw [((gibbsState_posSemidef β (isHermitian_hamiltonian hΦ)).1.sub hherm).eq, hD,
      exp_sub_truncatedExp G large rfl, Matrix.trace_mul_comm, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_sum, Matrix.trace_sum, norm_smul, norm_neg,
      Real.norm_of_nonneg (inv_pos.2 hZ0).le, inv_mul_le_iff₀ hZ0]
    have hv0 : 0 ≤ Real.exp (b + s) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
    refine (norm_sum_nonempty_admissible_le G (large := large) hZ0.le
      (f := fun C ↦ (Real.exp (b + s) - 1) ^ #C * Real.exp ((b - s) * #(C ∪ boundary G C)))
      (fun C ↦ by positivity) fun U hUl hU ↦ ?_).trans ?_
    · rw [Matrix.mul_smul, Matrix.trace_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul]
      exact (norm_trace_mul_clusterPart_neg_one_le hyh hy0 hyn O hU).trans
        (mul_le_mul (mul_le_of_le_one_left hZ0.le hO) (prod_weight_le G hv0 (sub_nonneg.2 hsb) hU
          fun C hC ↦ ((mem_largeConnected _).1 (hUl hC)).1) (by positivity) hZ0.le)
    · have hsumw := (sum_le_sum fun C hC ↦ hweight C ((mem_largeConnected (large := large) _).1
        hC).1).trans_eq (mul_sum _ _ _).symm
      have hbound := hsumw.trans (mul_le_mul_of_nonneg_left hS hK0)
      gcongr
  · have h := exists_productForm_smul_truncatedExp_card_index T near hnear Ψ (-1)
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

/-! ### The tensor size for a given error -/

/-- The length for which the error of the product form is at most `ε`. The real number
`x = log (2 a / ((1 - q) ε)) / log (1 / q)` gives `e^{a q^L / (1 - q)} - 1 ≤ ε` for `L > x`. -/
private theorem exp_mul_pow_sub_one_le {a q ε : ℝ} (ha : 0 ≤ a) (hq0 : 0 ≤ q) (hq : q < 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1) {L : ℕ} (hL : 0 < L)
    (hLx : Real.log (2 * a / ((1 - q) * ε)) / Real.log (1 / q) ≤ L) :
    Real.exp (a * (q ^ L / (1 - q))) - 1 ≤ ε := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hx : a * (q ^ L / (1 - q)) ≤ ε / 2 := by
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_mul]
      positivity
    rcases hq0.eq_or_lt with rfl | hq0
    · rw [zero_pow hL.ne', zero_div, mul_zero]
      positivity
    have hlog : 0 < Real.log (1 / q) := Real.log_pos (one_lt_one_div hq0 hq)
    have hy : 0 < 2 * a / ((1 - q) * ε) := by positivity
    rw [div_le_iff₀ hlog, ← Real.log_pow, Real.log_le_log_iff hy (by positivity), one_div, inv_pow,
      div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hLx
    rw [mul_div_assoc', div_le_iff₀ h1q]
    linarith
  have hx0 : 0 ≤ a * (q ^ L / (1 - q)) := by positivity
  have h := Real.abs_exp_sub_one_le (abs_le.mpr ⟨by linarith, by linarith⟩ :
    |a * (q ^ L / (1 - q))| ≤ 1)
  rw [abs_of_nonneg hx0] at h
  linarith [le_abs_self (Real.exp (a * (q ^ L / (1 - q))) - 1)]

/-- **The tensor size for error `ε`** (arXiv:1309.0816, Corollary `cor:tensor_size`). Let
`q = α w < 1`, and suppose that at most `M L^D` terms contain a site at distance less than `L` from
a given site, for all `L ≥ 1`. With `n` terms and `0 < ε ≤ 1` the thermal state is within `ε`, in
trace norm, of a product form whose index sets have at most `(2^{M (x + 1)^D} + 1) d_i²` elements,
where `x = log (1 + C n / ε) / log (1 / q)` and `C = 2 K / (1 - q)`. -/
theorem Interaction.exists_productForm_traceNorm_gibbsState_sub_le_epsilon
    [Nonempty V] (Φ : Interaction X T) (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ k, ‖Φ.term k‖ ≤ J) {α : ℝ} (hα0 : 0 ≤ α) (hα : HasGrowthConstant T α) {β K w : ℝ}
    (hweight : HasClusterWeight T (|β| * J) K w) (hr : α * w < 1) {M : ℝ} {D : ℕ}
    (hM : ∀ i, ∀ L : ℕ, 0 < L →
      (#{k | ∃ j ∈ T k, connectingDist T {i} {j} < L} : ℝ) ≤ M * (L : ℝ) ^ D)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) :
    ∃ (L : ℕ) (ρL : Matrix (Config X) (Config X) ℂ), ρL.IsHermitian ∧
      Matrix.traceNorm (gibbsState β Φ.hamiltonian - ρL) ≤ ε ∧
      ∃ P : ProductForm X (fun i j ↦ connectingDist T {i} {j} < L) ρL, ∀ i,
        (Fintype.card (P.Index i) : ℝ) ≤
          ((2 : ℝ) ^ (M * (Real.log (1 + 2 * K / (1 - α * w) * Fintype.card κ / ε) /
              Real.log (1 / (α * w)) + 1) ^ D) + 1) * (Fintype.card (X i) : ℝ) ^ 2 := by
  have hK0 : 0 ≤ K := hweight.1
  have hw0 : 0 ≤ w := hweight.2.1
  have hq0 : 0 ≤ α * w := mul_nonneg hα0 hw0
  have h1q : 0 < 1 - α * w := sub_pos.mpr hr
  set y := 2 * K / (1 - α * w) * Fintype.card κ / ε with hy
  set x := Real.log (1 + y) / Real.log (1 / (α * w)) with hx
  have hy0 : 0 ≤ y := by positivity
  have hq1 : 0 ≤ Real.log (1 / (α * w)) := by
    rcases hq0.eq_or_lt with h | h
    · rw [← h, div_zero, Real.log_zero]
    · exact Real.log_nonneg (one_le_one_div h hr.le)
  have hx0 : 0 ≤ x := div_nonneg (Real.log_nonneg (by linarith)) hq1
  obtain ⟨ρL, hρL, herr, P, hP⟩ :=
    Φ.exists_productForm_traceNorm_gibbsState_sub_le_of_hasClusterWeight hΦ hJ0 hJ hα0 hα hweight hr
      (Nat.succ_pos ⌊x⌋₊)
  refine ⟨⌊x⌋₊ + 1, ρL, hρL, herr.trans ?_, P, fun i ↦ ?_⟩
  · rw [← mul_assoc]
    refine exp_mul_pow_sub_one_le (by positivity) hq0 hr hε0 hε (Nat.succ_pos _) ?_
    have hyx : 2 * (K * Fintype.card κ) / ((1 - α * w) * ε) = y := by
      rw [hy]
      field_simp
    rw [hyx]
    have hlog : Real.log y ≤ Real.log (1 + y) := by
      rcases hy0.eq_or_lt with h | h
      · rw [← h, Real.log_zero, add_zero, Real.log_one]
      · exact Real.log_le_log h (by linarith)
    refine (div_le_div_of_nonneg_right hlog hq1).trans ?_
    push_cast
    exact (Nat.lt_floor_add_one x).le
  · have hM0 : 0 ≤ M := by
      have h := (Nat.cast_nonneg _).trans (hM i 1 one_pos)
      simpa using h
    have hcount := hM i (⌊x⌋₊ + 1) (Nat.succ_pos _)
    have hpow : M * ((⌊x⌋₊ + 1 : ℕ) : ℝ) ^ D ≤ M * (x + 1) ^ D := by
      push_cast
      gcongr
      exact Nat.floor_le hx0
    have hP' : (Fintype.card (P.Index i) : ℝ) ≤
        ((2 : ℝ) ^ #{k | ∃ j ∈ T k, connectingDist T {i} {j} < (⌊x⌋₊ + 1 : ℕ)} + 1) *
          ((Fintype.card (X i) : ℝ) * Fintype.card (X i)) := by
      exact_mod_cast hP i
    refine hP'.trans ?_
    rw [← sq, ← Real.rpow_natCast 2]
    gcongr
    · norm_num
    · exact hcount.trans hpow

/-- **The tensor size on a chain is polynomial** in the number of terms and the inverse error
(arXiv:1309.0816, Corollary `cor:tensor_size` for `D = 1`). If at most `M L` terms contain a site at
distance less than `L` from a given site, the index sets have at most
`(2^M (1 + C n / ε)^{M log 2 / log (1 / q)} + 1) d_i²` elements. -/
theorem Interaction.exists_productForm_traceNorm_gibbsState_sub_le_epsilon_chain
    [Nonempty V] (Φ : Interaction X T) (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ k, ‖Φ.term k‖ ≤ J) {α : ℝ} (hα0 : 0 ≤ α) (hα : HasGrowthConstant T α) {β K w : ℝ}
    (hweight : HasClusterWeight T (|β| * J) K w) (hr : α * w < 1) {M : ℝ}
    (hM : ∀ i, ∀ L : ℕ, 0 < L → (#{k | ∃ j ∈ T k, connectingDist T {i} {j} < L} : ℝ) ≤ M * L)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) :
    ∃ (L : ℕ) (ρL : Matrix (Config X) (Config X) ℂ), ρL.IsHermitian ∧
      Matrix.traceNorm (gibbsState β Φ.hamiltonian - ρL) ≤ ε ∧
      ∃ P : ProductForm X (fun i j ↦ connectingDist T {i} {j} < L) ρL, ∀ i,
        (Fintype.card (P.Index i) : ℝ) ≤
          ((2 : ℝ) ^ M * (1 + 2 * K / (1 - α * w) * Fintype.card κ / ε) ^
              (M * Real.log 2 / Real.log (1 / (α * w))) + 1) * (Fintype.card (X i) : ℝ) ^ 2 := by
  obtain ⟨L, ρL, hρL, herr, P, hP⟩ :=
    Φ.exists_productForm_traceNorm_gibbsState_sub_le_epsilon hΦ hJ0 hJ hα0 hα hweight hr (D := 1)
      (by simpa only [pow_one] using hM) hε0 hε
  refine ⟨L, ρL, hρL, herr, P, fun i ↦ (hP i).trans_eq ?_⟩
  have hK0 : 0 ≤ K := hweight.1
  have h1q : 0 < 1 - α * w := sub_pos.mpr hr
  have hy : 0 < 1 + 2 * K / (1 - α * w) * Fintype.card κ / ε := by positivity
  rw [pow_one, Real.rpow_def_of_pos hy, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos,
    ← Real.exp_add]
  congr 4
  ring

end ManyBody
