/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QICLean.Analysis.Norm.SchattenNorm
public import QICLean.ManyBody.Thermal.Clustering
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Entropy.Relative.LiebTraceExponential
import QICLean.ManyBody.Thermal.PerturbationFormula
import QICLean.ManyBody.Sites.Product.ProductOperatorTrace

/-!
# Locality of temperature

The Hamiltonian of an interaction is truncated to a region `B` by deleting the terms that cross the
boundary of `B`. The error in the expectation value of an observable on `B` is an averaged
generalized covariance with the deleted terms. At high temperature it is therefore exponentially
small in the distance between the observable and the boundary of `B`.

## Main results

* `ManyBody.regionMatrix_gibbsState_place`: the Gibbs state of a Hamiltonian acting on `B` only,
  reduced to `B`, is the Gibbs state on `B`.
* `ManyBody.Interaction.trace_truncated_sub_eq_integral`: the truncation formula.
* `ManyBody.Interaction.norm_trace_gibbsState_sub_truncated_le_of_covariance_le`: the error by the
  covariances with the deleted terms.
* `ManyBody.Interaction.norm_trace_gibbsState_sub_truncated_le_of_hasClusterWeight`,
  `ManyBody.Interaction.traceNorm_regionMatrix_gibbsState_sub_truncated_le_of_hasClusterWeight`: the
  error for a given weight of the clusters.
* `ManyBody.Interaction.norm_trace_gibbsState_sub_truncated_le`: the error at high temperature.
* `ManyBody.Interaction.traceNorm_regionMatrix_gibbsState_sub_truncated_le`: universal locality at
  high temperature.
* `ManyBody.Interaction.traceNorm_regionMatrix_gibbsState_sub_le_of_eqOn_of_hasClusterWeight`,
  `ManyBody.Interaction.traceNorm_regionMatrix_gibbsState_sub_le_of_eqOn`: stability against distant
  perturbations.

## References

* M. Kliesch, C. Gogolin, M. J. Kastoryano, A. Riera, J. Eisert, *Locality of temperature*,
  arXiv:1309.0816, Corollaries `truncation_formula` and `intensivity`, Implication `impl:stability`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Finset ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]

/-- The Gibbs state of a Hamiltonian acting on the region `B` only, reduced to `B`, is the Gibbs
state on `B`. -/
theorem regionMatrix_gibbsState_place (β : ℝ) (B : Finset V)
    (K : Matrix (RegionConfig X B) (RegionConfig X B) ℂ) :
    regionMatrix (gibbsState β (place B K)) B = gibbsState β K := by
  have hd : (Fintype.card (ComplConfig X B) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hE : NormedSpace.exp (-(β : ℝ) • place B K) = place B (NormedSpace.exp (-(β : ℝ) • K)) := by
    rw [place_exp, ← Complex.coe_smul, ← place_smul, Complex.coe_smul]
  dsimp only [gibbsState]
  rw [hE, trace_place, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]
  ext a b
  have h := congrFun (congrFun (regionMatrix_place (X := X) B (NormedSpace.exp (-(β : ℝ) • K))) a) b
  simp only [regionMatrix_apply, Matrix.smul_apply, ← Finset.smul_sum] at h ⊢
  rw [h, smul_eq_mul, Complex.real_smul, Complex.real_smul, mul_inv, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  have hd' : (Fintype.card (ComplConfig X B) : ℂ) ≠ 0 := by exact_mod_cast hd
  field_simp

/-- On independent parts of the Hamiltonian, the part away from the observable does not matter. -/
private theorem trace_gibbsState_add_mul {R R' : Finset V} (hR : Disjoint R R')
    {H₁ H₂ A : Matrix (Config X) (Config X) ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (h₁ : H₁ ∈ supportedOperators X R) (h₂ : H₂ ∈ supportedOperators X R')
    (hA : A ∈ supportedOperators X R) (β : ℝ) :
    (gibbsState β (H₁ + H₂) * A).trace = (gibbsState β H₁ * A).trace := by
  have hpow : ∀ {H : Matrix (Config X) (Config X) ℂ}, H.IsHermitian → (-β • H).IsHermitian :=
    fun hH ↦ hH.smul (IsSelfAdjoint.all (-β))
  have hs : ∀ {R : Finset V} {H : Matrix (Config X) (Config X) ℂ}, H ∈ supportedOperators X R →
      -β • H ∈ supportedOperators X R := fun {R} _ h ↦ Submodule.smul_of_tower_mem
        (Subalgebra.toSubmodule (supportedOperators X R).toSubalgebra) (-β) h
  have hc := commute_of_mem_supportedOperators_of_disjoint (hs h₁) (hs h₂) hR
  have hE₁ := exp_mem_supportedOperators (hs h₁)
  have hE₂ := exp_mem_supportedOperators (hs h₂)
  have hval : ∀ {H : Matrix (Config X) (Config X) ℂ}, H.IsHermitian → (gibbsState β H * A).trace =
      (NormedSpace.exp (-β • H) * A).trace / (NormedSpace.exp (-β • H)).trace := fun hH ↦ by
    rw [gibbsState, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.ofReal_inv,
      ← trace_exp_eq_ofReal_re (hpow hH), div_eq_inv_mul]
  have t1 := trace_mul_mul_trace_one_of_disjoint hR (mul_mem hE₁ hA) hE₂
  have t2 := trace_mul_mul_trace_one_of_disjoint hR hE₁ hE₂
  have hz : ∀ {H : Matrix (Config X) (Config X) ℂ}, H.IsHermitian →
      (NormedSpace.exp (-β • H)).trace ≠ 0 := fun hH ↦ (hpow hH).posDef_exp.trace_pos.ne'
  have hd : (1 : Matrix (Config X) (Config X) ℂ).trace ≠ 0 := by
    rw [Matrix.trace_one]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : NormedSpace.exp (-β • (H₁ + H₂)) =
      NormedSpace.exp (-β • H₁) * NormedSpace.exp (-β • H₂) := by
    rw [smul_add, Matrix.exp_add_of_commute _ _ hc]
  have hz12 := hz (hH₁.add hH₂)
  rw [hval (hH₁.add hH₂), hval hH₁, div_eq_div_iff hz12 (hz hH₁), hexp, Matrix.mul_assoc,
    (commute_of_mem_supportedOperators_of_disjoint hA hE₂ hR).symm.eq, ← Matrix.mul_assoc]
  refine mul_right_cancel₀ hd ?_
  linear_combination (NormedSpace.exp (-β • H₁)).trace * t1 -
    (NormedSpace.exp (-β • H₁) * A).trace * t2

namespace Interaction

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → Finset V}

omit [DecidableEq κ] in
/-- **Truncation formula** (arXiv:1309.0816, Corollary `truncation_formula`). Let `H_B` be the sum
of the terms supported in the region `B`, let `H_∂B` be the sum of the terms crossing the boundary
of `B`, and let `ρ_s` be the Gibbs state of `H - (1 - s) H_∂B`. For every observable `A` on `B`,
`Tr(A ρ[H_B]) - Tr(A ρ[H]) = β ∫₀¹ ∫₀¹ cov_{ρ_s}^τ(H_∂B, A) ds dτ`.
Here `ρ[H_B]` is taken on all sites; its restriction to `B` is the Gibbs state of `H_B` on `B`
(`ManyBody.regionMatrix_gibbsState_place`). -/
theorem trace_truncated_sub_eq_integral (Φ : Interaction X T) (hΦ : ∀ k, (Φ.term k).IsHermitian)
    (β : ℝ) (B : Finset V) {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X B) :
    (gibbsState β (Φ.partialHamiltonian {k | T k ⊆ B}) * A).trace -
        (gibbsState β Φ.hamiltonian * A).trace =
      β * ∫ τ in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        generalizedCovariance (gibbsState β
          (Φ.hamiltonian - (1 - s) • Φ.partialHamiltonian (crossingTerms T B))) τ
            (Φ.partialHamiltonian (crossingTerms T B)) A := by
  classical
  have hherm : ∀ s : Finset κ, (Φ.partialHamiltonian s).IsHermitian := fun s ↦
    isSelfAdjoint_sum _ fun k _ ↦ (hΦ k).isSelfAdjoint
  set D := Φ.partialHamiltonian (crossingTerms T B)
  set F : Finset κ := {k | T k ⊆ B}
  set K : Finset κ := {k | ¬ T k ⊆ B ∧ k ∉ crossingTerms T B} with hK
  have hsplit : Φ.hamiltonian - D = Φ.partialHamiltonian F + Φ.partialHamiltonian K := by
    have h1 := Φ.partialHamiltonian_filter_add_filter_not (T · ⊆ B)
    have h2 : Φ.partialHamiltonian {k | ¬ T k ⊆ B} = D + Φ.partialHamiltonian K := by
      have hun : ({k | ¬ T k ⊆ B} : Finset κ) = crossingTerms T B ∪ K := by
        ext k
        simp only [hK, mem_union, mem_filter, mem_univ, true_and]
        have : k ∈ crossingTerms T B → ¬ T k ⊆ B := fun h hs ↦ notMem_crossingTerms_of_subset hs h
        tauto
      rw [hun, LocalInteraction.partialHamiltonian, sum_union]
      · rfl
      · exact Finset.disjoint_left.2 fun k hk hk' ↦ (mem_filter.1 hk').2.2 hk
    rw [← h1, h2]
    abel
  have hK' : Φ.partialHamiltonian K ∈ supportedOperators X Bᶜ :=
    Φ.partialHamiltonian_mem_supportedOperators fun k hk v hv ↦ by
      obtain ⟨-, hkB, hkc⟩ := mem_filter.1 hk
      exact mem_compl.2 fun hvB ↦ hkc (mem_crossingTerms.2 ⟨⟨v, hv, hvB⟩, not_subset.1 hkB⟩)
  have h := trace_gibbsState_sub_eq_integral_generalizedCovariance β
    ((isHermitian_hamiltonian hΦ).sub (hherm _)) (isHermitian_hamiltonian hΦ) (H₀ := _ - D) A
  have hseg : ∀ s : ℝ, Φ.hamiltonian - D + s • D = Φ.hamiltonian - (1 - s) • D := fun s ↦ by
    rw [sub_smul, one_smul]; abel
  simp only [sub_sub_cancel, hseg] at h
  rw [← h, hsplit, trace_gibbsState_add_mul disjoint_compl_right (hherm _) (hherm _)
    (Φ.partialHamiltonian_mem_supportedOperators fun k hk ↦ (mem_filter.1 hk).2) hK' hA]

omit [DecidableEq κ] in
/-- **The error of truncating the Hamiltonian by the covariance with the deleted terms.** Suppose
that for every interaction whose terms are multiples of those of `Φ` and have norm at most `J`, the
generalized covariances of an observable `A` on `B` with the terms of `Φ` crossing the boundary of
`B` are at most `C`. Then the truncation of the Hamiltonian to `B` changes the expectation value of
`A` by at most `|β| |∂B| C`. -/
theorem norm_trace_gibbsState_sub_truncated_le_of_covariance_le (Φ : Interaction X T)
    (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ : ∀ k, ‖Φ.term k‖ ≤ J) {β : ℝ} {B : Finset V}
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X B) {C : ℝ}
    (hC : ∀ Ψ : Interaction X T, (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J) →
      (∀ k, ∃ s : ℝ, Ψ.term k = s • Φ.term k) → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ∀ k ∈ crossingTerms T B,
        ‖generalizedCovariance (gibbsState β Ψ.hamiltonian) τ (Φ.term k) A‖ ≤ C) :
    ‖(gibbsState β (Φ.partialHamiltonian {k | T k ⊆ B}) * A).trace -
        (gibbsState β Φ.hamiltonian * A).trace‖ ≤ |β| * (#(crossingTerms T B) * C) := by
  classical
  -- The covariance with each boundary term, along the whole segment of Hamiltonians.
  have hcov : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
      ‖generalizedCovariance (gibbsState β
        (Φ.hamiltonian - (1 - s) • Φ.partialHamiltonian (crossingTerms T B))) τ
          (Φ.partialHamiltonian (crossingTerms T B)) A‖ ≤ #(crossingTerms T B) * C := by
    intro s hs τ hτ
    rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at hs hτ
    let Ψ : Interaction X T :=
      ⟨fun k ↦ if k ∈ crossingTerms T B then s • Φ.term k else Φ.term k, fun k ↦ by
        split_ifs
        · exact Submodule.smul_of_tower_mem (Subalgebra.toSubmodule
            (supportedOperators X (T k)).toSubalgebra) s (Φ.mem k)
        · exact Φ.mem k⟩
    have hΨh : ∀ k, (Ψ.term k).IsHermitian := fun k ↦ by
      dsimp only [Ψ]
      split_ifs
      · exact (hΦ k).smul (IsSelfAdjoint.all s)
      · exact hΦ k
    have hΨJ : ∀ k, ‖Ψ.term k‖ ≤ J := fun k ↦ by
      dsimp only [Ψ]
      split_ifs
      · rw [norm_smul, Real.norm_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hJ k)
      · exact hJ k
    have hΨ : Ψ.hamiltonian =
        Φ.hamiltonian - (1 - s) • Φ.partialHamiltonian (crossingTerms T B) := by
      have : ∀ k, Ψ.term k =
          Φ.term k - if k ∈ crossingTerms T B then (1 - s) • Φ.term k else 0 := fun k ↦ by
        dsimp only [Ψ]
        split_ifs
        · rw [sub_smul, one_smul, sub_sub_cancel]
        · rw [sub_zero]
      rw [LocalInteraction.hamiltonian, sum_congr rfl fun k _ ↦ this k, sum_sub_distrib,
        ← sum_filter, filter_mem_eq_inter, univ_inter, ← smul_sum]
      rfl
    rw [← hΨ, LocalInteraction.partialHamiltonian, generalizedCovariance_sum_left]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ C fun k hk ↦
      hC Ψ hΨh hΨJ (fun k ↦ ?_) τ hτ.1.le hτ.2 k hk).trans_eq (nsmul_eq_mul _ _))
    dsimp only [Ψ]
    split_ifs
    · exact ⟨s, rfl⟩
    · exact ⟨1, (one_smul _ _).symm⟩
  rw [Φ.trace_truncated_sub_eq_integral hΦ β B (hA), norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hint : ∀ τ ∈ Set.uIoc (0 : ℝ) 1, ‖∫ s in (0 : ℝ)..1, generalizedCovariance (gibbsState β
      (Φ.hamiltonian - (1 - s) • Φ.partialHamiltonian (crossingTerms T B))) τ
        (Φ.partialHamiltonian (crossingTerms T B)) A‖ ≤ #(crossingTerms T B) * C := fun τ hτ ↦
    (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ hcov s hs τ hτ).trans_eq
      (by rw [sub_zero, abs_one, mul_one])
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hint
  rw [sub_zero, abs_one, mul_one] at h2
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg β)

omit [Fintype κ] [DecidableEq κ] in
/-- A bound of the expectation values of all observables on `S` in two Gibbs states bounds the trace
norm of the difference of the reductions to `S`. -/
theorem _root_.ManyBody.traceNorm_regionMatrix_gibbsState_sub_le {β : ℝ}
    {H H' : Matrix (Config X) (Config X) ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    {S : Finset V} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ A ∈ supportedOperators X S,
      ‖(gibbsState β H * A).trace - (gibbsState β H' * A).trace‖ ≤ C * ‖A‖) :
    Matrix.traceNorm (regionMatrix (gibbsState β H) S - regionMatrix (gibbsState β H') S) ≤ C := by
  have hρ : ∀ {H : Matrix (Config X) (Config X) ℂ}, H.IsHermitian →
      (regionMatrix (gibbsState β H) S).IsHermitian := fun hH ↦
    (regionMatrix_posSemidef X (gibbsState_posSemidef β hH) S).1
  refine Matrix.traceNorm_le_of_forall_contraction _ _ fun U hU ↦ ?_
  rw [((hρ hH).sub (hρ hH')).eq, Matrix.sub_mul, Matrix.trace_sub, ← trace_mul_place,
    ← trace_mul_place]
  exact (hC _ (place_mem_supportedOperators U)).trans
    (mul_le_of_le_one_right hC0 ((norm_place_le U).trans hU))

/-- **The error of truncating the Hamiltonian for a given weight of the clusters**: the bound of
`Interaction.traceNorm_regionMatrix_gibbsState_sub_truncated_le_of_hasClusterWeight` for one
observable. -/
theorem norm_trace_gibbsState_sub_truncated_le_of_hasClusterWeight (Φ : Interaction X T)
    (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ k, ‖Φ.term k‖ ≤ J)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : HasGrowthConstant T α) {β K w : ℝ}
    (hw : HasClusterWeight T (2 * |β| * J) K w) (hr : α * w < 1) {S B : Finset V} (hSB : S ⊆ B)
    {L : ℕ} (hL1 : 0 < L) (hL : (L : ℕ∞) ≤ termsDist T S (crossingTerms T B))
    (hL0 : K * #(crossingTerms T S) * (α * w) ^ L ≤ Real.log 3 * (1 - α * w))
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X S) :
    ‖(gibbsState β (Φ.partialHamiltonian {k | T k ⊆ B}) * A).trace -
        (gibbsState β Φ.hamiltonian * A).trace‖ ≤
      4 * K * #(crossingTerms T S) * #(crossingTerms T B) / Real.log 3 * |β| * J /
          (1 - α * w) * (α * w) ^ L * ‖A‖ := by
  classical
  have h1r : 0 < 1 - α * w := sub_pos.2 hr
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hK0 := hw.1
  have hr0 : 0 ≤ α * w := mul_nonneg hα0 hw.2.1
  set E := (α * w) ^ L
  set q := 1 - α * w
  refine (Φ.norm_trace_gibbsState_sub_truncated_le_of_covariance_le hΦ hJ
    (supportedOperators_mono hSB hA)
    (C := 4 * K * (#(crossingTerms T S) : ℝ) * J * ‖A‖ / (Real.log 3 * q) * E)
    fun Ψ hΨh hΨJ _ τ hτ0 hτ1 k hk ↦ ?_).trans_eq (by field_simp)
  have hdist : (L : ℕ∞) ≤ connectingDist T S (T k) := hL.trans (termsDist_le hk)
  have hdisj : Disjoint S (T k) :=
    disjoint_of_connectingDist_pos (lt_of_lt_of_le (by exact_mod_cast hL1) hdist)
  have hmin : ((min #(crossingTerms T (T k)) #(crossingTerms T S) : ℕ) : ℝ) ≤
      #(crossingTerms T S) := by exact_mod_cast min_le_right _ _
  refine (Ψ.norm_generalizedCovariance_le_of_hasClusterWeight hΨh hJ0 hΨJ hα0 hα hw hr
    hdisj.symm (Φ.mem k) hA (connectingDist_comm (T := T) S (T k) ▸ hdist)
    (le_trans (by gcongr) hL0) hτ0 hτ1).trans ?_
  have := hJ k
  gcongr

/-- **Universal locality for a given weight of the clusters.** Let the terms of a Hermitian
interaction have norm at most `J`, let its supports have growth constant at most `α`, and let terms
of norm at most `2|β|J` with these supports have cluster weight `w` with constant `K`, where
`r = α w < 1`. Let `S ⊆ B` be regions, let `L ≥ 1` be at most the distance of `S` and the set `∂B`
of terms crossing the boundary of `B`, and let `K |∂S| r^L ≤ ln 3 (1 - r)`. Then the reductions to
`S` of the Gibbs states of the Hamiltonian and of its truncation to `B` satisfy
`‖ρ^S - ρ_B^S‖₁ ≤ v |β| J / (1 - r) r^L` with `v = 4 K |∂S| |∂B| / ln 3`. -/
theorem traceNorm_regionMatrix_gibbsState_sub_truncated_le_of_hasClusterWeight
    (Φ : Interaction X T) (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ k, ‖Φ.term k‖ ≤ J)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : HasGrowthConstant T α) {β K w : ℝ}
    (hw : HasClusterWeight T (2 * |β| * J) K w) (hr : α * w < 1) {S B : Finset V} (hSB : S ⊆ B)
    {L : ℕ} (hL1 : 0 < L) (hL : (L : ℕ∞) ≤ termsDist T S (crossingTerms T B))
    (hL0 : K * #(crossingTerms T S) * (α * w) ^ L ≤ Real.log 3 * (1 - α * w)) :
    Matrix.traceNorm (regionMatrix (gibbsState β (Φ.partialHamiltonian {k | T k ⊆ B})) S -
        regionMatrix (gibbsState β Φ.hamiltonian) S) ≤
      4 * K * #(crossingTerms T S) * #(crossingTerms T B) / Real.log 3 * |β| * J /
          (1 - α * w) * (α * w) ^ L := by
  have h1r : 0 < 1 - α * w := sub_pos.2 hr
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hK0 := hw.1
  have hr0 : 0 ≤ α * w := mul_nonneg hα0 hw.2.1
  exact traceNorm_regionMatrix_gibbsState_sub_le
    (isSelfAdjoint_sum _ fun k _ ↦ (hΦ k).isSelfAdjoint) (isHermitian_hamiltonian hΦ)
    (by positivity) fun A hA ↦ Φ.norm_trace_gibbsState_sub_truncated_le_of_hasClusterWeight hΦ hJ0
      hJ hα0 hα hw hr hSB hL1 hL hL0 hA

omit [DecidableEq κ] in
/-- **The error of truncating the Hamiltonian at high temperature**: the bound of
`Interaction.traceNorm_regionMatrix_gibbsState_sub_truncated_le` for one observable. -/
theorem norm_trace_gibbsState_sub_truncated_le (Φ : Interaction X T)
    (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 < J) (hJ : ∀ k, ‖Φ.term k‖ ≤ J)
    {α : ℝ} (hα0 : 0 < α) (hα : HasGrowthConstant T α) {β : ℝ} (hβ0 : β ≠ 0)
    (hβ : |β| < criticalInverseTemperature α J) {S B : Finset V} (hSB : S ⊆ B)
    {L : ℕ} (hL1 : 0 < L) (hL : (L : ℕ∞) ≤ termsDist T S (crossingTerms T B))
    (hL0 : #(crossingTerms T S) * Real.exp (-(L / thermalCorrelationLength α β J)) ≤
      Real.log 3 * (1 - Real.exp (-(1 / thermalCorrelationLength α β J))))
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X S) :
    ‖(gibbsState β (Φ.partialHamiltonian {k | T k ⊆ B}) * A).trace -
        (gibbsState β Φ.hamiltonian * A).trace‖ ≤
      4 * #(crossingTerms T S) * #(crossingTerms T B) / Real.log 3 * |β| * J /
          (1 - Real.exp (-(1 / thermalCorrelationLength α β J))) *
        Real.exp (-(L / thermalCorrelationLength α β J)) * ‖A‖ := by
  classical
  have hr1 : clusteringRatio α β J < 1 := (clusteringRatio_lt_one_iff hα0 hJ0).2 hβ
  have hr0 : 0 < clusteringRatio α β J :=
    mul_pos hα0 (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity)))
  rw [exp_neg_one_div_thermalCorrelationLength hr0 hr1,
    exp_neg_div_thermalCorrelationLength hr0 hr1] at *
  have h := Φ.norm_trace_gibbsState_sub_truncated_le_of_hasClusterWeight hΦ hJ0.le hJ
    hα0.le hα (hasClusterWeight_two_copies hJ0.le) hr1 hSB hL1 hL (by rwa [one_mul]) hA
  rwa [mul_one] at h

omit [DecidableEq κ] in
/-- **Universal locality at high temperature** (arXiv:1309.0816, Corollary `intensivity`). Under the
hypotheses of `Interaction.norm_generalizedCovariance_le`, let `S ⊆ B` be regions, let `L ≥ 1` be at
most the distance of `S` and the set `∂B` of terms crossing the boundary of `B`, and let
`|∂S| e^{-L/ξ} ≤ ln 3 (1 - e^{-1/ξ})`. Then the reductions to `S` of the Gibbs states of the
Hamiltonian and of its truncation to `B` satisfy
`‖ρ^S - ρ_B^S‖₁ ≤ v |β| J / (1 - e^{-1/ξ}) e^{-L/ξ}` with `v = 4 |∂S| |∂B| / ln 3`.

**Scope restriction (constants):** as in `Interaction.norm_generalizedCovariance_le`, the inverse
temperature `β*` and the length `ξ` are smaller, respectively larger, than in the source. See
`docs/paper-gaps/kgkre14_cluster_boundary_cost.tex`. -/
theorem traceNorm_regionMatrix_gibbsState_sub_truncated_le (Φ : Interaction X T)
    (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 < J) (hJ : ∀ k, ‖Φ.term k‖ ≤ J)
    {α : ℝ} (hα0 : 0 < α) (hα : HasGrowthConstant T α) {β : ℝ} (hβ0 : β ≠ 0)
    (hβ : |β| < criticalInverseTemperature α J) {S B : Finset V} (hSB : S ⊆ B)
    {L : ℕ} (hL1 : 0 < L) (hL : (L : ℕ∞) ≤ termsDist T S (crossingTerms T B))
    (hL0 : #(crossingTerms T S) * Real.exp (-(L / thermalCorrelationLength α β J)) ≤
      Real.log 3 * (1 - Real.exp (-(1 / thermalCorrelationLength α β J)))) :
    Matrix.traceNorm (regionMatrix (gibbsState β (Φ.partialHamiltonian {k | T k ⊆ B})) S -
        regionMatrix (gibbsState β Φ.hamiltonian) S) ≤
      4 * #(crossingTerms T S) * #(crossingTerms T B) / Real.log 3 * |β| * J /
          (1 - Real.exp (-(1 / thermalCorrelationLength α β J))) *
        Real.exp (-(L / thermalCorrelationLength α β J)) := by
  classical
  have hr1 : clusteringRatio α β J < 1 := (clusteringRatio_lt_one_iff hα0 hJ0).2 hβ
  have hr0 : 0 < clusteringRatio α β J :=
    mul_pos hα0 (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity)))
  rw [exp_neg_one_div_thermalCorrelationLength hr0 hr1,
    exp_neg_div_thermalCorrelationLength hr0 hr1] at *
  have h := Φ.traceNorm_regionMatrix_gibbsState_sub_truncated_le_of_hasClusterWeight hΦ hJ0.le hJ
    hα0.le hα (hasClusterWeight_two_copies hJ0.le) hr1 hSB hL1 hL (by rwa [one_mul])
  rwa [mul_one] at h

/-! ### Stability against distant perturbations -/

omit [DecidableEq κ] [∀ v, Nonempty (X v)] in
private theorem partialHamiltonian_eq_of_eqOn {Φ Ψ : Interaction X T} {B : Finset V}
    (h : ∀ k, T k ⊆ B → Φ.term k = Ψ.term k) :
    Φ.partialHamiltonian {k | T k ⊆ B} = Ψ.partialHamiltonian {k | T k ⊆ B} :=
  sum_congr rfl fun k hk ↦ h k (mem_filter.1 hk).2

/-- **Stability against distant perturbations for a given weight of the clusters**
(arXiv:1309.0816, Implication `impl:stability`). Let two interactions of strength at most `J` agree
on all terms inside `B`. Under the conditions of
`Interaction.traceNorm_regionMatrix_gibbsState_sub_truncated_le_of_hasClusterWeight` their Gibbs
states are exponentially close on every region `S ⊆ B` far from the boundary of `B`, whatever the
terms outside `B` are. -/
theorem traceNorm_regionMatrix_gibbsState_sub_le_of_eqOn_of_hasClusterWeight
    (Φ Ψ : Interaction X T) (hΦ : ∀ k, (Φ.term k).IsHermitian) (hΨ : ∀ k, (Ψ.term k).IsHermitian)
    {J : ℝ} (hJ0 : 0 ≤ J) (hΦJ : ∀ k, ‖Φ.term k‖ ≤ J) (hΨJ : ∀ k, ‖Ψ.term k‖ ≤ J)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : HasGrowthConstant T α) {β K w : ℝ}
    (hw : HasClusterWeight T (2 * |β| * J) K w) (hr : α * w < 1) {S B : Finset V} (hSB : S ⊆ B)
    (h : ∀ k, T k ⊆ B → Φ.term k = Ψ.term k)
    {L : ℕ} (hL1 : 0 < L) (hL : (L : ℕ∞) ≤ termsDist T S (crossingTerms T B))
    (hL0 : K * #(crossingTerms T S) * (α * w) ^ L ≤ Real.log 3 * (1 - α * w)) :
    Matrix.traceNorm (regionMatrix (gibbsState β Φ.hamiltonian) S -
        regionMatrix (gibbsState β Ψ.hamiltonian) S) ≤
      2 * (4 * K * #(crossingTerms T S) * #(crossingTerms T B) / Real.log 3 * |β| * J /
          (1 - α * w) * (α * w) ^ L) := by
  have h1 := Φ.traceNorm_regionMatrix_gibbsState_sub_truncated_le_of_hasClusterWeight hΦ hJ0 hΦJ
    hα0 hα hw hr hSB hL1 hL hL0
  have h2 := Ψ.traceNorm_regionMatrix_gibbsState_sub_truncated_le_of_hasClusterWeight hΨ hJ0 hΨJ
    hα0 hα hw hr hSB hL1 hL hL0
  rw [partialHamiltonian_eq_of_eqOn h] at h1
  rw [Matrix.traceNorm_sub_comm] at h1
  exact (Matrix.traceNorm_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)

omit [DecidableEq κ] in
/-- **Stability against distant perturbations at high temperature** (arXiv:1309.0816, Implication
`impl:stability`). Below the critical inverse temperature, two interactions of strength at most `J`
that agree on all terms inside `B` have Gibbs states that are exponentially close on every region
`S ⊆ B` far from the boundary of `B`. The constants are those of
`Interaction.traceNorm_regionMatrix_gibbsState_sub_truncated_le`. -/
theorem traceNorm_regionMatrix_gibbsState_sub_le_of_eqOn (Φ Ψ : Interaction X T)
    (hΦ : ∀ k, (Φ.term k).IsHermitian) (hΨ : ∀ k, (Ψ.term k).IsHermitian)
    {J : ℝ} (hJ0 : 0 < J) (hΦJ : ∀ k, ‖Φ.term k‖ ≤ J) (hΨJ : ∀ k, ‖Ψ.term k‖ ≤ J)
    {α : ℝ} (hα0 : 0 < α) (hα : HasGrowthConstant T α) {β : ℝ} (hβ0 : β ≠ 0)
    (hβ : |β| < criticalInverseTemperature α J) {S B : Finset V} (hSB : S ⊆ B)
    (h : ∀ k, T k ⊆ B → Φ.term k = Ψ.term k)
    {L : ℕ} (hL1 : 0 < L) (hL : (L : ℕ∞) ≤ termsDist T S (crossingTerms T B))
    (hL0 : #(crossingTerms T S) * Real.exp (-(L / thermalCorrelationLength α β J)) ≤
      Real.log 3 * (1 - Real.exp (-(1 / thermalCorrelationLength α β J)))) :
    Matrix.traceNorm (regionMatrix (gibbsState β Φ.hamiltonian) S -
        regionMatrix (gibbsState β Ψ.hamiltonian) S) ≤
      2 * (4 * #(crossingTerms T S) * #(crossingTerms T B) / Real.log 3 * |β| * J /
          (1 - Real.exp (-(1 / thermalCorrelationLength α β J))) *
        Real.exp (-(L / thermalCorrelationLength α β J))) := by
  have h1 := Φ.traceNorm_regionMatrix_gibbsState_sub_truncated_le hΦ hJ0 hΦJ hα0 hα hβ0 hβ hSB
    hL1 hL hL0
  have h2 := Ψ.traceNorm_regionMatrix_gibbsState_sub_truncated_le hΨ hJ0 hΨJ hα0 hα hβ0 hβ hSB
    hL1 hL hL0
  classical
  rw [partialHamiltonian_eq_of_eqOn h] at h1
  rw [Matrix.traceNorm_sub_comm] at h1
  exact (Matrix.traceNorm_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)

end Interaction

end ManyBody
