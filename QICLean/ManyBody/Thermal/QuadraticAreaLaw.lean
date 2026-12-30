/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.AreaLaw
public import QICLean.Analysis.Norm.SchattenNorm
public import QICLean.ManyBody.Sites.Lattice.BoundarySmoothing
import QICLean.Algebra.Combinatorics.GateIncidence
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Entropy.MutualInformation.CorrelationBound
import QICLean.Entropy.Relative.Pinsker
import QICLean.ManyBody.Entropy.MixedRegionEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quadratic thermal area law

Keep the reverse relative entropy in the free-energy balance. Pinsker
in both directions gives a trace-distance bound linear in the norm of
the coupling and a mutual information bound quadratic in that norm.
The off-equilibrium estimate has an additional term measured by the
relative entropy from the Gibbs state.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open Finset Matrix ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ρ : Matrix (Config X) (Config X) ℂ}

/-- In cut coordinates the product of regional states is the
Kronecker product of the two partial traces. -/
theorem productOfMarginals_compl_eq (ρ : Matrix (Config X) (Config X) ℂ) (A : Finset V) :
    let e := (cutEquiv X A).symm
    let ω := ρ.submatrix e e
    productOfMarginals ρ A Aᶜ =
      (partialTraceRight ω ⊗ₖ partialTraceLeft ω).reindex e e := by
  rw [productOfMarginals, regionMatrix_compl_eq_partialTraceLeft,
    place_mul_place_compl_reindex]
  rfl

/-- Pinsker's inequality for the correlations across a region cut. -/
theorem half_traceNorm_sq_le_stateMutualInformation (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (A : Finset V) :
    1 / 2 * traceNorm (productOfMarginals ρ A Aᶜ - ρ) ^ 2 ≤
      stateMutualInformation ρ hρ.isHermitian A Aᶜ := by
  let e := (cutEquiv X A).symm
  let ω := ρ.submatrix e e
  have hω : ω.PosSemidef := hρ.submatrix e
  have he : ω.reindex e e = ρ := by ext; simp [ω]
  have hn : traceNorm (productOfMarginals ρ A Aᶜ - ρ) =
      traceNorm (ω - partialTraceRight ω ⊗ₖ partialTraceLeft ω) := by
    rw [traceNorm_sub_comm, ← traceNorm_reindex e e
      (ω - partialTraceRight ω ⊗ₖ partialTraceLeft ω)]
    change _ = traceNorm (ω.reindex e e -
      (partialTraceRight ω ⊗ₖ partialTraceLeft ω).reindex e e)
    rw [he, productOfMarginals_compl_eq]
  have hc : regionEntropyOf ρ hρ.isHermitian Aᶜ =
      vonNeumannEntropy (partialTraceLeft ω) hω.partialTraceLeft.isHermitian := by
    have h := regionMatrix_compl_eq_partialTraceLeft X ρ A
    exact (vonNeumannEntropy_congr (h.trans (Matrix.reindex_apply _ _ _)) _
      ((isHermitian_submatrix_equiv _).mpr hω.partialTraceLeft.isHermitian)).trans
        (vonNeumannEntropy_submatrix_equiv _ _ _)
  rw [hn, stateMutualInformation, union_compl, regionEntropyOf_univ, hc]
  have hp := half_mul_traceNorm_sub_sq_le_mutualInformation hω
    (by rw [show ω = ρ.submatrix e e from rfl, trace_submatrix_equiv, hρ1])
  rw [vonNeumannEntropy_submatrix_equiv e ρ hρ.isHermitian] at hp
  exact hp

/-- The product of the marginals factorizes on products of local observables. -/
theorem trace_productOfMarginals_mul_mul {A B : Finset V} (hAB : Disjoint A B)
    (hU : A ∪ B = univ) (ρ : Matrix (Config X) (Config X) ℂ)
    {L R : Matrix (Config X) (Config X) ℂ} (hL : L ∈ supportedOperators X A)
    (hR : R ∈ supportedOperators X B) :
    (productOfMarginals ρ A B * (L * R)).trace = (ρ * L).trace * (ρ * R).trace := by
  obtain ⟨P, rfl⟩ := exists_eq_place_of_mem_supportedOperators hL
  obtain ⟨Q, rfl⟩ := exists_eq_place_of_mem_supportedOperators hR
  have h := commute_of_mem_supportedOperators_of_disjoint
    (place_mem_supportedOperators (regionMatrix ρ B)) (place_mem_supportedOperators P) hAB.symm
  rw [productOfMarginals, Matrix.mul_assoc, ← Matrix.mul_assoc _ (place A P), h.eq,
    Matrix.mul_assoc (place A P), ← Matrix.mul_assoc, ← place_mul, ← place_mul,
    trace_place_mul_place_of_compl hAB hU, trace_mul_place, trace_mul_place]

/-- A local observable sees only the way the cut divides its own
support. Thus the cut can be replaced by its intersection with that support. -/
theorem trace_productOfMarginals_mul_inter (ρ : Matrix (Config X) (Config X) ℂ)
    (A : Finset V) {Z : Finset V} {M : Matrix (Config X) (Config X) ℂ}
    (hM : M ∈ supportedOperators X Z) :
    (productOfMarginals ρ A Aᶜ * M).trace =
      (productOfMarginals ρ (Z ∩ A) (Z ∩ A)ᶜ * M).trace := by
  induction hM using supportedOperators_induction with
  | add L R _ _ ih ih' => simp only [Matrix.mul_add, trace_add, ih, ih']
  | smul c M _ ih => simp only [Matrix.mul_smul, trace_smul, ih]
  | prod m hm =>
    let L (v : V) := if v ∈ A then m v else 1
    let R (v : V) := if v ∈ A then 1 else m v
    have hL : piKronecker L ∈ supportedOperators X (Z ∩ A) := by
      refine piKronecker_mem_supportedOperators fun v hv ↦ ?_
      by_cases ha : v ∈ A
      · simp [L, hm v (fun hz ↦ hv (mem_inter.mpr ⟨hz, ha⟩))]
      simp [L, ha]
    have hR : piKronecker R ∈ supportedOperators X Aᶜ := by
      refine piKronecker_mem_supportedOperators fun v hv ↦ ?_
      simp [R, notMem_compl.mp hv]
    have he : piKronecker m = piKronecker L * piKronecker R := by
      rw [piKronecker_mul]
      congr 1
      funext v
      by_cases h : v ∈ A <;> simp [L, R, h]
    rw [he, trace_productOfMarginals_mul_mul disjoint_compl_right (union_compl A) ρ
      (supportedOperators_mono inter_subset_right hL) hR,
      trace_productOfMarginals_mul_mul disjoint_compl_right (union_compl _) ρ hL
        (supportedOperators_mono (compl_le_compl inter_subset_right) hR)]

/-- The two orders of the complementary marginals give the same state. -/
theorem productOfMarginals_compl (ρ : Matrix (Config X) (Config X) ℂ) (A : Finset V) :
    productOfMarginals ρ Aᶜ A = productOfMarginals ρ A Aᶜ :=
  (commute_of_mem_supportedOperators_of_disjoint (place_mem_supportedOperators _)
    (place_mem_supportedOperators _) disjoint_compl_left).eq

section Balance

variable [∀ v, Nonempty (X v)] {A : Finset V} {H HA Hc HB : Matrix (Config X) (Config X) ℂ}

/-- The trace distance to a full-rank Gibbs state is controlled by
the relative entropy at any real inverse temperature. -/
theorem half_traceNorm_sq_le_relativeEntropy_gibbsState (hH : H.IsHermitian)
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (β : ℝ) :
    1 / 2 * traceNorm (ρ - gibbsState β H) ^ 2 ≤ quantumRelativeEntropy ρ (gibbsState β H) := by
  refine half_mul_traceNorm_sub_sq_le_quantumRelativeEntropy hρ hρ1 (gibbsState_posSemidef β hH)
    (gibbsState_trace β hH) fun v hv ↦ ?_
  have he : v = 0 := mulVec_injective_of_isUnit (gibbsState_posDef β hH).isUnit
    (hv.trans (mulVec_zero _).symm)
  rw [he, mulVec_zero]

omit [∀ v, Nonempty (X v)] in
private theorem energy_le (β : ℝ) (K Δ : Matrix (Config X) (Config X) ℂ) :
    β * (K * Δ).trace.re ≤ |β| * ‖K‖ * traceNorm Δ := by
  rw [trace_mul_comm, mul_assoc]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_trace_mul_le_l2_opNorm_mul_traceNorm _ _)) (abs_nonneg β)

/-- **Robust quadratic area law.** The free-energy error of the state
is additive. The distance to equilibrium multiplies the boundary
interaction. At equilibrium both errors vanish. -/
theorem stateMutualInformation_le_relativeEntropy_add_quadratic
    (hA : HA ∈ supportedOperators X A) (hB : HB ∈ supportedOperators X Aᶜ)
    (hH : H.IsHermitian) (hsplit : H = HA + Hc + HB) (β : ℝ)
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤
      quantumRelativeEntropy ρ (gibbsState β H) +
        |β| * ‖Hc‖ * traceNorm (ρ - gibbsState β H) + (|β| * ‖Hc‖) ^ 2 / 2 := by
  let τ := productOfMarginals ρ A Aᶜ
  let σ := gibbsState β H
  have hp := half_traceNorm_sq_le_relativeEntropy_gibbsState hH
    (productOfMarginals_posSemidef disjoint_compl_right (union_compl A) hρ)
    (trace_productOfMarginals disjoint_compl_right (union_compl A) hρ1) β
  have hb := stateMutualInformation_add_relativeEntropy_eq disjoint_compl_right
    (union_compl A) hA hB hH hsplit β hρ hρ1
  have ht := traceNorm_sub_le τ σ ρ
  rw [traceNorm_sub_comm σ ρ] at ht
  have h := (energy_le β Hc (τ - ρ)).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))
  linarith only [hp, hb, h, sq_nonneg (traceNorm (τ - σ) - |β| * ‖Hc‖)]

/-- **Quadratic thermal area law.** The coefficient `1/2` is obtained
by retaining the reverse relative entropy and completing the square.
The usual linear estimate is also available at all temperatures. -/
theorem stateMutualInformation_gibbsState_le_sq
    (hA : HA ∈ supportedOperators X A) (hB : HB ∈ supportedOperators X Aᶜ)
    (hH : H.IsHermitian) (hsplit : H = HA + Hc + HB) (β : ℝ) :
    stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH) A Aᶜ ≤
      (|β| * ‖Hc‖) ^ 2 / 2 := by
  simpa using stateMutualInformation_le_relativeEntropy_add_quadratic hA hB hH hsplit β
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH)

/-- Linear trace-norm error on replacing a thermal state by its
uncorrelated marginals. The coefficient uses the operator norm of
the sum of the crossing terms, allowing cancellation. -/
theorem traceNorm_productOfMarginals_sub_gibbsState_le
    (hA : HA ∈ supportedOperators X A) (hB : HB ∈ supportedOperators X Aᶜ)
    (hH : H.IsHermitian) (hsplit : H = HA + Hc + HB) (β : ℝ) :
    traceNorm (productOfMarginals (gibbsState β H) A Aᶜ - gibbsState β H) ≤ |β| * ‖Hc‖ := by
  have h := (half_traceNorm_sq_le_stateMutualInformation (gibbsState_posSemidef β hH)
    (gibbsState_trace β hH) A).trans (stateMutualInformation_gibbsState_le_sq hA hB hH hsplit β)
  apply le_of_sq_le_sq _ (by positivity)
  linarith

/-- A state with small free-energy excess is close to the product of
its own marginals whenever the boundary coupling is weak. -/
theorem traceNorm_productOfMarginals_sub_le_of_relativeEntropy
    (hA : HA ∈ supportedOperators X A) (hB : HB ∈ supportedOperators X Aᶜ)
    (hH : H.IsHermitian) (hsplit : H = HA + Hc + HB) (β : ℝ)
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    traceNorm (productOfMarginals ρ A Aᶜ - ρ) ≤
      √(2 * quantumRelativeEntropy ρ (gibbsState β H)) + |β| * ‖Hc‖ := by
  have hp := half_traceNorm_sq_le_relativeEntropy_gibbsState hH hρ hρ1 β
  have hd : traceNorm (ρ - gibbsState β H) ≤ √(2 * quantumRelativeEntropy ρ (gibbsState β H)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hs := Real.sq_sqrt
    (show 0 ≤ 2 * quantumRelativeEntropy ρ (gibbsState β H) by
      linarith [sq_nonneg (traceNorm (ρ - gibbsState β H))])
  have h := (half_traceNorm_sq_le_stateMutualInformation hρ hρ1 A).trans
    (stateMutualInformation_le_relativeEntropy_add_quadratic hA hB hH hsplit β hρ hρ1)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hs, h, mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ |β| * ‖Hc‖)]

end Balance

/-- The last two regions exhaust the complement of the first. -/
theorem GlobalMarkov.IsTripartition.union_eq_compl_left {A B C : Finset V}
    (hpart : IsTripartition A B C) : B ∪ C = Aᶜ := by
  ext x
  have hall : x ∈ A ∪ B ∪ C := hpart.union_eq_univ ▸ mem_univ _
  have hab : x ∈ A → x ∉ B := fun hx ↦ Finset.disjoint_left.mp hpart.disjoint_AB hx
  have hac : x ∈ A → x ∉ C := fun hx ↦ Finset.disjoint_left.mp hpart.disjoint_AC hx
  simp only [mem_union, mem_compl] at hall ⊢
  tauto

/-- Conditional mutual information is at most the mutual information
across either full cut. This direction needs just subadditivity. -/
theorem mixedCMI_le_stateMutualInformation (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    {A B C : Finset V} (hpart : IsTripartition A B C) :
    mixedCMI ρ hρ.isHermitian A B C ≤ stateMutualInformation ρ hρ.isHermitian A Aᶜ := by
  have h := stateMutualInformation_nonneg hρ hρ1 hpart.disjoint_AB
  rw [stateMutualInformation] at h
  rw [mixedCMI, hpart.union_eq_compl_left, stateMutualInformation, union_compl,
    regionEntropyOf_univ]
  linarith

namespace Interaction

variable [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
  (Φ : Interaction X S) (hH : Φ.hamiltonian.IsHermitian) (β : ℝ) {J : ℝ}
  (hJ : 0 ≤ J) (hsite : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J)

omit [∀ v, Nonempty (X v)] in
include hsite in
/-- The sum of the norms of the terms crossing any region is bounded
by the site budget times the number of sites in that region. -/
theorem sum_norm_crossingTerms_le_card (A : Finset V) :
    ∑ i ∈ crossingTerms S A, ‖Φ.term i‖ ≤ J * A.card := by
  refine le_trans ?_ (sum_filter_not_disjoint_le S (fun _ ↦ norm_nonneg _) hsite A)
  refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ norm_nonneg _
  exact mem_filter.mpr ⟨mem_univ _, not_disjoint_iff.mpr (mem_crossingTerms.mp hi).1⟩

include hH hsite in
/-- A local cut costs at most the total incident budget, with an
additive term for the relative entropy from equilibrium. -/
theorem traceNorm_productOfMarginals_sub_le (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (A : Finset V) :
    traceNorm (productOfMarginals ρ A Aᶜ - ρ) ≤
      √(2 * quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)) + |β| * (J * A.card) := by
  obtain ⟨HA, hA, HB, hB, h⟩ := Φ.exists_hamiltonian_eq_add_crossing A
  refine (traceNorm_productOfMarginals_sub_le_of_relativeEntropy hA hB hH h β hρ hρ1).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  exact (norm_sum_le _ _).trans (Φ.sum_norm_crossingTerms_le_card hsite A)

include hH hsite in
/-- A term on `Z` sees the smaller of `Z ∩ A` and `Z ∖ A`. Decoupling
just those sites has the same expectation as decoupling the full region. -/
theorem crossing_energy_le_mul_cutMultiplicity (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (A : Finset V) {Z : Finset V} {K : Matrix (Config X) (Config X) ℂ}
    (hK : K ∈ supportedOperators X Z) :
    β * (K * (productOfMarginals ρ A Aᶜ - ρ)).trace.re ≤
      |β| * ‖K‖ * (√(2 * quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)) +
        |β| * (J * cutMultiplicity A Z)) := by
  let δ := √(2 * quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian))
  have hb (R : Finset V) : β * (K * (productOfMarginals ρ R Rᶜ - ρ)).trace.re ≤
      |β| * ‖K‖ * (δ + |β| * (J * (Z ∩ R).card)) := by
    have he : (K * (productOfMarginals ρ R Rᶜ - ρ)).trace =
        (K * (productOfMarginals ρ (Z ∩ R) (Z ∩ R)ᶜ - ρ)).trace := by
      rw [trace_mul_comm, trace_mul_comm K, Matrix.sub_mul, Matrix.sub_mul, trace_sub,
        trace_sub, trace_productOfMarginals_mul_inter ρ R hK]
    rw [he]
    exact (energy_le _ _ _).trans (mul_le_mul_of_nonneg_left
      (Φ.traceNorm_productOfMarginals_sub_le hH β hsite hρ hρ1 _) (by positivity))
  rcases le_total (Z ∩ A).card (Z \ A).card with h | h
  · rw [cutMultiplicity, min_eq_left h]
    exact hb A
  rw [cutMultiplicity, min_eq_right h, sdiff_eq_inter_compl]
  simpa only [compl_compl, productOfMarginals_compl] using hb Aᶜ

include hH hsite in
/-- **Local quadratic bound.** The temperature-squared term is a
sum over the crossing supports weighted by their smaller side.
Only the first power of the total crossing budget enters. -/
theorem stateMutualInformation_le_relativeEntropy_add_sum_cutMultiplicity
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (A : Finset V) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian) +
      |β| * √(2 * quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)) *
        (∑ i ∈ crossingTerms S A, ‖Φ.term i‖) +
      β ^ 2 * J * ∑ i ∈ crossingTerms S A, ‖Φ.term i‖ * cutMultiplicity A (S i) := by
  let τ := productOfMarginals ρ A Aᶜ
  let σ := gibbsState β Φ.hamiltonian
  obtain ⟨HA, hA, HB, hB, h⟩ := Φ.exists_hamiltonian_eq_add_crossing A
  have he := stateMutualInformation_add_relativeEntropy_eq disjoint_compl_right
    (union_compl A) hA hB hH h β hρ hρ1
  have hnn : 0 ≤ quantumRelativeEntropy τ σ := le_trans
    (mul_nonneg (by norm_num) (sq_nonneg _)) (half_traceNorm_sq_le_relativeEntropy_gibbsState
      hH (productOfMarginals_posSemidef disjoint_compl_right (union_compl A) hρ)
      (trace_productOfMarginals disjoint_compl_right (union_compl A) hρ1) β)
  refine (le_add_of_nonneg_right hnn).trans (he.trans_le ?_)
  rw [add_assoc, LocalInteraction.partialHamiltonian, sum_mul, trace_sum, Complex.re_sum,
    mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun i _ ↦ ?_)
  refine (Φ.crossing_energy_le_mul_cutMultiplicity hH β hsite hρ hρ1 A (Φ.mem i)).trans_eq ?_
  rw [← sq_abs β]
  ring

include hH hsite in
/-- **Thermal area law quadratic in inverse temperature.** There is
no system-size or on-site dimension factor. -/
theorem stateMutualInformation_gibbsState_le_sum_cutMultiplicity (A : Finset V) :
    stateMutualInformation (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A Aᶜ ≤
      β ^ 2 * J * ∑ i ∈ crossingTerms S A, ‖Φ.term i‖ * cutMultiplicity A (S i) := by
  simpa using Φ.stateMutualInformation_le_relativeEntropy_add_sum_cutMultiplicity hH β hsite
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH) A

include hH hJ hsite in
/-- From a geometric bound on the weighted cut to the better of
the linear and quadratic temperature laws. -/
theorem stateMutualInformation_gibbsState_le_min (A : Finset V) (P : ℝ)
    (hcut : ∑ i ∈ crossingTerms S A, ‖Φ.term i‖ * cutMultiplicity A (S i) ≤ J * P) :
    stateMutualInformation (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A Aᶜ ≤
      min (2 * |β| * J) ((β * J) ^ 2) * P := by
  -- Each crossing carries multiplicity at least one.
  have hs : ∑ i ∈ crossingTerms S A, ‖Φ.term i‖ ≤ J * P := by
    refine (sum_le_sum fun i hi ↦ le_mul_of_one_le_right (norm_nonneg _) ?_).trans hcut
    exact_mod_cast (cutMultiplicity_pos A _).mpr (mem_crossingTerms.mp hi)
  have hlin := (Φ.stateMutualInformation_gibbsState_le_sum_norm hH β A).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  have hsq := (Φ.stateMutualInformation_gibbsState_le_sum_cutMultiplicity hH β hsite A).trans
    (mul_le_mul_of_nonneg_left hcut (by positivity))
  rcases le_total (2 * |β| * J) ((β * J) ^ 2) with h | h
  · rw [min_eq_left h]; exact hlin.trans_eq (by ring)
  rw [min_eq_right h]; exact hsq.trans_eq (by ring)

end Interaction

end ManyBody
