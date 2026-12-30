/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.Separator
public import QICLean.ManyBody.Thermal.QuadraticAreaLaw
public import QICLean.ManyBody.Entropy.GibbsMarkov.CommutatorBound
public import QICLean.ManyBody.Entropy.GibbsMarkov.HighTemperature
import QICLean.ManyBody.Entropy.GibbsMarkov.RelaxationLimit

/-!
# A sharp area coefficient from a vertex separator

Charge a single-site cut at each site of a separator. The strength at
a site is the norm of the sum of the bonds coupling it to other sites.
This can exploit cancellations and excludes arbitrary on-site fields.

For a commuting interaction this accounts for the full information.
For general interactions the remaining information is at most quartic
in the inverse temperature. Hence the quadratic coefficient is bounded
by half the sum of squared strengths on any separator.
-/

@[expose] public section

open Finset Matrix Filter Topology ManyBody.GlobalMarkov
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι]
    {S : ι → Finset V} (Φ : Interaction X S) (hh : ∀ i, (Φ.term i).IsHermitian)
    {A U : Finset V}

omit [∀ v, Nonempty (X v)] in
/-- Mutual information is conditional information with an empty buffer. -/
theorem stateMutualInformation_eq_mixedCMI {ρ : Matrix (Config X) (Config X) ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (A : Finset V) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ = mixedCMI ρ hρ.isHermitian A ∅ Aᶜ := by
  simp [mixedCMI, stateMutualInformation, regionEntropyOf_empty hρ ht, regionEntropyOf_univ]

/-- Limit of the mutual information across a fixed cut, divided by `β²`. -/
theorem tendsto_stateMutualInformation_div_sq {H : Matrix (Config X) (Config X) ℂ}
    (hH : H.IsHermitian) (A : Finset V) :
    Tendsto (fun β : ℝ ↦ stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH)
        A Aᶜ / β ^ 2) (𝓝[≠] 0)
      (𝓝 (((jointFluctuation A Aᶜ H) ^ 2).trace.re / (2 * Fintype.card (Config X)))) := by
  have hp : IsTripartition A ∅ Aᶜ := by simpa using cut_tripartition A ∅
  have h := tendsto_gibbsState_mixedCMI_div_sq hp hH
  rw [union_empty, empty_union] at h
  exact h.congr fun β ↦ by
    rw [stateMutualInformation_eq_mixedCMI (gibbsState_posSemidef β hH) (gibbsState_trace β hH)]

namespace Interaction

/-- Strength coupling a site to the rest, measured after summing its bonds.
An arbitrarily strong one-site field contributes zero. -/
noncomputable def bondStrength (x : V) :=
  ‖Φ.partialHamiltonian (crossingTerms S {x})‖

omit [∀ v, Nonempty (X v)] in
theorem bondStrength_nonneg (x : V) : 0 ≤ Φ.bondStrength x := norm_nonneg _

omit [∀ v, Nonempty (X v)] in
/-- Only interactions with at least two distinct sites enter the budget. -/
theorem bondStrength_le (x : V) :
    Φ.bondStrength x ≤
      ∑ i ∈ univ.filter (fun i ↦ x ∈ S i ∧ 2 ≤ (S i).card), ‖Φ.term i‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _)
  intro i hi
  obtain ⟨⟨y, hy, hyx⟩, ⟨z, hz, hzx⟩⟩ := mem_crossingTerms.mp hi
  obtain rfl := mem_singleton.mp hyx
  exact mem_filter.mpr ⟨mem_univ _, hy, one_lt_card.mpr
    ⟨z, hz, y, hy, fun he ↦ hzx (mem_singleton.mpr he)⟩⟩

omit [∀ v, Nonempty (X v)] in
/-- The coefficient is the sum of squared site strengths on the chosen separator. -/
noncomputable def separatorCost (U : Finset V) := (∑ x ∈ U, Φ.bondStrength x ^ 2) / 2

omit [∀ v, Nonempty (X v)] in
theorem separatorCost_le {J : ℝ} (h : ∀ x ∈ U, Φ.bondStrength x ≤ J) :
    Φ.separatorCost U ≤ U.card * J ^ 2 / 2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum
    (fun x hx ↦ pow_le_pow_left₀ (Φ.bondStrength_nonneg x) (h x hx) 2)

include hh in
/-- Localize the quadratic cost of decoupling to a separator. The residual
term is exactly conditional information given the separator. -/
theorem stateMutualInformation_le_separatorCost_add_cmi (A U : Finset V) (β : ℝ) :
    let σ := gibbsState β Φ.hamiltonian
    let hσ := gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)
    stateMutualInformation σ hσ A Aᶜ ≤
      β ^ 2 * Φ.separatorCost U + mixedCMI σ hσ (A \ U) U (Aᶜ \ U) := by
  have hH := Φ.isHermitian_hamiltonian hh
  refine (stateMutualInformation_le_sum_add_mixedCMI (gibbsState_posSemidef β hH)
    (gibbsState_trace β hH) A U).trans (add_le_add ?_ le_rfl)
  rw [separatorCost, ← mul_div_assoc, mul_sum, sum_div]
  apply sum_le_sum
  intro x _
  obtain ⟨K, hK, M, hM, he⟩ := Φ.exists_hamiltonian_eq_add_crossing {x}
  refine (stateMutualInformation_gibbsState_le_sq hK hM hH he β).trans_eq ?_
  rw [mul_pow, sq_abs, bondStrength]

variable (hs : ∀ i, S i ⊆ A \ U ∪ U ∨ S i ⊆ U ∪ (Aᶜ \ U))
include hh hs

/-- The only remaining term is bounded by the two-cluster relaxation gap. -/
theorem stateMutualInformation_le_separatorCost_add_medGap (β : ℝ) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤
        β ^ 2 * Φ.separatorCost U + medGap (cut_tripartition A U) β Φ :=
  (Φ.stateMutualInformation_le_separatorCost_add_cmi hh A U β).trans
    (add_le_add le_rfl (gibbsState_mixedCMI_le_medGap (cut_tripartition A U) hh hs β))

/-- A finite-temperature estimate with an explicit quartic correction. -/
theorem stateMutualInformation_le_separatorCost_add_commutatorCost (β : ℝ) :
    let L := Φ.partialHamiltonian (univ.filter fun i ↦ S i ⊆ A \ U ∪ U)
    stateMutualInformation (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤
        β ^ 2 * Φ.separatorCost U + commutatorCost β L (Φ.hamiltonian - L) :=
  (Φ.stateMutualInformation_le_separatorCost_add_medGap hh hs β).trans
    (add_le_add le_rfl (medGap_le_commutatorCost (cut_tripartition A U) hh hs β))

/-- For commuting interactions the quadratic estimate holds without correction
at every temperature. Only commutation across the split is necessary. -/
theorem stateMutualInformation_le_separatorCost_of_commute_across
    (hc : ∀ i j, S i ⊆ A \ U ∪ U → ¬S j ⊆ A \ U ∪ U → Commute (Φ.term i) (Φ.term j))
    (β : ℝ) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤
        β ^ 2 * Φ.separatorCost U := by
  have h := Φ.stateMutualInformation_le_separatorCost_add_medGap hh hs β
  rwa [medGap_eq_zero_of_commute_across (cut_tripartition A U) hh hs hc, add_zero] at h

/-- Sharp separator estimate for commuting Gibbs states, including all on-site fields. -/
theorem stateMutualInformation_le_separatorCost
    (hc : Pairwise fun i j ↦ Commute (Φ.term i) (Φ.term j)) (β : ℝ) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤ β ^ 2 * Φ.separatorCost U :=
  Φ.stateMutualInformation_le_separatorCost_of_commute_across hh hs
    (fun _ _ hi hj ↦ hc fun he ↦ hj (he ▸ hi)) β

/-- **Sharp quadratic coefficient for arbitrary interactions.** The result bounds
the normalized squared Hilbert–Schmidt norm of the part coupling both sides. -/
theorem jointFluctuation_le_separatorCost :
    ((jointFluctuation A Aᶜ Φ.hamiltonian) ^ 2).trace.re / (2 * Fintype.card (Config X)) ≤
      Φ.separatorCost U := by
  have ht := tendsto_medGap_div_fourth (cut_tripartition A U) hh hs
  have hu : Tendsto (fun β : ℝ ↦ β ^ 2) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).pow 2)
  have hz := (ht.mul hu).const_add (Φ.separatorCost U)
  rw [mul_zero, add_zero] at hz
  refine le_of_tendsto_of_tendsto
    (tendsto_stateMutualInformation_div_sq (Φ.isHermitian_hamiltonian hh) A) hz ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  change β ≠ 0 at hβ
  rw [div_le_iff₀ (by positivity : 0 < β ^ 2)]
  refine (Φ.stateMutualInformation_le_separatorCost_add_medGap hh hs β).trans_eq ?_
  field_simp

end Interaction

end ManyBody
