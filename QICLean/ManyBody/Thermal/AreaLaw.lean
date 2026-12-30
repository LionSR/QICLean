/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Cut
public import QICLean.ManyBody.Thermal.MutualInformation
import QICLean.Entropy.Relative.KleinInequality

/-!
# The area law for the mutual information of a thermal state

Let `ρ` be the Gibbs state at inverse temperature `β` of `H = H_A + H_∂ + H_B`, where `H_A` acts on
a region `A`, `H_B` on its complement `B`, and `H_∂` is arbitrary. The product `ρ_A ⊗ ρ_B` of the
marginals has free energy at least that of `ρ`, and `H_A` and `H_B` have the same expectation in
both states. Hence `I(A : B) ≤ β tr(H_∂ (ρ_A ⊗ ρ_B - ρ))`, a bound by the interaction across the
boundary alone, at every temperature.

## Main results

* `ManyBody.stateMutualInformation_gibbsState_add_relativeEntropy`: the exact identity
  `I(A : B) + D(ρ_A ⊗ ρ_B ‖ ρ) = β tr(H_∂ (ρ_A ⊗ ρ_B - ρ))`.
* `ManyBody.stateMutualInformation_gibbsState_le`,
  `ManyBody.stateMutualInformation_gibbsState_le_norm`: the area law of arXiv:0704.3906, eq.
  `QthermalArea`, and its bound `2 β ‖H_∂‖`.
* `ManyBody.Interaction.stateMutualInformation_gibbsState_le_sum_norm`,
  `ManyBody.Interaction.stateMutualInformation_gibbsState_le_card`: for an interaction, the bound by
  the norms and by the number of the terms crossing the cut.

## References

* M. M. Wolf, F. Verstraete, M. B. Hastings, J. I. Cirac, *Area laws in quantum systems: mutual
  information and correlations*, arXiv:0704.3906.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The product `ρ_A ⊗ ρ_B` of the marginals of `ρ` on two regions, as a matrix on all sites. -/
noncomputable def productOfMarginals (ρ : Matrix (Config X) (Config X) ℂ) (A B : Finset V) :
    Matrix (Config X) (Config X) ℂ :=
  place A (regionMatrix ρ A) * place B (regionMatrix ρ B)

section Marginals

variable {ρ : Matrix (Config X) (Config X) ℂ} {A B : Finset V}

/-- The product of the marginals on two complementary regions is a state. -/
theorem productOfMarginals_posSemidef (hAB : Disjoint A B) (hU : A ∪ B = Finset.univ)
    (hρ : ρ.PosSemidef) : (productOfMarginals ρ A B).PosSemidef :=
  posSemidef_place_mul_place hAB hU (regionMatrix_posSemidef X hρ A)
    (regionMatrix_posSemidef X hρ B)

/-- The product of the marginals on two complementary regions has trace one. -/
theorem trace_productOfMarginals (hAB : Disjoint A B) (hU : A ∪ B = Finset.univ)
    (hρ1 : ρ.trace = 1) : (productOfMarginals ρ A B).trace = 1 := by
  rw [productOfMarginals, trace_place_mul_place_of_compl hAB hU, trace_regionMatrix,
    trace_regionMatrix, hρ1, mul_one]

/-- The product of the marginals agrees with the state on observables of the first region. -/
theorem trace_productOfMarginals_mul_left (hAB : Disjoint A B) (hU : A ∪ B = Finset.univ)
    (hρ1 : ρ.trace = 1) {M : Matrix (Config X) (Config X) ℂ} (hM : M ∈ supportedOperators X A) :
    (productOfMarginals ρ A B * M).trace = (ρ * M).trace := by
  obtain ⟨m, rfl⟩ := exists_eq_place_of_mem_supportedOperators hM
  rw [trace_mul_place, trace_mul_place, productOfMarginals,
    regionMatrix_place_mul_place_left hAB hU _ (by rw [trace_regionMatrix, hρ1])]

/-- The product of the marginals agrees with the state on observables of the second region. -/
theorem trace_productOfMarginals_mul_right (hAB : Disjoint A B) (hU : A ∪ B = Finset.univ)
    (hρ1 : ρ.trace = 1) {M : Matrix (Config X) (Config X) ℂ} (hM : M ∈ supportedOperators X B) :
    (productOfMarginals ρ A B * M).trace = (ρ * M).trace := by
  obtain ⟨m, rfl⟩ := exists_eq_place_of_mem_supportedOperators hM
  rw [trace_mul_place, trace_mul_place, productOfMarginals,
    regionMatrix_place_mul_place_right hAB hU (by rw [trace_regionMatrix, hρ1])]

end Marginals

section AreaLaw

variable [∀ v, Nonempty (X v)] {A B : Finset V} {H HA Hc HB : Matrix (Config X) (Config X) ℂ}

/-- **Free-energy balance off equilibrium.** Taking the product of the
marginals changes only the crossing energy and the mutual information.
The two relative entropies measure the initial and final free-energy excess. -/
theorem stateMutualInformation_add_relativeEntropy_eq (hAB : Disjoint A B)
    (hU : A ∪ B = Finset.univ) (hA : HA ∈ supportedOperators X A)
    (hB : HB ∈ supportedOperators X B) (hH : H.IsHermitian)
    (hsplit : H = HA + Hc + HB) (β : ℝ)
    {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    stateMutualInformation ρ hρ.isHermitian A B +
        quantumRelativeEntropy (productOfMarginals ρ A B) (gibbsState β H) =
      quantumRelativeEntropy ρ (gibbsState β H) +
        β * (Hc * (productOfMarginals ρ A B - ρ)).trace.re := by
  have hD := quantumRelativeEntropy_gibbsState_eq_freeEnergy_add_log β hH
    (productOfMarginals_posSemidef hAB hU hρ) (trace_productOfMarginals hAB hU hρ1)
  have hF := quantumRelativeEntropy_gibbsState_eq_freeEnergy_add_log β hH hρ hρ1
  have hS : vonNeumannEntropy (productOfMarginals ρ A B)
      (productOfMarginals_posSemidef hAB hU hρ).isHermitian =
      regionEntropyOf ρ hρ.isHermitian A + regionEntropyOf ρ hρ.isHermitian B :=
    vonNeumannEntropy_place_mul_place hAB hU (regionMatrix_posSemidef X hρ A)
      (regionMatrix_posSemidef X hρ B) (by rw [trace_regionMatrix, hρ1])
      (by rw [trace_regionMatrix, hρ1])
  have hI : regionEntropyOf ρ hρ.isHermitian (A ∪ B) = vonNeumannEntropy ρ hρ.isHermitian := by
    rw [hU, regionEntropyOf_univ]
  have h1 := trace_productOfMarginals_mul_left hAB hU hρ1 hA
  have h2 := trace_productOfMarginals_mul_right hAB hU hρ1 hB
  have h3 : ((productOfMarginals ρ A B * H).trace.re : ℝ) - (ρ * H).trace.re =
      (Hc * (productOfMarginals ρ A B - ρ)).trace.re := by
    rw [hsplit, Matrix.trace_mul_comm Hc, Matrix.sub_mul]
    simp only [Matrix.mul_add, Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re,
      h1, h2]
    ring
  unfold freeEnergy at hD hF
  unfold stateMutualInformation
  rw [← h3]
  linarith

/-- **The exact form of the thermal area law.** For the Gibbs state `ρ` of `H = H_A + H_∂ + H_B`,
with `A` and `B` complementary, and any real `β`,
`I(A : B) + D(ρ_A ⊗ ρ_B ‖ ρ) = β tr(H_∂ (ρ_A ⊗ ρ_B - ρ))`. The relative entropy is the excess free
energy that arXiv:0704.3906 discards in eq. `QthermalArea`. -/
theorem stateMutualInformation_gibbsState_add_relativeEntropy (hAB : Disjoint A B)
    (hU : A ∪ B = Finset.univ) (hA : HA ∈ supportedOperators X A)
    (hB : HB ∈ supportedOperators X B) (hH : H.IsHermitian)
    (hsplit : H = HA + Hc + HB) (β : ℝ) :
    stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH) A B +
        quantumRelativeEntropy (productOfMarginals (gibbsState β H) A B)
          (gibbsState β H) =
      β * (Hc * (productOfMarginals (gibbsState β H) A B -
        gibbsState β H)).trace.re := by
  simpa only [quantumRelativeEntropy_self, zero_add] using
    stateMutualInformation_add_relativeEntropy_eq hAB hU hA hB hH hsplit β
      (gibbsState_posSemidef β hH) (gibbsState_trace β hH)

/-- **Area law for the mutual information of a thermal state** (arXiv:0704.3906, eq.
`QthermalArea`). For the Gibbs state `ρ` of `H = H_A + H_∂ + H_B`, with `A` and `B` complementary,
`I(A : B) ≤ β tr(H_∂ (ρ_A ⊗ ρ_B - ρ))`. The proof needs no sign of `β`. -/
theorem stateMutualInformation_gibbsState_le (hAB : Disjoint A B)
    (hU : A ∪ B = Finset.univ) (hA : HA ∈ supportedOperators X A)
    (hB : HB ∈ supportedOperators X B) (hH : H.IsHermitian)
    (hsplit : H = HA + Hc + HB) (β : ℝ) :
    stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH) A B ≤
      β * (Hc * (productOfMarginals (gibbsState β H) A B -
        gibbsState β H)).trace.re := by
  have hρ := gibbsState_posSemidef β hH
  have hρ1 := gibbsState_trace β hH
  have h := quantumRelativeEntropy_nonneg (productOfMarginals_posSemidef hAB hU hρ)
    (trace_productOfMarginals hAB hU hρ1) hρ hρ1
    ((Matrix.isUnit_iff_isUnit_det _).mp (gibbsState_posDef β hH).isUnit)
  linarith [stateMutualInformation_gibbsState_add_relativeEntropy hAB hU hA hB hH hsplit β]

/-- **The thermal area law by the norm of the boundary interaction** (arXiv:0704.3906, after eq.
`QthermalArea`): `I(A : B) ≤ 2 |β| ‖H_∂‖`. -/
theorem stateMutualInformation_gibbsState_le_norm (hAB : Disjoint A B)
    (hU : A ∪ B = Finset.univ) (hA : HA ∈ supportedOperators X A)
    (hB : HB ∈ supportedOperators X B) (hH : H.IsHermitian)
    (hsplit : H = HA + Hc + HB) (β : ℝ) :
    stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH) A B ≤
      2 * |β| * ‖Hc‖ := by
  have hρ := gibbsState_posSemidef β hH
  have hρ1 := gibbsState_trace β hH
  refine (stateMutualInformation_gibbsState_le hAB hU hA hB hH hsplit β).trans ?_
  have h1 := abs_re_trace_mul_le_norm (productOfMarginals_posSemidef hAB hU hρ)
    (trace_productOfMarginals hAB hU hρ1) Hc
  have h2 := abs_re_trace_mul_le_norm hρ hρ1 Hc
  rw [Matrix.trace_mul_comm, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  calc _ ≤ |β| * (‖Hc‖ + ‖Hc‖) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) (abs_nonneg β)
    _ = _ := by ring

end AreaLaw

namespace Interaction

variable [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V} (Φ : Interaction X S)

omit [∀ v, Nonempty (X v)] in
/-- Splitting a Hamiltonian at a region into the terms inside the region, the terms crossing its
boundary, and the terms outside. -/
theorem exists_hamiltonian_eq_add_crossing (A : Finset V) :
    ∃ HA ∈ supportedOperators X A, ∃ HB ∈ supportedOperators X Aᶜ,
      Φ.hamiltonian = HA + Φ.partialHamiltonian (crossingTerms S A) + HB := by
  classical
  let rest := Finset.univ.filter fun i ↦ i ∉ crossingTerms S A
  refine ⟨Φ.partialHamiltonian (rest.filter fun i ↦ S i ⊆ A),
    Φ.partialHamiltonian_mem_supportedOperators fun i hi ↦ (Finset.mem_filter.mp hi).2,
    Φ.partialHamiltonian (rest.filter fun i ↦ ¬ S i ⊆ A),
    Φ.partialHamiltonian_mem_supportedOperators fun i hi v hv ↦ ?_, ?_⟩
  · obtain ⟨hi, hiA⟩ := Finset.mem_filter.mp hi
    obtain ⟨w, hw, hwA⟩ := Finset.not_subset.mp hiA
    exact Finset.mem_compl.mpr fun hvA ↦
      (Finset.mem_filter.mp hi).2 (mem_crossingTerms.mpr ⟨⟨v, hv, hvA⟩, w, hw, hwA⟩)
  · rw [← Φ.partialHamiltonian_filter_add_filter_not (· ∈ crossingTerms S A),
      Finset.filter_mem_eq_inter, Finset.univ_inter, add_right_comm, add_comm]
    simp only [LocalInteraction.partialHamiltonian, rest, Finset.sum_filter_add_sum_filter_not]

/-- **The thermal area law for an interaction** (arXiv:0704.3906, eq. `QthermalArea` and the text
after it). For the Gibbs state of an interaction on any finite family of supports, the mutual
information of a region with its complement is at most `2 |β|` times the sum of the norms of the
terms whose support meets both. -/
theorem stateMutualInformation_gibbsState_le_sum_norm (hH : Φ.hamiltonian.IsHermitian) (β : ℝ)
    (A : Finset V) :
    stateMutualInformation (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A Aᶜ ≤
      2 * |β| * ∑ i ∈ crossingTerms S A, ‖Φ.term i‖ := by
  obtain ⟨HA, hA, HB, hB, h⟩ := Φ.exists_hamiltonian_eq_add_crossing A
  exact (stateMutualInformation_gibbsState_le_norm disjoint_compl_right (Finset.union_compl A)
    hA hB hH h β).trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))

/-- **The thermal area law counted by crossing terms** (arXiv:0704.3906, after eq.
`QthermalArea`). If every term has norm at most `J`, then
`I(A : Aᶜ) ≤ 2 |β| J |∂A|`, with `|∂A|` the number of terms crossing the boundary of `A`. -/
theorem stateMutualInformation_gibbsState_le_card (hH : Φ.hamiltonian.IsHermitian) {J : ℝ}
    (hJ : ∀ i, ‖Φ.term i‖ ≤ J) (β : ℝ) (A : Finset V) :
    stateMutualInformation (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A Aᶜ ≤
      2 * |β| * J * (crossingTerms S A).card := by
  refine (Φ.stateMutualInformation_gibbsState_le_sum_norm hH β A).trans ?_
  rw [mul_assoc _ J]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (abs_nonneg β))
  exact (Finset.sum_le_card_nsmul _ _ J fun i _ ↦ hJ i).trans_eq (by rw [nsmul_eq_mul, mul_comm])

end Interaction

end ManyBody
