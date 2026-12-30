/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.BoxDecay

/-!
# Markov bounds with a coupling budget on an open box

The range controls the distance and the cut. The arity, which can be
much smaller than the size of a set of the allowed diameter, controls
the dimension penalty. Arbitrary one-site fields are free throughout.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator ComplexOrder Real

namespace ManyBody.GlobalMarkov

variable {D d r k : ℕ} {a b : Fin D → ℤ} {X : integerBox a b → Type*}
    [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)} {Φ : Interaction X S}
    {A B C : Finset (integerBox a b)} {J : ℝ}

section Arity

variable (hr : 0 < r) (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r)
    (hk : ∀ i, 1 < (S i).card → (S i).card ≤ k)
    (hdim : ∀ x, Fintype.card (X x) ≤ d) (hJ : 0 ≤ J)
    (hs : ∀ x, ∑ i with x ∈ S i ∧ 1 < (S i).card, ‖Φ.term i‖ ≤ J)
    (hHerm : ∀ i, (Φ.term i).IsHermitian)

include hr hdiam hk hdim hJ hs

/-- The same cost profile works for every cut and both directions. -/
theorem exists_box_coupling_profile :
    ∃ w : ι → ℝ, ∀ A C : Finset (integerBox a b),
      Interaction.PathBound Φ.couplings w A C
        (graphStepPotential (integerBoxGraph a b) A (regionDist A C) r)
        (regionDist A C ⌈/⌉ r) (k * arityCost k d * J) (boxCutCost r A) := by
  obtain ⟨w, hw, hb⟩ := Interaction.arity_budget hk hdim hs
  have ha := zero_lt_one.trans_le (one_le_arityCost k d)
  exact ⟨w, fun A C ↦ boxPathBound A C hr hdiam hw (by positivity) hb⟩

include hHerm

/-- Free energy relaxation error with an arity bound. -/
theorem medGap_box_arity (hpart : IsTripartition A B C) (β : ℝ) :
    Real.PathEstimate (medGap hpart β Φ) (k * arityCost k d * (|β| * J))
      (boxCutCost r A) (regionDist A C ⌈/⌉ r) := by
  obtain ⟨w, hw⟩ := exists_box_coupling_profile hr hdiam hk hdim hJ hs
  rw [mul_left_comm]
  exact medGap_couplingEstimate hpart hHerm (hw A C) β

/-- Two-sided conditional mutual information estimate for arbitrary
input states, with no bound on the fields. -/
theorem mixedCMI_sub_relativeEntropy_box_arity (hpart : IsTripartition A B C) (β : ℝ)
    {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    Real.PathEstimate (mixedCMI ρ hρ.isHermitian A B C -
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)) (k * arityCost k d * (|β| * J))
        (min (boxCutCost r A) (boxCutCost r C)) (regionDist A C ⌈/⌉ r) := by
  obtain ⟨w, hw⟩ := exists_box_coupling_profile hr hdiam hk hdim hJ hs
  have h := hw C A
  rw [regionDist_comm] at h
  rw [mul_left_comm]
  exact mixedCMI_sub_relativeEntropy_couplingEstimate_min hpart hHerm (hw A C) h β hρ hρ1

/-- At the Gibbs state the relative entropy vanishes. -/
theorem gibbsState_mixedCMI_box_arity (hpart : IsTripartition A B C) (β : ℝ) :
    Real.PathEstimate (mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C)
      (k * arityCost k d * (|β| * J))
        (min (boxCutCost r A) (boxCutCost r C)) (regionDist A C ⌈/⌉ r) := by
  have hH := Φ.isHermitian_hamiltonian hHerm
  have hi := mixedCMI_sub_relativeEntropy_box_arity hr hdiam hk hdim hJ hs hHerm hpart β
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH)
  rwa [quantumRelativeEntropy_self, sub_zero] at hi

end Arity

/-- **Nearest-neighbour Gibbs states.** At any signed inverse temperature
the normalized exponent is `1/(8d)` and the prefactor is at most
`64d (1 + |β| J)` times the smaller inner boundary. The incident strength
`J` counts pair interactions only. -/
theorem gibbsState_mixedCMI_nearest (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ 1)
    (hd : 2 ≤ d) (hdim : ∀ x, Fintype.card (X x) ≤ d) (hJ : 0 ≤ J)
    (hs : ∀ x, ∑ i with x ∈ S i ∧ 1 < (S i).card, ‖Φ.term i‖ ≤ J) (β : ℝ) :
    mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C ≤
      64 * d * (1 + |β| * J) * (min (boxBoundary A).card (boxBoundary C).card : ℕ) *
        (|β| * J / (1 + |β| * J)) ^ (1 / (8 * d) * (regionDist A C : ℝ)) := by
  have hk (i) (_ : 1 < (S i).card) : (S i).card ≤ 2 := by
    refine (card_subset_le_diameterBound_of_diam_le (hdiam i)).trans ?_
    cases D <;> simp [IntegerLattice.diameterBound]
  have h := gibbsState_mixedCMI_box_arity zero_lt_one hdiam hk hdim hJ hs hHerm hpart β
  rw [arityCost_two d hd, Nat.cast_ofNat] at h
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb (Z : Finset (integerBox a b)) : boxCutCost 1 Z ≤ (boxBoundary Z).card := by
    refine (min_le_right _ _).trans ?_
    have hf : integerBoxGraph.crossingFactor D 1 ≤ 1 := by
      simp [integerBoxGraph.crossingFactor]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hf)
  have hi := h.rpow_distance zero_lt_one (by positivity) (by linarith)
  rw [Nat.cast_one, show (2 : ℝ) * 1 * (2 * (2 * d)) = 8 * d by ring,
    show (16 : ℝ) * (2 * (2 * d)) = 64 * d by ring] at hi
  rw [Nat.cast_min]
  refine hi.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact mul_le_mul_of_nonneg_left (min_le_min (hb A) (hb C)) (by positivity)

end ManyBody.GlobalMarkov
