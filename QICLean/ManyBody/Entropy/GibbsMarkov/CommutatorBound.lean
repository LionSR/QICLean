/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.Commuting
public import QICLean.Entropy.Relative.GoldenThompsonGap

/-!
# Quartic temperature dependence of the Markov error

The logarithmic partition function bound gives fourth-order
conditional information at a single separating region. Its
coefficient involves a commutator and is independent of the dimension.
The asymptotic version sees the normalized Hilbert–Schmidt square.
-/

@[expose] public section

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

/-- Fourth-order cost for two noncommuting pieces. The smaller
operator norm controls the exponential correction. -/
noncomputable def commutatorCost {n : Type*} [Fintype n] [DecidableEq n] (β : ℝ)
    (L R : Matrix n n ℂ) : ℝ :=
  β ^ 4 * ‖L * R - R * L‖ ^ 2 * ((2 + 3 * Real.exp (2 * |β| * min ‖L‖ ‖R‖)) / 120)

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A B C : Finset V}
    {L R H ρ : Matrix (Config X) (Config X) ℂ}
    (hpart : IsTripartition A B C)

section Split

variable (hL : L.IsHermitian) (hR : R.IsHermitian)
    (hl : L ∈ supportedOperators X (A ∪ B)) (hr : R ∈ supportedOperators X (B ∪ C))
include hpart hL hR hl hr

/-- **Fourth-order bound for the full relaxation error.** Neither
Hamiltonian is required to be a sum of local terms. -/
theorem med_gap_le_commutatorCost (β : ℝ) :
    optimalFreeEnergy β (L + R) -
        optimalMedFreeEnergy β L R hpart.disjoint_AB hpart.disjoint_BC ≤
      commutatorCost β L R :=
  (med_gap_le_goldenThompsonGap hpart hL hR hl hr β).trans
    (goldenThompsonGap_neg_smul_le hL hR β)

/-- Departure from equilibrium costs at most an additive relative entropy. -/
theorem mixedCMI_le_relativeEntropy_add_commutatorCost (β : ℝ) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) :
    mixedCMI ρ hρ.isHermitian A B C ≤
      quantumRelativeEntropy ρ (gibbsState β (L + R)) + commutatorCost β L R := by
  rw [add_comm, ← sub_le_iff_le_add]
  exact (mixedCMI_sub_relativeEntropy_le_goldenThompsonGap hpart hL hR hl hr β hρ ht).trans
    (goldenThompsonGap_neg_smul_le hL hR β)

/-- **Quartic thermal conditional information** at a single separator. -/
theorem gibbsState_mixedCMI_le_commutatorCost (β : ℝ) :
    mixedCMI (gibbsState β (L + R)) (gibbsState_isHermitian β (hL.add hR)) A B C ≤
      commutatorCost β L R :=
  (gibbsState_mixedCMI_le_goldenThompsonGap hpart hL hR hl hr β).trans
    (goldenThompsonGap_neg_smul_le hL hR β)

/-- High-temperature estimate in terms of a normalized Hilbert–Schmidt
square. Any strict enlargement of the leading coefficient suffices,
simultaneously for the relaxation error and every input state. -/
theorem eventually_med_gap_le_fourth {c : ℝ}
    (hc : ((L * R - R * L)ᴴ * (L * R - R * L)).trace.re /
      (24 * Fintype.card (Config X)) < c) :
    ∀ᶠ β : ℝ in 𝓝[≠] 0, optimalFreeEnergy β (L + R) -
        optimalMedFreeEnergy β L R hpart.disjoint_AB hpart.disjoint_BC ≤ c * β ^ 4 := by
  have h := tendsto_goldenThompsonGap_div_fourth hL.neg hR.neg
  simp only [neg_mul_neg, smul_neg, ← neg_smul] at h
  filter_upwards [self_mem_nhdsWithin, h.eventually (gt_mem_nhds hc)] with β hβ ht
  change β ≠ 0 at hβ
  exact (med_gap_le_goldenThompsonGap hpart hL hR hl hr β).trans
    ((div_lt_iff₀ (by positivity : 0 < β ^ 4)).mp ht).le

end Split

variable {ι : Type*} [Fintype ι] {S : ι → Finset V} {Φ : Interaction X S}
    (hh : ∀ i, (Φ.term i).IsHermitian) (hsplit : ∀ i, S i ⊆ A ∪ B ∨ S i ⊆ B ∪ C)
include hpart hh hsplit

/-- Canonical split of an arbitrary separated interaction hypergraph. -/
theorem medGap_le_commutatorCost (β : ℝ) :
    let L := Φ.partialHamiltonian (Finset.univ.filter fun i ↦ S i ⊆ A ∪ B)
    medGap hpart β Φ ≤ commutatorCost β L (Φ.hamiltonian - L) := by
  obtain ⟨_, _, _, hL, hR⟩ := split_hamiltonian_props Φ hh hsplit
  exact (medGap_le_goldenThompsonGap hpart hh hsplit β).trans
    (goldenThompsonGap_neg_smul_le hL hR β)

end ManyBody.GlobalMarkov
