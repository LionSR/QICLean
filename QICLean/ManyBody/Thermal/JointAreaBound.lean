/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.PairedCuts
public import QICLean.ManyBody.Thermal.SpectralAreaLaw

/-!
# Joint entropy bounds for a pair of cuts

Retain both relative entropies of the decorrelated systems
and the correlations within the separator. The same free-energy
error is used for both cuts.
-/

@[expose] public section

open scoped symmDiff Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Finset Matrix ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
    {Φ : Interaction X S} {w : ι → ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

section State

variable [∀ v, Nonempty (X v)] {H ρ : Matrix (Config X) (Config X) ℂ}
    (hH : H.IsHermitian) (β : ℝ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)

include hH hρ ht

/-- Free-energy identity expressed through the total energy change. -/
theorem stateMutualInformation_add_eq_cutEnergyChange (A : Finset V) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ +
      quantumRelativeEntropy (productOfMarginals ρ A Aᶜ) (gibbsState β H) =
        quantumRelativeEntropy ρ (gibbsState β H) + cutEnergyChange β ρ A H :=
  stateMutualInformation_add_relativeEntropy_eq disjoint_compl_right (union_compl A)
    (zero_mem _) (zero_mem _) hH (Hc := H) (by simp) β hρ ht

/-- Free-energy excess of the decorrelated state. -/
theorem productOfMarginals_relativeEntropy_nonneg (A : Finset V) :
    0 ≤ quantumRelativeEntropy (productOfMarginals ρ A Aᶜ) (gibbsState β H) :=
  le_trans (mul_nonneg (by norm_num) (sq_nonneg _))
    (half_traceNorm_sq_le_relativeEntropy_gibbsState hH
      (productOfMarginals_posSemidef disjoint_compl_right (union_compl A) hρ)
      (trace_productOfMarginals disjoint_compl_right (union_compl A) ht) β)

/-- A convenient form when the reverse entropy is not needed. -/
theorem stateMutualInformation_le_cutEnergyChange (A : Finset V) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤
      quantumRelativeEntropy ρ (gibbsState β H) + cutEnergyChange β ρ A H :=
  (le_add_of_nonneg_right (productOfMarginals_relativeEntropy_nonneg hH β hρ ht A)).trans_eq
    (stateMutualInformation_add_eq_cutEnergyChange hH β hρ ht A)

end State

namespace Interaction.IsCouplingWeight

variable [∀ v, Nonempty (X v)] {ρ : Matrix (Config X) (Config X) ℂ}
    (hw : Φ.IsCouplingWeight w) (hH : Φ.hamiltonian.IsHermitian) (β : ℝ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {b : V → ℝ}
    (hb : ∀ x, |β| * siteCoupling S w x ≤ b x)
local notation "E" => quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)

include hw hH hρ ht hb

variable {A U : Finset V} (hs : ∀ i, S i ⊆ A \ U ∪ U ∨ S i ⊆ U ∪ (Aᶜ \ U))

include hs

/-- **Paired separator inequality.** The sum on the right pays once
for each site. Both reverse entropies and the intra-separator
mutual information survive on the left. -/
theorem paired_information_le :
    let σ := gibbsState β Φ.hamiltonian
    let B := A ∆ U
    2 * stateMutualInformation ρ hρ.isHermitian A Aᶜ +
        stateMutualInformation ρ hρ.isHermitian (A ∩ U) (Aᶜ ∩ U) +
        quantumRelativeEntropy (productOfMarginals ρ A Aᶜ) σ +
        quantumRelativeEntropy (productOfMarginals ρ B Bᶜ) σ ≤
      2 * E + ∑ x ∈ U, (stateMutualInformation ρ hρ.isHermitian {x} {x}ᶜ +
        b x * Real.thermalResponse (b x) E) := by
  dsimp only
  rw [sum_add_distrib]
  linarith only [stateMutualInformation_add_inter_le_symmDiff hρ ht A U,
    stateMutualInformation_add_eq_cutEnergyChange hH β hρ ht A,
    stateMutualInformation_add_eq_cutEnergyChange hH β hρ ht (A ∆ U),
    hw.cutEnergyChange_add_symmDiff_le hH β hρ ht hb hs]

/-- The paired argument for any information quantity `y` with an
additive comparison estimate when part of the separator is moved. -/
theorem le_adaptive_of_move {y : ℝ} (I : V → ℝ)
    (hf : ∀ T ⊆ U, y ≤ (∑ x ∈ T, I x) +
      stateMutualInformation ρ hρ.isHermitian (A ∆ T) (A ∆ T)ᶜ) :
    y ≤ E + ∑ x ∈ U, min (b x * Real.thermalResponse (b x) E)
      ((I x + b x * Real.thermalResponse (b x) E) / 2) := by
  classical
  let J (x : V) := b x * Real.thermalResponse (b x) E
  let T := U.filter fun x ↦ I x ≤ J x
  have ht' : T ⊆ U := filter_subset _ _
  have h := hw.cutEnergyChange_add_le_two hH β hρ ht hb (A := A) (B := A ∆ T)
    (U := U) (W := U \ T) (fun i _ hg ↦ cutCharge_add_symmDiff_le_of_subset hg (hs i) ht')
  let m (x : V) := min (J x) ((I x + J x) / 2)
  have he : 2 * (∑ x ∈ U, m x) =
      (∑ x ∈ T, I x) + (∑ x ∈ U, J x) + ∑ x ∈ U \ T, J x := by
    rw [← sum_sdiff ht' (f := m), ← sum_sdiff ht' (f := J), mul_add, mul_sum, mul_sum]
    have hl : ∑ x ∈ T, 2 * m x = (∑ x ∈ T, I x) + ∑ x ∈ T, J x := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x hx ↦ ?_
      have hi : I x ≤ J x := (mem_filter.mp hx).2
      unfold m
      rw [min_eq_right (by linarith only [hi])]
      ring
    have hr : ∑ x ∈ U \ T, 2 * m x = 2 * ∑ x ∈ U \ T, J x := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx ↦ ?_
      have hi : ¬I x ≤ J x := fun ha ↦ (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, ha⟩)
      unfold m
      rw [min_eq_left (by linarith only [hi])]
    rw [hl, hr]
    ring
  unfold m J at he
  have h₀ := hf ∅ (empty_subset _)
  simp only [sum_empty, zero_add, show A ∆ ∅ = A by ext; simp [mem_symmDiff]] at h₀
  linarith only [he, h, h₀, hf T ht',
    stateMutualInformation_le_cutEnergyChange hH β hρ ht A,
    stateMutualInformation_le_cutEnergyChange hH β hρ ht (A ∆ T)]

/-- **Adaptive separator.** Choose the cheaper bound independently
at every site, even though the entropy is global. -/
theorem stateMutualInformation_le_adaptive :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤ E +
      ∑ x ∈ U, min (b x * Real.thermalResponse (b x) E)
        ((stateMutualInformation ρ hρ.isHermitian {x} {x}ᶜ +
          b x * Real.thermalResponse (b x) E) / 2) := by
  exact hw.le_adaptive_of_move hH β hρ ht hb hs
    (fun x ↦ stateMutualInformation ρ hρ.isHermitian {x} {x}ᶜ)
    (fun T _ ↦ stateMutualInformation_le_symmDiff hρ ht A T)

/-- A state-dependent area bound with the free-energy error appearing
only once. Local mutual informations can be used as measured. -/
theorem stateMutualInformation_le_paired :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤
      E + (∑ x ∈ U, (stateMutualInformation ρ hρ.isHermitian {x} {x}ᶜ +
        b x * Real.thermalResponse (b x) E)) / 2 := by
  rw [sum_div]
  exact (hw.stateMutualInformation_le_adaptive hH β hρ ht hb hs).trans
    (add_le_add le_rfl (sum_le_sum fun _ _ ↦ min_le_right _ _))

/-- A second option for large errors. Discard the branch charging
single-site mutual information. -/
theorem stateMutualInformation_le_response :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤
      E + ∑ x ∈ U, b x * Real.thermalResponse (b x) E := by
  exact (hw.stateMutualInformation_le_adaptive hH β hρ ht hb hs).trans
    (add_le_add le_rfl (sum_le_sum fun _ _ ↦ min_le_left _ _))

end Interaction.IsCouplingWeight

end ManyBody
