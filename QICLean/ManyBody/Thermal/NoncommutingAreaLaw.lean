/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.BufferArea
import QICLean.Analysis.Real.PolarizationBounds

/-!
# From separator estimates to boundary laws

A geometric separator count is enough to transfer the paired-cut
estimate to any graph. For conditional information one may take any
cut in the buffer, or use the better end. When every term crossing
the chosen cut lies wholly in the buffer the coefficient drops again.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Finset Matrix ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
    {Φ : Interaction X S} {w : ι → ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

namespace Interaction.IsCouplingWeight

variable [∀ v, Nonempty (X v)] {ρ : Matrix (Config X) (Config X) ℂ}
    (hw : Φ.IsCouplingWeight w) (hH : Φ.hamiltonian.IsHermitian) (β : ℝ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
local notation "E" => quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)

include hw hH

variable {G : SimpleGraph V} {r k : ℕ} {J : ℝ}
    (hJ : 0 ≤ J) (hj : ∀ x, siteCoupling S w x ≤ J)
    (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, G.edist x y ≤ r)
    {A B C D : Finset V}

include hJ hj hd

include hρ ht in
/-- The full robust estimate from a separator cardinality bound. -/
theorem stateMutualInformation_le_of_separator
    (hs : ∃ U, IsGraphSeparated G (A \ U) (Aᶜ \ U) r ∧ U.card ≤ k) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤
      E + k * Real.robustArea (|β| * J) E := by
  obtain ⟨U, hu, hk⟩ := hs
  have hm := hw.stateMutualInformation_le_robustArea hH β hρ ht
    (fun i ↦ hu.support_split (hd i)) (b := fun _ ↦ |β| * J)
    (fun x _ ↦ mul_le_mul_of_nonneg_left (hj x) (abs_nonneg _))
  have hn : 0 ≤ E := le_trans (mul_nonneg (by norm_num) (sq_nonneg _))
    (half_traceNorm_sq_le_relativeEntropy_gibbsState hH hρ ht β)
  rw [sum_const, nsmul_eq_mul] at hm
  exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
    (Real.robustArea_nonneg (by positivity) hn)))

/-- Noncommuting equilibrium estimate from a separator size. -/
theorem stateMutualInformation_gibbsState_le_of_separator
    (hs : ∃ U, IsGraphSeparated G (A \ U) (Aᶜ \ U) r ∧ U.card ≤ k) :
    stateMutualInformation (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A Aᶜ ≤
      k * Real.pairedArea (|β| * J) := by
  simpa [Real.robustArea_zero (show 0 ≤ |β| * J by positivity)] using
    hw.stateMutualInformation_le_of_separator hH β (gibbsState_posSemidef β hH)
      (gibbsState_trace β hH) hJ hj hd hs

include hρ ht in
/-- The cheaper end of a tripartition gives an explicit CMI estimate. -/
theorem mixedCMI_le_of_separators (hp : IsTripartition A B C) {l : ℕ}
    (ha : ∃ U, IsGraphSeparated G (A \ U) (Aᶜ \ U) r ∧ U.card ≤ k)
    (hc : ∃ U, IsGraphSeparated G (C \ U) (Cᶜ \ U) r ∧ U.card ≤ l) :
    mixedCMI ρ hρ.isHermitian A B C ≤ E + (min k l : ℕ) * Real.robustArea (|β| * J) E := by
  rcases le_total k l with h | h
  · rw [min_eq_left h]
    exact (mixedCMI_le_stateMutualInformation hρ ht hp).trans
      (hw.stateMutualInformation_le_of_separator hH β hρ ht hJ hj hd ha)
  rw [min_eq_right h, mixedCMI_comm]
  exact (mixedCMI_le_stateMutualInformation hρ ht hp.swap).trans
    (hw.stateMutualInformation_le_of_separator hH β hρ ht hJ hj hd hc)

omit hw hH hJ hj hd in
private theorem restrict_separator {D U B : Finset V}
    (hs : ∀ i, S i ⊆ D \ U ∪ U ∨ S i ⊆ U ∪ (Dᶜ \ U))
    (hb : ∀ i ∈ crossingTerms S D, S i ⊆ B) (i : ι) :
    S i ⊆ D \ (U ∩ B) ∪ (U ∩ B) ∨ S i ⊆ U ∩ B ∪ (Dᶜ \ (U ∩ B)) := by
  classical
  by_cases h : i ∈ crossingTerms S D
  · rcases hs i with hi | hi
    · left
      intro x hx
      have h₁ := hi hx
      have h₂ := hb i h hx
      simp only [mem_union, mem_sdiff, mem_inter] at h₁ ⊢
      tauto
    right
    intro x hx
    have h₁ := hi hx
    have h₂ := hb i h hx
    simp only [mem_union, mem_sdiff, mem_inter] at h₁ ⊢
    tauto
  by_cases hl : S i ⊆ D
  · left; rw [sdiff_union_self_eq_union]; exact hl.trans subset_union_left
  right
  rw [union_comm, sdiff_union_self_eq_union]
  obtain ⟨y, hy, hn⟩ := not_subset.mp hl
  exact fun x hx ↦ mem_union_left _ (mem_compl.mpr fun hd ↦
    h (mem_crossingTerms.mpr ⟨⟨x, hx, hd⟩, y, hy, hn⟩))

include hρ ht in
/-- **Narrow cut inside the buffer.** When the supports crossing `D`
lie wholly in `B`, only half the symmetric price is needed. -/
theorem mixedCMI_le_of_interior_cut (hp : IsTripartition A B C) (ha : A ⊆ D) (hc : C ⊆ Dᶜ)
    (hb : ∀ i ∈ crossingTerms S D, S i ⊆ B)
    (hs : ∃ U, IsGraphSeparated G (D \ U) (Dᶜ \ U) r ∧ U.card ≤ k) :
    mixedCMI ρ hρ.isHermitian A B C ≤ E +
      k * (|β| * J * Real.thermalResponse (|β| * J) E / 2) := by
  obtain ⟨U, hu, hk⟩ := hs
  have hm := hw.mixedCMI_le_bufferArea hH β hρ ht hp ha hc
    (restrict_separator (fun i ↦ hu.support_split (hd i)) hb) (b := fun _ ↦ |β| * J)
    (fun x _ ↦ mul_le_mul_of_nonneg_left (hj x) (abs_nonneg _))
  refine hm.trans (add_le_add le_rfl ?_)
  refine le_trans (sum_le_sum fun x hx ↦ (ite_eq_left (mem_inter.mp hx).2).le) ?_
  rw [sum_const, nsmul_eq_mul]
  have := Real.thermalResponse_nonneg (show 0 ≤ |β| * J by positivity) E
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card inter_subset_left).trans hk))
    (by positivity)

/-- An interior cut at equilibrium has per-site price `t tanh(t/2)`. -/
theorem mixedCMI_gibbsState_le_of_interior_cut (hp : IsTripartition A B C)
    (ha : A ⊆ D) (hc : C ⊆ Dᶜ) (hb : ∀ i ∈ crossingTerms S D, S i ⊆ B)
    (hs : ∃ U, IsGraphSeparated G (D \ U) (Dᶜ \ U) r ∧ U.card ≤ k) :
    mixedCMI (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A B C ≤
      k * (|β| * J * Real.tanh (|β| * J / 2)) := by
  have h := hw.mixedCMI_le_of_interior_cut hH β (gibbsState_posSemidef β hH)
    (gibbsState_trace β hH) hJ hj hd hp ha hc hb hs
  rw [quantumRelativeEntropy_self, Real.thermalResponse_zero, zero_add] at h
  exact h.trans_eq (by ring)

end Interaction.IsCouplingWeight

end ManyBody
