/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.LocalResponse
public import QICLean.ManyBody.Thermal.SwitchedCut
public import QICLean.ManyBody.Sites.Lattice.BoundarySmoothing

/-!
# Two cuts sharing one boundary budget

Let `U` separate the interiors of `A` and its complement. After
moving every site in `U` across the cut, each term can pay for
both cuts with disjoint sets of sites in `U`. Double counting
therefore charges each site only for its own incident terms.
-/

@[expose] public section

open scoped symmDiff Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Finset Matrix ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
    {Φ : Interaction X S} {w : ι → ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

section Charges

variable {A U Z : Finset V} {g : V → ℝ}

omit [Fintype V] in
/-- The cheaper of the two sides of one support, with arbitrary site weights. -/
noncomputable def cutCharge (g : V → ℝ) (A Z : Finset V) :=
  min (∑ x ∈ Z ∩ A, g x) (∑ x ∈ Z \ A, g x)

omit [Fintype V] in
theorem cutCharge_nonneg (hg : ∀ x, 0 ≤ g x) (A Z : Finset V) :
    0 ≤ cutCharge g A Z :=
  le_min (sum_nonneg fun x _ ↦ hg x) (sum_nonneg fun x _ ↦ hg x)

omit [Fintype V] in
/-- With constant weights this is cut multiplicity times the constant. -/
theorem cutCharge_const {c : ℝ} (hc : 0 ≤ c) (A Z : Finset V) :
    cutCharge (fun _ ↦ c) A Z = cutMultiplicity A Z * c := by
  simp only [cutCharge, cutMultiplicity, sum_const, nsmul_eq_mul, Nat.cast_min,
    min_mul_of_nonneg _ _ hc]

/-- Moving an arbitrary part of the separator. Each moved site
is charged at most once, each remaining site at most twice. -/
theorem cutCharge_add_symmDiff_le_of_subset (hg : ∀ x, 0 ≤ g x)
    (hs : Z ⊆ A \ U ∪ U ∨ Z ⊆ U ∪ (Aᶜ \ U)) {T : Finset V} (ht : T ⊆ U) :
    cutCharge g A Z + cutCharge g (A ∆ T) Z ≤
      (∑ x ∈ Z ∩ U, g x) + ∑ x ∈ Z ∩ (U \ T), g x := by
  have aux {D E : Finset V} (h₁ : D ∪ E ⊆ Z ∩ U) (h₂ : D ∩ E ⊆ Z ∩ (U \ T)) :
      (∑ x ∈ D, g x) + ∑ x ∈ E, g x ≤
        (∑ x ∈ Z ∩ U, g x) + ∑ x ∈ Z ∩ (U \ T), g x := by
    rw [← sum_union_inter]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg h₁ fun x _ _ ↦ hg x)
      (sum_le_sum_of_subset_of_nonneg h₂ fun x _ _ ↦ hg x)
  unfold cutCharge
  rcases hs with hs | hs
  · refine (add_le_add (min_le_right _ _) (min_le_right _ _)).trans (aux ?_ ?_)
    all_goals
      intro x hx
      have h₁ := @hs x
      have h₂ := @ht x
      simp only [mem_union, mem_sdiff, mem_inter, mem_symmDiff] at hx h₁ ⊢
      tauto
  refine (add_le_add (min_le_left _ _) (min_le_left _ _)).trans (aux ?_ ?_)
  all_goals
    intro x hx
    have h₁ := @hs x
    have h₂ := @ht x
    simp only [mem_union, mem_sdiff, mem_inter, mem_compl, mem_symmDiff] at hx h₁ ⊢
    tauto

/-- **One charge for two cuts.** For a support on the left, the
right sides of the two cuts partition its separator sites. For a
support on the right, use the left sides instead. -/
theorem cutCharge_add_symmDiff_le (hg : ∀ x, 0 ≤ g x)
    (hs : Z ⊆ A \ U ∪ U ∨ Z ⊆ U ∪ (Aᶜ \ U)) :
    cutCharge g A Z + cutCharge g (A ∆ U) Z ≤ ∑ x ∈ Z ∩ U, g x := by
  simpa using cutCharge_add_symmDiff_le_of_subset hg hs (Subset.refl U)

end Charges

namespace Interaction

/-- Only interactions on two or more sites contribute to a cut. -/
theorem cutEnergyChange_eq_sum (Φ : Interaction X S) (β : ℝ)
    {ρ : Matrix (Config X) (Config X) ℂ} (ht : ρ.trace = 1) (A : Finset V) :
    cutEnergyChange β ρ A Φ.hamiltonian =
      ∑ i ∈ univ.filter (fun i ↦ 2 ≤ (S i).card), cutEnergyChange β ρ A (Φ.term i) := by
  classical
  unfold cutEnergyChange LocalInteraction.hamiltonian
  rw [sum_mul, trace_sum, Complex.re_sum, mul_sum]
  symm
  refine sum_subset (filter_subset _ _) fun i _ hi ↦ ?_
  have hs : S i ⊆ A ∨ S i ⊆ Aᶜ := by
    by_contra! h
    obtain ⟨x, hx, ha⟩ := not_subset.mp h.1
    obtain ⟨y, hy, hb⟩ := not_subset.mp h.2
    exact hi (mem_filter.mpr ⟨mem_univ _, one_lt_card.mpr
      ⟨x, hx, y, hy, fun he ↦ hb (mem_compl.mpr (he ▸ ha))⟩⟩)
  rw [trace_mul_comm, Matrix.sub_mul, trace_sub]
  have hh : (productOfMarginals ρ A Aᶜ * Φ.term i).trace = (ρ * Φ.term i).trace := by
    rcases hs with hs | hs
    · exact trace_productOfMarginals_mul_left disjoint_compl_right (union_compl _) ht
        (supportedOperators_mono hs (Φ.mem i))
    exact trace_productOfMarginals_mul_right disjoint_compl_right (union_compl _) ht
      (supportedOperators_mono hs (Φ.mem i))
  simp [hh]

namespace IsCouplingWeight

variable [∀ v, Nonempty (X v)] {ρ : Matrix (Config X) (Config X) ℂ}
    (hw : Φ.IsCouplingWeight w) (hH : Φ.hamiltonian.IsHermitian) (β : ℝ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {b : V → ℝ}
    (hb : ∀ x, |β| * siteCoupling S w x ≤ b x)
local notation "E" => quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)

include hw hH hρ ht hb

/-- A pair of cuts can be paid for by two families of sites with overlap. -/
theorem cutEnergyChange_add_le_two {A B U W : Finset V}
    (hs : ∀ i, ∀ g : V → ℝ, (∀ x, 0 ≤ g x) →
      cutCharge g A (S i) + cutCharge g B (S i) ≤
        (∑ x ∈ S i ∩ U, g x) + ∑ x ∈ S i ∩ W, g x) :
    cutEnergyChange β ρ A Φ.hamiltonian + cutEnergyChange β ρ B Φ.hamiltonian ≤
      (∑ x ∈ U, b x * Real.thermalResponse (b x) E) +
        ∑ x ∈ W, b x * Real.thermalResponse (b x) E := by
  let g (x : V) := Real.thermalResponse (b x) E
  have hg (x : V) : 0 ≤ g x := Real.thermalResponse_nonneg
    ((mul_nonneg (abs_nonneg β) (siteCoupling_nonneg S w hw.nonneg x)).trans (hb x)) _
  have hv (U : Finset V) : |β| * (∑ x ∈ U, siteCoupling S w x * g x) ≤ ∑ x ∈ U, b x * g x := by
    rw [mul_sum]
    exact sum_le_sum fun x _ ↦ by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hb x) (hg x)
  refine le_trans ?_ (add_le_add (hv U) (hv W))
  rw [sum_siteCoupling, sum_siteCoupling, cutEnergyChange_eq_sum Φ β ht,
    cutEnergyChange_eq_sum Φ β ht, ← sum_add_distrib, ← mul_add, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  refine (add_le_add (hw.cutEnergyChange_le_min hH β hρ ht hb A i)
    (hw.cutEnergyChange_le_min hH β hρ ht hb B i)).trans ?_
  rw [← mul_add, ← mul_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs i g hg) (mul_nonneg (abs_nonneg _) (hw.nonneg i))

/-- Two simultaneous budgets from a combinatorial bound on each support. -/
theorem cutEnergyChange_add_le {A B U : Finset V}
    (hs : ∀ i, ∀ g : V → ℝ, (∀ x, 0 ≤ g x) →
      cutCharge g A (S i) + cutCharge g B (S i) ≤ ∑ x ∈ S i ∩ U, g x) :
    cutEnergyChange β ρ A Φ.hamiltonian + cutEnergyChange β ρ B Φ.hamiltonian ≤
      ∑ x ∈ U, b x * Real.thermalResponse (b x) E := by
  simpa using hw.cutEnergyChange_add_le_two hH β hρ ht hb
    (A := A) (B := B) (U := U) (W := ∅) (fun i g hg ↦ by simpa using hs i g hg)

/-- Total energy changes for a cut and the reflected separator cut.
Only separator incidences appear. No commutation assumptions enter. -/
theorem cutEnergyChange_add_symmDiff_le {A U : Finset V}
    (hs : ∀ i, S i ⊆ A \ U ∪ U ∨ S i ⊆ U ∪ (Aᶜ \ U)) :
    cutEnergyChange β ρ A Φ.hamiltonian + cutEnergyChange β ρ (A ∆ U) Φ.hamiltonian ≤
      ∑ x ∈ U, b x * Real.thermalResponse (b x) E :=
  hw.cutEnergyChange_add_le hH β hρ ht hb fun i _ hg ↦ cutCharge_add_symmDiff_le hg (hs i)

end IsCouplingWeight

end Interaction

end ManyBody
