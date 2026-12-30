/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.QuadraticAreaLaw
public import QICLean.ManyBody.Sites.Lattice.BoxCrossing
public import QICLean.ManyBody.Sites.Lattice.CirculantCrossing
import Mathlib.Tactic.Ring

/-!
# Thermal area laws on open boxes and periodic lattices

For range `r` and local norm budget `J`, the mutual information per cut
edge is at most `r min(2 |β| J, (β J)²)`. The estimate is uniform in
local Hilbert space dimensions, the number of bodies in each term and
the system size. It also bounds conditional mutual information using the
smaller of the two end boundaries. The state need not be at equilibrium
in the relative-entropy version.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Finset Matrix ManyBody.GlobalMarkov

namespace ManyBody.Interaction

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
  (Φ : Interaction X S) (hH : Φ.hamiltonian.IsHermitian) (β : ℝ) {J : ℝ}
  (hJ : 0 ≤ J) (hsite : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J)
  (P : Finset V → ℝ)
  (hcut : ∀ R, ∑ i ∈ crossingTerms S R, ‖Φ.term i‖ * cutMultiplicity R (S i) ≤ J * P R)

omit [Fintype V] in
private theorem crossingTerms_eq_filter (S : ι → Finset V) (A : Finset V) :
    crossingTerms S A = univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)) := by
  ext i
  simp only [mem_crossingTerms, mem_filter, mem_univ, true_and]

include hH hJ hsite hcut

/-- Transfer a bound on crossing supports to an approximate thermal
state. The error parameter is its relative entropy from equilibrium. -/
theorem stateMutualInformation_le_relativeEntropy_add_of_cut
    {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (A : Finset V) :
    let D := quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤
      D + (|β| * J * √(2 * D) + (β * J) ^ 2) * P A := by
  intro D
  have hs : ∑ i ∈ crossingTerms S A, ‖Φ.term i‖ ≤ J * P A := by
    refine (sum_le_sum fun i hi ↦ le_mul_of_one_le_right (norm_nonneg _) ?_).trans (hcut A)
    exact_mod_cast (cutMultiplicity_pos A _).mpr (mem_crossingTerms.mp hi)
  refine (Φ.stateMutualInformation_le_relativeEntropy_add_sum_cutMultiplicity hH β hsite
    hρ hρ1 A).trans ?_
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity)))
    (mul_le_mul_of_nonneg_left (hcut A) (by positivity))).trans_eq ?_
  dsimp only [D]
  ring

/-- The smaller of the two end boundaries suffices for conditional
mutual information off equilibrium. -/
theorem mixedCMI_le_relativeEntropy_add_of_cut {A B C : Finset V}
    (hpart : IsTripartition A B C) {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) :
    let D := quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)
    mixedCMI ρ hρ.isHermitian A B C ≤
      D + (|β| * J * √(2 * D) + (β * J) ^ 2) * min (P A) (P C) := by
  intro D
  have h := Φ.stateMutualInformation_le_relativeEntropy_add_of_cut hH β hJ hsite P hcut hρ hρ1
  rcases le_total (P A) (P C) with ha | hc
  · rw [min_eq_left ha]
    exact (mixedCMI_le_stateMutualInformation hρ hρ1 hpart).trans (h A)
  rw [min_eq_right hc, mixedCMI_comm]
  exact (mixedCMI_le_stateMutualInformation hρ hρ1 hpart.swap).trans (h C)

/-- **Conditional thermal area law.** Take the better temperature
dependence and the smaller boundary independently. -/
theorem mixedCMI_gibbsState_le_of_cut {A B C : Finset V}
    (hpart : IsTripartition A B C) :
    mixedCMI (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A B C ≤
      min (2 * |β| * J) ((β * J) ^ 2) * min (P A) (P C) := by
  have h (R) := Φ.stateMutualInformation_gibbsState_le_min hH β hJ hsite R _ (hcut R)
  have hp := gibbsState_posSemidef β hH
  have ht := gibbsState_trace β hH
  rcases le_total (P A) (P C) with ha | hc
  · rw [min_eq_left ha]
    exact (mixedCMI_le_stateMutualInformation hp ht hpart).trans (h A)
  rw [min_eq_right hc, mixedCMI_comm]
  exact (mixedCMI_le_stateMutualInformation hp ht hpart.swap).trans (h C)

end General

section Box

variable {D : ℕ} {a b : Fin D → ℤ}
  {X : integerBox a b → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
  (Φ : Interaction X S) (hH : Φ.hamiltonian.IsHermitian) (β : ℝ) {J : ℝ} {r : ℕ}
  (hJ : 0 ≤ J) (hsite : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J)
  (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r)

include hJ hsite hdiam

omit [∀ v, Nonempty (X v)] in
theorem sum_crossing_mul_cutMultiplicity_le_box (A : Finset (integerBox a b)) :
    ∑ i ∈ crossingTerms S A, ‖Φ.term i‖ * cutMultiplicity A (S i) ≤
      J * (r * (edgeBoundary (integerBoxGraph a b) A).card : ℝ) := by
  rw [mul_left_comm, ← mul_assoc, crossingTerms_eq_filter]
  exact integerBoxGraph.sum_weight_mul_cutMultiplicity_le_edgeBoundary A S
      (fun i ↦ ‖Φ.term i‖) J r (fun _ ↦ norm_nonneg _) hJ hdiam hsite

include hH

/-- **Thermal area law for arbitrary regions in a finite box.** -/
theorem stateMutualInformation_gibbsState_le_box (A : Finset (integerBox a b)) :
    stateMutualInformation (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A Aᶜ ≤
      min (2 * |β| * J) ((β * J) ^ 2) * (r * (edgeBoundary (integerBoxGraph a b) A).card) :=
  Φ.stateMutualInformation_gibbsState_le_min hH β hJ hsite A _
    (Φ.sum_crossing_mul_cutMultiplicity_le_box hJ hsite hdiam A)

/-- **Conditional thermal area law for a box.** -/
theorem mixedCMI_gibbsState_le_box {A B C : Finset (integerBox a b)}
    (hpart : IsTripartition A B C) :
    mixedCMI (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A B C ≤
      min (2 * |β| * J) ((β * J) ^ 2) * min (r * (edgeBoundary (integerBoxGraph a b) A).card : ℝ)
        (r * (edgeBoundary (integerBoxGraph a b) C).card) :=
  Φ.mixedCMI_gibbsState_le_of_cut hH β hJ hsite _
    (Φ.sum_crossing_mul_cutMultiplicity_le_box hJ hsite hdiam) hpart

/-- **Stability of the area law for a box.** The state can be
arbitrary. Its relative entropy from equilibrium enters explicitly. -/
theorem mixedCMI_le_relativeEntropy_add_box {A B C : Finset (integerBox a b)}
    (hpart : IsTripartition A B C) {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) :
    let Δ := quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)
    mixedCMI ρ hρ.isHermitian A B C ≤
      Δ + (|β| * J * √(2 * Δ) + (β * J) ^ 2) *
        min (r * (edgeBoundary (integerBoxGraph a b) A).card : ℝ)
          (r * (edgeBoundary (integerBoxGraph a b) C).card) :=
  Φ.mixedCMI_le_relativeEntropy_add_of_cut hH β hJ hsite _
    (Φ.sum_crossing_mul_cutMultiplicity_le_box hJ hsite hdiam) hpart hρ hρ1

end Box

section Periodic

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
  {ι : Type*} [Fintype ι] {S : ι → Finset V}
  (Φ : Interaction X S) (hH : Φ.hamiltonian.IsHermitian) (β : ℝ) {J : ℝ} {r : ℕ}
  (hJ : 0 ≤ J) (hsite : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J)
  (U : Set V)
  (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, (SimpleGraph.circulantGraph U).edist x y ≤ r)

include hJ hsite hdiam

omit [∀ v, Nonempty (X v)] in
theorem sum_crossing_mul_cutMultiplicity_le_circulant (A : Finset V) :
    ∑ i ∈ crossingTerms S A, ‖Φ.term i‖ * cutMultiplicity A (S i) ≤
      J * (r * (edgeBoundary (SimpleGraph.circulantGraph U) A).card : ℝ) := by
  rw [mul_left_comm, ← mul_assoc, crossingTerms_eq_filter]
  exact sum_weight_mul_cutMultiplicity_le_circulant A U S (fun i ↦ ‖Φ.term i‖)
    (fun _ ↦ norm_nonneg _) hJ hdiam hsite

include hH

/-- **Thermal area law for an abelian Cayley graph.** In particular
this applies to arbitrary rectangular tori with their graph metric. -/
theorem stateMutualInformation_gibbsState_le_circulant (A : Finset V) :
    stateMutualInformation (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A Aᶜ ≤
      min (2 * |β| * J) ((β * J) ^ 2) *
        (r * (edgeBoundary (SimpleGraph.circulantGraph U) A).card) :=
  Φ.stateMutualInformation_gibbsState_le_min hH β hJ hsite A _
    (Φ.sum_crossing_mul_cutMultiplicity_le_circulant hJ hsite U hdiam A)

/-- **Conditional thermal area law for an abelian Cayley graph.** -/
theorem mixedCMI_gibbsState_le_circulant {A B C : Finset V}
    (hpart : IsTripartition A B C) :
    let G := SimpleGraph.circulantGraph U
    mixedCMI (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A B C ≤
      min (2 * |β| * J) ((β * J) ^ 2) * min (r * (edgeBoundary G A).card : ℝ)
        (r * (edgeBoundary G C).card) :=
  Φ.mixedCMI_gibbsState_le_of_cut hH β hJ hsite _
    (Φ.sum_crossing_mul_cutMultiplicity_le_circulant hJ hsite U hdiam) hpart

/-- **Stability on periodic lattices** for a state of finite
relative entropy from the Gibbs state. -/
theorem mixedCMI_le_relativeEntropy_add_circulant {A B C : Finset V}
    (hpart : IsTripartition A B C) {ρ : Matrix (Config X) (Config X) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    let G := SimpleGraph.circulantGraph U
    let Δ := quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)
    mixedCMI ρ hρ.isHermitian A B C ≤
      Δ + (|β| * J * √(2 * Δ) + (β * J) ^ 2) *
        min (r * (edgeBoundary G A).card : ℝ) (r * (edgeBoundary G C).card) :=
  Φ.mixedCMI_le_relativeEntropy_add_of_cut hH β hJ hsite _
    (Φ.sum_crossing_mul_cutMultiplicity_le_circulant hJ hsite U hdiam) hpart hρ hρ1

end Periodic

end ManyBody.Interaction
