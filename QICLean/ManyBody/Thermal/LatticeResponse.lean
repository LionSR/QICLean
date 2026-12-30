/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.NoncommutingAreaLaw

/-!
# Dimension-free area laws for noncommuting lattice models

The edge counts are undirected. Both open and periodic geometries
have one factor of the interaction range. The thermal factors
come from the paired cuts and depend only on the coupling budget.
-/

@[expose] public section

open Finset Matrix ManyBody.GlobalMarkov SimpleGraph
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.Interaction.IsCouplingWeight

section Box

variable {d : ℕ} {a b : Fin d → ℤ} {X : integerBox a b → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι]
    {S : ι → Finset (integerBox a b)} {Φ : Interaction X S} {w : ι → ℝ}
    (hw : Φ.IsCouplingWeight w) (hH : Φ.hamiltonian.IsHermitian) (β : ℝ)
    {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    {J : ℝ} (hJ : 0 ≤ J) (hj : ∀ x, siteCoupling S w x ≤ J) {r : ℕ}
    (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r)
    {A B C D : Finset (integerBox a b)}
local notation "E" => quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)

include hw hH hJ hj hd

include hρ ht in
/-- Robust mutual information on an open integer box. -/
theorem stateMutualInformation_le_box (A : Finset (integerBox a b)) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤ E +
      (r * (edgeBoundary (integerBoxGraph a b) A).card : ℕ) * Real.robustArea (|β| * J) E :=
  hw.stateMutualInformation_le_of_separator hH β hρ ht hJ hj
    (G := integerBoxGraph a b) (r := r)
    (fun i x hx y hy ↦ by rw [integerBoxGraph.edist, Nat.cast_le]; exact hd i x hx y hy)
    (integerBoxGraph.exists_cut_separator A r)

/-- **Noncommuting area law** on an open integer box.
The linear range factor is independent of the support arities. -/
theorem stateMutualInformation_gibbsState_le_box (A : Finset (integerBox a b)) :
    stateMutualInformation (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A Aᶜ ≤
      (r * (edgeBoundary (integerBoxGraph a b) A).card : ℕ) * Real.pairedArea (|β| * J) :=
  hw.stateMutualInformation_gibbsState_le_of_separator hH β hJ hj
    (G := integerBoxGraph a b) (r := r)
    (fun i x hx y hy ↦ by rw [integerBoxGraph.edist, Nat.cast_le]; exact hd i x hx y hy)
    (integerBoxGraph.exists_cut_separator A r)

include hρ ht in
/-- Robust conditional information with the cheaper end boundary. -/
theorem mixedCMI_le_box (hp : IsTripartition A B C) :
    mixedCMI ρ hρ.isHermitian A B C ≤ E +
      (r * min (edgeBoundary (integerBoxGraph a b) A).card
        (edgeBoundary (integerBoxGraph a b) C).card : ℕ) * Real.robustArea (|β| * J) E := by
  rw [mul_min_of_nonneg _ _ (Nat.zero_le r)]
  exact hw.mixedCMI_le_of_separators hH β hρ ht hJ hj
    (G := integerBoxGraph a b) (r := r)
    (fun i x hx y hy ↦ by rw [integerBoxGraph.edist, Nat.cast_le]; exact hd i x hx y hy)
    hp (integerBoxGraph.exists_cut_separator A r) (integerBoxGraph.exists_cut_separator C r)

/-- Conditional information at equilibrium on an open integer box. -/
theorem mixedCMI_gibbsState_le_box (hp : IsTripartition A B C) :
    mixedCMI (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A B C ≤
      (r * min (edgeBoundary (integerBoxGraph a b) A).card
        (edgeBoundary (integerBoxGraph a b) C).card : ℕ) * Real.pairedArea (|β| * J) := by
  simpa [Real.robustArea_zero (show 0 ≤ |β| * J by positivity)] using
    hw.mixedCMI_le_box hH β (gibbsState_posSemidef β hH)
      (gibbsState_trace β hH) hJ hj hd hp

/-- Every interior cut whose crossing supports stay inside the
conditioning region has the improved half coefficient. -/
theorem mixedCMI_gibbsState_le_interior_box (hp : IsTripartition A B C)
    (ha : A ⊆ D) (hc : C ⊆ Dᶜ) (hb : ∀ i ∈ crossingTerms S D, S i ⊆ B) :
    mixedCMI (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A B C ≤
      (r * (edgeBoundary (integerBoxGraph a b) D).card : ℕ) *
        (|β| * J * Real.tanh (|β| * J / 2)) :=
  hw.mixedCMI_gibbsState_le_of_interior_cut hH β hJ hj
    (G := integerBoxGraph a b) (r := r)
    (fun i x hx y hy ↦ by rw [integerBoxGraph.edist, Nat.cast_le]; exact hd i x hx y hy)
    hp ha hc hb (integerBoxGraph.exists_cut_separator D r)

end Box

section Periodic

variable {V : Type*} [Fintype V] [AddCommGroup V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι]
    {S : ι → Finset V} {Φ : Interaction X S} {w : ι → ℝ}
    (hw : Φ.IsCouplingWeight w) (hH : Φ.hamiltonian.IsHermitian) (β : ℝ)
    {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    {J : ℝ} (hJ : 0 ≤ J) (hj : ∀ x, siteCoupling S w x ≤ J) {r : ℕ} (T : Set V)
    (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, (circulantGraph T).edist x y ≤ r)
    {A B C D : Finset V}
local notation "E" => quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)

include hw hH hJ hj hd

include hρ ht in
/-- Robust mutual information on a finite abelian Cayley graph. -/
theorem stateMutualInformation_le_circulant (A : Finset V) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤ E +
      (r * (edgeBoundary (circulantGraph T) A).card : ℕ) * Real.robustArea (|β| * J) E :=
  hw.stateMutualInformation_le_of_separator hH β hρ ht hJ hj hd
    (exists_cut_separator_circulant T A r)

/-- **Noncommuting area law** on a finite abelian Cayley graph.
The linear range factor is independent of the support arities. -/
theorem stateMutualInformation_gibbsState_le_circulant (A : Finset V) :
    stateMutualInformation (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A Aᶜ ≤
      (r * (edgeBoundary (circulantGraph T) A).card : ℕ) * Real.pairedArea (|β| * J) :=
  hw.stateMutualInformation_gibbsState_le_of_separator hH β hJ hj hd
    (exists_cut_separator_circulant T A r)

include hρ ht in
/-- Robust conditional information with the cheaper end boundary. -/
theorem mixedCMI_le_circulant (hp : IsTripartition A B C) :
    mixedCMI ρ hρ.isHermitian A B C ≤ E +
      (r * min (edgeBoundary (circulantGraph T) A).card
        (edgeBoundary (circulantGraph T) C).card : ℕ) * Real.robustArea (|β| * J) E := by
  rw [mul_min_of_nonneg _ _ (Nat.zero_le r)]
  exact hw.mixedCMI_le_of_separators hH β hρ ht hJ hj hd
    hp (exists_cut_separator_circulant T A r) (exists_cut_separator_circulant T C r)

/-- Conditional information at equilibrium on a finite abelian Cayley graph. -/
theorem mixedCMI_gibbsState_le_circulant (hp : IsTripartition A B C) :
    mixedCMI (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A B C ≤
      (r * min (edgeBoundary (circulantGraph T) A).card
        (edgeBoundary (circulantGraph T) C).card : ℕ) * Real.pairedArea (|β| * J) := by
  simpa [Real.robustArea_zero (show 0 ≤ |β| * J by positivity)] using
    hw.mixedCMI_le_circulant hH β (gibbsState_posSemidef β hH)
      (gibbsState_trace β hH) hJ hj T hd hp

/-- Every interior cut whose crossing supports stay inside the
conditioning region has the improved half coefficient. -/
theorem mixedCMI_gibbsState_le_interior_circulant (hp : IsTripartition A B C)
    (ha : A ⊆ D) (hc : C ⊆ Dᶜ) (hb : ∀ i ∈ crossingTerms S D, S i ⊆ B) :
    mixedCMI (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A B C ≤
      (r * (edgeBoundary (circulantGraph T) D).card : ℕ) *
        (|β| * J * Real.tanh (|β| * J / 2)) :=
  hw.mixedCMI_gibbsState_le_of_interior_cut hH β hJ hj hd
    hp ha hc hb (exists_cut_separator_circulant T D r)

end Periodic

end ManyBody.Interaction.IsCouplingWeight
