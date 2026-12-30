/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.ActiveAxes
public import QICLean.Algebra.Combinatorics.IncidentCount
public import QICLean.Algebra.Combinatorics.Delannoy
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting small-diameter subsets using coordinate subspaces

The intersection of a ball with an `m`-dimensional coordinate subspace
is often much smaller than the ball. Choose the subspace first and
count the remaining sites inside it.
-/

@[expose] public section

namespace Nat

/-- Subspace count with exponent `axisCount k r` in dimension `d`. -/
def axesCountBound (d k r : ℕ) : ℕ :=
  let m := min d (axisCount k r)
  d.choose m * incidentCount (delannoy m r) k

/-- Use the smaller of the ball and coordinate-subspace counts. -/
def latticeIncidentCount (d k r : ℕ) : ℕ :=
  min (incidentCount (delannoy d r) k) (axesCountBound d k r)

theorem latticeIncidentCount_le {d k r : ℕ} :
    latticeIncidentCount d k r ≤ incidentCount (delannoy d r) k :=
  min_le_left _ _

/-- A bound with no dimension dependence outside the binomial factor.
For fixed `k,r` the exponent is optimal on boxes containing a binary cube. -/
theorem latticeIncidentCount_le_choose {d k r : ℕ} (hd : axisCount k r ≤ d) :
    latticeIncidentCount d k r ≤ d.choose (axisCount k r) *
      incidentCount (delannoy (axisCount k r) r) k := by
  simp only [latticeIncidentCount, axesCountBound, min_eq_right hd]
  exact min_le_right _ _

end Nat

namespace Finset

variable {V ι I : Type*} {v k r : ℕ} {F : Finset (Finset V)} {x : V}

/-- Cover all admissible supports through a point by `#s` containers
of size at most `v`. Overlap among the containers is allowed. -/
theorem card_le_incidentCount_of_cover {s : Finset ι} (B : ι → Finset V)
    (hx : ∀ Z ∈ F, x ∈ Z) (hk : ∀ Z ∈ F, Z.card ≤ k)
    (hB : ∀ i ∈ s, (B i).card ≤ v)
    (hc : ∀ Z ∈ F, ∃ i ∈ s, Z ⊆ B i) :
    F.card ≤ s.card * v.incidentCount k := by
  classical
  let C := fun i ↦ (B i).incidentSubsets x k
  have hs : F ⊆ s.biUnion C := by
    intro Z hZ
    obtain ⟨i, hi, h⟩ := hc Z hZ
    exact mem_biUnion.mpr ⟨i, hi, mem_incidentSubsets.mpr ⟨h, hx Z hZ, hk Z hZ⟩⟩
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  refine le_trans (b := ∑ _i ∈ s, v.incidentCount k) (sum_le_sum fun i hi ↦ ?_)
    (by simp)
  by_cases ht : x ∈ B i
  · unfold C
    rw [card_incidentSubsets ht]
    exact Nat.incidentCount_mono (hB i hi) le_rfl
  have he : C i = ∅ := eq_empty_iff_forall_notMem.mpr fun Z hZ ↦ by
    obtain ⟨hz, hx, _⟩ := mem_incidentSubsets.mp hZ
    exact ht (hz hx)
  simp [he]

variable [Fintype I] [DecidableEq I] {X : I → Type*} [∀ i, DecidableEq (X i)] (f : V → ∀ i, X i)

/-- Members of `W` differing from the centre only along the axes in `A`. -/
def axesPatch (W : Finset V) (x : V) (A : Finset I) : Finset V :=
  W.filter fun y ↦ differingAxes f x y ⊆ A

@[simp] theorem mem_axesPatch {W : Finset V} {A : Finset I} {y : V} :
    y ∈ axesPatch f W x A ↔ y ∈ W ∧ differingAxes f x y ⊆ A := by simp [axesPatch]

/-- If every `m`-axis patch contains at most `D(m,r)` sites, the
dimension dependence of the support count is at most `choose(d,m)`. -/
theorem card_le_axesCountBound {W : Finset V} (hx : ∀ Z ∈ F, x ∈ Z)
    (hk : ∀ Z ∈ F, Z.card ≤ k) (hw : ∀ Z ∈ F, Z ⊆ W)
    (hr : ∀ Z ∈ F, ∀ a ∈ Z, ∀ b ∈ Z, (differingAxes f a b).card ≤ r)
    (hp : ∀ A, (axesPatch f W x A).card ≤ Nat.delannoy A.card r) :
    F.card ≤ Nat.axesCountBound (Fintype.card I) k r := by
  classical
  let m := min (Fintype.card I) (Nat.axisCount k r)
  let s := powersetCard m (univ : Finset I)
  have he : F.card ≤ s.card * (Nat.delannoy m r).incidentCount k := by
    refine card_le_incidentCount_of_cover (axesPatch f W x) hx hk ?_ ?_
    · intro A hA
      simpa only [(mem_powersetCard.mp hA).2] using hp A
    intro Z hZ
    have hm : (activeAxes f Z).card ≤ m := le_min (card_le_univ _)
      ((card_activeAxes_le f Z (hr Z hZ)).trans (Nat.axisCount_mono (hk Z hZ) r))
    obtain ⟨A, ha, hA, hcard⟩ := exists_subsuperset_card_eq (subset_univ _) hm
      (by rw [card_univ]; exact min_le_left _ _)
    refine ⟨A, mem_powersetCard.mpr ⟨hA, hcard⟩, fun y hy ↦ (mem_axesPatch f).mpr
      ⟨hw Z hZ hy, fun i hi ↦ ha ((mem_activeAxes f).mpr ?_)⟩⟩
    exact ⟨x, hx Z hZ, y, hy, (mem_differingAxes f).mp hi⟩
  simpa only [s, card_powersetCard, card_univ, Nat.axesCountBound, m] using he

end Finset
