/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.CutMoment
public import QICLean.ManyBody.Sites.Lattice.BoxCrossing
public import QICLean.ManyBody.Sites.Lattice.CirculantCrossing

/-!
# Surface bounds for the second cut moment

Charging the support size once in the local interaction norm suffices
for the second moment, with factor one half and linear range dependence.
-/

@[expose] public section

open Finset SimpleGraph

namespace ManyBody

variable {ι : Type*} [Fintype ι] {R : ℕ} {J : ℝ} {w : ι → ℝ}

/-- Open box estimate for arbitrary cuts, including cuts at a wall. -/
theorem integerBoxGraph.two_mul_cutMoment_two_le {d : ℕ} {a b : Fin d → ℤ}
    (T : ι → Finset (integerBox a b)) (hw : ∀ i, 0 ≤ w i) (hJ : 0 ≤ J)
    (hdiam : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, l1Dist x.val y.val ≤ R)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i), (T i).card * w i ≤ J)
    (D : Finset (integerBox a b)) :
    2 * cutMoment T D w 2 ≤ R * J * (edgeBoundary (integerBoxGraph a b) D).card := by
  refine (ManyBody.two_mul_cutMoment_two_le T D w hw).trans ?_
  rw [cutMoment_one]
  exact integerBoxGraph.sum_weight_mul_cutMultiplicity_le_edgeBoundary _ _ _ _ _
    (fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hw i)) hJ hdiam hs

/-- The same bound for every finite abelian Cayley graph. -/
theorem two_mul_cutMoment_two_le_circulant {V : Type*} [AddCommGroup V] [Fintype V]
    [DecidableEq V] (U : Set V) (T : ι → Finset V) (hw : ∀ i, 0 ≤ w i) (hJ : 0 ≤ J)
    (hdiam : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (circulantGraph U).edist x y ≤ R)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i), (T i).card * w i ≤ J)
    (D : Finset V) :
    2 * cutMoment T D w 2 ≤ R * J * (edgeBoundary (circulantGraph U) D).card := by
  refine (two_mul_cutMoment_two_le T D w hw).trans ?_
  rw [cutMoment_one]
  exact sum_weight_mul_cutMultiplicity_le_circulant _ U _ _
    (fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hw i)) hJ hdiam hs

/-- Rectangular tori, with no lower bound on the positive periods. -/
theorem rectangularTorusGraph.two_mul_cutMoment_two_le {d : ℕ} {L : Fin d → ℕ}
    [∀ i, NeZero (L i)] (T : ι → Finset (∀ i, ZMod (L i))) (hw : ∀ i, 0 ≤ w i) (hJ : 0 ≤ J)
    (hdiam : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (rectangularTorusGraph L).edist x y ≤ R)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i), (T i).card * w i ≤ J)
    (D : Finset (∀ i, ZMod (L i))) :
    2 * cutMoment T D w 2 ≤ R * J * (edgeBoundary (rectangularTorusGraph L) D).card :=
  two_mul_cutMoment_two_le_circulant (Set.range fun j ↦ Pi.single j 1) T hw hJ hdiam hs D

end ManyBody
