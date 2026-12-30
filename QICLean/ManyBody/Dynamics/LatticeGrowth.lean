/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.PolynomialPropagation
public import QICLean.ManyBody.Sites.Lattice.RectangularTorus
public import QICLean.ManyBody.Sites.Lattice.IntegerBoxGraph
public import QICLean.ManyBody.Sites.Lattice.Plane
public import QICLean.ManyBody.Sites.Lattice.Line
public import QICLean.ManyBody.Sites.Lattice.Ring

/-!
# Explicit propagation volumes on lattices

On an open or periodic lattice of dimension `d`, insert the exact
Delannoy volume at the propagation radius in the observable estimates.
The coefficients are uniform over all side lengths. A circulant graph
on an infinite group is included as well.
-/

@[expose] public section

open SimpleGraph Finset

namespace ManyBody.BallGrowthAt

variable {V : Type*} {G : SimpleGraph V} {x : V} {d : ℕ}

/-- A comparison to integer lattice balls at all radii suffices, with
no extra dilation factor. -/
theorem of_delannoy [Fintype V]
    (h : ∀ ρ, (graphBall G x ρ).card ≤ Nat.delannoy d ρ) (r : ℕ) :
    BallGrowthAt G x r d (Nat.delannoy d r) := by
  refine of_card fun j ↦ ?_
  rw [mul_comm (_ : ℝ)]
  exact_mod_cast (h _).trans (Nat.delannoy_mul_le d j.succ_pos r)

/-- Any abelian group with `d` signed jumps, including infinite groups. -/
theorem circulant [AddCommGroup V] (g : Fin d → V) (x : V) (r : ℕ) :
    BallGrowthAt (circulantGraph (Set.range g)) x r d (Nat.delannoy d r) := by
  classical
  intro j
  refine ⟨(IntegerLattice.ball d ((j + 1) * r)).image (fun z ↦ x + jumpSum g z),
    fun _ ↦ mem_image_jumpSum_iff g, ?_⟩
  have h := Nat.delannoy_mul_le d j.succ_pos r
  rw [← IntegerLattice.card_ball d ((j + 1) * r)] at h
  rw [mul_comm (_ : ℝ)]
  exact_mod_cast (card_image_le (f := fun z ↦ x + jumpSum g z)).trans h

/-- Rectangular tori in arbitrary dimension. -/
theorem rectangularTorus {L : Fin d → ℕ} [∀ i, NeZero (L i)]
    (x : ∀ i, ZMod (L i)) (r : ℕ) :
    BallGrowthAt (rectangularTorusGraph L) x r d (Nat.delannoy d r) :=
  of_delannoy (rectangularTorusGraph.card_graphBall_le_delannoy x) r

/-- Integer boxes with open boundary. -/
theorem box {a b : Fin d → ℤ} (x : integerBox a b) (r : ℕ) :
    BallGrowthAt (integerBoxGraph a b) x r d (Nat.delannoy d r) :=
  of_delannoy (integerBoxGraph.card_graphBall_le_delannoy x) r

/-- Induced planar domains, including non-convex and disconnected sets. -/
theorem planeDomain {Λ : Finset (ℤ × ℤ)} (x : ↥Λ) (r : ℕ) :
    BallGrowthAt (planeDomainGraph Λ) x r 2 (Nat.delannoy 2 r) := by
  refine of_delannoy (x := x) (fun ρ ↦ ?_) r
  rw [Nat.delannoy_two]
  exact card_le_diamond_of_edist_le (G := planeDomainGraph Λ) Subtype.val
    (graphBall (planeDomainGraph Λ) x ρ) Subtype.val_injective
    (fun _ _ ↦ latticeL1Distance_le_one_of_planeDomainGraph_adj) x ρ (fun _ hy ↦
      mem_graphBall.mp hy)

/-- The sharp one-dimensional ball bound from a two-point sphere bound. -/
theorem of_sphere_le_two [Fintype V]
    (h : ∀ ρ : ℕ, (univ.filter fun y ↦ G.edist x y = ρ).card ≤ 2) (r : ℕ) :
    BallGrowthAt G x r 1 (Nat.delannoy 1 r) := by
  classical
  refine of_delannoy (x := x) (fun ρ ↦ ?_) r
  rw [Nat.delannoy_one]
  induction ρ with
  | zero =>
    refine le_trans (card_le_card (t := {x}) fun y hy ↦ ?_) (by simp)
    simpa [G.edist_eq_zero_iff, eq_comm] using mem_graphBall.mp hy
  | succ ρ ih =>
    have hsub : graphBall G x (ρ + 1) ⊆
        graphBall G x ρ ∪ univ.filter (fun y ↦ G.edist x y = ↑(ρ + 1 : ℕ)) := by
      intro y hy
      rcases (mem_graphBall.mp hy).lt_or_eq with hl | he
      · rw [Nat.cast_succ, ENat.lt_add_one_iff (ENat.natCast_ne_top ρ)] at hl
        exact mem_union_left _ (mem_graphBall.mpr hl)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, he⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      ((Nat.add_le_add ih (h _)).trans_eq (by ring)))

/-- A finite open chain. -/
theorem path {N : ℕ} (x : Fin N) (r : ℕ) :
    BallGrowthAt (pathGraph N) x r 1 (Nat.delannoy 1 r) :=
  of_sphere_le_two (pathGraph_card_sphere_le_two N x) r

/-- A periodic chain. -/
theorem cycle {N : ℕ} [NeZero N] (x : Fin N) (r : ℕ) :
    BallGrowthAt (cycleGraph N) x r 1 (Nat.delannoy 1 r) :=
  of_sphere_le_two (card_edist_eq_cycleGraph_le x) r

/-- Any finite induced subgraph of the integer line. -/
theorem lineDomain (Λ : Finset ℤ) (x : Fin Λ.card) (r : ℕ) :
    BallGrowthAt (lineDomainGraph Λ) x r 1 (Nat.delannoy 1 r) :=
  of_sphere_le_two (lineDomainGraph_card_sphere_le_two Λ x) r

end ManyBody.BallGrowthAt
