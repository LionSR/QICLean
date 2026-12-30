/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.SupportFamily
public import QICLean.ManyBody.Sites.Lattice.IntegerBoxGraph
public import QICLean.ManyBody.Sites.Lattice.RectangularTorus
import QICLean.Algebra.Combinatorics.CoordinateBall

/-!
# Arity and dimension bounds on open and periodic lattices

An admissible support uses at most `r + (k - 2) ⌊r/2⌋` axes for
`k ≥ 2`. Uniformity includes short and unequal periods.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {d : ℕ}

private theorem support_count {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X : Fin d → Type*}
    (f : V → ∀ i, X i) (z : V → V → Fin d → ℤ)
    (h0 : ∀ x y i, z x y i = 0 ↔ f x i = f y i)
    (hinj : ∀ x, Function.Injective (z x))
    (hd : ∀ x y, G.edist x y = IntegerLattice.length (z x y))
    (x : V) (r k : ℕ) :
    (supportFamily G x r k).card ≤ Nat.latticeIncidentCount d k r := by
  classical
  have hb (y : V) (hy : y ∈ graphBall G x r) : IntegerLattice.length (z x y) ≤ r := by
    simpa only [mem_graphBall, hd, Nat.cast_le] using hy
  refine le_min ((card_supportFamily_le_incidentCount G x r k).trans
    (Nat.incidentCount_mono ?_ le_rfl)) ?_
  · rw [← IntegerLattice.card_ball]
    exact card_le_card_of_injOn (z x) (fun y hy ↦ IntegerLattice.mem_ball.mpr (hb y hy))
      (hinj x).injOn
  rw [← Fintype.card_fin d]
  refine card_le_axesCountBound f (x := x) (W := graphBall G x r)
    (fun Z hZ ↦ (mem_supportFamily.mp hZ).1) (fun Z hZ ↦ (mem_supportFamily.mp hZ).2.1)
    (fun Z hZ ↦ (mem_incidentSubsets.mp (mem_filter.mp hZ).1).1) ?_
    (IntegerLattice.card_axesPatch_le (h0 x) (hinj x) hb)
  intro Z hZ a ha b hb
  refine (IntegerLattice.card_differingAxes_le (h0 a b)).trans ?_
  simpa only [hd, Nat.cast_le] using (mem_supportFamily.mp hZ).2.2 a ha b hb

/-- Arity-sensitive count on every finite open box. -/
theorem integerBoxGraph.card_supportFamily_le {a b : Fin d → ℤ}
    (x : integerBox a b) (r k : ℕ) :
    (supportFamily (integerBoxGraph a b) x r k).card ≤ Nat.latticeIncidentCount d k r := by
  refine support_count (X := fun _ ↦ ℤ) Subtype.val (fun u v ↦ u.val - v.val)
    (fun _ _ _ ↦ sub_eq_zero) ?_ (fun u v ↦ edist u v) x r k
  exact fun _ _ _ h ↦ Subtype.ext (sub_right_inj.mp h)

/-- Arity-sensitive count on every rectangular torus. -/
theorem rectangularTorusGraph.card_supportFamily_le {L : Fin d → ℕ} [∀ i, NeZero (L i)]
    (x : ∀ i, ZMod (L i)) (r k : ℕ) :
    (supportFamily (rectangularTorusGraph L) x r k).card ≤ Nat.latticeIncidentCount d k r := by
  refine support_count (X := fun i ↦ ZMod (L i)) id (fun u v i ↦ (v i - u i).valMinAbs)
    (fun _ _ _ ↦ (ZMod.valMinAbs_eq_zero _).trans (sub_eq_zero.trans eq_comm)) ?_ edist x r k
  intro u v w h
  exact funext fun i ↦ sub_left_inj.mp (ZMod.injective_valMinAbs (congrFun h i))

end ManyBody
