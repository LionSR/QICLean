/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.ProfileInteraction
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.GraphBoundary
public import Mathlib.Algebra.Order.Floor.Div
import QICLean.ManyBody.Sites.Lattice.BoundarySmoothing

/-!
# Separation in the interaction graph

In the graph obtained by making each support a clique, distance counts
interaction steps exactly. The same construction handles interactions
of finite range on an ambient graph. Distances are capped before taking
the ceiling, so the graph may be disconnected.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {Ω ι : Type*} {S : ι → Finset Ω} {G : SimpleGraph Ω} {D r : ℕ}
    {A C : Finset Ω}

/-- The graph joining two distinct sites precisely when they occur
together in some interaction support. -/
def supportGraph (S : ι → Finset Ω) : SimpleGraph Ω where
  Adj x y := x ≠ y ∧ ∃ i, x ∈ S i ∧ y ∈ S i
  symm := ⟨by
    rintro x y ⟨h, i, hx, hy⟩
    exact ⟨h.symm, i, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem supportGraph_edist_le_one (i : ι) {x y : Ω} (hx : x ∈ S i) (hy : y ∈ S i) :
    (supportGraph S).edist x y ≤ 1 :=
  edist_le_one_iff_adj_or_eq.mpr ((ne_or_eq x y).imp_left fun h ↦ ⟨h, i, hx, hy⟩)

/-- Graph distance to a region, capped at `D` and rounded up in
units of the interaction range `r`. -/
noncomputable def graphStepPotential (G : SimpleGraph Ω) (A : Finset Ω) (D r : ℕ) (x : Ω) : ℕ :=
  (min (setEdist G A x) (D : ℕ∞)).toNat ⌈/⌉ r

theorem graphStepPotential_step (A : Finset Ω) (D : ℕ) (hr : 0 < r) {x y : Ω}
    (hxy : G.edist x y ≤ r) :
    graphStepPotential G A D r x ≤ graphStepPotential G A D r y + 1 := by
  have ht : min (setEdist G A x) (D : ℕ∞) ≤ min (setEdist G A y) (D : ℕ∞) + r := by
    rcases le_or_gt (D : ℕ∞) (setEdist G A y) with he | he
    · rw [min_eq_right he]
      exact (min_le_right _ _).trans le_self_add
    rw [min_eq_left he.le]
    obtain ⟨z, hz, hez⟩ := exists_mem_edist_eq_setEdist (ne_top_of_lt he)
    exact (min_le_left _ _).trans ((setEdist_le_edist hz).trans
      (SimpleGraph.edist_triangle.trans (add_le_add hxy hez.le) |>.trans_eq (add_comm _ _)))
  have hy : min (setEdist G A y) (D : ℕ∞) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top D) (min_le_right _ _)
  have hn : (min (setEdist G A x) (D : ℕ∞)).toNat ≤
      (min (setEdist G A y) (D : ℕ∞)).toNat + r := by
    rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, ENat.natCast_toNat hy]
    exact (ENat.natCast_toNat_le_self _).trans ht
  unfold graphStepPotential
  rw [ceilDiv_le_iff_le_mul hr, mul_add, mul_one]
  exact hn.trans (Nat.add_le_add_right ((ceilDiv_le_iff_le_mul hr).mp le_rfl) _)

variable [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    {Φ : Interaction X S} {w : ι → ℝ} {L b : ℝ}

namespace Interaction.PathBound

/-- A graph range `r` and separation `D` give at least `⌈D / r⌉`
interaction steps, without any assumption of connectedness. -/
theorem of_graph (hw : ∀ i, HasOnsiteCost (S i) (Φ.term i) (w i))
    (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hs : ∀ x, ∑ i with x ∈ S i, w i * (S i).card ≤ L)
    (hc : ∑ i with (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A), w i * (S i).card ≤ b * L)
    (hr : 0 < r) (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, G.edist x y ≤ r)
    (hdist : ∀ x ∈ A, ∀ y ∈ C, (D : ℕ∞) ≤ G.edist x y) :
    PathBound Φ w A C (graphStepPotential G A D r) (D ⌈/⌉ r) L b where
  cost := hw
  site_nonneg := hL
  cut_nonneg := hb
  site := hs
  cut := hc
  left x hx := by simp [graphStepPotential, setEdist_eq_zero_iff.mpr hx]
  right y hy := by
    have he : D ≤ setEdist G A y := le_setEdist_iff.mpr fun x hx ↦ by
      rw [edist_comm]
      exact hdist x hx y hy
    rw [graphStepPotential, min_eq_right he, ENat.toNat_natCast]
  step i x hx y hy := graphStepPotential_step A D hr (hdiam i x hx y hy)

/-- Unit-range specialization with only an incident cost bound.
The boundary coefficient is the number of sites on the inner boundary
of the support graph. -/
theorem of_supportGraph (hw : ∀ i, HasOnsiteCost (S i) (Φ.term i) (w i))
    (hL : 0 ≤ L) (hs : ∀ x, ∑ i with x ∈ S i, w i * (S i).card ≤ L)
    (hdist : ∀ x ∈ A, ∀ y ∈ C, (D : ℕ∞) ≤ (supportGraph S).edist x y) :
    PathBound Φ w A C (graphStepPotential (supportGraph S) A D 1) D L
      (innerBoundary (supportGraph S) A).card := by
  have hg : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, (supportGraph S).edist x y ≤ 1 :=
    fun i _ hx _ hy ↦ supportGraph_edist_le_one i hx hy
  have hn (i : ι) : 0 ≤ w i * (S i).card := mul_nonneg (hw i).nonneg (by positivity)
  have hc := (sum_weight_crossing_le_mul_cutMultiplicity A S _ hn).trans
    (sum_weight_crossing_le_of_edist_le_one A S _ hn hs _ hg)
  rw [mul_comm L] at hc
  have hd : D ⌈/⌉ 1 = D := by simp
  have hp := of_graph hw hL (Nat.cast_nonneg _) hs hc (r := 1) one_pos (by simpa using hg) hdist
  rwa [hd] at hp

end Interaction.PathBound
end ManyBody
