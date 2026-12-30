/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.GraphBall
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Diameter of a finite support

The extended diameter includes disconnected supports. Empty and
one-site supports have diameter zero.
-/

@[expose] public section

namespace ManyBody

variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {x y : V} {r : ℕ∞}

/-- Maximum graph distance between sites of a finite region. -/
noncomputable def supportDiameter (G : SimpleGraph V) (S : Finset V) : ℕ∞ :=
  S.sup fun x ↦ S.sup fun y ↦ G.edist x y

theorem supportDiameter_le_iff :
    supportDiameter G S ≤ r ↔ ∀ x ∈ S, ∀ y ∈ S, G.edist x y ≤ r := by
  simp only [supportDiameter, Finset.sup_le_iff]

theorem edist_le_supportDiameter (hx : x ∈ S) (hy : y ∈ S) :
    G.edist x y ≤ supportDiameter G S := supportDiameter_le_iff.mp le_rfl x hx y hy

theorem supportDiameter_mono (h : S ⊆ T) : supportDiameter G S ≤ supportDiameter G T :=
  supportDiameter_le_iff.mpr fun _ hx _ hy ↦ edist_le_supportDiameter (h hx) (h hy)

@[simp]
theorem supportDiameter_eq_zero_iff : supportDiameter G S = 0 ↔ S.card ≤ 1 := by
  rw [← nonpos_iff_eq_zero, supportDiameter_le_iff, Finset.card_le_one]
  simp only [nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]

/-- A support containing `x` lies in a ball of its own diameter around `x`. -/
theorem subset_graphBall_of_supportDiameter_le [Fintype V] (hx : x ∈ S)
    {R : ℕ} (hR : supportDiameter G S ≤ R) : S ⊆ graphBall G x R :=
  fun _ hy ↦ mem_graphBall.mpr ((edist_le_supportDiameter hx hy).trans hR)

end ManyBody
