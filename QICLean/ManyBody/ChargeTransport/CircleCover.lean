/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.CutCover
public import QICLean.ManyBody.ChargeTransport.Torus

/-!
# The full width of a strip

A crossing pair with separation at most the half width lies together
in one of the two strips, also for odd circumferences. This uses
only a circle coordinate that does not increase distances.
-/

@[expose] public section

namespace ManyBody

variable {L d l : ℕ} [NeZero L]

/-- Both endpoints of a short crossing step lie in the same strip. -/
theorem circle_crossing_pair {a b : ZMod L} (ha : a.val < L / 2) (hb : L / 2 ≤ b.val)
    (hab : (b - a).valMinAbs.natAbs ≤ l) :
    ((a - 0).valMinAbs.natAbs ≤ l ∧ (b - 0).valMinAbs.natAbs ≤ l) ∨
    ((a - ((L / 2 : ℕ) : ZMod L)).valMinAbs.natAbs ≤ l ∧
      (b - ((L / 2 : ℕ) : ZMod L)).valMinAbs.natAbs ≤ l) := by
  have hbL := b.val_lt
  have hh : ((L / 2 : ℕ) : ZMod L).val = L / 2 := ZMod.val_natCast_of_lt (by omega)
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub (by omega)] at hab
  rw [sub_zero, sub_zero, ← ZMod.natAbs_valMinAbs_neg (a - _), neg_sub]
  simp only [ZMod.valMinAbs_natAbs_eq_min]
  rw [ZMod.val_sub (by omega), ZMod.val_sub (by omega), hh]
  omega

/-- A pair cover for a circle coordinate, with no translation
symmetry assumed for the graph. -/
theorem isCutCover_circleStrip {V : Type*} [Fintype V] {G : SimpleGraph V} {π : V → ZMod L}
    (hπ : ∀ x y, ((π y - π x).valMinAbs.natAbs : ℕ∞) ≤ G.edist x y) (hl : l + l < L / 2) :
    IsCutCover G (circleHalf π 0) (circleStrip π 0 l)
      (circleStrip π ((L / 2 : ℕ) : ZMod L) l) (l + 1) := by
  have h (x y : V) (hx : x ∈ circleHalf π 0) (hy : y ∉ circleHalf π 0)
      (hd : G.edist x y < ((l + 1 : ℕ) : ℕ∞)) :
      (x ∈ circleStrip π 0 l ∧ y ∈ circleStrip π 0 l) ∨
      (x ∈ circleStrip π ((L / 2 : ℕ) : ZMod L) l ∧
        y ∈ circleStrip π ((L / 2 : ℕ) : ZMod L) l) := by
    rw [mem_circleHalf, sub_zero] at hx hy
    have hxy : (π y - π x).valMinAbs.natAbs < l + 1 := by
      exact_mod_cast (hπ x y).trans_lt hd
    simp only [mem_circleStrip]
    exact circle_crossing_pair hx (not_lt.mp hy) (Nat.le_of_lt_succ hxy)
  refine ⟨Finset.disjoint_left.mpr fun x hx hy ↦ ?_, fun x y hxy hd ↦ ?_⟩
  · have := le_natAbs_valMinAbs_sub_of_mem_circleStrip hx hy
    rw [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero] at this
    omega
  by_cases hx : x ∈ circleHalf π 0
  · exact h x y hx (hxy.mp hx) hd
  have hy : y ∈ circleHalf π 0 := not_not.mp (mt hxy.mpr hx)
  exact (h y x hy hx (by rwa [G.edist_comm])).imp And.symm And.symm

theorem isCutCover_torusStrip (j : Fin d) (hl : l + l < L / 2) :
    IsCutCover (torusGraph d L) (halfTorus j) (torusStrip j 0 l)
      (torusStrip j ((L / 2 : ℕ) : ZMod L) l) (l + 1) := by
  rw [← circleHalf_eq_halfTorus]
  exact isCutCover_circleStrip (isCircleTranslation_torusShift j).natAbs_valMinAbs_sub_le_edist hl

theorem card_edist_eq_torusGraph_le_sharp (x : Fin d → ZMod L) (r : ℕ) :
    ((Finset.univ.filter fun y ↦ (torusGraph d L).edist x y = r).card : ℝ) ≤
      max 1 (2 * (d : ℝ)) * ((r : ℝ) + 1) ^ (d - 1) :=
  rectangularTorusGraph.card_sphere_le_sharp (L := fun _ : Fin d ↦ L) x r

end ManyBody
