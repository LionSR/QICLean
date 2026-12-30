/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Wire.Word
public import QICLean.ManyBody.ChargeTransport.Torus

/-!
# Embedding the exchange word in a torus

Two coordinates suffice. The path lies on the horizontal axis,
the tag spins above it. An extra step to the bridge handles both
parities of the strip width.
-/

@[expose] public section

open Finset

namespace ManyBody.Wire

/-- A periodic spin lattice in any dimension at least two. -/
abbrev Site (d L : ℕ) := Fin (d + 2) → ZMod L

variable {d L n m w : ℕ} [NeZero L]

/-- A point of the coordinate plane, counted backwards in the first direction. -/
def point (d L k t : ℕ) : Site d L :=
  Fin.cons (-(k : ZMod L)) (Fin.cons (t : ZMod L) fun _ ↦ 0)

omit [NeZero L] in
private theorem cycle_dist {a b : ℕ} (ha : a ≤ L / 2) (hb : b ≤ L / 2) :
    ((a : ZMod L) - b).valMinAbs.natAbs = a - b + (b - a) := by
  rcases le_total b a with h | h
  · rw [← Nat.cast_sub h, ZMod.valMinAbs_natCast_of_le_half (by omega)]
    omega
  · rw [← ZMod.natAbs_valMinAbs_neg, neg_sub, ← Nat.cast_sub h,
      ZMod.valMinAbs_natCast_of_le_half (by omega)]
    omega

/-- In a half-period rectangle the torus distance is the planar taxicab distance. -/
theorem edist_point (d : ℕ) {a b s t : ℕ}
    (ha : a ≤ L / 2) (hb : b ≤ L / 2) (hs : s ≤ L / 2) (ht : t ≤ L / 2) :
    (torusGraph (d + 2) L).edist (point d L a s) (point d L b t) =
      ↑(a - b + (b - a) + (t - s + (s - t))) := by
  rw [show torusGraph (d + 2) L = rectangularTorusGraph (fun _ : Fin (d + 2) ↦ L) from rfl,
    rectangularTorusGraph.edist, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [point, Fin.cons_zero, Fin.cons_succ, neg_sub_neg, cycle_dist ha hb,
    cycle_dist ht hs, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, sum_const_zero, add_zero]

theorem point_eq_iff {a b s t : ℕ}
    (ha : a ≤ L / 2) (hb : b ≤ L / 2) (hs : s ≤ L / 2) (ht : t ≤ L / 2) :
    point d L a s = point d L b t ↔ a = b ∧ s = t := by
  rw [← SimpleGraph.edist_eq_zero_iff (G := torusGraph (d + 2) L),
    edist_point d ha hb hs ht, Nat.cast_eq_zero]
  omega

/-- The site numbered `2n+2` is one step farther away, outside either width. -/
def offset (n k : ℕ) := if k = 2 * n + 2 then 2 * n + 3 else k

/-- Embedding of the active spins along the wire. -/
def axis (d L n k : ℕ) : Site d L := point d L (offset n k) 0

/-- A separate column for each exchange. -/
def column (e : Edge n) := if e.val = 2 * n + 2 then 0 else e.val + 1

theorem column_injective : Function.Injective (column (n := n)) := by
  intro i j hij
  unfold column at hij
  apply Fin.ext
  split_ifs at hij <;> omega

theorem edge_pos (e : Edge n) :
    src e < dst e ∧ dst e ≤ 2 * n + 2 ∧ column e ≤ 2 * n + 2 ∧
    src e ≤ column e ∧ column e ≤ offset n (dst e) ∧
    offset n (dst e) ≤ src e + 3 := by
  unfold column src dst offset
  split_ifs <;> omega

theorem offset_le {i : ℕ} (hi : i ≤ 2 * n + 2) : offset n i ≤ 2 * n + 3 := by
  unfold offset
  split <;> omega

theorem axis_ne (d : ℕ) (hL : 8 * (2 * n + 1) ≤ L)
    (i j : ℕ) (hij : i < j) (hj : j ≤ 2 * n + 2) : axis d L n i ≠ axis d L n j := by
  rw [axis, axis, Ne, point_eq_iff (by have := offset_le (n := n) (i := i) (by omega); omega)
    (by have := offset_le hj; omega) (by omega) (by omega)]
  unfold offset
  split_ifs <;> omega

theorem axis_zero_mem (d : ℕ) (hL : 8 * (2 * n + 1) ≤ L) :
    axis d L n 0 ∈ halfTorus 0 := by
  simp [axis, point, offset, halfTorus]
  omega

theorem axis_one_notMem (d : ℕ) (hL : 8 * (2 * n + 1) ≤ L) :
    axis d L n 1 ∉ halfTorus 0 := by
  have h : offset n 1 = 1 := ite_eq_right (by omega)
  cases L with
  | zero => omega
  | succ k =>
    simp [axis, point, h, halfTorus, ZMod.val_neg_one]
    omega

theorem point_mem_strip {a t : ℕ} (ha : a ≤ L / 2) :
    point d L a t ∈ torusStrip 0 0 w ↔ a ≤ w := by
  rw [mem_torusStrip]
  simp [point, ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natCast_of_le_half ha]

/-- The far strip may be centered at the half-period or one site before it. -/
theorem axis_src_notMem_far (d : ℕ) (e : Edge n) (hw : 2 * n + 1 ≤ w) (hL : 8 * w ≤ L)
    {c : ZMod L} (hc : (c - ↑(L / 2)).valMinAbs.natAbs ≤ 1) :
    axis d L n (src e) ∉ torusStrip 0 c w := by
  intro h
  have hs := edge_pos e
  have ho : offset n (src e) = src e := ite_eq_right (by omega)
  have h₀ : axis d L n (src e) ∈ torusStrip 0 0 w := by
    rw [axis, ho, point_mem_strip (by omega)]
    omega
  have h₁ : axis d L n (src e) ∈ torusStrip 0 ((L / 2 : ℕ) : ZMod L) (w + 1) :=
    torusStrip_subset (Nat.add_le_add_left hc w) h
  have h₂ := le_natAbs_valMinAbs_sub_of_mem_torusStrip h₀ h₁
  rw [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero] at h₂
  omega

end ManyBody.Wire
