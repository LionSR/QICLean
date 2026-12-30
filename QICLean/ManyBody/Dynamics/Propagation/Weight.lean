/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.GraphBall
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Submultiplicative weights and capped distances

A spatial weight increasing from the initial region to its exterior
allows the cost of motion to be charged to a moment of the jump length.
Capping both distances keeps the test finite even across disconnected
components. Only one moment at the radius in question is needed.
-/

@[expose] public section

open Real

namespace ManyBody

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {L l : ℕ} {x y : V}
  {W : ℕ → ℝ} {c α : ℝ}

/-- An increasing cost of distance, normalized at zero. -/
structure IsRadialWeight (W : ℕ → ℝ) : Prop where
  zero : W 0 = 1
  mono : Monotone W
  add_le : ∀ r s, W (r + s) ≤ W r * W s

namespace IsRadialWeight

theorem one_le (h : IsRadialWeight W) (r : ℕ) : 1 ≤ W r :=
  h.zero.ge.trans (h.mono (Nat.zero_le _))

theorem pos (h : IsRadialWeight W) (r : ℕ) : 0 < W r :=
  zero_lt_one.trans_le (h.one_le _)

theorem pow (q : ℕ) : IsRadialWeight (fun r ↦ ((r : ℝ) + 1) ^ q) where
  zero := by simp
  mono i j h := pow_le_pow_left₀ (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _) _
  add_le r s := by
    rw [← mul_pow, Nat.cast_add]
    have h : 0 ≤ (r : ℝ) * (s : ℝ) := by positivity
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem stretched (hc : 0 ≤ c) (hα : 0 < α) (hα' : α ≤ 1) :
    IsRadialWeight (fun r ↦ exp (c * (r : ℝ) ^ α)) where
  zero := by simp [zero_rpow hα.ne']
  mono i j h := exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) hα.le) hc)
  add_le r s := by
    rw [← exp_add, exp_le_exp, ← mul_add, Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (rpow_add_le_add_rpow (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) hα.le hα') hc

theorem exponential (hc : 0 ≤ c) : IsRadialWeight (fun r ↦ exp (c * r)) := by
  simpa using stretched hc zero_lt_one le_rfl

theorem mul {U : ℕ → ℝ} (h : IsRadialWeight W) (hU : IsRadialWeight U) :
    IsRadialWeight (fun r ↦ W r * U r) where
  zero := by rw [h.zero, hU.zero, one_mul]
  mono i j he := mul_le_mul (h.mono he) (hU.mono he) (hU.pos _).le (h.pos _).le
  add_le r s := (mul_le_mul (h.add_le _ _) (hU.add_le _ _) (hU.pos _).le
    (mul_pos (h.pos _) (h.pos _)).le).trans_eq (by ring)

end IsRadialWeight

/-- Distance capped before conversion to natural numbers. -/
noncomputable def capDistance (L : ℕ) (r : ℕ∞) : ℕ := (min r (L : ℕ∞)).toNat

theorem coe_capDistance (L : ℕ) (r : ℕ∞) :
    (capDistance L r : ℕ∞) = min r (L : ℕ∞) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (min_le_right _ _))

theorem capDistance_le {r : ℕ∞} (hr : r ≤ (l : ℕ∞)) : capDistance L r ≤ l :=
  Nat.cast_le (α := ℕ∞) |>.mp ((coe_capDistance L r).le.trans ((min_le_left _ _).trans hr))

theorem capDistance_of_le {r : ℕ∞} (hr : (L : ℕ∞) ≤ r) : capDistance L r = L := by
  simp [capDistance, min_eq_right hr]

theorem capDistance_triangle (G : SimpleGraph V) (S : Finset V) (L : ℕ) (x y : V) :
    capDistance L (setEdist G S y) ≤
      capDistance L (G.edist x y) + capDistance L (setEdist G S x) := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, coe_capDistance, coe_capDistance, coe_capDistance]
  rcases le_or_gt (L : ℕ∞) (G.edist x y) with he | he
  · rw [min_eq_right he]
    exact (min_le_right _ _).trans le_self_add
  rcases le_or_gt (L : ℕ∞) (setEdist G S x) with hd | hd
  · rw [min_eq_right hd]
    exact (min_le_right _ _).trans le_add_self
  rw [min_eq_left he.le, min_eq_left hd.le]
  obtain ⟨z, hz, hez⟩ := exists_mem_edist_eq_setEdist (ne_top_of_lt hd)
  rw [SimpleGraph.edist_comm, ← hez]
  exact (min_le_left _ _).trans ((setEdist_le_edist hz).trans SimpleGraph.edist_triangle)

/-- Potential equal to one outside the radius `l` neighbourhood and
`1/W(l+1)` at every source site. -/
noncomputable def sourceWeight (G : SimpleGraph V) (S : Finset V) (W : ℕ → ℝ) (l : ℕ)
    (x : V) : ℝ :=
  W (capDistance (l + 1) (setEdist G S x)) / W (l + 1)

theorem IsRadialWeight.source_pos (h : IsRadialWeight W) : 0 < sourceWeight G S W l x :=
  div_pos (h.pos _) (h.pos _)

theorem IsRadialWeight.source_of_mem (h : IsRadialWeight W) (hx : x ∈ S) :
    sourceWeight G S W l x = 1 / W (l + 1) := by
  simp [sourceWeight, capDistance, setEdist_eq_zero_iff.mpr hx, h.zero]

theorem IsRadialWeight.source_of_outside [Fintype V] [DecidableEq V]
    (h : IsRadialWeight W) (hx : x ∉ graphNeighborhood G S l) : sourceWeight G S W l x = 1 := by
  have he := lt_of_not_ge (mt mem_graphNeighborhood_iff_setEdist_le.mpr hx)
  have hd : ((l + 1 : ℕ) : ℕ∞) ≤ setEdist G S x := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mpr he
  rw [sourceWeight, capDistance_of_le hd, div_self (h.pos _).ne']

theorem IsRadialWeight.source_le (h : IsRadialWeight W) :
    sourceWeight G S W l y ≤ W (capDistance (l + 1) (G.edist x y)) * sourceWeight G S W l x := by
  rw [sourceWeight, sourceWeight, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((h.mono (capDistance_triangle G S _ x y)).trans (h.add_le _ _)) (h.pos _).le

end ManyBody
