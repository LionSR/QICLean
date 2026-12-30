/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.Cycle.ParityCertificate
public import QICLean.Analysis.Real.OddSlopes
public import QICLean.Analysis.Real.MedianPairs

/-!
# Alternating slopes on the shorter arc

Take m+1 steps of height u interleaved with m steps of height v.
Their total length agrees with 2m+2 unit steps of descent.
-/

@[expose] public section

open Finset Real

namespace Incidence.AlternatingStaircase

variable {m k : ℕ}
local notation "Site" => Fin (4 * m + 3)
local notation "rot" => finRotate (4 * m + 3)

/-- Cyclic pairs on 4m+3 sites. -/
def edge (m : ℕ) : Fin (4 * m + 3) → Finset (Fin (4 * m + 3)) :=
  CyclicPairs.edge (4 * m + 2)

theorem edge_card (i : Site) : (edge m i).card = 2 :=
  CyclicPairs.edge_card (n := 4 * m + 2) (by omega) i

variable (q : OddSlopes m k)

/-- Scalar field realizing the alternating jump prescription. -/
noncomputable def profile (i : Site) : ℝ :=
  if i.val < 2 * m + 1 then (((i.val + 1) / 2 : ℕ) : ℝ) * q.u + (↑(i.val / 2 : ℕ)) * q.v
  else 4 * (m : ℝ) + 3 - i.val

private theorem profile_up {i : Site} (h : i.val ≤ 2 * m + 1) :
    profile q i = (((i.val + 1) / 2 : ℕ) : ℝ) * q.u + (↑(i.val / 2 : ℕ)) * q.v := by
  unfold profile
  rcases h.eq_or_lt with he | hl
  · rw [he, ite_eq_right (lt_irrefl _), show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1) / 2 = m by omega]
    push_cast
    linarith only [q.total]
  rw [ite_eq_left hl]

/-- Each edge on the descending side, including the closing edge,
has a negative unit jump. -/
theorem change (i : Site) :
    profile q (rot i) - profile q i =
      if i.val < 2 * m + 1 then (if i.val % 2 = 0 then q.u else q.v) else -1 := by
  by_cases hi : i = Fin.last _
  · rw [hi, finRotate_last]
    simp [profile, show ¬4 * m + 2 < 2 * m + 1 by omega]
    ring
  have hr : (rot i).val = i.val + 1 := coe_finRotate_of_ne_last hi
  by_cases h : i.val < 2 * m + 1
  · rw [ite_eq_left h, profile_up q (by omega : (rot i).val ≤ 2 * m + 1),
      profile_up q h.le, hr, show (i.val + 1 + 1) / 2 = i.val / 2 + 1 by omega]
    split
    · rw [show (i.val + 1) / 2 = i.val / 2 by omega]
      push_cast
      ring
    rw [show (i.val + 1) / 2 = i.val / 2 + 1 by omega]
    push_cast
    ring
  rw [profile, profile, ite_eq_right (by omega : ¬(rot i).val < 2 * m + 1),
    ite_eq_right h, ite_eq_right h, hr]
  push_cast
  ring

theorem reward (i : Site) :
    (edge m i).medianCost (profile q) ^ k =
      if i.val < 2 * m + 1 then (if i.val % 2 = 0 then q.u ^ k else q.v ^ k) else 1 := by
  rw [edge, CyclicPairs.edge, medianCost_pair, abs_sub_comm, change q]
  split
  · split
    · rw [abs_of_nonneg (zero_le_one.trans q.one_le)]
    rw [abs_of_nonneg (zero_le_one.trans q.one_le_v)]
  simp

end Incidence.AlternatingStaircase
