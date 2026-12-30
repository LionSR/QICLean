/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.LadderMotion
import Mathlib.Tactic.Ring

/-!
# One spin at the end of a homogeneous chain

The coefficient at an arbitrary site obeys the tilted energy estimate
for every nonnegative tilt. This estimate also controls the boundary
error in the signed moment identity.
-/

@[expose] public section

open Real Finset

namespace SpinRotation

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Vec" => Fin (n + 1) → ℝ

variable {s t T : ℝ}

/-- Unit angular velocity along every edge. -/
def uniformWeights (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

theorem row_uniform (j : Site) : row (fun i ↦ |uniformWeights n i|) j ≤ 2 := by
  have he : (univ.filter fun i : Fin n ↦ j = i.castSucc ∨ j = i.succ) =
      (univ.filter fun i : Fin n ↦ j = i.castSucc) ∪ (univ.filter fun i : Fin n ↦ j = i.succ) := by
    ext i
    simp
  simp only [row, uniformWeights, abs_one, sum_const, nsmul_eq_mul, mul_one, he]
  norm_cast
  refine (card_union_le _ _).trans (show _ ≤ 1 + 1 from Nat.add_le_add
    (card_le_one.mpr ?_) (card_le_one.mpr ?_))
  · exact fun i hi k hk ↦ Fin.castSucc_injective _ ((mem_filter.mp hi).2.symm.trans
      (mem_filter.mp hk).2)
  exact fun i hi k hk ↦ Fin.succ_injective _ ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hk).2)

/-- Amplitude from the first site to site `j` at time `t`. -/
noncomputable def edgeAmplitude (t : ℝ) (j : Site) : ℝ :=
  motion (uniformWeights n) (source 0) t j

theorem abs_edgeAmplitude_le (hs : 0 ≤ s) (t : ℝ) (j : Site) :
    |edgeAmplitude t j| ≤ exp (2 * sinh s * |t| - s * j.val) := by
  have h : HasFluxBound (uniformWeights n) (fun i ↦ s * i.val) (2 * sinh s) := by
    refine hasFluxBound_of_row hs (fun i ↦ ?_) row_uniform
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    rw [mul_add, mul_one, add_sub_cancel_left, abs_of_nonneg hs]
  have hp := h.sum_sq_le 0 {j} (r := s * j.val) (by simp) t
  rw [sum_singleton] at hp
  exact (sq_le_sq.mp hp).trans_eq (abs_of_pos (exp_pos _))

theorem abs_edgeAmplitude_le_one (t : ℝ) (j : Site) : |edgeAmplitude t j| ≤ 1 := by
  simpa using abs_edgeAmplitude_le le_rfl t j

end SpinRotation
