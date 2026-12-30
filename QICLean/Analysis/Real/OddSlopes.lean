/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CycleCost
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two slope heights for cycles of length `4m+3`

The smaller sign class has at most `2m+1` entries. Its alternating
groups can have sizes `m+1` and `m`. Balancing the excess powers
in the two groups gives different slopes while their total length
remains `2m+2`.
-/

@[expose] public section

namespace Real

variable {m k : ℕ} {c : ℝ}

/-- The two slope equations for the sharp odd case. -/
structure OddSlopes (m k : ℕ) where
  /-- Step used `m+1` times. -/
  u : ℝ
  /-- Step used `m` times. -/
  v : ℝ
  one_le : 1 ≤ u
  ordered : u ≤ v
  total : (m + 1 : ℝ) * u + m * v = 2 * m + 2
  balance : (m + 1 : ℝ) * (u ^ k - 1) = m * (v ^ k - 1)

/-- Allocate a fraction of the missing unit length to each group
and choose it by the intermediate value theorem. -/
theorem exists_oddSlopes (hm : 0 < m) (hk : 0 < k) : Nonempty (OddSlopes m k) := by
  have h₀ : (0 : ℝ) < m := by exact_mod_cast hm
  let u (t : ℝ) := 1 + t / (m + 1 : ℝ)
  let v (t : ℝ) := 1 + (1 - t) / (m : ℝ)
  let d (t : ℝ) := (m + 1 : ℝ) * (u t ^ k - 1) - m * (v t ^ k - 1)
  have hd : Continuous d := by unfold d u v; fun_prop
  have hl : d 0 ≤ 0 := by
    have hv : 1 ≤ v 0 := by simp [v]
    unfold d
    have hu : u 0 = 1 := by simp [u]
    rw [hu, one_pow, sub_self, mul_zero, zero_sub, neg_nonpos]
    exact mul_nonneg h₀.le (sub_nonneg.mpr (one_le_pow₀ hv))
  have hr : 0 ≤ d 1 := by
    have hu : 1 ≤ u 1 := le_add_of_nonneg_right (by positivity)
    unfold d
    have hv : v 1 = 1 := by simp [v]
    rw [hv, one_pow, sub_self, mul_zero, sub_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ hu))
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := intermediate_value_Icc zero_le_one hd.continuousOn ⟨hl, hr⟩
  have hu : 1 ≤ u t := le_add_of_nonneg_right (by positivity)
  have hv : 1 ≤ v t := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr ht') h₀.le)
  have hb := sub_eq_zero.mp he
  refine ⟨u t, v t, hu, ?_, ?_, hb⟩
  · by_contra! h
    have hp := pow_lt_pow_left₀ h (zero_le_one.trans hv) hk.ne'
    have h₁ := mul_lt_mul_of_pos_left hp h₀
    have h₂ : 1 ≤ u t ^ k := one_le_pow₀ hu
    linarith
  unfold u v
  field_simp
  ring

namespace OddSlopes

variable (q : OddSlopes m k)

theorem one_le_v : 1 ≤ q.v := q.one_le.trans q.ordered

/-- The common excess in the two alternating classes. -/
noncomputable def bonus : ℝ := m * (q.v ^ k - 1)

theorem bonus_nonneg : 0 ≤ q.bonus :=
  mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (one_le_pow₀ q.one_le_v))

theorem bonus_eq : q.bonus = (m + 1 : ℝ) * (q.u ^ k - 1) := q.balance.symm

theorem small_jump : q.u ^ k = 1 + m * (q.v ^ k - q.u ^ k) := by linarith only [q.balance]

/-- Weight captured by an optimal matching. -/
noncomputable def matched : ℝ := 2 * m + 1 + q.bonus

theorem matched_pos : 0 < q.matched := by
  unfold matched
  exact add_pos_of_pos_of_nonneg (by positivity) q.bonus_nonneg

/-- Relative excess on the cycle with the two specified slopes. -/
noncomputable def excess : ℝ := 1 / (2 * q.matched)

theorem excess_pos : 0 < q.excess := one_div_pos.mpr (mul_pos zero_lt_two q.matched_pos)

theorem excess_mul_matched : q.excess * q.matched = 1 / 2 := by
  have := q.matched_pos
  unfold excess
  field_simp

end OddSlopes

end Real
