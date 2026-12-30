/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CriticalWidth

/-!
# Excluding lengths outside the critical window

A trial at the next even half-length on the side of the change
of slope strictly beats every candidate sufficiently far from it.
The argument applies to all maximizing lengths, including ties.
-/

@[expose] public section

namespace Real

variable {n p j k : ℕ}

private theorem strict_comparison (hp : 2 ≤ p) (hj : 2 ≤ j)
    (ht : 0 < (p - (j : ℝ)) * cycleSlope n j) :
    cycleLoss p (n + 1) < cycleExcess j (n + 1) := by
  refine (cycleLoss_le _ _).trans_lt ?_
  exact one_div_lt_one_div_of_lt (cycleDenom_pos (by omega : 0 < j) _)
    ((lt_add_of_pos_right _ ht).trans_le (cycleDenom_tangent (by omega) (by omega : 0 < p) n))

/-- Any ring that meets or beats all even half-lengths is close to
the predicted critical location. The endpoints need no uniqueness. -/
theorem cycle_critical (hp : 2 ≤ p) (hk : 0 < k)
    (hb : ∀ j, 0 < j → cycleExcess (2 * j) k ≤ cycleLoss p k) :
    -4 < (p : ℝ) - k / cycleRate ∧ (p : ℝ) - k / cycleRate < 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have ha := one_lt_cycleRate
  have ha' := cycleRate_pos
  push_cast
  constructor
  · by_contra! hn
    rw [sub_le_comm, le_div_iff₀ ha'] at hn
    let j := p / 2 + 1
    have hj : p < 2 * j := by unfold j; omega
    have hu : ((2 * j : ℕ) : ℝ) ≤ p + 2 := by
      exact_mod_cast (show 2 * j ≤ p + 2 by unfold j; omega)
    have hs := cycleSlope_neg_of_le (n := n) (p := 2 * j) (by omega) (by
      linarith [mul_le_mul_of_nonneg_right hu ha'.le])
    exact (strict_comparison hp (by omega : 2 ≤ 2 * j) (mul_pos_of_neg_of_neg
      (sub_neg.mpr (Nat.cast_lt.mpr hj)) hs)).not_ge (hb j (by omega))
  by_contra! hn
  rw [le_sub_comm, div_le_iff₀ ha'] at hn
  have h₀ : 2 < (p : ℝ) := by
    have hh : 0 < (n + 1 : ℝ) := by positivity
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha'.le]
  have hp' : 2 < p := by exact_mod_cast h₀
  let j := (p - 1) / 2
  have hj : 2 * j < p := by unfold j; omega
  have hj' : 0 < j := by unfold j; omega
  have hl : (p : ℝ) ≤ ((2 * j : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show p ≤ 2 * j + 2 by unfold j; omega)
  have hs := cycleSlope_pos_of_lt (n := n) (p := 2 * j) (by omega) (by
    linarith [mul_le_mul_of_nonneg_right hl ha'.le])
  exact (strict_comparison hp (by omega : 2 ≤ 2 * j) (mul_pos
    (sub_pos.mpr (Nat.cast_lt.mpr hj)) hs)).not_ge (hb j hj')

/-- Restricting the site count merely clips the predicted location.
The additive error remains bounded by four half-length steps. -/
theorem CycleBracket.capped_distance {m P : ℕ} (h : CycleBracket n m)
    (hp : p ≤ P) (hl : 2 * min m (P / 2) ≤ p) (hu : p ≤ 2 * min m (P / 2) + 2) :
    |(p : ℝ) - min (P : ℝ) (((n : ℝ) + 1) / cycleRate)| ≤ 4 := by
  rcases le_total (2 * m) P with hs | hs
  · have hh := abs_le.mp (h.distance (j := p) (by omega) (by omega))
    have hp' := (Nat.cast_le (α := ℝ)).mpr hp
    rw [abs_le, le_sub_comm, sub_le_comm]
    exact ⟨(min_le_right _ _).trans (by linarith),
      le_min (by linarith) (by linarith)⟩
  have h₀ : (P : ℝ) ≤ p + 1 := by exact_mod_cast (show P ≤ p + 1 by omega)
  have h₁ := abs_le.mp (h.distance (j := 2 * m) le_rfl (by omega))
  have h₂ := (Nat.cast_le (α := ℝ)).mpr (hp.trans hs)
  have h₃ := (Nat.cast_le (α := ℝ)).mpr hp
  rw [abs_le, le_sub_comm, sub_le_comm]
  exact ⟨(min_le_left _ _).trans (by linarith), le_min (by linarith) (by linarith)⟩

end Real
