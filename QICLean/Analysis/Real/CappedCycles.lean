/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CycleLoss
public import QICLean.Analysis.Real.CycleComparison

/-!
# Optimizing with a site cap

If the largest allowed half-length truncates the bracket, shift its
left endpoint down to the largest available even half-length. Clamping
the other two candidates to the cap now covers every case.
-/

@[expose] public section

namespace Real

variable {n k m p j P : ℕ}

/-- Two supporting lines give the order of the slopes. -/
theorem cycleSlope_mono (hp : 0 < p) (hj : p ≤ j) (n : ℕ) :
    cycleSlope n p ≤ cycleSlope n j := by
  rcases hj.eq_or_lt with rfl | hl
  · exact le_rfl
  have hj' := hp.trans hl
  have ht : 0 < (j : ℝ) - p := sub_pos.mpr (Nat.cast_lt.mpr hl)
  exact le_of_mul_le_mul_left
    (by linarith only [cycleDenom_tangent hp hj' n, cycleDenom_tangent hj' hp n]) ht

/-- Largest of the three candidates at the specified bracket. -/
noncomputable def threeCycleValue (m k : ℕ) : ℝ :=
  max (max (cycleExcess (2 * m) k) (cycleExcess (2 * (m + 1)) k)) (cycleLoss (2 * m + 1) k)

/-- The analogous test with maximum half-length `P`. -/
noncomputable def cappedCycleValue (P m k : ℕ) : ℝ :=
  let r := 2 * min m (P / 2)
  max (max (cycleLoss r k) (cycleLoss (min P (r + 2)) k)) (cycleLoss (min P (r + 1)) k)

theorem cappedCycleValue_eq (hp : 2 * (m + 1) ≤ P) (hm : 0 < m) (hk : 0 < k) :
    cappedCycleValue P m k = threeCycleValue m k := by
  unfold cappedCycleValue
  rw [min_eq_left (by omega : m ≤ P / 2)]
  dsimp
  rw [min_eq_right (by omega : 2 * m + 2 ≤ P), min_eq_right (by omega : 2 * m + 1 ≤ P),
    ← Nat.mul_succ, cycleLoss_even hm hk, cycleLoss_even (by omega) hk]
  rfl

theorem exists_cappedCycleValue (hp : 2 ≤ P) (hm : 0 < m) (k : ℕ) :
    ∃ j, 2 ≤ j ∧ j ≤ P ∧ 2 * min m (P / 2) ≤ j ∧ j ≤ 2 * min m (P / 2) + 2 ∧
      cycleLoss j k = cappedCycleValue P m k := by
  let r := 2 * min m (P / 2)
  have hr : 2 ≤ r ∧ r ≤ P := by unfold r; omega
  change ∃ j, 2 ≤ j ∧ j ≤ P ∧ r ≤ j ∧ j ≤ r + 2 ∧ cycleLoss j k =
    max (max (cycleLoss r k) (cycleLoss (min P (r + 2)) k)) (cycleLoss (min P (r + 1)) k)
  rcases max_choice (max (cycleLoss r k) (cycleLoss (min P (r + 2)) k))
      (cycleLoss (min P (r + 1)) k) with h | h
  · rcases max_choice (cycleLoss r k) (cycleLoss (min P (r + 2)) k) with h₁ | h₁
    · exact ⟨r, hr.1, hr.2, le_rfl, by omega, (h.trans h₁).symm⟩
    exact ⟨min P (r + 2), by omega, by omega, by omega, by omega, (h.trans h₁).symm⟩
  exact ⟨min P (r + 1), by omega, by omega, by omega, by omega, h.symm⟩

theorem exists_threeCycleValue (hm : 0 < m) (hk : 0 < k) :
    ∃ j, 2 * m ≤ j ∧ j ≤ 2 * m + 2 ∧ cycleLoss j k = threeCycleValue m k := by
  obtain ⟨j, _, hu, hl, _, he⟩ := exists_cappedCycleValue (P := 2 * (m + 1)) (by omega) hm k
  rw [cappedCycleValue_eq le_rfl hm hk] at he
  exact ⟨j, by omega, by omega, he⟩

namespace CycleBracket

theorem cycleLoss_le_three (h : CycleBracket n m) (hp : 2 ≤ p) :
    cycleLoss p (n + 1) ≤ threeCycleValue m (n + 1) := by
  by_cases he : p = 2 * m + 1
  · subst p
    exact le_max_right _ _
  exact le_max_of_le_left ((cycleLoss_le p _).trans (h.outside hp he))

/-- **Three tests suffice also with a finite cap.** -/
theorem cycleLoss_le_capped (h : CycleBracket n m) (hp : 2 ≤ p) (hc : p ≤ P) :
    cycleLoss p (n + 1) ≤ cappedCycleValue P m (n + 1) := by
  by_cases hb : 2 * (m + 1) ≤ P
  · rw [cappedCycleValue_eq hb h.pos (Nat.succ_pos _)]
    exact h.cycleLoss_le_three hp
  have hm := h.pos
  have he : min m (P / 2) = P / 2 := min_eq_right (by omega)
  unfold cappedCycleValue
  rw [he]
  dsimp
  by_cases hu : p ≤ 2 * (P / 2)
  · refine le_max_of_le_left (le_max_of_le_left ?_)
    rw [cycleLoss_even (by omega) (Nat.succ_pos _)]
    refine (cycleLoss_le p _).trans ?_
    rcases h.left with h₁ | h₁
    · rw [show p = 2 * (P / 2) by omega]
    have hn := (cycleSlope_mono (p := 2 * (P / 2)) (by omega) (by omega : _ ≤ 2 * m) n).trans h₁
    exact cycleExcess_compare (by omega) (by omega) (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Nat.cast_le.mpr hu)) hn)
  refine le_max_of_le_right ?_
  rw [show min P (2 * (P / 2) + 1) = p by omega]

end CycleBracket

end Real
