/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CycleTangent
import Mathlib.Data.Nat.Find

/-!
# Three candidate lengths

A tangent to the power gives a supporting line to the denominator
as a function of the half-length. Consecutive even half-lengths
bracketing the change of slope control every candidate outside the
bracket. Only the interior odd half-length needs a separate calculation.
-/

@[expose] public section

namespace Real

variable {n p j m : ℕ}

/-- Slope of the denominator of `cycleExcess p (n+1)` with respect
to the half-length `p`. Its sign is a rational test. -/
noncomputable def cycleSlope (n p : ℕ) : ℝ :=
  1 + (1 - n / (p : ℝ)) * (1 + 1 / (p : ℝ)) ^ n

theorem cycleSlope_pos (h : n ≤ p) : 0 < cycleSlope n p := by
  have ht : (n : ℝ) / p ≤ 1 := by
    rcases p.eq_zero_or_pos with rfl | hp
    · simp
    exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr h)
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr ht) (by positivity))

/-- The tangent bound on the denominator. No calculus or rounding
assumptions on the maximizing half-length are needed. -/
theorem cycleDenom_tangent (hp : 0 < p) (hj : 0 < j) (n : ℕ) :
    p * (1 + (1 + 1 / (p : ℝ)) ^ (n + 1)) + (j - (p : ℝ)) * cycleSlope n p ≤
      j * (1 + (1 + 1 / (j : ℝ)) ^ (n + 1)) := by
  let b := 1 + 1 / (p : ℝ)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h := mul_le_mul_of_nonneg_left
    (cycle_power_tangent (by positivity : 0 ≤ 1 + 1 / (j : ℝ)) (by positivity : 0 < b) n) hj'.le
  have he : p * (1 + b ^ (n + 1)) + (j - (p : ℝ)) * cycleSlope n p =
      j + j * (((n : ℝ) + 1) * (1 + 1 / (j : ℝ)) * b ^ n - n * b ^ (n + 1)) := by
    unfold cycleSlope
    rw [pow_succ b]
    change p * (1 + b ^ n * b) + (j - (p : ℝ)) * (1 + (1 - n / (p : ℝ)) * b ^ n) = _
    generalize b ^ n = z
    unfold b
    field_simp
    ring
  exact he.trans_le (by linarith only [h])

theorem cycleExcess_compare (hp : 0 < p) (hj : 0 < j)
    (hs : 0 ≤ (j - (p : ℝ)) * cycleSlope n p) :
    cycleExcess j (n + 1) ≤ cycleExcess p (n + 1) := by
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact (le_add_of_nonneg_right hs).trans (cycleDenom_tangent hp hj n)

/-- Even half-lengths `2m` and `2m+2` bracketing the optimum.
The search starts at five sites because triangles have zero loss. -/
structure CycleBracket (n m : ℕ) : Prop where
  pos : 0 < m
  left : m = 1 ∨ cycleSlope n (2 * m) ≤ 0
  right : 0 ≤ cycleSlope n (2 * (m + 1))

theorem exists_cycleBracket (n : ℕ) : ∃ m, CycleBracket n m := by
  classical
  have h : ∃ m, 0 < m ∧ 0 ≤ cycleSlope n (2 * (m + 1)) :=
    ⟨n + 1, Nat.succ_pos _, (cycleSlope_pos (by omega)).le⟩
  let m := Nat.find h
  obtain ⟨hm, hs⟩ := Nat.find_spec h
  refine ⟨m, hm, ?_, hs⟩
  change 0 < m at hm
  by_cases he : m = 1
  · exact Or.inl he
  have h₀ := Nat.find_min h (show m - 1 < m by omega)
  rw [Nat.sub_add_cancel hm] at h₀
  exact Or.inr ((lt_of_not_ge fun h ↦ h₀ ⟨by omega, h⟩).le)

namespace CycleBracket

/-- A linear bound on the number of sites needed by all three examples. -/
theorem size (h : CycleBracket n m) : 4 * m + 5 ≤ max 9 (2 * (n + 1) + 1) := by
  rcases h.left with he | hl
  · omega
  have ht : 2 * m < n := lt_of_not_ge fun h ↦ hl.not_gt (cycleSlope_pos h)
  omega

theorem lower_side (h : CycleBracket n m) (hj : 2 ≤ j) (hle : j ≤ 2 * m) :
    cycleExcess j (n + 1) ≤ cycleExcess (2 * m) (n + 1) := by
  rcases h.left with he | hl
  · rw [show j = 2 * m by omega]
  exact cycleExcess_compare (by omega) (by omega) (mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr (Nat.cast_le.mpr hle)) hl)

theorem upper_side (h : CycleBracket n m) (hle : 2 * (m + 1) ≤ j) :
    cycleExcess j (n + 1) ≤ cycleExcess (2 * (m + 1)) (n + 1) :=
  cycleExcess_compare (by omega) (by omega) (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))
    h.right)

theorem outside (h : CycleBracket n m) (hj : 2 ≤ j) (hne : j ≠ 2 * m + 1) :
    cycleExcess j (n + 1) ≤
      max (cycleExcess (2 * m) (n + 1)) (cycleExcess (2 * (m + 1)) (n + 1)) := by
  by_cases hs : j ≤ 2 * m
  · exact le_max_of_le_left (h.lower_side hj hs)
  exact le_max_of_le_right (h.upper_side (by omega))

end CycleBracket

end Real
