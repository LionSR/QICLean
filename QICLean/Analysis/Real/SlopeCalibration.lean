/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.OddSlopes
public import QICLean.Analysis.Real.CycleTangent

/-!
# Certifying the odd-cycle constant

A trial pair of heights satisfying the linear balance alone gives
both an upper and a lower bound. The difference of the two excess
powers is thus a rigorous error certificate for rational bisection.
-/

@[expose] public section

namespace Real.OddSlopes

variable {m k : ℕ} (q : OddSlopes m k) {u v : ℝ}

/-- Any trial pair with the right total length brackets the
common bonus by its two excess powers. -/
theorem calibrate (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : (m + 1 : ℝ) * u + m * v = 2 * m + 2) :
    let L := (m + 1 : ℝ) * (u ^ k - 1)
    let R := (m : ℝ) * (v ^ k - 1)
    min L R ≤ q.bonus ∧ q.bonus ≤ max L R := by
  have h₁ : 0 ≤ q.u := zero_le_one.trans q.one_le
  have h₂ : 0 ≤ q.v := zero_le_one.trans q.one_le_v
  rcases le_total u q.u with h | h
  · have hl : (m + 1 : ℝ) * (u ^ k - 1) ≤ q.bonus := by
      rw [q.bonus_eq]
      gcongr
    have hr : q.bonus ≤ m * (v ^ k - 1) := by
      rcases m.eq_zero_or_pos with rfl | hm
      · simp [bonus]
      have h' : q.v ≤ v := le_of_mul_le_mul_left (by
        linarith only [q.total, ht, mul_le_mul_of_nonneg_left h
          (by positivity : 0 ≤ (m + 1 : ℝ))]) (by positivity : (0 : ℝ) < m)
      unfold bonus
      gcongr
    exact ⟨min_le_of_left_le hl, le_max_of_le_right hr⟩
  have hl : q.bonus ≤ (m + 1 : ℝ) * (u ^ k - 1) := by
    rw [q.bonus_eq]
    gcongr
  have hr : m * (v ^ k - 1) ≤ q.bonus := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp [bonus]
    have h' : v ≤ q.v := le_of_mul_le_mul_left (by
      linarith only [q.total, ht, mul_le_mul_of_nonneg_left h
        (by positivity : 0 ≤ (m + 1 : ℝ))]) (by positivity : (0 : ℝ) < m)
    unfold bonus
    gcongr
  exact ⟨min_le_of_right_le hr, le_max_of_le_left hl⟩

theorem bonus_unique (r : OddSlopes m k) : q.bonus = r.bonus := by
  have h := q.calibrate (zero_le_one.trans r.one_le) (zero_le_one.trans r.one_le_v) r.total
  simp only [← r.bonus_eq, show (m : ℝ) * (r.v ^ k - 1) = r.bonus from rfl,
    min_self, max_self] at h
  exact le_antisymm h.2 h.1

theorem excess_unique (r : OddSlopes m k) : q.excess = r.excess := by
  rw [excess, matched, q.bonus_unique r]
  rfl

/-- The two heights can only improve the upper bound obtained
from the mean length. -/
theorem excess_le_cycleExcess (hk : 0 < k) : q.excess ≤ cycleExcess (2 * m + 1) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let p := 2 * (m : ℝ) + 1
  let b := 1 + 1 / p
  have hp : 0 < p := by positivity
  have hb : 0 < b := by positivity
  have h₁ := mul_le_mul_of_nonneg_left
    (cycle_power_tangent (zero_le_one.trans q.one_le) hb n)
    (by positivity : 0 ≤ (m : ℝ) + 1)
  have h₂ := mul_le_mul_of_nonneg_left
    (cycle_power_tangent (zero_le_one.trans q.one_le_v) hb n) (Nat.cast_nonneg m)
  have ht : (m + 1 : ℝ) * q.u + m * q.v = (2 * m + 1) * b := by
    rw [q.total]
    change _ = p * (1 + 1 / p)
    rw [mul_add, mul_one, mul_div_cancel₀ _ hp.ne']
    unfold p
    ring
  have h := congrArg (fun x : ℝ ↦ ((n : ℝ) + 1) * x * b ^ n) ht
  have he : (2 * m + 1) * b ^ (n + 1) ≤
      ((m : ℝ) + 1) * q.u ^ (n + 1) + m * q.v ^ (n + 1) := by
    rw [pow_succ b] at h₁ h₂ ⊢
    linarith only [h₁, h₂, h]
  unfold cycleExcess excess
  push_cast
  refine one_div_le_one_div_of_le (by positivity) ?_
  change (2 * (m : ℝ) + 1) * (1 + b ^ (n + 1)) ≤ _
  unfold matched bonus
  have ha := q.balance
  simp only [Nat.succ_eq_add_one] at ha ⊢
  linarith only [ha, he]

end Real.OddSlopes
