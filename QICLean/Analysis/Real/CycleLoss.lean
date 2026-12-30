/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SlopeCalibration

/-!
# Sharp odd-cycle coefficients

An even half-length has the simple power-mean formula. An odd
half-length of at least three uses the unique balanced reward.
The two exceptional cases, loops and triangles, have zero loss.
-/

@[expose] public section

namespace Real

variable {p k m : ℕ}

/-- Sharp relative excess at length `2p+1` and positive order `k`.
We assign zero to order zero. -/
noncomputable def cycleLoss (p k : ℕ) : ℝ :=
  if h : 2 ≤ p ∧ 0 < k then
    if p % 2 = 0 then cycleExcess p k
    else (Classical.choice (exists_oddSlopes (m := p / 2) (by omega) h.2)).excess
  else 0

theorem cycleLoss_small (hp : p ≤ 1) (k : ℕ) : cycleLoss p k = 0 := by
  rw [cycleLoss, dite_eq_right (by omega)]

theorem cycleLoss_even (hm : 0 < m) (hk : 0 < k) :
    cycleLoss (2 * m) k = cycleExcess (2 * m) k := by
  rw [cycleLoss, dite_eq_left (by omega), ite_eq_left (by omega)]

theorem cycleLoss_odd (hm : 0 < m) (hk : 0 < k) (q : OddSlopes m k) :
    cycleLoss (2 * m + 1) k = q.excess := by
  rw [cycleLoss, dite_eq_left (by omega), ite_eq_right (by omega)]
  have he : (2 * m + 1) / 2 = m := by omega
  generalize (Classical.choice _) = r
  revert r
  rw [he]
  exact fun r ↦ r.excess_unique q

theorem cycleLoss_pos (hp : 2 ≤ p) (hk : 0 < k) : 0 < cycleLoss p k := by
  rw [cycleLoss, dite_eq_left ⟨hp, hk⟩]
  split
  · have h : 0 < p := by omega
    unfold cycleExcess
    positivity
  exact OddSlopes.excess_pos _

theorem cycleLoss_nonneg (p k : ℕ) : 0 ≤ cycleLoss p k := by
  by_cases h : 2 ≤ p ∧ 0 < k
  · exact (cycleLoss_pos h.1 h.2).le
  rw [cycleLoss, dite_eq_right h]

theorem cycleLoss_le (p k : ℕ) : cycleLoss p k ≤ cycleExcess p k := by
  rw [cycleLoss]
  split
  · split
    · exact le_rfl
    rename_i h _
    let q := Classical.choice (exists_oddSlopes (m := p / 2) (by omega) h.2)
    exact (q.excess_le_cycleExcess h.2).trans_eq (by rw [show 2 * (p / 2) + 1 = p by omega])
  exact cycleExcess_nonneg p k

end Real
