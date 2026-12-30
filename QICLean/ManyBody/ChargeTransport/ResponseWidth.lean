/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseCrossover
public import QICLean.Analysis.Real.CycleBoundary

/-!
# Second-order crossover at the critical system size

Take the positive part of the shortfall from the leading critical
size in half-length units, multiplied by the critical rate. Only
the square of this shortfall divided by the order enters the correction.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace ManyBody.Wire

variable {k N p : ℕ} {d : ℝ} {S : ℕ → ℕ}

/-- Amount by which the site budget falls below the critical line,
expressed in units of derivative order. -/
noncomputable def siteShortfall (N k : ℕ) : ℝ :=
  max 0 ((k : ℝ) - N / 2 * cycleRate)

theorem siteShortfall_eq (N k : ℕ) :
    siteShortfall N k = (k : ℝ) - min (N / 2 : ℝ) (k / cycleRate) * cycleRate := by
  have ha := cycleRate_pos
  unfold siteShortfall
  rcases le_total (N / 2 : ℝ) (k / cycleRate) with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr ((le_div_iff₀ ha).mp h))]
  rw [min_eq_right h, div_mul_cancel₀ _ ha.ne', sub_self,
    max_eq_left (sub_nonpos.mpr ((div_le_iff₀ ha).mp h))]

private theorem shortfall_near (h : |(p : ℝ) - min (N / 2 : ℝ) (k / cycleRate)| ≤ 6) :
    |((k : ℝ) - p * cycleRate) - siteShortfall N k| ≤ 12 := by
  rw [siteShortfall_eq, sub_sub_sub_cancel_left, ← sub_mul, abs_mul,
    abs_of_pos cycleRate_pos, abs_sub_comm]
  exact (mul_le_mul h cycleRate_le_two cycleRate_pos.le (by norm_num)).trans_eq (by norm_num)

/-- A power-mean candidate above and an even candidate below the
optimal value, each with a uniformly bounded shortfall error. -/
theorem finiteWorst_between (N : ℕ) (hk : 0 < k) :
    ∃ i j, cycleExcess i k ≤ finiteWorst N k ∧ finiteWorst N k ≤ cycleExcess j k ∧
      |((k : ℝ) - i * cycleRate) - siteShortfall N k| ≤ 12 ∧
      |((k : ℝ) - j * cycleRate) - siteShortfall N k| ≤ 12 := by
  by_cases hs : 5 ≤ N
  · obtain ⟨p, hp, hN, he, hd⟩ := finite_index_large hs hk
    let m := p / 2
    have hm : 0 < m := by unfold m; omega
    refine ⟨2 * m, p, ?_, he.trans_le (cycleLoss_le p k), shortfall_near ?_,
      shortfall_near (hd.trans (by norm_num))⟩
    · rw [← cycleLoss_even hm hk]
      exact cycleLoss_le_finiteWorst (by omega) (by unfold m; omega) hk
    have h₁ : ((2 * m : ℕ) : ℝ) ≤ p := by
      exact_mod_cast (show 2 * m ≤ p by unfold m; omega)
    have h₂ : (p : ℝ) ≤ ((2 * m : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show p ≤ 2 * m + 1 by unfold m; omega)
    rw [abs_le] at hd ⊢
    constructor <;> linarith
  have h₀ : |((0 : ℕ) : ℝ) - min (N / 2 : ℝ) (k / cycleRate)| ≤ 6 := by
    have := cycleRate_pos
    rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    exact (min_le_left _ _).trans (by
      linarith [show (N : ℝ) ≤ 4 by exact_mod_cast (by omega : N ≤ 4)])
  refine ⟨0, 0, ?_, ?_, shortfall_near h₀, shortfall_near h₀⟩ <;>
    simp [cycleExcess, finiteWorst_small (by omega : N ≤ 4) hk]

/-- **Square-root threshold.** A squared shortfall converging after
division by the order changes the second coefficient by the factor
`1-d`. The leading coefficient stays fixed. -/
theorem tendsto_finiteWorst_boundary
    (h : Tendsto (fun k : ℕ ↦ siteShortfall (S k) k ^ 2 / k) atTop (𝓝 d)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (k * finiteWorst (S k) k - cycleConstant))
      atTop (𝓝 (cycleSecond d)) := by
  classical
  have hw (k : ℕ) : ∃ i j, 0 < k →
      cycleExcess i k ≤ finiteWorst (S k) k ∧ finiteWorst (S k) k ≤ cycleExcess j k ∧
      |((k : ℝ) - i * cycleRate) - siteShortfall (S k) k| ≤ 12 ∧
      |((k : ℝ) - j * cycleRate) - siteShortfall (S k) k| ≤ 12 := by
    rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨0, 0, by simp⟩
    obtain ⟨i, j, he⟩ := finiteWorst_between (S k) hk
    exact ⟨i, j, fun _ ↦ he⟩
  choose I J hIJ using hw
  have hi := tendsto_cycleExcess_second (P := I) (tendsto_sq_div_of_offset (C := 12) h
    ((eventually_gt_atTop 0).mono fun k hk ↦ (hIJ k hk).2.2.1))
  have hj := tendsto_cycleExcess_second (P := J) (tendsto_sq_div_of_offset (C := 12) h
    ((eventually_gt_atTop 0).mono fun k hk ↦ (hIJ k hk).2.2.2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hi hj ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have := (hIJ k hk).1
    gcongr
  filter_upwards [eventually_gt_atTop 0] with k hk
  have := (hIJ k hk).2.1
  gcongr

end ManyBody.Wire
