/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.CriticalSites

/-!
# The finite-size crossover curve

When the available number of sites grows proportionally to the
order, the exact scaled optimum is the single-ring curve evaluated
at the smaller of the available and critical half-length ratios.
The result also covers sublinear growth and bounded sizes.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace ManyBody.Wire

variable {N k : ℕ}

theorem finiteWorst_small (hs : N ≤ 4) (hk : 0 < k) : finiteWorst N k = 0 := by
  unfold finiteWorst
  by_cases h : 2 ≤ N
  · rw [finiteExcesses_small h hs hk, csSup_singleton]
  rw [finiteExcesses_trivial (by omega) hk, Real.sSup_empty]

/-- An attaining ring near the clipped critical length, with its size constraint. -/
theorem finite_index_large (hN : 5 ≤ N) (hk : 0 < k) :
    ∃ p, 2 ≤ p ∧ 2 * p + 1 ≤ N ∧ finiteWorst N k = cycleLoss p k ∧
      |(p : ℝ) - min (N / 2 : ℝ) (k / cycleRate)| ≤ 5 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨m, h⟩ := exists_cycleBracket n
  let P := (N - 1) / 2
  have hP : 2 ≤ P := by unfold P; omega
  obtain ⟨p, hp, hs, hl, hu, he⟩ := exists_cappedCycleValue hP h.pos (n + 1)
  refine ⟨p, hp, by unfold P at hs; omega, (finiteWorst_eq hN h).trans he.symm, ?_⟩
  have h₁ : (2 : ℝ) * P ≤ N := by exact_mod_cast (show 2 * P ≤ N by unfold P; omega)
  have h₂ : (N : ℝ) ≤ 2 * P + 2 := by exact_mod_cast (show N ≤ 2 * P + 2 by unfold P; omega)
  have h₃ := abs_le.mp (h.capped_distance hs hl hu)
  rw [Nat.cast_succ, abs_le]
  have h₄ := (Nat.cast_le (α := ℝ)).mpr hs
  have h₅ := min_le_right (P : ℝ) (((n : ℝ) + 1) / cycleRate)
  constructor
  · rw [le_sub_comm]
    rcases min_choice (P : ℝ) (((n : ℝ) + 1) / cycleRate) with h₀ | h₀
    · exact (min_le_left _ _).trans (by linarith)
    exact (min_le_right _ _).trans (by linarith)
  rw [sub_le_comm]
  exact le_min (by linarith) (by linarith)

/-- An exact representative within five steps of the clipped
prediction. Zero denotes the trivial response when there is no
eligible cycle. -/
theorem exists_finite_index (N : ℕ) (hk : 0 < k) :
    ∃ p, finiteWorst N k = cycleLoss p k ∧
      |(p : ℝ) - min (N / 2 : ℝ) (k / cycleRate)| ≤ 5 := by
  by_cases hN : 5 ≤ N
  · obtain ⟨p, _, _, he, hd⟩ := finite_index_large hN hk
    exact ⟨p, he, hd⟩
  refine ⟨0, by rw [cycleLoss_small (by omega), finiteWorst_small (by omega) hk], ?_⟩
  have := cycleRate_pos
  rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  exact (min_le_left _ _).trans (by
    linarith [show (N : ℝ) ≤ 4 by exact_mod_cast (by omega : N ≤ 4)])

private theorem tendsto_clipped {S : ℕ → ℕ} {s : ℝ}
    (h : Tendsto (fun k : ℕ ↦ (S k : ℝ) / k) atTop (𝓝 s)) :
    Tendsto (fun k : ℕ ↦ min (S k / 2 : ℝ) (k / cycleRate) / k)
      atTop (𝓝 (min (s / 2) (1 / cycleRate))) := by
  refine ((h.div_const 2).min (tendsto_const_nhds (x := 1 / cycleRate))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h₀ : (0 : ℝ) < k := by positivity
  rw [← min_div_div_right h₀.le, div_right_comm, div_right_comm (k : ℝ), div_self h₀.ne']

/-- **Exact crossover**, valid for every sequence of system size caps.
The scaled excess converges to zero for any sublinear cap. -/
theorem tendsto_finiteWorst {S : ℕ → ℕ} {s : ℝ} (hs : 0 ≤ s)
    (h : Tendsto (fun k : ℕ ↦ (S k : ℝ) / k) atTop (𝓝 s)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * finiteWorst (S k) k) atTop
      (𝓝 (cycleCurve (min (s / 2) (1 / cycleRate)))) := by
  classical
  have ha : ∀ k : ℕ, ∃ p, 0 < k → finiteWorst (S k) k = cycleLoss p k ∧
      |(p : ℝ) - min (S k / 2 : ℝ) (k / cycleRate)| ≤ 5 := by
    intro k
    rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨0, by simp⟩
    obtain ⟨p, h⟩ := exists_finite_index (S k) hk
    exact ⟨p, fun _ ↦ h⟩
  choose P hP using ha
  have hl : Tendsto (fun k : ℕ ↦ (P k : ℝ) / k) atTop (𝓝 (min (s / 2) (1 / cycleRate))) :=
    tendsto_div_of_bounded_offset (C := 5) (tendsto_clipped h)
      ((eventually_gt_atTop 0).mono fun k hk ↦ (hP k hk).2)
  have := cycleRate_pos
  refine (tendsto_cycleLoss_variable (by positivity) hl).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [(hP k hk).1]

theorem tendsto_finiteWorst_above {S : ℕ → ℕ} {s : ℝ} (hs : 2 / cycleRate ≤ s)
    (h : Tendsto (fun k : ℕ ↦ (S k : ℝ) / k) atTop (𝓝 s)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * finiteWorst (S k) k) atTop (𝓝 cycleConstant) := by
  have := cycleRate_pos
  have ht := tendsto_finiteWorst ((by positivity : 0 ≤ 2 / cycleRate).trans hs) h
  have he : 1 / cycleRate ≤ s / 2 := by
    rw [le_div_iff₀ (by norm_num), div_mul_eq_mul_div, one_mul]; exact hs
  rwa [min_eq_right he, cycleCurve_critical] at ht

end ManyBody.Wire
