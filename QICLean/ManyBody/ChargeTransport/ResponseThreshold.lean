/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseWidth

/-!
# Testing the second coefficient with rounded system sizes

At each target nonnegative squared shortfall, round the continuous
budget down to the nearest integer. These tests have the correct
limit and can be compared to any other budget by monotonicity.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace ManyBody.Wire

variable {d : ℝ} {k M N : ℕ}

/-- Scaled deviation from the leading response law. -/
noncomputable def responseCorrection (N k : ℕ) : ℝ :=
  k * (k * finiteWorst N k - cycleConstant)

/-- Normalized squared site shortfall. -/
noncomputable def shortfallCost (N k : ℕ) : ℝ := siteShortfall N k ^ 2 / k

theorem shortfallCost_nonneg (N k : ℕ) : 0 ≤ shortfallCost N k := by
  unfold shortfallCost
  positivity

theorem shortfallCost_anti (k : ℕ) : Antitone fun N ↦ shortfallCost N k := by
  intro M N h
  dsimp only
  have := cycleRate_pos
  unfold shortfallCost siteShortfall
  gcongr

theorem finiteWorst_mono (hk : 0 < k) : Monotone fun N ↦ finiteWorst N k := by
  intro M N h
  dsimp only
  by_cases hN : N ≤ 4
  · rw [finiteWorst_small hN hk, finiteWorst_small (h.trans hN) hk]
  by_cases hM : M ≤ 4
  · rw [finiteWorst_small hM hk]
    exact finiteWorst_nonneg (by omega) hk
  obtain ⟨V, ι, _, _, _, T, f, hv, ht, he⟩ :=
    (isGreatest_finiteWorst (by omega : 2 ≤ M) hk).1
  exact (isGreatest_finiteWorst (by omega : 2 ≤ N) hk).2
    ⟨V, ι, inferInstance, inferInstance, inferInstance, T, f, hv.trans h, ht, he⟩

theorem responseCorrection_mono (k : ℕ) : Monotone fun N ↦ responseCorrection N k := by
  intro M N h
  dsimp only
  unfold responseCorrection
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  have : finiteWorst M k ≤ finiteWorst N k := finiteWorst_mono hk h
  gcongr

/-- A site budget attaining any desired finite normalized squared
shortfall in the limit. -/
noncomputable def boundaryCap (d : ℝ) (k : ℕ) : ℕ :=
  ⌊2 * ((k : ℝ) - √(d * k)) / cycleRate⌋₊

private theorem boundaryCap_distance (hk : d ≤ (k : ℝ)) :
    |siteShortfall (boundaryCap d k) k - √(d * k)| ≤ 1 := by
  let x := √(d * k)
  have hx : 0 ≤ x := sqrt_nonneg _
  have hh : x ≤ (k : ℝ) := by
    rw [show x = √(d * k) from rfl, sqrt_le_iff]
    exact ⟨Nat.cast_nonneg _, by nlinarith⟩
  have ha := cycleRate_pos
  have h₀ : 0 ≤ 2 * ((k : ℝ) - x) / cycleRate :=
    div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hh)) ha.le
  have hl : (boundaryCap d k : ℝ) ≤ 2 * ((k : ℝ) - x) / cycleRate := Nat.floor_le h₀
  have hu : 2 * ((k : ℝ) - x) / cycleRate < boundaryCap d k + (1 : ℝ) :=
    Nat.lt_floor_add_one _
  rw [le_div_iff₀ ha] at hl
  rw [div_lt_iff₀ ha] at hu
  have he : x ≤ k - (boundaryCap d k : ℝ) / 2 * cycleRate := by linarith only [hl]
  change |siteShortfall _ _ - x| ≤ 1
  rw [siteShortfall, max_eq_right (hx.trans he), abs_of_nonneg (sub_nonneg.mpr he)]
  linarith only [hu, cycleRate_le_two]

theorem tendsto_boundaryCap (hd : 0 ≤ d) :
    Tendsto (fun k ↦ shortfallCost (boundaryCap d k) k) atTop (𝓝 d) := by
  have hl : Tendsto (fun k : ℕ ↦ √(d * k) ^ 2 / k) atTop (𝓝 d) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [sq_sqrt (by positivity), mul_div_cancel_right₀ _ (by positivity)]
  exact tendsto_sq_div_of_offset (C := 1) hl
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)).mono
      fun _ hk ↦ boundaryCap_distance hk)

theorem tendsto_boundaryCap_correction (hd : 0 ≤ d) :
    Tendsto (fun k ↦ responseCorrection (boundaryCap d k) k) atTop (𝓝 (cycleSecond d)) :=
  tendsto_finiteWorst_boundary (tendsto_boundaryCap hd)

end ManyBody.Wire
