/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CycleScaling

/-!
# Uniform relative estimates at sublinear lengths

After extracting the full exponential, the relative error costs
at most one inverse half-length plus the half-length to order ratio.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

variable {p k : ℕ} {P : ℕ → ℕ}

/-- Two independent finite-size corrections, one from parity
and the other from adding one to the powered height. -/
theorem cycleLoss_relative (hp : 2 ≤ p) (hk : 0 < k) :
    1 - (1 / (p + 1 : ℝ) + p / (k : ℝ)) ≤ p * cycleRatio p ^ k * cycleLoss p k ∧
      p * cycleRatio p ^ k * cycleLoss p k ≤ 1 := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let H := cycleRatio p ^ k
  have hh : 0 < H := pow_pos (cycleRatio_pos _) _
  obtain ⟨hl, hu⟩ := cycleLoss_sandwich hp hk
  have h₀ : 1 / (1 + H) ≤ p / (k : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← div_le_iff₀' hp₀]
    have ht : 1 + (k : ℝ) * (1 / p) ≤ H :=
      one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / p by positivity]) k
    rw [← div_eq_mul_one_div] at ht
    linarith
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ p * H))
    refine le_trans (show 1 - (1 / (p + 1 : ℝ) + p / (k : ℝ)) ≤
      1 - (1 / (p + 1 : ℝ) + 1 / (1 + H)) by linarith) ?_
    change _ ≤ p * H * (1 / ((p + 1 : ℝ) * (1 + H)))
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ p * H)).trans ?_
  change p * H * (1 / (p * (1 + H))) ≤ 1
  field_simp
  linarith

/-- Full sublinear growth asymptotic, retaining the exact base
even when many terms of its logarithm matter. -/
theorem tendsto_cycleLoss_sublinear (hp : Tendsto (fun k ↦ (P k : ℝ)) atTop atTop)
    (hs : Tendsto (fun k : ℕ ↦ (P k : ℝ) / k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ P k * cycleRatio (P k) ^ k * cycleLoss (P k) k) atTop (𝓝 1) := by
  have h₀ : Tendsto (fun k ↦ 1 / (P k + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun _ ↦ le_add_of_nonneg_right zero_le_one) hp)
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub (h₀.add hs)
  rw [add_zero, sub_zero] at hl
  have h : ∀ᶠ k in atTop, 2 ≤ P k :=
    (hp.eventually (eventually_ge_atTop 2)).mono fun _ h ↦ by exact_mod_cast h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [h, eventually_gt_atTop 0] with k hk hk'
    exact (cycleLoss_relative hk hk').1
  filter_upwards [h, eventually_gt_atTop 0] with k hk hk'
  exact (cycleLoss_relative hk hk').2

end Real
