/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.Correction
public import QICLean.Analysis.Spin.ModerateAmplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Refinement of the peak location

Compare a tilt `bu` with `bu+d u²`. After subtracting the limiting
derivative of the cubic the two fifth-order terms cancel in the limit.
Both signs of `d` are allowed.
-/

@[expose] public section

open Real Filter Topology

namespace SpinRotation

variable {s b α t a d : ℝ}

private theorem refined_secant {n : ℕ} {u : ℝ} (ht : 1 ≤ t) (hu : 0 < u)
    (hb : 0 < b) (hd : 0 < b + d * u) (hn : horizon (b * u) * t ≤ n) :
    d * ((((peak n (b * u) t).val - 2 * t) / (t * u ^ 2) - b ^ 2) / u) ≤
      b * d ^ 2 + d ^ 3 * u / 3 +
        (fifth ((b + d * u) * u) / u ^ 5 - fifth (b * u) / u ^ 5) +
        volumeLog n / (t * u ^ 5) := by
  have ht' := zero_lt_one.trans_le ht
  have h := peak_secant (mul_pos hb hu).le ht hn (mul_pos hd hu).le
  unfold fifth
  apply (mul_le_mul_iff_left₀ (show 0 < t * u ^ 5 by positivity)).mp
  rw [add_mul, div_mul_cancel₀ _ (by positivity : t * u ^ 5 ≠ 0)]
  have he : d * ((((peak n (b * u) t).val - 2 * t) / (t * u ^ 2) - b ^ 2) / u) * (t * u ^ 5)
      = ((b + d * u) * u - b * u) * ((peak n (b * u) t).val - 2 * t) -
        d * b ^ 2 * t * u ^ 4 := by
    field_simp
    ring
  rw [he]
  refine (sub_le_sub_right h _).trans_eq ?_
  field_simp
  ring

private theorem tendsto_of_quadratic {x : ℝ → ℝ} (hb : 0 < b)
    (h : ∀ d r : ℝ, b * d ^ 2 < r → ∀ᶠ t in atTop, d * x t < r) :
    Tendsto x atTop (𝓝 0) := by
  have h₂ : 0 < 2 * b := by positivity
  rw [tendsto_order]
  constructor
  · intro y hy
    have hd := div_neg_of_neg_of_pos hy h₂
    have he : b * (y / (2 * b)) ^ 2 < y / (2 * b) * y := by
      field_simp
      nlinarith
    filter_upwards [h _ _ he] with t ht
    by_contra! ht'
    exact ht.not_ge (mul_le_mul_of_nonpos_left ht' hd.le)
  intro y hy
  have hd := div_pos hy h₂
  have he : b * (y / (2 * b)) ^ 2 < y / (2 * b) * y := by
    field_simp
    nlinarith
  filter_upwards [h _ _ he] with t ht
  exact (mul_lt_mul_iff_right₀ hd).mp ht

/-- Vanishing first-order position error on the scale of rescaled
tilt. This suffices because the two profiles meet tangentially. -/
theorem tendsto_centered_displacement (hα : 2 / 3 < α) (hα' : α < 1) (hb : 0 < b) :
    Tendsto (fun t ↦ (displacement (frontTilt α) b t - b ^ 2) / frontTilt α t)
      atTop (𝓝 0) := by
  have hm := moderateTilt_frontTilt (by linarith : 0 < α) hα'
  refine tendsto_of_quadratic hb fun d r hr ↦ ?_
  have hd := (hm.small.const_mul d).const_add b
  rw [mul_zero, add_zero] at hd
  have hv := tendsto_fifth hm.small hm.pos hd hb
  have hw := tendsto_fifth hm.small hm.pos tendsto_const_nhds hb
  have hl := (((((hm.small.const_mul (d ^ 3)).div_const 3).const_add (b * d ^ 2)).add
    (hv.sub hw))).add (tendsto_volume_div_fifth hα hα'.le)
  rw [mul_zero, zero_div, sub_self, add_zero, add_zero, add_zero] at hl
  filter_upwards [hm.eventually b, hd.eventually (lt_mem_nhds hb), hl.eventually (gt_mem_nhds hr)]
    with t ht hd' hr'
  exact (refined_secant ht.1 ht.2.1 hb hd' ht.2.2).trans_lt hr'

end SpinRotation
