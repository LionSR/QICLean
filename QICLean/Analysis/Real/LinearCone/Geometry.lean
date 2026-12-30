/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distance estimates for doubling a time interval

At scale `s` use radius `2s-√s`. At twice the scale the radius
gains `(2-√2)√s` beyond the sum of the two previous radii. This
margin will absorb the volume factors of two overlapping tails.
-/

@[expose] public section

namespace Real.LinearCone

variable {r r₁ r₂ a α s : ℝ}

/-- Distance weight equal to one throughout the ball. -/
noncomputable def profile (a α R r : ℝ) : ℝ :=
  exp (-(a * (max (r - R) 0) ^ α))

theorem profile_pos (a α R r : ℝ) : 0 < profile a α R r := exp_pos _

theorem profile_le_one (ha : 0 ≤ a) (α R r : ℝ) : profile a α R r ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem profile_of_le {R : ℝ} (a : ℝ) (hα : 0 < α) (hr : r ≤ R) :
    profile a α R r = 1 := by
  rw [profile, max_eq_right (sub_nonpos.mpr hr), zero_rpow hα.ne', mul_zero, neg_zero, exp_zero]

/-- Slowing the decay and enlarging the radius both weaken the weight. -/
theorem profile_mono {a' R R' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hα : 0 ≤ α)
    (hR : R ≤ R') (r : ℝ) : profile a' α R r ≤ profile a α R' r := by
  unfold profile
  have := ha.trans haa
  gcongr

/-- Sublinear correction to a linear propagation radius. -/
noncomputable def radius (s : ℝ) : ℝ := 2 * s - √s

theorem radius_le (s : ℝ) : radius s ≤ 2 * s := sub_le_self _ (sqrt_nonneg _)

theorem le_radius (hs : 1 ≤ s) : s ≤ radius s := by
  have : √s ≤ s := sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  unfold radius
  linarith

/-- The extra width available after doubling. -/
theorem radius_double (s : ℝ) :
    radius (2 * s) = 2 * radius s + (2 - √2) * √s := by
  rw [radius, radius, sqrt_mul zero_le_two]
  ring

/-- Sum of the two powers of excess distance. -/
noncomputable def excess (α s r₁ r₂ : ℝ) : ℝ :=
  (max (r₁ - radius s) 0) ^ α + (max (r₂ - radius s) 0) ^ α

theorem margin_pos : 0 < 2 - √(2 : ℝ) := by
  exact sub_pos.mpr (by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num)

private theorem excess_ge (hα : 0 < α) (hα' : α ≤ 1) :
    (max (r₁ - radius s) 0 + max (r₂ - radius s) 0) ^ α ≤ excess α s r₁ r₂ :=
  rpow_add_le_add_rpow (by positivity) (by positivity) hα.le hα'

theorem excess_ge_target (hα : 0 < α) (hα' : α ≤ 1) (hr : r ≤ r₁ + r₂) :
    (max (r - radius (2 * s)) 0) ^ α ≤ excess α s r₁ r₂ := by
  refine le_trans (rpow_le_rpow (by positivity) ?_ hα.le) (excess_ge hα hα')
  refine max_le ?_ (by positivity)
  have h : 2 * radius s ≤ radius (2 * s) := by
    rw [radius_double s]
    exact le_add_of_nonneg_right (mul_nonneg margin_pos.le (sqrt_nonneg _))
  linarith [le_max_left (r₁ - radius s) (0 : ℝ), le_max_left (r₂ - radius s) (0 : ℝ)]

/-- Outside the new cone, the same sum pays for the margin raised to `α`. -/
theorem excess_ge_margin (hs : 0 ≤ s) (hα : 0 < α) (hα' : α ≤ 1)
    (hr : radius (2 * s) ≤ r₁ + r₂) :
    (2 - √(2 : ℝ)) ^ α * (s ^ (α / 4) * s ^ (α / 4)) ≤ excess α s r₁ r₂ := by
  have h : (2 - √(2 : ℝ)) * √s ≤ max (r₁ - radius s) 0 + max (r₂ - radius s) 0 := by
    rw [radius_double s] at hr
    linarith [le_max_left (r₁ - radius s) (0 : ℝ), le_max_left (r₂ - radius s) (0 : ℝ)]
  have h₁ : (√s) ^ α = s ^ (α / 4) * s ^ (α / 4) := by
    rw [sqrt_eq_rpow, ← rpow_mul hs, ← rpow_add_of_nonneg hs (by positivity) (by positivity)]
    ring_nf
  rw [← h₁, ← mul_rpow margin_pos.le (sqrt_nonneg _)]
  exact (rpow_le_rpow (mul_nonneg margin_pos.le (sqrt_nonneg _)) h hα.le).trans
    (excess_ge hα hα')

end Real.LinearCone
