/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.OverlapExponent
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Optimal two-exponential majorant on a spectral interval

The tangent lower bound is one. Placing the center at `overlapCenter`
makes the values at the two endpoints equal. Convexity now bounds
the whole interval at the exact cost `exp (overlapExponent s r)`.
-/

@[expose] public section

open Set

namespace Real

/-- Exponential moment of a centered Bernoulli variable. -/
noncomputable def overlapMix (s x : ℝ) :=
  s * exp ((1 - s) * x) + (1 - s) * exp (-s * x)

variable {s r x : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)

include hs

/-- Weighted arithmetic-geometric mean in log coordinates. -/
theorem one_le_overlapMix (x : ℝ) : 1 ≤ overlapMix s x := by
  unfold overlapMix
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp ((1 - s) * x)) hs.1,
    mul_le_mul_of_nonneg_left (add_one_le_exp (-s * x)) (sub_nonneg.mpr hs.2)]

/-- Convexity reduces estimates to the two ends of an interval. -/
theorem convexOn_overlapMix : ConvexOn ℝ univ (overlapMix s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h (t : ℝ) :
      exp (t * (a * x + b * y)) ≤ a * exp (t * x) + b * exp (t * y) := by
    rw [show t * (a * x + b * y) = a * (t * x) + b * (t * y) by ring]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  simp only [smul_eq_mul, overlapMix]
  linarith only [mul_le_mul_of_nonneg_left (h (1 - s)) hs.1,
    mul_le_mul_of_nonneg_left (h (-s)) (sub_nonneg.mpr hs.2)]

private theorem normalize_mix (hr : 0 ≤ r) (x : ℝ) :
    r * exp (logSinhc r - overlapExponent s r) *
        overlapMix s (overlapCenter s r + x) =
      sinh (s * r) * exp ((1 - s) * x) + sinh ((1 - s) * r) * exp (-s * x) := by
  rw [← mul_exp_logSinhc (mul_nonneg hs.1 hr),
    ← mul_exp_logSinhc (mul_nonneg (sub_nonneg.mpr hs.2) hr),
    overlapMix, overlapExponent, overlapCenter, mul_add]
  congr 1
  · rw [mul_mul_mul_comm, mul_assoc (s * r), ← exp_add, ← exp_add, mul_comm r s]
    ring_nf
  rw [mul_mul_mul_comm, mul_assoc ((1 - s) * r), ← exp_add, ← exp_add, mul_comm r (1 - s)]
  ring_nf

omit hs in
private theorem endpoint (a b : ℝ) :
    sinh a * exp b + sinh b * exp (-a) = sinh (a + b) := by
  rw [sinh_eq, sinh_eq, sinh_eq, div_mul_eq_mul_div, div_mul_eq_mul_div,
    sub_mul, sub_mul, ← exp_add, ← exp_add, ← exp_add, ← exp_add,
    add_comm (-a), show -b + -a = -(a + b) by ring]
  ring

/-- Both endpoints of the optimal interval give the same value. -/
theorem overlapMix_endpoint (hr : 0 ≤ r) (hx : |x| = r) :
    overlapMix s (overlapCenter s r + x) = exp (overlapExponent s r) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [abs_eq_zero.mp hx, overlapMix, overlapCenter]
  apply mul_left_cancel₀ (show r * exp (logSinhc r - overlapExponent s r) ≠ 0 by positivity)
  rw [normalize_mix hs hr.le, mul_assoc r, ← exp_add, sub_add_cancel, mul_exp_logSinhc hr.le]
  rcases (abs_eq hr.le).mp hx with hx | hx
  · rw [hx, neg_mul, endpoint, show s * r + (1 - s) * r = r by ring]
  rw [hx, mul_neg, neg_mul_neg, add_comm, endpoint, show (1 - s) * r + s * r = r by ring]

/-- Optimal scalar inequality underlying the log-width overlap estimate. -/
theorem overlapMix_le_exp (hx : |x| ≤ r) :
    overlapMix s (overlapCenter s r + x) ≤ exp (overlapExponent s r) := by
  have hr := (abs_nonneg x).trans hx
  rcases hr.eq_or_lt with rfl | hr
  · exact (overlapMix_endpoint hs le_rfl (hx.antisymm (abs_nonneg _))).le
  let a := (r - x) / (2 * r)
  let b := (r + x) / (2 * r)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (abs_le.mp hx).2) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith only [(abs_le.mp hx).1]) (by positivity)
  have he : a + b = 1 := by unfold a b; field_simp; ring
  have h := (convexOn_overlapMix hs).2 (mem_univ (overlapCenter s r + -r))
    (mem_univ (overlapCenter s r + r)) ha hb he
  have hc (c : ℝ) : a * (c + -r) + b * (c + r) = c + x := by
    unfold a b
    field_simp
    ring
  simp only [smul_eq_mul, hc] at h
  rwa [overlapMix_endpoint hs hr.le (abs_of_pos hr),
    overlapMix_endpoint hs hr.le (by rw [abs_neg, abs_of_pos hr] : |-r| = r),
    ← add_mul, he, one_mul] at h

end Real
