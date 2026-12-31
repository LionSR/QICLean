/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.ExponentialCost
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import QICLean.Init.EmptyIndex

/-!
# Optimal shift in the exponential moment bound

Suppose a real random variable has nonpositive mean and at least mass `p`
at distance at least `r` from zero. The least possible expectation of its
negative exponential is obtained by moving the tangent point toward the
negative endpoint. The shift stops when the two exterior endpoint costs
become equal. An extremizing probability measure needs at most three atoms.
-/

@[expose] public section

namespace Real

/-- The distance to the point at which the two endpoint costs agree. -/
noncomputable def expWindowBalance (r : ℝ) : ℝ := log (sinh r / r)

/-- The optimal distance to move the tangent point to the left when the
exterior mass is at least `p`. -/
noncomputable def expWindowShift (r p : ℝ) : ℝ :=
  if p * r < (1 - p) * expWindowBalance r then p * r / (1 - p) else expWindowBalance r

/-- The lower bound on the negative exponential moment. -/
noncomputable def expWindowBound (r p : ℝ) : ℝ :=
  let z := expWindowShift r p
  exp z * (1 - z + p * expForwardCost (r + z))

variable {r p : ℝ}

/-- The balancing point lies strictly between the center and the endpoint. -/
theorem expWindowBalance_mem (hr : 0 < r) : expWindowBalance r ∈ Set.Ioo 0 r := by
  have hh := self_lt_sinh_iff.mpr hr
  have hp := div_pos (hr.trans hh) hr
  refine ⟨log_pos ((one_lt_div hr).mpr hh), (log_lt_iff_lt_exp hp).mpr ?_⟩
  rw [div_lt_iff₀ hr, sinh_eq]
  have h := mul_lt_mul_of_pos_right (add_one_lt_exp (show -r - r ≠ 0 by linarith)) (exp_pos r)
  rw [← exp_add, sub_add_cancel] at h
  linarith

/-- The shift saturates either the mean constraint with a single exterior
atom, or the balance of endpoint costs. -/
theorem expWindowShift_spec (hr : 0 < r) (hp : 0 ≤ p) :
    let z := expWindowShift r p
    0 ≤ z ∧ z ≤ expWindowBalance r ∧ (1 - p) * z ≤ p * r ∧
    ((1 - p) * z = p * r ∨ z = expWindowBalance r) := by
  have hk := (expWindowBalance_mem hr).1
  unfold expWindowShift
  split_ifs with h
  · have hh : 0 < 1 - p := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) h) hk.le
    have he := mul_div_cancel₀ (p * r) hh.ne'
    exact ⟨by positivity, (div_lt_iff₀' hh).mpr h |>.le, he.le, Or.inl he⟩
  · exact ⟨hk.le, le_rfl, le_of_not_gt h, Or.inr rfl⟩

/-- After multiplication by the exponential of the shift, the difference
of the endpoint costs has a simple expression. -/
theorem expForwardCost_endpoint_sub (r z : ℝ) :
    exp z * (expForwardCost (-r + z) - expForwardCost (r + z)) =
      2 * (sinh r - r * exp z) := by
  unfold expForwardCost
  rw [mul_sub, mul_add, mul_sub, ← exp_add, show z + -(-r + z) = r by ring,
    mul_add (exp z) _ (r + z), mul_sub (exp z) (exp _), ← exp_add,
    show z + -(r + z) = -r by ring, sinh_eq]
  ring

/-- All shifts up to the balancing point select the right endpoint. -/
theorem expForwardCost_endpoint_le (hr : 0 < r) {z : ℝ} (hz : z ≤ expWindowBalance r) :
    expForwardCost (r + z) ≤ expForwardCost (-r + z) := by
  have hh := exp_le_exp.mpr hz
  rw [expWindowBalance, exp_log (div_pos (sinh_pos_iff.mpr hr) hr), le_div_iff₀' hr] at hh
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (exp_pos z)
  rw [expForwardCost_endpoint_sub]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr hh)


/-- The expected negative exponential in the extremizer, written as the
sum of the right endpoint contribution and an affine expression in `p`. -/
theorem expWindowBound_eq (r p : ℝ) :
    let z := expWindowShift r p
    expWindowBound r p = p * exp (-r) + exp z * ((1 - p) * (1 - z) + p * r) := by
  let z := expWindowShift r p
  have he : exp z * exp (-(r + z)) = exp (-r) := by
    rw [← exp_add, show z + -(r + z) = -r by ring]
  dsimp only [expWindowBound, expForwardCost, z] at *
  rw [← he]
  ring

/-- In the range before balance the extremizer has no atom at the left
endpoint. -/
theorem expWindowBound_of_le (hr : 0 < r) (hp : 0 ≤ p)
    (h : p * r ≤ (1 - p) * expWindowBalance r) :
    expWindowBound r p = p * exp (-r) + (1 - p) * exp (p * r / (1 - p)) := by
  obtain ⟨_, _, he, hh⟩ := expWindowShift_spec hr hp
  have h1 : (1 - p) * expWindowShift r p = p * r := by
    rcases hh with hh | hh
    · exact hh
    · rw [hh] at he ⊢
      exact le_antisymm he h
  have hc : 0 < 1 - p := by
    by_contra! hle
    have hg := mul_nonpos_of_nonpos_of_nonneg hle (expWindowBalance_mem hr).1.le
    exact (not_lt_of_ge (h.trans hg)) (mul_pos (by linarith) hr)
  have hz : p * r / (1 - p) = expWindowShift r p := by
    rw [div_eq_iff hc.ne', mul_comm (expWindowShift r p), h1]
  rw [expWindowBound_eq, hz, show (1 - p) * (1 - expWindowShift r p) + p * r = 1 - p
    by linarith only [h1], mul_comm (exp (expWindowShift r p))]

/-- At or beyond balance the bound is affine in the exterior mass. -/
theorem expWindowBound_of_ge
    (h : (1 - p) * expWindowBalance r ≤ p * r) :
    expWindowBound r p =
      p * exp (-r) + exp (expWindowBalance r) * ((1 - p) * (1 - expWindowBalance r) + p * r) := by
  rw [expWindowBound_eq]
  simp only [expWindowShift, ite_eq_right (not_lt_of_ge h)]

/-- A distribution on `-r, -z, r` of mean zero and exterior mass `p`
attains the bound. The middle mass is `1 - p`, including at the endpoints
`p = 0` and `p = 1`. -/
theorem exists_expWindowBound_weights (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let z := expWindowShift r p
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = p ∧
      a * (-r) + (1 - p) * (-z) + b * r = 0 ∧
      a * exp r + (1 - p) * exp z + b * exp (-r) = expWindowBound r p := by
  let z := expWindowShift r p
  let a := (p * r - (1 - p) * z) / (2 * r)
  obtain ⟨hz, _, he, hh⟩ := expWindowShift_spec hr hp.1
  have hm := sub_nonneg.mpr hp.2
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr he) (by positivity)
  have ha' : a * (2 * r) = p * r - (1 - p) * z := div_mul_cancel₀ _ (by positivity)
  have hb : 0 ≤ p - a := by
    apply nonneg_of_mul_nonneg_left _ hr
    linarith only [ha', mul_nonneg hm hz, mul_nonneg hp.1 hr.le]
  have hc : a * (sinh r - r * exp z) = 0 := by
    rcases hh with h | h
    · have h0 : a = 0 := by simp only [a, z, h, sub_self, zero_div]
      rw [h0, zero_mul]
    · dsimp only [z]
      rw [h, expWindowBalance, exp_log (div_pos (sinh_pos_iff.mpr hr) hr),
        mul_div_cancel₀ _ hr.ne', sub_self, mul_zero]
  refine ⟨a, p - a, ha, hb, by ring, ?_, ?_⟩
  · change a * (-r) + (1 - p) * (-z) + (p - a) * r = 0
    linarith only [ha']
  · rw [sinh_eq] at hc
    rw [expWindowBound_eq]
    change a * exp r + (1 - p) * exp z + (p - a) * exp (-r) =
      p * exp (-r) + exp z * ((1 - p) * (1 - z) + p * r)
    linarith only [hc, congrArg (fun v ↦ v * exp z) ha']


/-- The exponential bounds an affine function plus a positive multiple
of the exterior indicator. -/
theorem expWindow_minorant (hr : 0 < r) {z : ℝ} (hz : 0 ≤ z)
    (hk : z ≤ expWindowBalance r) (y : ℝ) :
    exp z * (1 - z - y + if y ≤ -r ∨ r ≤ y then expForwardCost (r + z) else 0) ≤
      exp (-y) := by
  have hh : exp z * (1 - z - y + expForwardCost (y + z)) = exp (-y) := by
    rw [expForwardCost, show 1 - z - y + (exp (-(y + z)) - 1 + (y + z)) =
      exp (-(y + z)) by ring, ← exp_add, show z + -(y + z) = -y by ring]
  rw [← hh]
  apply mul_le_mul_of_nonneg_left _ (exp_pos z).le
  apply add_le_add le_rfl
  split_ifs with h
  · have hh' : y + z ≤ -r + z ∨ r + z ≤ y + z := by
      exact h.imp (fun h ↦ by linarith) (fun h ↦ by linarith)
    have hm := (expCosts_outside (show -r + z ≤ 0 by
      linarith [(expWindowBalance_mem hr).2]) (show 0 ≤ r + z by linarith) hh').1
    rwa [min_eq_right (expForwardCost_endpoint_le hr hk)] at hm
  · exact expForwardCost_nonneg _

/-- Each shift through the balancing point gives a supporting line for the
optimal value as a function of the exterior mass. -/
theorem expWindow_support (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1) {z : ℝ}
    (hz : 0 ≤ z) (hk : z ≤ expWindowBalance r) :
    exp z * (1 - z + p * expForwardCost (r + z)) ≤ expWindowBound r p := by
  let v := expWindowShift r p
  have hv : 0 ≤ v := (expWindowShift_spec hr hp.1).1
  have hv' : v < r := (expWindowShift_spec hr hp.1).2.1.trans_lt (expWindowBalance_mem hr).2
  obtain ⟨a, b, ha, hb, hs, hm, he⟩ := exists_expWindowBound_weights hr hp
  have h1 := expWindow_minorant hr hz hk (-r)
  have h2 := expWindow_minorant hr hz hk (-v)
  have h3 := expWindow_minorant hr hz hk r
  rw [ite_eq_left (Or.inl le_rfl), neg_neg] at h1
  rw [ite_eq_right (show ¬(-v ≤ -r ∨ r ≤ -v) by push Not; constructor <;> linarith),
    neg_neg] at h2
  rw [ite_eq_left (Or.inr le_rfl)] at h3
  have h := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 ha)
    (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp.2))) (mul_le_mul_of_nonneg_left h3 hb)
  change a * (-r) + (1 - p) * (-v) + b * r = 0 at hm
  rw [← he]
  change _ ≤ a * exp r + (1 - p) * exp v + b * exp (-r)
  refine le_trans (le_of_eq ?_) h
  rw [show 1 - z + p * expForwardCost (r + z) =
    (a + (1 - p) + b) * (1 - z) - (a * (-r) + (1 - p) * (-v) + b * r) +
      (a + b) * expForwardCost (r + z) by
        rw [hm, hs, show a + (1 - p) + b = 1 by linarith]; ring]
  ring

/-- The optimal value is strictly increasing on the full mass interval. -/
theorem strictMonoOn_expWindowBound (hr : 0 < r) :
    StrictMonoOn (expWindowBound r) (Set.Icc 0 1) := by
  intro p hp q hq hpq
  obtain ⟨hz, hk, _, _⟩ := expWindowShift_spec hr hp.1
  refine lt_of_lt_of_le ?_ (expWindow_support hr hq hz hk)
  exact mul_lt_mul_of_pos_left
    (add_lt_add_right (mul_lt_mul_of_pos_right hpq
      (expForwardCost_pos (by linarith : r + expWindowShift r p ≠ 0))) _) (exp_pos _)


end Real
