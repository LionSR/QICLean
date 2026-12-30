/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.PinskerCurve

/-!
# A finite error bar for the optimal Pinsker polynomial

The reverse differential certificate puts a polynomial upper bound on
the dual problem at every trace norm up to one. Together with the lower
bound this pins down all six nonzero coefficients.
-/

@[expose] public section

open Set

namespace Real

private noncomputable def scale (r : ℝ) : ℝ :=
  1 + r / 9 + r ^ 2 / 45 + 221 * r ^ 3 / 42525 +
    299 * r ^ 4 / 229635 + 5983 * r ^ 5 / 17681895 + 14 * r ^ 6 / 100000

private noncomputable def curvature (r : ℝ) : ℝ :=
  1 + 3 * r / 9 + 5 * r ^ 2 / 45 + 7 * 221 * r ^ 3 / 42525 +
    9 * 299 * r ^ 4 / 229635 + 11 * 5983 * r ^ 5 / 17681895 + 13 * 14 * r ^ 6 / 100000

private theorem upper_certificate {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    4 * r * curvature r ^ 2 * scale r * (scale r - 1) ≤
      ((4 * scale r - 3) * curvature r - scale r) ^ 2 := by
  let u := r / (1 - r)
  have hu : 0 ≤ u := div_nonneg hr.1 (sub_nonneg.mpr hr.2.le)
  have he : r = u / (1 + u) := by
    rw [eq_div_iff (by positivity : 1 + u ≠ 0)]
    unfold u
    field_simp [(sub_pos.mpr hr.2).ne']
    ring
  rw [← sub_nonneg, he, scale, curvature]
  field_simp
  ring_nf
  positivity

private theorem upper_deriv (x : ℝ) :
    HasDerivAt (fun y ↦ pinskerPoly y + y ^ 14 / 100000) (x * scale (x ^ 2)) x := by
  have h := hasDerivAt_id' x
  convert (hasDerivAt_pinskerPoly x).fun_add ((h.fun_pow 14).div_const 100000) using 1
  unfold scale
  norm_num
  ring

private theorem upper_slope_deriv (x : ℝ) :
    HasDerivAt (fun y ↦ y * scale (y ^ 2)) (curvature (x ^ 2)) x := by
  have h := hasDerivAt_id' x
  have g := h.fun_pow 2
  have hk := ((((((g.div_const 9).const_add 1).fun_add
    ((g.fun_pow 2).div_const 45)).fun_add
    (((g.fun_pow 3).const_mul 221).div_const 42525)).fun_add
    (((g.fun_pow 4).const_mul 299).div_const 229635)).fun_add
    (((g.fun_pow 5).const_mul 5983).div_const 17681895)).fun_add
    (((g.fun_pow 6).const_mul 14).div_const 100000)
  convert h.fun_mul hk using 1
  · rfl
  unfold curvature
  norm_num
  ring

/-- The optimal entropy curve exceeds the polynomial by at most
`d ^ 14 / 100000` on the closed unit interval. -/
theorem pinsker_dual_le_poly_add {d t : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    d * t - logSpecht (2 * t) ≤ pinskerPoly d + d ^ 14 / 100000 := by
  refine mul_sub_logSpecht_le_of_deriv (p := fun x ↦ pinskerPoly x + x ^ 14 / 100000)
    (t := fun x ↦ x * scale (x ^ 2)) (b := fun x ↦ curvature (x ^ 2)) hd.1
    (fun x _ ↦ (upper_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (upper_slope_deriv x).continuousAt.continuousWithinAt)
    (by simp [pinskerPoly]) (by simp) ?_ (fun x _ ↦ upper_deriv x) ?_ ?_ ht
  · intro x hx
    have h := hx.1
    refine lt_mul_of_one_lt_right h ?_
    unfold scale
    refine lt_add_of_le_of_pos ?_ (by positivity)
    repeat' apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_rfl
  · intro x _
    refine ⟨upper_slope_deriv x, ?_⟩
    unfold curvature
    repeat' apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_rfl
  intro x hx
  have hr : x ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hx.1, hx.2, hd.2]⟩
  linarith only [mul_le_mul_of_nonneg_left (upper_certificate hr) (sq_nonneg x)]

end Real
