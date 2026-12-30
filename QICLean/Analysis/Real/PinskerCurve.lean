/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SpechtComparison

/-!
# An explicit Pinsker curve

Write `r = d²/4` for the squared trace distance. The first six polynomial
terms are supplemented by the positive tail of `-log (1-r)` from degree
eight. This keeps the logarithmic growth at the opposite endpoint.
-/

@[expose] public section

open Set

namespace Real

/-- The part of `-log (1-r)` after its terms of degrees one through `n`. -/
noncomputable def logSeriesTail (n : ℕ) (r : ℝ) : ℝ :=
  -log (1 - r) - ∑ j ∈ Finset.range n, r ^ (j + 1) / (j + 1 : ℝ)

@[simp]
theorem logSeriesTail_zero (n : ℕ) : logSeriesTail n 0 = 0 := by simp [logSeriesTail]

/-- Geometric derivative of the logarithmic tail. -/
theorem hasDerivAt_logSeriesTail (n : ℕ) {r : ℝ} (hr : r < 1) :
    HasDerivAt (logSeriesTail n) (r ^ n / (1 - r)) r := by
  have h := (sub_pos.mpr hr).ne'
  induction n with
  | zero =>
    convert (((hasDerivAt_id' r).const_sub 1).log h).neg using 1
    · ext x
      simp [logSeriesTail]
    ring
  | succ n ih =>
    have he : logSeriesTail (n + 1) =
        fun x ↦ logSeriesTail n x - x ^ (n + 1) / (n + 1 : ℝ) := by
      ext x
      rw [logSeriesTail, Finset.sum_range_succ, logSeriesTail, sub_add_eq_sub_sub]
    rw [he]
    convert ih.fun_sub (((hasDerivAt_id' r).fun_pow (n + 1)).div_const (n + 1 : ℝ)) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp
    ring

/-- Two-sided remainder bounds, including the first omitted term. -/
theorem logSeriesTail_bounds (n : ℕ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    r ^ (n + 1) / (n + 1 : ℝ) ≤ logSeriesTail n r ∧
    logSeriesTail n r ≤ r ^ (n + 1) / (n + 1 : ℝ) / (1 - r) := by
  rcases hr.1.eq_or_lt with h | h
  · simp [← h]
  have hd (x : ℝ) (hx : x ∈ Icc 0 r) := hasDerivAt_logSeriesTail n (hx.2.trans_lt hr.2)
  have hp (x : ℝ) :
      HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / (n + 1 : ℝ)) (x ^ n) x := by
    convert ((hasDerivAt_id' x).fun_pow (n + 1)).div_const (n + 1 : ℝ) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp
  obtain ⟨x, hx, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (logSeriesTail n)
    (fun x ↦ x ^ n / (1 - x)) h (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (Ioo_subset_Icc_self ht)) _ _ (by fun_prop) (fun t _ ↦ hp t)
  simp only [logSeriesTail_zero, sub_zero, zero_pow (Nat.succ_ne_zero n), zero_div] at he
  have hxp := pow_pos hx.1 n
  have hxr := sub_pos.mpr (hx.2.trans hr.2)
  have hr' := sub_pos.mpr hr.2
  have hq : logSeriesTail n r = r ^ (n + 1) / (n + 1 : ℝ) / (1 - x) := by
    apply mul_right_cancel₀ hxp.ne'
    exact he.symm.trans (by ring)
  rw [hq]
  constructor
  · exact le_div_self (by positivity) hxr (sub_le_self _ hx.1.le)
  exact div_le_div_of_nonneg_left (by positivity) hr' (sub_le_sub_left hx.2.le _)

/-- Twelve-degree polynomial lower estimate in the full trace norm. -/
noncomputable def pinskerPoly (d : ℝ) : ℝ :=
  d ^ 2 / 2 + d ^ 4 / 36 + d ^ 6 / 270 + 221 * d ^ 8 / 340200 +
    299 * d ^ 10 / 2296350 + 5983 * d ^ 12 / 212182740

/-- Slope polynomial for the two differential certificates. -/
theorem hasDerivAt_pinskerPoly (x : ℝ) :
    HasDerivAt pinskerPoly
      (x + x ^ 3 / 9 + x ^ 5 / 45 + 221 * x ^ 7 / 42525 +
        299 * x ^ 9 / 229635 + 5983 * x ^ 11 / 17681895) x := by
  have h := hasDerivAt_id' x
  have hk := ((((((h.fun_pow 2).div_const 2).fun_add ((h.fun_pow 4).div_const 36)).fun_add
    ((h.fun_pow 6).div_const 270)).fun_add (((h.fun_pow 8).const_mul 221).div_const 340200)).fun_add
    (((h.fun_pow 10).const_mul 299).div_const 2296350)).fun_add
    (((h.fun_pow 12).const_mul 5983).div_const 212182740)
  convert hk using 1
  · rfl
  norm_num
  ring

/-- The polynomial plus a logarithmic correction for nearly orthogonal states. -/
noncomputable def pinskerCurve (d : ℝ) : ℝ :=
  pinskerPoly d + logSeriesTail 7 (d ^ 2 / 4)

private noncomputable def a (r : ℝ) : ℝ :=
  1 + 4 * r / 9 + 16 * r ^ 2 / 45 + 64 * 221 * r ^ 3 / 42525 +
    256 * 299 * r ^ 4 / 229635 + 1024 * 5983 * r ^ 5 / 17681895 +
    r ^ 7 / (2 * (1 - r))

private noncomputable def b (r : ℝ) : ℝ :=
  1 + 3 * 4 * r / 9 + 5 * 16 * r ^ 2 / 45 + 7 * 64 * 221 * r ^ 3 / 42525 +
    9 * 256 * 299 * r ^ 4 / 229635 + 11 * 1024 * 5983 * r ^ 5 / 17681895 +
    r ^ 7 * (15 - 13 * r) / (2 * (1 - r) ^ 2)

private theorem certificate {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ((4 * a r - 3) * b r - a r) ^ 2 ≤ 16 * r * b r ^ 2 * a r * (a r - 1) := by
  let u := r / (1 - r)
  have hu : 0 ≤ u := div_nonneg hr.1 (sub_nonneg.mpr hr.2.le)
  have he : r = u / (1 + u) := by
    rw [eq_div_iff (by positivity : 1 + u ≠ 0)]
    unfold u
    field_simp [(sub_pos.mpr hr.2).ne']
    ring
  have hk : 1 - u / (1 + u) = 1 / (1 + u) := by field_simp; ring
  rw [← sub_nonneg, he, a, b, hk]
  field_simp
  ring_nf
  positivity

private noncomputable def slope (x : ℝ) := x * a (x ^ 2 / 4)

private theorem scale_mem {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 2) : x ^ 2 / 4 ∈ Ico (0 : ℝ) 1 :=
  ⟨by positivity, by nlinarith [hx.1, hx.2]⟩

private theorem curve_deriv {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 2) :
    HasDerivAt pinskerCurve (slope x) x := by
  have h := hasDerivAt_id' x
  have hr := (scale_mem hx).2
  convert (hasDerivAt_pinskerPoly x).fun_add
    ((hasDerivAt_logSeriesTail 7 hr).comp x ((h.fun_pow 2).div_const 4)) using 1
  · rfl
  unfold slope a
  norm_num
  have hk' : 0 < 4 - x ^ 2 := by linarith only [hr]
  field_simp [hk'.ne', (sub_pos.mpr hr).ne']
  ring

private theorem slope_deriv {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 2) :
    HasDerivAt slope (b (x ^ 2 / 4)) x := by
  have h := hasDerivAt_id' x
  have hr := (scale_mem hx).2
  have g := (h.fun_pow 2).div_const 4
  have hk := ((((((g.const_mul 4).div_const 9).const_add 1).fun_add
    (((g.fun_pow 2).const_mul 16).div_const 45)).fun_add
    (((g.fun_pow 3).const_mul (64 * 221)).div_const 42525)).fun_add
    (((g.fun_pow 4).const_mul (256 * 299)).div_const 229635)).fun_add
    (((g.fun_pow 5).const_mul (1024 * 5983)).div_const 17681895)
  have hd := (g.fun_pow 7).div ((g.const_sub 1).const_mul 2)
    (mul_ne_zero (by norm_num) (sub_pos.mpr hr).ne')
  convert h.fun_mul (hk.fun_add hd) using 1
  · rfl
  unfold b
  norm_num
  have hk' : 0 < 4 - x ^ 2 := by linarith only [hr]
  field_simp [hk'.ne', (sub_pos.mpr hr).ne']
  ring

private theorem lt_slope {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) : x < slope x := by
  have h0 := hx.1
  have h1 := sub_pos.mpr (scale_mem (Ioo_subset_Ico_self hx)).2
  refine lt_mul_of_one_lt_right h0 ?_
  unfold a
  refine lt_add_of_le_of_pos ?_ (by positivity)
  repeat' apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_rfl

/-- Every value of the explicit curve is certified by a single slope
in the optimal affine lower bound. -/
theorem pinskerCurve_le_dual {d : ℝ} (hd : d ∈ Ico (0 : ℝ) 2) :
    ∃ t ≥ (0 : ℝ), pinskerCurve d ≤ d * t - logSpecht (2 * t) := by
  rcases hd.1.eq_or_lt with h | h
  · subst d
    exact ⟨0, le_rfl, by simp [pinskerCurve, pinskerPoly]⟩
  have hm {x : ℝ} (hx : x ∈ Icc 0 d) : x ∈ Ico (0 : ℝ) 2 := ⟨hx.1, hx.2.trans_lt hd.2⟩
  have hs {x : ℝ} (hx : x ∈ Ioo 0 d) : x ∈ Ico (0 : ℝ) 2 := hm (Ioo_subset_Icc_self hx)
  refine ⟨slope d, (h.trans (lt_slope ⟨h, hd.2⟩)).le,
    le_mul_sub_logSpecht_of_deriv (b := fun x ↦ b (x ^ 2 / 4)) hd.1
      (fun x hx ↦ (curve_deriv (hm hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (slope_deriv (hm hx)).continuousAt.continuousWithinAt)
      (by simp [pinskerCurve, pinskerPoly]) (by simp [slope])
      (fun x hx ↦ lt_slope ⟨hx.1, hx.2.trans_lt hd.2⟩)
      (fun _ hx ↦ curve_deriv (hs hx)) ?_ ?_⟩
  · intro x hx
    have hu := (scale_mem (hs hx)).2
    have hp : 0 ≤ 15 - 13 * (x ^ 2 / 4) := by linarith
    refine ⟨slope_deriv (hs hx), ?_⟩
    unfold b
    positivity
  intro x hx
  have hc := certificate (scale_mem (hs hx))
  unfold slope
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg x)]

/-- Discarding the positive tail leaves the twelve-degree estimate. -/
theorem pinskerPoly_le_pinskerCurve {d : ℝ} (hd : d ∈ Ico (0 : ℝ) 2) :
    pinskerPoly d ≤ pinskerCurve d := by
  exact le_add_of_nonneg_right ((show 0 ≤ (d ^ 2 / 4) ^ (7 + 1) / (7 + 1 : ℝ) by
    positivity).trans (logSeriesTail_bounds 7 (scale_mem hd)).1)

end Real
