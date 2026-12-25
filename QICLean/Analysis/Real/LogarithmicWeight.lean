/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The weight `r / (log r)^p`

The function `r / (log r)^p`, replaced by its value `e^p / p^p` up to `r = e^p`, is nonnegative,
nondecreasing and subadditive. Its exponential `e^{-g}` decays faster than every stretched
exponential and more slowly than an exponential; it is the decay obtained from filter functions of
compactly supported Fourier transform.

## References

* Nachtergaele, Sims and Young, arXiv:1810.02428, Appendix, Section `sec:3_common_weights`.
-/

public section

namespace Real

/-- The function `r / (log r)^p` for `r ≥ e^p`, with the value `e^p / p^p` for `r ≤ e^p`.
Nachtergaele, Sims and Young, arXiv:1810.02428, Section `sec:3_common_weights`. -/
noncomputable def logWeight (p r : ℝ) : ℝ := max r (exp p) / log (max r (exp p)) ^ p

variable {p : ℝ}

private theorem le_log_max (p r : ℝ) : p ≤ log (max r (exp p)) :=
  (le_log_iff_exp_le (lt_max_of_lt_right (exp_pos p))).mpr (le_max_right _ _)

theorem logWeight_nonneg (hp : 0 ≤ p) (r : ℝ) : 0 ≤ logWeight p r :=
  div_nonneg ((exp_pos p).le.trans (le_max_right _ _))
    (rpow_nonneg (hp.trans (le_log_max p r)) p)

/-- The weight is nondecreasing: `u - p log u` is nondecreasing for `u = log r ≥ p`. -/
theorem monotone_logWeight (hp : 0 < p) : Monotone (logWeight p) := fun r s h ↦ by
  have hx : 0 < max r (exp p) := lt_max_of_lt_right (exp_pos p)
  have hy : 0 < max s (exp p) := lt_max_of_lt_right (exp_pos p)
  have hu := le_log_max p r
  have hv := le_log_max p s
  have huv := log_le_log hx (max_le_max_right (exp p) h)
  unfold logWeight
  set u := log (max r (exp p)) with hu'
  set v := log (max s (exp p)) with hv'
  have hu0 : 0 < u := hp.trans_le hu
  have hv0 : 0 < v := hp.trans_le hv
  have key : p * (log v - log u) ≤ v - u := by
    rw [← log_div hv0.ne' hu0.ne']
    calc _ ≤ p * (v / u - 1) := by gcongr; exact log_le_sub_one_of_pos (by positivity)
      _ = p / u * (v - u) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (sub_nonneg.mpr huv) ((div_le_one hu0).mpr hu)
  rw [← exp_log hx, ← exp_log hy, ← hu', ← hv', rpow_def_of_pos hu0, rpow_def_of_pos hv0,
    ← exp_sub, ← exp_sub, exp_le_exp]
  linarith

/-- The weight is subadditive on the nonnegative numbers. Nachtergaele, Sims and Young,
arXiv:1810.02428, Section `sec:3_common_weights`. -/
theorem logWeight_add_le (hp : 0 < p) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    logWeight p (r + s) ≤ logWeight p r + logWeight p s := by
  rcases le_total (r + s) (exp p) with h | h
  · calc logWeight p (r + s) = logWeight p 0 := by
          rw [logWeight, logWeight, max_eq_right h, max_eq_right (exp_pos p).le]
      _ ≤ logWeight p r := monotone_logWeight hp hr
      _ ≤ _ := le_add_of_nonneg_right (logWeight_nonneg hp.le s)
  · have hL := le_log_max p (r + s)
    have key {x : ℝ} (hx : x ≤ r + s) :
        x / log (max (r + s) (exp p)) ^ p ≤ logWeight p x := by
      have hx' := le_log_max p x
      have hm : 0 < max x (exp p) := lt_max_of_lt_right (exp_pos p)
      exact div_le_div₀ hm.le (le_max_left _ _) (rpow_pos_of_pos (hp.trans_le hx') p)
        (rpow_le_rpow (hp.le.trans hx') (log_le_log hm (max_le_max_right _ hx)) hp.le)
    calc logWeight p (r + s) = r / log (max (r + s) (exp p)) ^ p +
          s / log (max (r + s) (exp p)) ^ p := by
          rw [← add_div, logWeight, max_eq_left h]
      _ ≤ _ := add_le_add (key (le_add_of_nonneg_right hs)) (key (le_add_of_nonneg_left hr))

end Real
