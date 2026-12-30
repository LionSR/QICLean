/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.TiltDivergence

/-!
# Endpoint of the thermal information curve

Put `w = 1 / (1 - d/2)`. The comparison cost `log(1+(w-1)exp(-2t))`
is exact up to an exponentially small term for large `w` at fixed
field. It is the cost of tilting a prior `1/w` all the way to one.
-/

@[expose] public section

open Set

namespace Real

/-- Entropy cost of the limiting pure binary alternative. -/
noncomputable def tiltEdge (t w : ℝ) := log (w + (exp (2 * t) - 1)) - 2 * t

/-- Exponential scale of the first correction at the endpoint. -/
noncomputable def tiltGapScale (t w : ℝ) :=
  exp (-(2 * t + w ^ 2 / (w + (exp (2 * t) - 1))))

variable {t w z q : ℝ}

theorem tiltGapScale_pos (t w : ℝ) : 0 < tiltGapScale t w := exp_pos _

/-- The pure-state cost isolates the shift of the logarithmic divergence. -/
theorem tiltEdge_eq_log (t : ℝ) (hw : 1 ≤ w) :
    tiltEdge t w = log (1 + (w - 1) * exp (-(2 * t))) := by
  have hz : 0 < w + (exp (2 * t) - 1) := by linarith only [hw, exp_pos (2 * t)]
  have he : 1 + (w - 1) * exp (-(2 * t)) = (w + (exp (2 * t) - 1)) / exp (2 * t) := by
    rw [exp_neg]
    field_simp
    ring
  rw [tiltEdge, he, log_div hz.ne' (exp_pos _).ne', log_exp]

private theorem edge_upper (ht : 0 ≤ t) (hw : 1 ≤ w) :
    tiltDivergence t (2 - 2 / w) ≤ tiltEdge t w := by
  have hw0 := zero_lt_one.trans_le hw
  obtain ⟨a, ha, he⟩ := exists_tiltDivergence_slope ht
    (show 2 - 2 / w < 2 by exact sub_lt_self _ (by positivity))
  have hp : 1 / w ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hw0).mpr hw⟩
  have hz := binaryPartition_pos (Ioc_subset_Icc_self hp) (2 * t)
  have hl := log_le_log (mul_pos hp.1 (exp_pos (2 * (t + a))))
    (show 1 / w * exp (2 * (t + a)) ≤ binaryPartition (1 / w) (2 * (t + a))
      from le_add_of_nonneg_left (sub_nonneg.mpr hp.2))
  rw [log_mul hp.1.ne' (exp_pos _).ne', log_exp, log_div one_ne_zero hw0.ne', log_one] at hl
  have hb : w + (exp (2 * t) - 1) = w * binaryPartition (1 / w) (2 * t) := by
    unfold binaryPartition
    field_simp
    ring
  rw [he, tiltEdge, hb, log_mul hw0.ne' hz.ne']
  have hu := tiltPenalty_le_tiltCost (Ioc_subset_Icc_self hp) ht ha
  unfold tiltPenalty at hu
  rw [div_eq_mul_one_div 2 w]
  linarith only [hu, hl]

private theorem edge_tangent (ht : 0 ≤ t) (hw : 1 ≤ w)
    (hz : z = w + (exp (2 * t) - 1)) (hq : q ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    log (binaryPartition q v) - log (binaryPartition q (2 * t)) - v + log z ≤
      w ^ 2 / z * (q - 1 / w) + z * exp (-v) := by
  have hw0 := zero_lt_one.trans_le hw
  have hx := sub_nonneg.mpr (one_le_exp_iff.mpr (show 0 ≤ 2 * t by positivity))
  have hz0 : 0 < z := hz ▸ add_pos_of_pos_of_nonneg hw0 hx
  let Z := binaryPartition q (2 * t)
  have hZ : 0 < Z := binaryPartition_pos hq _
  have hd : 1 - q ≤ Z := le_add_of_nonneg_right (mul_nonneg hq.1 (exp_pos _).le)
  have hp := binaryPartition_pos hq v
  have hl := log_le_sub_one_of_pos (div_pos (mul_pos hp hz0) (mul_pos hZ (exp_pos v)))
  rw [log_div (mul_pos hp hz0).ne' (mul_pos hZ (exp_pos v)).ne', log_mul hp.ne' hz0.ne',
    log_mul hZ.ne' (exp_pos v).ne', log_exp] at hl
  have he : binaryPartition q v * z / (Z * exp v) - 1 =
      w ^ 2 / z * (q - 1 / w) - (exp (2 * t) - 1) * (w * q - 1) ^ 2 / (z * Z) +
      ((1 - q) / Z) * (z * exp (-v)) := by
    rw [exp_neg]
    field_simp
    unfold Z binaryPartition
    rw [hz]
    ring
  have hu := mul_le_of_le_one_left (show 0 ≤ z * exp (-v) by positivity)
    ((div_le_one hZ).mpr hd)
  have hn := div_nonneg (mul_nonneg hx (sq_nonneg (w * q - 1))) (mul_pos hz0 hZ).le
  rw [he] at hl
  change log (binaryPartition q v) - log Z - v + log z ≤ _
  linarith only [hl, hu, hn]

/-- **Exponentially accurate endpoint estimate.** At zero field the
upper bound on the gap reduces to `w exp(-w)`. -/
theorem tiltDivergence_endpoint_bounds (ht : 0 ≤ t) (hw : 1 ≤ w) :
    0 ≤ tiltEdge t w - tiltDivergence t (2 - 2 / w) ∧
    tiltEdge t w - tiltDivergence t (2 - 2 / w) ≤
      (w + (exp (2 * t) - 1)) * tiltGapScale t w := by
  refine ⟨sub_nonneg.mpr (edge_upper ht hw), ?_⟩
  have hw0 := zero_lt_one.trans_le hw
  let z := w + (exp (2 * t) - 1)
  have hx := sub_nonneg.mpr (one_le_exp_iff.mpr (show 0 ≤ 2 * t by positivity))
  have hz : 0 < z := add_pos_of_pos_of_nonneg hw0 hx
  let a := w ^ 2 / z / 2
  have ha : 0 < a := by unfold a; positivity
  have h := edge_tangent ht hw (show z = _ from rfl)
    (Ioo_subset_Icc_self (tiltWeight_spec ht ha).1) (2 * (t + a))
  have hb := le_tiltDivergence ht
    (show 2 - 2 / w < 2 by exact sub_lt_self _ (by positivity)) ha.le
  unfold tiltCost tiltPenalty at hb
  change log z - 2 * t - _ ≤ z * exp (-(2 * t + w ^ 2 / z))
  rw [show 2 * t + w ^ 2 / z = 2 * (t + a) by unfold a; ring]
  rw [show w ^ 2 / z = 2 * a by unfold a; ring] at h
  rw [div_eq_mul_one_div 2 w] at hb ⊢
  linarith only [h, hb]

end Real
