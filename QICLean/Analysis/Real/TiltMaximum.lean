/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.TiltStability
public import QICLean.Analysis.Real.SpechtDual

/-!
# Exact dual cost with an applied field

The optimal reference probability solves one quadratic equation.
Rationalizing the smaller numerator keeps the formula regular as
the field tends to zero. A tangent of the logarithm at the optimum
gives a global certificate with an explicit remainder.
-/

@[expose] public section

open Set

namespace Real

/-- Positive solution of `(1+xq)(1+yq) = m` for `m > 1`,
`x ≥ 0` and `y > 0`, including the linear case. -/
noncomputable def partitionRoot (x y m : ℝ) :=
  2 * (m - 1) / (x + y + √((x - y) ^ 2 + 4 * x * y * m))

/-- The positive root is a probability for a target between the endpoint values. -/
theorem partitionRoot_spec {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hm : 1 < m) (hu : m < (1 + x) * (1 + y)) :
    let q := partitionRoot x y m
    q ∈ Ioo (0 : ℝ) 1 ∧ (1 + q * x) * (1 + q * y) = m := by
  have hm' := sub_pos.mpr hm
  have hsq : 0 ≤ (x - y) ^ 2 + 4 * x * y * m := by have := zero_lt_one.trans hm; positivity
  have h : 0 < partitionRoot x y m := by unfold partitionRoot; positivity
  have he : (1 + partitionRoot x y m * x) * (1 + partitionRoot x y m * y) = m := by
    unfold partitionRoot
    have hs := sq_sqrt hsq
    have hz := sqrt_nonneg ((x - y) ^ 2 + 4 * x * y * m)
    generalize √((x - y) ^ 2 + 4 * x * y * m) = z at hs hz ⊢
    field_simp
    linear_combination (1 - m) * hs
  refine ⟨⟨h, ?_⟩, he⟩
  by_contra! hh
  refine hu.not_ge (he ▸ mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact add_le_add le_rfl (le_mul_of_one_le_left hx hh)
  · exact add_le_add le_rfl (le_mul_of_one_le_left hy.le hh)

/-- Probability maximizing the centered log moment at slope `a > 0`
when the initial field is `t ≥ 0`. -/
noncomputable def tiltWeight (t a : ℝ) :=
  partitionRoot (exp (2 * t) - 1) (exp (2 * (t + a)) - 1)
    (exp (2 * t) * expSecant (2 * a))

/-- Sharp affine penalty in the discounted entropy triangle. -/
noncomputable def tiltCost (t a : ℝ) := tiltPenalty (tiltWeight t a) t a

variable {t a p : ℝ}

@[simp]
theorem tiltCost_zero (t : ℝ) : tiltCost t 0 = 0 := tiltPenalty_zero _ _

/-- At the optimum the two normalizers multiply to the secant of
the exponential over the interval of the tilt. -/
theorem tiltWeight_spec (ht : 0 ≤ t) (ha : 0 < a) :
    tiltWeight t a ∈ Ioo (0 : ℝ) 1 ∧
    binaryPartition (tiltWeight t a) (2 * t) *
      binaryPartition (tiltWeight t a) (2 * (t + a)) = exp (2 * t) * expSecant (2 * a) := by
  have hx := one_le_exp_iff.mpr (show 0 ≤ 2 * t by positivity)
  have hy := one_lt_exp_iff.mpr (show 0 < 2 * (t + a) by positivity)
  obtain ⟨hm, hu⟩ := expSecant_strict (show 0 < 2 * a by positivity)
  have h := partitionRoot_spec (sub_nonneg.mpr hx) (sub_pos.mpr hy)
    (hm.trans_le (le_mul_of_one_le_left (zero_lt_one.trans hm).le hx)) (by
      rw [add_sub_cancel, add_sub_cancel]
      exact mul_lt_mul_of_pos_left
        (hu.trans_le (exp_le_exp.mpr (by linarith))) (exp_pos _))
  dsimp only at h
  refine ⟨h.1, ?_⟩
  rw [← h.2]
  unfold binaryPartition tiltWeight
  ring

private theorem tangent {q u v : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    log (binaryPartition p v) - log (binaryPartition p u) -
        (log (binaryPartition q v) - log (binaryPartition q u)) ≤
      (p - q) * (exp v - exp u) / (binaryPartition p u * binaryPartition q v) := by
  have hu := binaryPartition_pos hp u
  have hv := binaryPartition_pos hp v
  have hw := binaryPartition_pos hq u
  have hx := binaryPartition_pos hq v
  have h := log_le_sub_one_of_pos
    (div_pos (mul_pos hv hw) (mul_pos hu hx))
  rw [log_div (mul_pos hv hw).ne' (mul_pos hu hx).ne', log_mul hv.ne' hw.ne',
    log_mul hu.ne' hx.ne'] at h
  have he : binaryPartition p v * binaryPartition q u /
      (binaryPartition p u * binaryPartition q v) - 1 =
      (p - q) * (exp v - exp u) / (binaryPartition p u * binaryPartition q v) := by
    field_simp
    unfold binaryPartition
    ring
  rw [he] at h
  linarith only [h]

/-- **Global optimality certificate.** At nonzero field even the
tangent argument gives a strictly positive loss away from the optimizer. -/
theorem tiltPenalty_add_le_tiltCost (hp : p ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (ha : 0 < a) :
    tiltPenalty p t a + 2 * a * (p - tiltWeight t a) ^ 2 * (exp (2 * t) - 1) /
      binaryPartition p (2 * t) ≤ tiltCost t a := by
  let q := tiltWeight t a
  obtain ⟨hq, he⟩ := tiltWeight_spec ht ha
  have hq' : q ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hq
  have hu := binaryPartition_pos hp (2 * t)
  have hv := binaryPartition_pos hq' (2 * (t + a))
  have he' : exp (2 * (t + a)) - exp (2 * t) =
      2 * a * (binaryPartition q (2 * t) * binaryPartition q (2 * (t + a))) := by
    rw [show q = tiltWeight t a by rfl, he, expSecant, ite_eq_right (by positivity),
      mul_add, exp_add]
    field_simp
  have hs : (p - q) * (exp (2 * (t + a)) - exp (2 * t)) /
      (binaryPartition p (2 * t) * binaryPartition q (2 * (t + a))) =
      2 * (p - q) * a - 2 * a * (p - q) ^ 2 * (exp (2 * t) - 1) /
        binaryPartition p (2 * t) := by
    rw [he']
    field_simp
    unfold binaryPartition
    ring
  have hb := tangent (u := 2 * t) (v := 2 * (t + a)) hp hq'
  rw [hs] at hb
  unfold tiltCost tiltPenalty
  unfold q at hb
  linarith only [hb]

/-- The exact entropy triangle penalty dominates every binary prior. -/
theorem tiltPenalty_le_tiltCost (hp : p ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    tiltPenalty p t a ≤ tiltCost t a := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  refine le_trans (le_add_of_nonneg_right ?_) (tiltPenalty_add_le_tiltCost hp ht ha)
  have := binaryPartition_pos hp (2 * t)
  have := sub_nonneg.mpr (one_le_exp_iff.mpr (show 0 ≤ 2 * t by positivity))
  positivity

/-- The sharp penalty still admits the elementary quadratic upper bound. -/
theorem tiltCost_le_quadratic (ht : 0 ≤ t) (ha : 0 ≤ a) :
    tiltCost t a ≤ 2 * tanh (t / 2) * a + a ^ 2 / (2 * cosh (t / 2) ^ 2) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  exact tiltPenalty_le_quadratic (Ioo_subset_Icc_self (tiltWeight_spec ht ha).1) ht ha.le

/-- At zero field the maximizing cost is the logarithm of Specht's ratio. -/
theorem tiltCost_zero_field (ha : 0 ≤ a) : tiltCost 0 a = logSpecht (2 * a) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  apply le_antisymm
  · simpa only [tiltCost, zero_div, tanh_zero, mul_zero, zero_mul, zero_add] using
      tiltPenalty_le_logSpecht (Ioo_subset_Icc_self (tiltWeight_spec le_rfl ha).1) le_rfl ha.le
  have hw : 0 < 2 * a := by positivity
  rw [← log_binaryPartition_spechtWeight hw]
  refine le_trans ?_ (tiltPenalty_le_tiltCost (Ioo_subset_Icc_self (spechtWeight_spec hw).1)
    le_rfl ha.le)
  have h : binaryPartition (spechtWeight (2 * a)) 0 = 1 := by simp [binaryPartition]
  rw [tiltPenalty, zero_add, mul_zero, h, log_one]
  exact le_of_eq (by ring)

end Real
