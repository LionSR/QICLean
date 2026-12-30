/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.TiltEndpoint
public import QICLean.Entropy.Relative.TiltedLikelihood

/-!
# A matching endpoint correction from a binary trial state

The pure binary upper bound on the information can be lowered by
moving a small, explicitly chosen probability to the other outcome.
The resulting correction has the correct exponential rate and prefactor.
-/

@[expose] public section

open Set

namespace Real

variable {t w p q : ℝ}

/-- Any two interior probabilities give a primal test, with the
reference tilted by `2t`. The input need not be a thermal state. -/
theorem tiltDivergence_le_binary (ht : 0 ≤ t)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    tiltDivergence t (2 * (p - q)) ≤
      binaryRelativeEntropy p q - 2 * t * p + log (binaryPartition q (2 * t)) := by
  have hd : 2 * (p - q) < 2 := by linarith only [hp.2, hq.1]
  obtain ⟨a, ha, he⟩ := exists_tiltDivergence_slope ht hd
  have hu := tiltPenalty_le_tiltCost (Ioo_subset_Icc_self hq) ht ha
  have hl := binaryRelativeEntropy_lower (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hq)
    (fun h ↦ (hq.1.ne' h).elim) (fun h ↦ (hq.2.ne h).elim) (2 * (t + a))
  unfold tiltPenalty at hu
  rw [he]
  linarith only [hl, hu]

private theorem log_partition_bound {z δ : ℝ} (hw : 1 < w)
    (hz : z = w + (exp (2 * t) - 1)) (hq : q ∈ Ioo (0 : ℝ) 1) (he : q = 1 / w - δ) :
    log (binaryPartition q (2 * t)) ≤ log z - log w - δ * (w - w ^ 2 / z) := by
  have hw0 := zero_lt_one.trans hw
  have hz0 : 0 < z := by linarith only [hz, hw, exp_pos (2 * t)]
  have hp := binaryPartition_pos (Ioo_subset_Icc_self hq) (2 * t)
  have h := log_le_sub_one_of_pos (div_pos (mul_pos hw0 hp) hz0)
  have h1 : w * binaryPartition q (2 * t) / z - 1 = -(δ * (w - w ^ 2 / z)) := by
    field_simp
    unfold binaryPartition
    rw [he, hz]
    field_simp
    ring
  rw [log_div (mul_pos hw0 hp).ne' hz0.ne', log_mul hw0.ne' hp.ne', h1] at h
  linarith only [h]

/-- **Lower bound on the improvement over a pure alternative.**
Writing `A=(w-1) exp(-2t-w²/(w+exp(2t)-1))`, the trial uses
`δ=A/(1+wA)` and input probability `1-δ`. -/
theorem tiltDivergence_endpoint_gap (ht : 0 ≤ t) (hw : 1 < w) :
    let A := (w - 1) * tiltGapScale t w
    let δ := A / (1 + w * A)
    δ * (1 - δ - w ^ 2 * A) ≤ tiltEdge t w - tiltDivergence t (2 - 2 / w) := by
  intro A δ
  let z := w + (exp (2 * t) - 1)
  let q := 1 / w - δ
  have hw0 := zero_lt_one.trans hw
  have hw1 := sub_pos.mpr hw
  have hA : 0 < A := mul_pos hw1 (tiltGapScale_pos t w)
  have hl : 0 < 1 + w * A := by positivity
  have hd : 0 < δ := div_pos hA hl
  have he : δ * (1 + w * A) = A := div_mul_cancel₀ A hl.ne'
  have hdA : δ ≤ A := he ▸ le_mul_of_one_le_right hd.le (by
    exact le_add_of_nonneg_right (by positivity : 0 ≤ w * A))
  have hq : q = 1 / (w * (1 + w * A)) := by
    change 1 / w - A / (1 + w * A) = _
    field_simp
    ring
  have hq0 : 0 < q := hq.symm ▸ div_pos zero_lt_one (mul_pos hw0 hl)
  have hq1 : q < 1 := (sub_lt_self (1 / w) hd).trans ((div_lt_one hw0).mpr hw)
  have hp : 1 - δ ∈ Ioo (0 : ℝ) 1 := by
    unfold q at hq0
    exact ⟨by linarith only [hq0, (div_lt_one hw0).mpr hw], sub_lt_self _ hd⟩
  have hb := tiltDivergence_le_binary ht hp ⟨hq0, hq1⟩
  have hx : 2 * (1 - δ - q) = 2 - 2 / w := by unfold q; ring
  rw [hx, binaryRelativeEntropy, sub_sub_cancel, log_div hp.1.ne' hq0.ne',
    log_div hd.ne' (sub_pos.mpr hq1).ne'] at hb
  have h₁ : -log w - w * A ≤ log q := by
    rw [hq, log_div one_ne_zero (mul_pos hw0 hl).ne', log_one, log_mul hw0.ne' hl.ne']
    linarith only [log_le_sub_one_of_pos hl]
  have h₂ : log (w - 1) - log w ≤ log (1 - q) := by
    rw [← log_div hw1.ne' hw0.ne']
    refine log_le_log (div_pos hw1 hw0) ?_
    rw [sub_div, div_self hw0.ne']
    unfold q
    linarith only [hd]
  have h₃ : log δ ≤ log (w - 1) - (2 * t + w ^ 2 / z) := by
    refine (log_le_log hd hdA).trans_eq ?_
    unfold A tiltGapScale
    rw [log_mul hw1.ne' (exp_pos _).ne', log_exp, sub_eq_add_neg (log _)]
  have h₄ := log_partition_bound hw (show z = w + (exp (2 * t) - 1) from rfl)
    ⟨hq0, hq1⟩ (show q = 1 / w - δ from rfl)
  have h₅ : log (1 - δ) ≤ -δ := by linarith only [log_le_sub_one_of_pos hp.1]
  change _ ≤ log z - 2 * t - _
  linarith only [hb, h₄, congrArg (w * ·) he, mul_le_mul_of_nonneg_left h₁ hp.1.le,
    mul_le_mul_of_nonneg_left h₂ hd.le, mul_le_mul_of_nonneg_left h₃ hd.le,
    mul_le_mul_of_nonneg_left h₅ hp.1.le, mul_pos (mul_pos hd hw0) hA]

end Real
