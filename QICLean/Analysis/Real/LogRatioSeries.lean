/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.OddMoments
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Odd moments and the logarithm of a ratio

The variable `z=(1-p)/(1+p)` turns the expansion for `-log p`
into a series of even moments after the leading `2z` is removed.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Real

/-- The normalized difference of one and the transmission probability. -/
noncomputable def logCoordinate (p : ℝ) : ℝ := (1 - p) / (1 + p)

/-- The closed interval is mapped into itself. -/
theorem logCoordinate_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    logCoordinate p ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : 0 < 1 + p := by linarith [hp.1]
  exact ⟨div_nonneg (sub_nonneg.mpr hp.2) hd.le, (div_le_iff₀ hd).mpr (by linarith [hp.1])⟩

/-- Interior probabilities give a strict interior argument. -/
theorem logCoordinate_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    logCoordinate p ∈ Set.Ioo (0 : ℝ) 1 := by
  have hd : 0 < 1 + p := by linarith [hp.1]
  exact ⟨div_pos (sub_pos.mpr hp.2) hd, (div_lt_iff₀ hd).mpr (by linarith [hp.1])⟩

/-- The change of variables is an involution. -/
theorem logCoordinate_involutive {p : ℝ} (hp : 0 ≤ p) : logCoordinate (logCoordinate p) = p := by
  unfold logCoordinate
  have hn : 1 + p ≠ 0 := by positivity
  have hm : 1 + (1 - p) / (1 + p) ≠ 0 := by
    intro h
    field_simp at h
    linarith
  field_simp
  ring

/-- The moment expansion of the log ratio on the open unit interval. -/
theorem log_ratio_eq_oddMoment {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    -log (logCoordinate z) = 2 * z * momentSeries oddMoment (z ^ 2) := by
  have hm := hasSum_log_sub_log_of_abs_lt_one
    (show |z| < 1 by rw [abs_of_pos hz.1]; exact hz.2)
  rw [logCoordinate, log_div (sub_pos.mpr hz.2).ne' (by linarith [hz.1]),
    neg_sub, ← hm.tsum_eq, momentSeries, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [oddMoment, pow_add, pow_mul]; ring

/-- The convergent reciprocal expansion in probability coordinates. -/
theorem inv_neg_log_eq_oddMoment {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (-log p)⁻¹ = (momentSeries oddMoment (logCoordinate p ^ 2))⁻¹ /
      (2 * logCoordinate p) := by
  have h := log_ratio_eq_oddMoment (logCoordinate_mem_Ioo hp)
  rw [logCoordinate_involutive hp.1.le] at h
  rw [h, mul_inv, div_eq_mul_inv, mul_comm]

end Real
