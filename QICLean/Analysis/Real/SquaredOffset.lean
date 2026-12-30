/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding at the square-root scale

Bounded changes of a real sequence preserve finite limits of its
square divided by the index. No convergence of the rounding errors
or of the signs is needed.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

variable {u v : ℕ → ℝ} {d C : ℝ}

theorem tendsto_div_of_sq_div
    (h : Tendsto (fun k : ℕ ↦ u k ^ 2 / k) atTop (𝓝 d)) :
    Tendsto (fun k : ℕ ↦ u k / k) atTop (𝓝 0) := by
  have hs := (h.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt
  rw [sqrt_zero] at hs
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq, sub_zero]
  refine hs.congr fun k ↦ ?_
  rw [← div_mul_eq_div_div, ← sq, ← div_pow, sqrt_sq_eq_abs]

/-- A bounded displacement preserves the squared scaling limit. -/
theorem tendsto_sq_div_of_offset
    (h : Tendsto (fun k : ℕ ↦ u k ^ 2 / k) atTop (𝓝 d))
    (hc : ∀ᶠ k in atTop, |v k - u k| ≤ C) :
    Tendsto (fun k : ℕ ↦ v k ^ 2 / k) atTop (𝓝 d) := by
  have hu := tendsto_div_of_sq_div h
  have hz : Tendsto (fun k : ℕ ↦ C / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun k : ℕ ↦ (v k - u k) / k) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hz
    filter_upwards [hc] with k hk
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right hk (Nat.cast_nonneg _)
  have ht := (hh.add (hu.const_mul 2)).abs.const_mul C
  simp only [mul_zero, add_zero, abs_zero] at ht
  have hd : Tendsto (fun k : ℕ ↦ v k ^ 2 / k - u k ^ 2 / k) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ht
    filter_upwards [hc] with k hk
    have he : v k ^ 2 / k - u k ^ 2 / k =
        (v k - u k) * ((v k - u k) / k + 2 * (u k / k)) := by ring
    rw [he, abs_mul]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  simpa only [sub_add_cancel, zero_add] using! hd.add h

end Real
