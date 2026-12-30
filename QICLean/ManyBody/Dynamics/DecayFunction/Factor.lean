/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.ManyBody.Dynamics.DecayFunction.Transformations
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable convolution constants under stronger weights

A positive nonincreasing multiplier bounded by one preserves both
constants when it is supermultiplicative in the distance. This applies
to strengthening the rate or the polynomial power of a stretched kernel.
-/

@[expose] public section

open Real

namespace ManyBody

variable {c c₀ p p₀ α : ℝ}

theorem stretchedDecayFunction_le_one (hc : 0 ≤ c) (hp : 0 ≤ p) (d : ℕ∞) :
    stretchedDecayFunction c α p d ≤ 1 := by
  cases d using ENat.recTopCoe with
  | top => simp
  | coe d =>
    exact (stretchedDecayFunction_le_inv_rpow hc d).trans
      (div_le_self zero_le_one (one_le_rpow (by simp) hp))

/-- Concatenating two paths cannot decrease this multiplier below the product. -/
theorem stretchedDecayFunction_supermul (hc : 0 ≤ c) (hα : 0 < α) (hα' : α ≤ 1)
    (hp : 0 ≤ p) (d e : ℕ∞) :
    stretchedDecayFunction c α p d * stretchedDecayFunction c α p e ≤
      stretchedDecayFunction c α p (d + e) := by
  cases d using ENat.recTopCoe with
  | top => simp
  | coe d =>
  cases e using ENat.recTopCoe with
  | top => simp
  | coe e =>
  rw [← Nat.cast_add, stretchedDecayFunction_natCast, stretchedDecayFunction_natCast,
    stretchedDecayFunction_natCast, Nat.cast_add, div_mul_div_comm]
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · rw [← exp_add, ← neg_add, ← mul_add, exp_le_exp]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (rpow_add_le_add_rpow (by positivity) (by positivity) hα.le hα') hc)
  · rw [← mul_rpow (by positivity) (by positivity)]
    apply rpow_le_rpow (by positivity) _ hp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg e)]

/-- Raising both decay parameters factors off an extra radial weight. -/
theorem stretchedDecayFunction_factor (c c₀ α p p₀ : ℝ) (d : ℕ∞) :
    stretchedDecayFunction c α p d =
      stretchedDecayFunction c₀ α p₀ d * stretchedDecayFunction (c - c₀) α (p - p₀) d := by
  cases d using ENat.recTopCoe with
  | top => simp
  | coe d =>
    simp only [stretchedDecayFunction_natCast, div_mul_div_comm, ← exp_add,
      ← rpow_add (by positivity : 0 < (d : ℝ) + 1), add_sub_cancel]
    ring_nf

/-- Both decay parameters may be increased without any change in constants. -/
theorem IsDecayFunction.stretched_mono {V : Type*} [Fintype V] {G : SimpleGraph V}
    {N C : ℝ} (h : IsDecayFunction G (stretchedDecayFunction c₀ α p₀) N C)
    (hα : 0 < α) (hα' : α ≤ 1) (hc : c₀ ≤ c) (hp : p₀ ≤ p) :
    IsDecayFunction G (stretchedDecayFunction c α p) N C := by
  rw [funext (fun d ↦ (stretchedDecayFunction_factor c c₀ α p p₀ d).trans (mul_comm _ _))]
  exact h.mul_weight (stretchedDecayFunction_nonneg _ _ _)
    (stretchedDecayFunction_le_one (sub_nonneg.mpr hc) (sub_nonneg.mpr hp))
    (antitone_stretchedDecayFunction (sub_nonneg.mpr hc) hα.le _ (sub_nonneg.mpr hp))
    (stretchedDecayFunction_supermul (sub_nonneg.mpr hc) hα hα' (sub_nonneg.mpr hp))

end ManyBody
