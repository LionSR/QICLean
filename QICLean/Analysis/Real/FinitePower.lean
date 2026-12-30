/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.MeanInequalities

/-!
# Power of a finite sum with a cardinality loss

The exact exponent of the number of summands is one less than
the positive integral order.
-/

@[expose] public section

open Finset

namespace Real

variable {ι : Type*}

/-- Distribute a positive integral power over a sum. Equality holds for
a constant list of nonnegative terms. -/
theorem abs_sum_pow_le_card (I : Finset ι) (f : ι → ℝ) {k : ℕ} (hk : 0 < k) :
    |∑ i ∈ I, f i| ^ k ≤ (I.card : ℝ) ^ (k - 1) * ∑ i ∈ I, |f i| ^ k := by
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) k).trans ?_
  have h := rpow_sum_le_const_mul_sum_rpow I f (p := k) (by exact_mod_cast hk)
  rw [show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk, Nat.cast_one]] at h
  simpa only [rpow_natCast] using h

end Real
