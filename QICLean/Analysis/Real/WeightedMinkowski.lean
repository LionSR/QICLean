/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.FinitePower

/-!
# Minkowski with weights and natural powers

For field profiles the moment is a finite sum with nonnegative
weights. Absorbing their roots into the entries includes zero
weights without division.
-/

@[expose] public section

open Finset

namespace Real

variable {ι : Type*} {w f g : ι → ℝ} {k : ℕ}

/-- Weighted Minkowski for nonnegative entries and integer order. -/
theorem weighted_minkowski (s : Finset ι) (hw : ∀ i, 0 ≤ w i) (hk : 0 < k)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ s, w i * (f i + g i) ^ k) ^ (k : ℝ)⁻¹ ≤
      (∑ i ∈ s, w i * f i ^ k) ^ (k : ℝ)⁻¹ + (∑ i ∈ s, w i * g i ^ k) ^ (k : ℝ)⁻¹ := by
  let a (i) := w i ^ (k : ℝ)⁻¹
  have ha (i) : 0 ≤ a i := rpow_nonneg (hw i) _
  have he (i) : a i ^ k = w i := rpow_inv_natCast_pow (hw i) hk.ne'
  have h := Lp_add_le_of_nonneg s (p := k) (f := fun i ↦ a i * f i)
    (g := fun i ↦ a i * g i) (by exact_mod_cast hk) (fun i _ ↦ mul_nonneg (ha i) (hf i))
    (fun i _ ↦ mul_nonneg (ha i) (hg i))
  simpa only [rpow_natCast, ← mul_add, mul_pow, he, one_div] using h

end Real
