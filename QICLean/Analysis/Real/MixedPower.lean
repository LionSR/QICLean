/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.WeightedMinkowski

/-!
# Hölder for a finite number of weighted factors

At order k it suffices to know a bound on the weighted kth
power of each of k factors. This normalization works without
assuming strict positivity or total mass one.
-/

@[expose] public section

open Finset

namespace Real

variable {ι α : Type*} {s : Finset α} {w : ι → ℝ} {k : ℕ}

/-- Arithmetic-geometric mean in a form using natural powers. -/
theorem card_mul_prod_le_sum_pow (hs : s.card = k) (hk : 0 < k)
    {f : α → ℝ} (hf : ∀ j ∈ s, 0 ≤ f j) :
    (k : ℝ) * ∏ j ∈ s, f j ≤ ∑ j ∈ s, f j ^ k := by
  have ht : (0 : ℝ) < k := by exact_mod_cast hk
  have hh := geom_mean_le_arith_mean_weighted s (fun _ ↦ (k : ℝ)⁻¹) (fun j ↦ f j ^ k)
    (fun _ _ ↦ by positivity) (by rw [sum_const, hs, nsmul_eq_mul, mul_inv_cancel₀ ht.ne'])
    (fun j hj ↦ pow_nonneg (hf j hj) _)
  rw [prod_congr rfl (g := f) (fun j hj ↦ pow_rpow_inv_natCast (hf j hj) hk.ne'),
    ← mul_sum] at hh
  exact (mul_le_mul_of_nonneg_left hh ht.le).trans_eq (mul_inv_cancel_left₀ ht.ne' _)

/-- Weighted Hölder with k directions, where each bound may be an
overestimate. Includes vanishing columns and zero-weight rows. -/
theorem weighted_holder_power (I : Finset ι) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hs : s.card = k) (hk : 0 < k) {f : ι → α → ℝ} {b : α → ℝ}
    (hf : ∀ i ∈ I, ∀ j ∈ s, 0 ≤ f i j) (hb : ∀ j ∈ s, 0 ≤ b j)
    (h : ∀ j ∈ s, ∑ i ∈ I, w i * (f i j) ^ k ≤ b j ^ k) :
    ∑ i ∈ I, w i * ∏ j ∈ s, f i j ≤ ∏ j ∈ s, b j := by
  by_cases he : ∃ j ∈ s, b j = 0
  · obtain ⟨j, hj, he⟩ := he
    have hu := h j hj
    rw [he, zero_pow hk.ne'] at hu
    rw [prod_eq_zero hj he]
    refine sum_nonpos fun i hi ↦ ?_
    have hl (i) (hi : i ∈ I) := mul_nonneg (hw i hi) (pow_nonneg (hf i hi j hj) k)
    rcases mul_eq_zero.mp (le_antisymm ((single_le_sum hl hi).trans hu) (hl i hi)) with hw | hz
    · rw [hw, zero_mul]
    rw [prod_eq_zero hj ((pow_eq_zero_iff hk.ne').mp hz), mul_zero]
  have hp (j) (hj : j ∈ s) : 0 < b j :=
    (hb j hj).lt_of_ne (fun h ↦ he ⟨j, hj, h.symm⟩)
  let g (i) (j) := f i j / b j
  have hu (j) (hj : j ∈ s) : ∑ i ∈ I, w i * (g i j) ^ k ≤ 1 := by
    simp only [g, div_pow, ← mul_div_assoc, ← sum_div]
    exact (div_le_one (pow_pos (hp j hj) k)).mpr (h j hj)
  have ht : (0 : ℝ) < k := by exact_mod_cast hk
  refine (div_le_one (prod_pos hp)).mp ?_
  rw [sum_div]
  simp only [mul_div_assoc, ← prod_div_distrib]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_sum, mul_one]
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ s, w i * (g i j) ^ k := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [mul_left_comm, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (card_mul_prod_le_sum_pow hs hk
        (fun j hj ↦ div_nonneg (hf i hi j hj) (hb j hj))) (hw i hi)
    _ ≤ _ := by
      rw [sum_comm]
      exact (sum_le_sum hu).trans_eq (by simp [hs])

end Real
