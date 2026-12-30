/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# A vector-valued Grüss inequality

A weighted, centered vector profile can be paired with arbitrary real
responses in intervals. Only the diameter of its range enters, with the
sharp half-diameter constant even in high-dimensional normed spaces.
-/

@[expose] public section

namespace Finset

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Finset ι} {r a : ι → ℝ} {f : ι → E} {D : ℝ}

private theorem sum_differences (s : Finset ι) (u v : ι → ℝ) (f : ι → E) :
    ∑ i ∈ s, ∑ j ∈ s, (u i * v j) • (f i - f j) =
      (∑ j ∈ s, v j) • (∑ i ∈ s, u i • f i) -
      (∑ i ∈ s, u i) • (∑ j ∈ s, v j • f j) := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_smul]
    exact sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
  rw [sum_smul]
  exact sum_congr rfl fun i _ ↦ by simp only [smul_sum, smul_smul]

/-- **Vector Grüss inequality.** The weights are allowed to vanish,
including the case of an empty sum. -/
theorem norm_sum_smul_le_half_diameter (hr : ∀ i ∈ s, |a i| ≤ r i)
    (hc : ∑ i ∈ s, r i • f i = 0) (hD : 0 ≤ D)
    (hd : ∀ i ∈ s, ∀ j ∈ s, ‖f i - f j‖ ≤ D) :
    ‖∑ i ∈ s, a i • f i‖ ≤ (∑ i ∈ s, r i) * (D / 2) := by
  have hr₀ (i) (hi : i ∈ s) := (abs_nonneg _).trans (hr i hi)
  rcases (sum_nonneg hr₀).eq_or_lt with hz | hpos
  · rw [← hz, zero_mul]
    have ha (i) (hi : i ∈ s) : a i = 0 :=
      abs_nonpos_iff.mp ((hr i hi).trans_eq ((sum_eq_zero_iff_of_nonneg hr₀).mp hz.symm i hi))
    rw [sum_eq_zero fun i hi ↦ by rw [ha i hi, zero_smul], norm_zero]
  let u (i : ι) := r i + a i
  let v (i : ι) := r i - a i
  have hp (i) (hi : i ∈ s) : 0 ≤ u i := by
    unfold u; linarith [(abs_le.mp (hr i hi)).1]
  have hm (i) (hi : i ∈ s) : 0 ≤ v i := sub_nonneg.mpr (abs_le.mp (hr i hi)).2
  have he : ∑ i ∈ s, ∑ j ∈ s, (u i * v j) • (f i - f j) =
      (2 * ∑ i ∈ s, r i) • ∑ i ∈ s, a i • f i := by
    rw [sum_differences]
    simp only [u, v, add_smul, sub_smul, sum_add_distrib, sum_sub_distrib, hc]
    module
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * ∑ i ∈ s, r i)
  rw [← abs_of_pos (by positivity : 0 < 2 * ∑ i ∈ s, r i), ← Real.norm_eq_abs,
    ← norm_smul, ← he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, u i * v j * D := by
      refine sum_le_sum fun i hi ↦ (norm_sum_le _ _).trans (sum_le_sum fun j hj ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp i hi) (hm j hj))]
      exact mul_le_mul_of_nonneg_left (hd i hi j hj) (mul_nonneg (hp i hi) (hm j hj))
    _ = (∑ i ∈ s, u i) * (∑ i ∈ s, v i) * D := by
      simp only [sum_mul, mul_sum]
      exact sum_comm
    _ ≤ _ := by
      simp only [u, v, sum_add_distrib, sum_sub_distrib, Real.norm_eq_abs,
        abs_of_pos (show 0 < 2 * ∑ i ∈ s, r i by positivity)]
      linarith only [mul_nonneg (sq_nonneg (∑ i ∈ s, a i)) hD]

end Finset
