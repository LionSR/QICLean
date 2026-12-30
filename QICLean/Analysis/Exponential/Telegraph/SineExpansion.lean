/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.Telegraph.SinePolynomial
public import QICLean.Analysis.Exponential.Telegraph.Reweight
import Mathlib.Algebra.Order.Chebyshev

/-!
# Concentration by a positive low-frequency band

If a time window has nonnegative cosine moments at the pair frequencies,
the squared sine polynomial has controlled mean. Its tilted cosine moment
is at least the path eigenvalue, uniformly in the width of the window.
-/

@[expose] public section

open Real Finset

namespace Telegraph

namespace Sine

variable {n i j : ℕ} {T a ε γ v ω : ℝ} {μ : Window T}

/-- Nonnegative cosine moments on the sums and differences that occur
in the polynomial and its two boundary terms. -/
def PositiveBand (μ : Window T) (n : ℕ) (a : ℝ) : Prop :=
  ∀ i ∈ range n, ∀ j ≤ n + 1,
    0 ≤ μ.avg (fun t ↦ cos ((freq n a (i + 1) - freq n a j) * t)) ∧
    0 ≤ μ.avg (fun t ↦ cos ((freq n a (i + 1) + freq n a j) * t))

theorem poly_mul_avg (μ : Window T) (n : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    μ.avg (fun t ↦ poly n a t * f t) =
      ∑ i ∈ range n, coeff n (i + 1) *
        μ.avg (fun t ↦ cos (freq n a (i + 1) * t) * f t) := by
  simp only [poly, sum_mul, mul_assoc]
  rw [μ.avg_sum (range n) (fun i t ↦ coeff n (i + 1) *
    (cos (freq n a (i + 1) * t) * f t))]
  simp only [μ.avg_mul]

namespace PositiveBand

variable (h : PositiveBand μ n a)
include h

private theorem pair (hi : i ∈ range n) (hj : j ≤ n + 1) :
    0 ≤ μ.avg (fun t ↦ cos (freq n a (i + 1) * t) * cos (freq n a j * t)) ∧
    (j = i + 1 → 1 / 2 ≤
      μ.avg (fun t ↦ cos (freq n a (i + 1) * t) * cos (freq n a j * t))) := by
  have he (x y t : ℝ) : 2 * (cos (x * t) * cos (y * t)) =
      cos ((x - y) * t) + cos ((x + y) * t) := by
    rw [← mul_assoc, two_mul_cos_mul_cos, sub_mul, add_mul]
  have ht := μ.avg_mul 2 (fun t ↦ cos (freq n a (i + 1) * t) * cos (freq n a j * t))
  simp only [he, Window.avg_add] at ht
  obtain ⟨hu, hv⟩ := h i hi j hj
  refine ⟨by linarith, fun hj' ↦ ?_⟩
  subst j
  simp only [sub_self, zero_mul, cos_zero, Window.avg_const] at ht
  linarith

private theorem boundary (hj : j ≤ n + 1) :
    0 ≤ μ.avg (fun t ↦ poly n a t * cos (freq n a j * t)) := by
  rw [poly_mul_avg μ n a (fun t ↦ cos (freq n a j * t))]
  exact sum_nonneg fun i hi ↦ mul_nonneg (coeff_pos hi).le (h.pair hi hj).1

/-- The diagonal cosine products suffice to lower bound the mass. -/
theorem mass :
    (∑ i ∈ range n, coeff n (i + 1)) ^ 2 ≤
      2 * n * μ.avg (fun t ↦ poly n a t ^ 2) := by
  have he : ∑ i ∈ range n, coeff n (i + 1) ^ 2 ≤
      2 * μ.avg (fun t ↦ poly n a t ^ 2) := by
    simp only [sq]
    rw [poly_mul_avg, Finset.mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    have hj : i + 1 ≤ n + 1 := Nat.add_le_add_right (mem_range.mp hi).le 1
    have hsym (t : ℝ) := mul_comm (cos (freq n a (i + 1) * t)) (poly n a t)
    simp only [hsym]
    rw [poly_mul_avg μ n a (fun t ↦ cos (freq n a (i + 1) * t))]
    have ht := (h.pair hi hj).2 rfl
    have hl := single_le_sum (f := fun j ↦ coeff n (j + 1) *
      μ.avg (fun t ↦ cos (freq n a (j + 1) * t) * cos (freq n a (i + 1) * t)))
      (fun j hm ↦ mul_nonneg (coeff_pos hm).le (h.pair hm hj).1) hi
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (coeff_pos hi).le
    linarith only [hl, mul_le_mul_of_nonneg_left ht (coeff_pos hi).le]
  refine (sq_sum_le_card_mul_sum_sq (s := range n) (f := fun i ↦ coeff n (i + 1))).trans ?_
  rw [card_range, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

theorem mass_pos (hn : 0 < n) : 0 < μ.avg (fun t ↦ poly n a t ^ 2) := by
  have hc := sum_pos (fun i hi ↦ coeff_pos (n := n) (i := i) hi) (nonempty_range_iff.mpr hn.ne')
  exact pos_of_mul_pos_right ((sq_pos_of_pos hc).trans_le h.mass) (by positivity)

/-- **The cosine concentration estimate.** -/
theorem cos_tilt (hn : 0 < n) :
    cos (angle n) ≤
      (μ.tilt (fun t ↦ poly n a t ^ 2) (fun _ ↦ sq_nonneg _) (h.mass_pos hn)).avg
        (fun t ↦ cos (a * t)) := by
  have ht := h.boundary (Nat.le_refl (n + 1))
  have hs := h.boundary (Nat.zero_le (n + 1))
  have hc : 0 < coeff n n := by
    simpa [Nat.sub_add_cancel hn] using
      coeff_pos (show n - 1 ∈ range n from mem_range.mpr (by omega))
  have he (t : ℝ) :
      2 * (poly n a t ^ 2 * cos (a * t) - cos (angle n) * poly n a t ^ 2) =
      coeff n n * (poly n a t * cos (freq n a (n + 1) * t)) +
      coeff n 1 * (poly n a t * cos (freq n a 0 * t)) := by
    linear_combination poly n a t * boundary_identity n a t
  have hi := congrArg μ.avg (funext he)
  rw [Window.avg_mul, Window.avg_sub, Window.avg_mul, Window.avg_add,
    Window.avg_mul, Window.avg_mul] at hi
  rw [Window.avg_tilt, le_div_iff₀ (h.mass_pos hn)]
  have hc' := coeff_pos (show 0 ∈ range n from mem_range.mpr hn)
  linarith only [hi, mul_nonneg hc.le ht, mul_nonneg hc'.le hs]

end PositiveBand

end Sine

end Telegraph
