/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CentralBinomialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Sums of odd powers of the sine over equidistant points

The average of `|sin πx|ⁿ` over `N` equidistant points of a period exceeds its integral `wₙ` by at
most `nπ/N`, and `w_{2i+1} = 2/(π(2i+1)qᵢ)` with `qᵢ = C(2i, i)/4ⁱ`.

## Main results

* `Real.sum_abs_sin_pow_le`, `Real.sinePowerMean_odd`
-/

@[expose] public section

namespace Real

/-- The mean `∫₀¹ |sin πx|ⁿ dx`. -/
noncomputable def sinePowerMean (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, |sin (π * x)| ^ n

theorem sinePowerMean_nonneg (n : ℕ) : 0 ≤ sinePowerMean n :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity

/-- `w_{2i+1} = 2/(π(2i+1)qᵢ)`. -/
theorem sinePowerMean_odd (i : ℕ) :
    sinePowerMean (2 * i + 1) = 2 / (π * ((2 * i + 1) * centralProb i)) := by
  have h1 : sinePowerMean (2 * i + 1) = ∫ x in (0 : ℝ)..1, sin (π * x) ^ (2 * i + 1) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have : 0 ≤ sin (π * x) := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx.1)
      (mul_le_of_le_one_right pi_pos.le hx.2)
    simp only [abs_of_nonneg this]
  rw [h1, intervalIntegral.integral_comp_mul_left (fun x ↦ sin x ^ (2 * i + 1)) pi_ne_zero,
    mul_zero, mul_one, integral_sin_pow_odd, smul_eq_mul]
  have h2 : (∏ j ∈ Finset.range i, (2 * (j : ℝ) + 2) / (2 * j + 3)) *
      ((2 * i + 1) * centralProb i) = 1 := by
    clear h1
    induction i with
    | zero => simp [centralProb_zero]
    | succ i ih =>
      have hq := centralProb_succ i
      rw [Finset.prod_range_succ]
      generalize ∏ j ∈ Finset.range i, (2 * (j : ℝ) + 2) / (2 * j + 3) = P at ih ⊢
      push_cast
      field_simp
      linear_combination (2 * (i : ℝ) + 3) * (2 * P * hq + ih)
  have hq := centralProb_pos i
  have := pi_pos
  rw [eq_div_iff (by positivity)]
  calc _ = 2 * ((∏ j ∈ Finset.range i, (2 * (j : ℝ) + 2) / (2 * j + 3)) *
        ((2 * i + 1) * centralProb i)) * (π⁻¹ * π) := by ring
    _ = 2 := by rw [h2, inv_mul_cancel₀ pi_ne_zero]; ring

private theorem abs_sin_pow_sub_le (n : ℕ) (x y : ℝ) :
    |sin (π * x)| ^ n - |sin (π * y)| ^ n ≤ n * π * |x - y| := by
  have h1 : |(|sin (π * x)| - |sin (π * y)|)| ≤ π * |x - y| := by
    refine (abs_abs_sub_abs_le _ _).trans ((abs_sin_sub_sin_le _ _).trans (le_of_eq ?_))
    rw [← mul_sub, abs_mul, abs_of_pos pi_pos]
  have h2 : max |(|sin (π * x)|)| |(|sin (π * y)|)| ^ (n - 1) ≤ 1 := by
    simp only [abs_abs]
    exact pow_le_one₀ (le_max_of_le_left (abs_nonneg _))
      (max_le (abs_sin_le_one _) (abs_sin_le_one _))
  calc _ ≤ |(|sin (π * x)| ^ n - |sin (π * y)| ^ n)| := le_abs_self _
    _ ≤ _ := abs_pow_sub_pow_le _ _ n
    _ ≤ π * |x - y| * n * 1 := by gcongr
    _ = _ := by ring

/-- The sum of `|sin πx|ⁿ` over `N` equidistant points of a period is at most `N wₙ + nπ`. -/
theorem sum_abs_sin_pow_le (n N : ℕ) (θ : ℝ) :
    ∑ j ∈ Finset.range N, |sin (π * (θ + j / N))| ^ n ≤ N * sinePowerMean n + n * π := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := pi_pos
    rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_add]
    positivity
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set g : ℝ → ℝ := fun x ↦ |sin (π * x)| ^ n with hg
  have hcont : Continuous g := by fun_prop
  have hper : Function.Periodic g 1 := fun x ↦ by
    simp only [hg, mul_add, mul_one, sin_add_pi, abs_neg]
  let a : ℕ → ℝ := fun j ↦ θ + j / N
  have hstep : ∀ j, a (j + 1) - a j = 1 / N := fun j ↦ by simp only [a]; push_cast; ring
  have hterm : ∀ j ∈ Finset.range N, g (a j) ≤ N * (∫ x in a j..a (j + 1), g x) + n * π / N := by
    intro j _
    have hle : a j ≤ a (j + 1) := by
      have := hstep j
      have : (0 : ℝ) ≤ 1 / N := by positivity
      linarith
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (f := fun _ ↦ g (a j) - n * π / N) hle
      intervalIntegrable_const (hcont.intervalIntegrable _ _) fun x hx ↦ by
        have h1 := abs_sin_pow_sub_le n (a j) x
        have h2 : |a j - x| ≤ 1 / N := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.1]), ← hstep j]; linarith [hx.2]
        have h3 : (n : ℝ) * π * |a j - x| ≤ n * π * (1 / N) := by
          have := pi_pos; gcongr
        rw [mul_one_div] at h3
        simp only [hg] at h1 ⊢
        linarith
    rw [intervalIntegral.integral_const, hstep, smul_eq_mul, one_div_mul_eq_div,
      div_le_iff₀ hN'] at h
    linarith
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hcont.intervalIntegrable _ _,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN'.ne']
  have h0 : a 0 = θ := by simp [a]
  have h1 : a N = θ + 1 := by simp [a, hN'.ne']
  have h2 := hper.intervalIntegral_add_eq θ 0
  rw [zero_add] at h2
  rw [h0, h1, h2, sinePowerMean]

end Real
