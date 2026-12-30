/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CriticalWidth
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Simultaneous limits of half-length and derivative order

At a positive limiting ratio the power-mean bound and its
parity-corrected version have the same limit. A quadratic
Bernoulli estimate includes the sublinear endpoint.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

variable {p k : ℕ} {x : ℝ} {P : ℕ → ℕ}

/-- Limiting scaled loss at fixed ratio of half-length to order.
The value at zero is the continuous extension. -/
noncomputable def cycleCurve (x : ℝ) : ℝ := 1 / (x * (1 + exp (1 / x)))

theorem cycleCurve_zero : cycleCurve 0 = 0 := by simp [cycleCurve]

theorem cycleCurve_critical : cycleCurve (1 / cycleRate) = cycleConstant := by
  have ha := cycleRate_pos
  have he : 1 / (1 / cycleRate) = cycleRate := by simp
  rw [cycleCurve, he, div_eq_iff (by positivity), ← mul_assoc, mul_one_div,
    div_mul_eq_mul_div, eq_div_iff ha.ne']
  unfold cycleRate
  linarith only [cycleConstant_eq]

/-- Keep the first two increments in Bernoulli's inequality. -/
theorem quadratic_bernoulli (hx : 0 ≤ x) (k : ℕ) :
    1 + k * x + (k : ℝ) * (k - 1 : ℝ) / 2 * x ^ 2 ≤ (1 + x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 + x) k, mul_add, mul_one, Nat.cast_succ]
    have hs := mul_le_mul_of_nonneg_right (one_add_mul_le_pow
      (a := x) (by linarith) k) hx
    linarith only [ih, hs]

/-- A useful uniform estimate in the sublinear regime. -/
theorem scaled_cycleLoss_le (p k : ℕ) : (k : ℝ) * cycleLoss p k ≤ 2 * (p : ℝ) / k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  by_cases hp : p ≤ 1
  · rw [cycleLoss_small hp, mul_zero]
    positivity
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans_le hp'
  refine (mul_le_mul_of_nonneg_left (cycleLoss_le _ _) (Nat.cast_nonneg _)).trans ?_
  have hh := quadratic_bernoulli (by positivity : 0 ≤ 1 / (p : ℝ)) k
  rw [cycleExcess]
  field_simp
  field_simp at hh
  nlinarith [mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α := ℝ) k)]

private theorem tendsto_plus_one (h : Tendsto (fun k ↦ (P k : ℝ) / k) atTop (𝓝 x)) :
    Tendsto (fun k ↦ ((P k : ℝ) + 1) / k) atTop (𝓝 x) := by
  have h₀ : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [← add_div, add_zero] using! h.add h₀

theorem tendsto_cycleRatio_pow (hx : 0 < x)
    (h : Tendsto (fun k ↦ (P k : ℝ) / k) atTop (𝓝 x)) :
    Tendsto (fun k ↦ cycleRatio (P k) ^ k) atTop (𝓝 (exp (1 / x))) := by
  have h₁ : Tendsto (fun k ↦ (P k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.num hx h
  have hp : ∀ᶠ k in atTop, 0 < P k :=
    (h₁.eventually (eventually_gt_atTop 0)).mono fun _ h ↦ Nat.cast_pos.mp h
  have hl := ((tendsto_plus_one h).inv₀ hx.ne').rexp
  have hu := (h.inv₀ hx.ne').rexp
  rw [one_div]
  simp only [inv_div] at hl hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hp.mono fun _ hi ↦ (cycleRatio_pow_bounds hi _).1)
    (hp.mono fun _ hi ↦ (cycleRatio_pow_bounds hi _).2)

/-- **Crossover on a variable ring.** The function `cycleCurve`
gives the full limit, including half-lengths growing sublinearly. -/
theorem tendsto_cycleLoss_variable (hx : 0 ≤ x)
    (h : Tendsto (fun k ↦ (P k : ℝ) / k) atTop (𝓝 x)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * cycleLoss (P k) k) atTop (𝓝 (cycleCurve x)) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [cycleCurve_zero]
    have h₂ := h.const_mul 2
    simp only [mul_zero, ← mul_div_assoc] at h₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (cycleLoss_nonneg _ _))
      (fun _ ↦ scaled_cycleLoss_le _ _)
  have ht := (tendsto_cycleRatio_pow hx h).const_add 1
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).div
    ((tendsto_plus_one h).mul ht) (by positivity)
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).div (h.mul ht) (by positivity)
  have h₁ : Tendsto (fun k ↦ (P k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.num hx h
  have hp : ∀ᶠ k in atTop, 2 ≤ P k :=
    (h₁.eventually (eventually_ge_atTop 2)).mono fun _ h ↦ by exact_mod_cast h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hp, eventually_gt_atTop 0] with k hp hk
    simp only [Pi.div_apply]
    rw [div_mul_eq_mul_div, div_div_eq_mul_div, one_mul, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left (cycleLoss_sandwich hp hk).1 (Nat.cast_nonneg _)
  filter_upwards [hp, eventually_gt_atTop 0] with k hp hk
  simp only [Pi.div_apply]
  rw [div_mul_eq_mul_div, div_div_eq_mul_div, one_mul, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left (cycleLoss_sandwich hp hk).2 (Nat.cast_nonneg _)

/-- A uniformly bounded rounding error disappears upon division
by the order. -/
theorem tendsto_div_of_bounded_offset {u v : ℕ → ℝ} {C : ℝ}
    (h : Tendsto (fun k : ℕ ↦ v k / k) atTop (𝓝 x))
    (hC : ∀ᶠ k in atTop, |u k - v k| ≤ C) :
    Tendsto (fun k : ℕ ↦ u k / k) atTop (𝓝 x) := by
  have hz : Tendsto (fun k : ℕ ↦ C / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := h.sub hz
  have hu := h.add hz
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hC] with k hk
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hk).1]) (Nat.cast_nonneg _)
  filter_upwards [hC] with k hk
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hk).2]) (Nat.cast_nonneg _)

end Real
