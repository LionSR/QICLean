/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.RateRescaling

/-!
# Decay rates for products and unshifted powers

A square doubles the decay power. Multiplication by the actual
volume of a torus loses exactly the dimension in the power bound.
-/

public section

namespace ManyBody

variable {f g : ℕ → ℝ} {p q α : ℝ}

/-- Exponents of power laws add under pointwise multiplication. -/
theorem HasPowerDecay.mul (hf : HasPowerDecay f p) (hg : HasPowerDecay g q) :
    HasPowerDecay (fun n ↦ f n * g n) (p + q) := by
  obtain ⟨C, hc, hf⟩ := hf.exists_nonneg_bound
  obtain ⟨D, _, hg⟩ := hg.exists_nonneg_bound
  refine ⟨C * D, fun n ↦ ?_⟩
  rw [abs_mul, Real.rpow_add (by positivity : (0 : ℝ) < n + 1), ← div_mul_div_comm]
  exact mul_le_mul (hf n) (hg n) (abs_nonneg _) (by positivity)

theorem HasPowerDecay.sq (hf : HasPowerDecay f p) :
    HasPowerDecay (fun n ↦ f n ^ 2) (p + p) := by
  simpa only [pow_two] using hf.mul hf

theorem HasStretchedRate.sq (hf : HasStretchedRate f α) :
    HasStretchedRate (fun n ↦ f n ^ 2) α := by
  obtain ⟨C, c, hc, hc', hf⟩ := hf
  refine ⟨C ^ 2, 2 * c, by positivity, by positivity, fun n ↦ ?_⟩
  rw [abs_pow, mul_assoc, ← mul_neg, two_mul, Real.exp_add, ← pow_two, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf n) _

private theorem abs_nat_pow_mul_le (f : ℕ → ℝ) (k n : ℕ) :
    |(n : ℝ) ^ k * f n| ≤ |((n : ℝ) + 1) ^ k * f n| := by
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ k),
    abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) ^ k)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (le_add_of_nonneg_right zero_le_one) _) (abs_nonneg _)

theorem HasPowerDecay.nat_pow_mul (hf : HasPowerDecay f p) (k : ℕ) :
    HasPowerDecay (fun n ↦ (n : ℝ) ^ k * f n) (p - k) :=
  (hf.pow_mul k).mono (abs_nat_pow_mul_le f k)

theorem HasStretchedRate.nat_pow_mul (hf : HasStretchedRate f α) (hα : 0 < α) (k : ℕ) :
    HasStretchedRate (fun n ↦ (n : ℝ) ^ k * f n) α :=
  (hf.pow_mul_of_pos hα k).mono (abs_nat_pow_mul_le f k)

theorem HasRapidDecay.nat_pow_mul (hf : HasRapidDecay f) (k : ℕ) :
    HasRapidDecay (fun n ↦ (n : ℝ) ^ k * f n) :=
  (hf.pow_mul k).mono (abs_nat_pow_mul_le f k)

end ManyBody
