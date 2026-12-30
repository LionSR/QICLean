/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.PowerDecay
import QICLean.Analysis.Real.StretchedExponentialSummability
import Mathlib.Tactic.Ring

/-!
# Rates under dilation by a real power

The dilation may take integer values by rounding, even at small sizes.
Polynomial prefactors are allowed to have any real exponent and the
exponential estimates include exponents above one.
-/

public section

open Real Set

namespace ManyBody

variable {f g : ℕ → ℝ} {d j L R K q : ℕ} {t b p κ z α : ℝ}

theorem HasPowerDecay.abs (hf : HasPowerDecay f p) :
    HasPowerDecay (fun r ↦ |f r|) p :=
  hf.mono (fun _ ↦ (abs_abs _).le)

theorem HasStretchedRate.abs (hf : HasStretchedRate f α) :
    HasStretchedRate (fun r ↦ |f r|) α :=
  hf.mono (fun _ ↦ (abs_abs _).le)

/-- Multiplication by a real power subtracts exactly that exponent. -/
theorem HasPowerDecay.rpow_mul (hf : HasPowerDecay f p) (s : ℝ) :
    HasPowerDecay (fun r ↦ ((r : ℝ) + 1) ^ s * f r) (p - s) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun r ↦ ?_⟩
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr s), Real.rpow_sub hr, div_div_eq_mul_div,
    mul_comm, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (hC r) (by positivity)

/-- An arbitrary polynomial factor can be paid for by half the
exponential rate, including for superexponential tails. -/
theorem HasStretchedRate.rpow_mul (hf : HasStretchedRate f α) (hα : 0 < α) (s : ℝ) :
    HasStretchedRate (fun r ↦ ((r : ℝ) + 1) ^ s * f r) α := by
  obtain ⟨C, c, hC, hc, h⟩ := hf
  obtain ⟨M, hM, hMk⟩ := Real.exists_one_add_pow_mul_exp_neg_rpow_le (half_pos hc) hα ⌈s⌉₊
  refine ⟨C * M, c / 2, by positivity, by positivity, fun r ↦ ?_⟩
  have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  have hs := Real.rpow_le_rpow_of_exponent_le hr (Nat.le_ceil s)
  rw [Real.rpow_natCast] at hs
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((r : ℝ) + 1) ^ s)]
  calc _ ≤ ((r : ℝ) + 1) ^ ⌈s⌉₊ * (C * exp (-(c * (r : ℝ) ^ α))) :=
      mul_le_mul hs (h r) (abs_nonneg _) (by positivity)
    _ = C * (((r : ℝ) + 1) ^ ⌈s⌉₊ * exp (-(c / 2 * (r : ℝ) ^ α))) *
        exp (-(c / 2 * (r : ℝ) ^ α)) := by
      rw [show -(c * (r : ℝ) ^ α) = -(c / 2 * (r : ℝ) ^ α) + -(c / 2 * (r : ℝ) ^ α) by ring,
        Real.exp_add]
      ring
    _ ≤ _ := by gcongr; exact hMk r (Nat.cast_nonneg _)

theorem HasStretchedRate.pow_mul_of_pos (hf : HasStretchedRate f α) (hα : 0 < α) (k : ℕ) :
    HasStretchedRate (fun r ↦ ((r : ℝ) + 1) ^ k * f r) α := by
  simpa only [Real.rpow_natCast] using hf.rpow_mul hα k

/-- If the new argument grows at least as a power, multiply the
exponents. This version needs no rounding allowance in the rate. -/
theorem HasStretchedRate.comp_of_rpow_le (hf : HasStretchedRate f α) (hα : 0 < α)
    {φ : ℕ → ℕ} {C s : ℝ} (hC : 0 < C)
    (hφ : ∀ r : ℕ, (r : ℝ) ^ s ≤ C * (φ r : ℝ)) :
    HasStretchedRate (fun r ↦ f (φ r)) (s * α) := by
  obtain ⟨D, c, hD, hc, h⟩ := hf
  refine ⟨D, c / C ^ α, hD, by positivity, fun r ↦ (h (φ r)).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hD
  rw [exp_le_exp, neg_le_neg_iff, Real.rpow_mul (Nat.cast_nonneg _),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc, mul_comm _ (C ^ α),
    ← Real.mul_rpow hC.le (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hφ r) hα.le) hc.le

/-- An additive rounding allowance on the new argument can be
absorbed into a constant, for every positive exponent. -/
theorem HasStretchedRate.comp_of_succ_rpow_le (hf : HasStretchedRate f α) (hα : 0 < α)
    {φ : ℕ → ℕ} {C s : ℝ} (hC : 0 < C) (hs : 0 ≤ s)
    (hφ : ∀ r : ℕ, ((r : ℝ) + 1) ^ s ≤ C * ((φ r : ℝ) + 1)) :
    HasStretchedRate (fun r ↦ f (φ r)) (s * α) := by
  obtain ⟨D, c, hD, hc, h⟩ := hf
  refine ⟨D * exp c, c / (2 * C) ^ α, by positivity, by positivity, fun r ↦ (h (φ r)).trans ?_⟩
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [exp_le_exp, Real.rpow_mul (Nat.cast_nonneg _)]
  have h1 := (Real.rpow_le_rpow (Nat.cast_nonneg r)
    (le_add_of_nonneg_right zero_le_one) hs).trans (hφ r)
  have h2 : ((r : ℝ) ^ s) ^ α ≤ (2 * C) ^ α * ((φ r : ℝ) ^ α + 1) := by
    rcases Nat.eq_zero_or_pos (φ r) with he | he
    · rw [he, Nat.cast_zero, Real.zero_rpow hα.ne', zero_add, mul_one]
      rw [he, Nat.cast_zero, zero_add, mul_one] at h1
      exact Real.rpow_le_rpow (by positivity) (h1.trans (by linarith)) hα.le
    have h3 : (1 : ℝ) ≤ φ r := by exact_mod_cast he
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ (2 * C) ^ α))
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (h1.trans (by nlinarith)) hα.le
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c / (2 * C) ^ α)
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)] at h3
  linarith

/-- A radius which grows as a positive power preserves rapid decay. -/
theorem HasRapidDecay.comp_of_succ_rpow_le (hf : HasRapidDecay f)
    {φ : ℕ → ℕ} {C s : ℝ} (hC : 0 ≤ C) (hs : 0 < s)
    (hφ : ∀ r : ℕ, ((r : ℝ) + 1) ^ s ≤ C * ((φ r : ℝ) + 1)) :
    HasRapidDecay (fun r ↦ f (φ r)) := by
  refine hasRapidDecay_iff_forall_hasPowerDecay.mpr fun p ↦ ?_
  refine ((hasRapidDecay_iff_forall_hasPowerDecay.mp hf (|p| / s)).comp_of_rpow_le
    (by positivity) hC hφ).of_le ?_
  rw [mul_div_cancel₀ _ hs.ne']
  exact le_abs_self p

end ManyBody
