/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.AveragedEnvelope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balancing a diameter cutoff against propagation

If the retained strength is at most `b K^κ`, take the largest
integer `K` satisfying `(1+2 e b) K^(1+z) ≤ r+1`, for any `z ≥ κ`,
or take one if the interval is empty. This leaves a propagation
factor `exp(-K^z)`. The cutoff is independent of the volume.
-/

@[expose] public section

open Real Set

namespace ManyBody

variable {f g : ℕ → ℝ} {d j L R K q : ℕ} {t b p κ z α : ℝ}

/-- Polynomial control of the strength through a single site. -/
structure HasStrengthPower (g : ℕ → ℝ) (b κ : ℝ) : Prop where
  coeff : 0 ≤ b
  exponent : 0 ≤ κ
  bound : ∀ K : ℕ, 0 < K → |g K| ≤ b * (K : ℝ) ^ κ

theorem hasStrengthPower_const (hb : 0 ≤ b) :
    HasStrengthPower (fun _ ↦ b) b 0 :=
  ⟨hb, le_rfl, fun _ _ ↦ by simp [abs_of_nonneg hb]⟩

theorem hasStrengthPower_pow (hb : 0 ≤ b) (k : ℕ) :
    HasStrengthPower (fun K ↦ b * (2 * (K : ℝ)) ^ k) (b * 2 ^ k) k :=
  ⟨by positivity, by positivity, fun K _ ↦ by
    rw [abs_of_nonneg (by positivity), mul_pow, Real.rpow_natCast, mul_assoc]⟩

/-- The volume-independent cost with one unit of tail weight. -/
noncomputable def averagedError (j : ℕ) (f g : ℕ → ℝ) (r : ℕ) : ℝ :=
  averagedEnvelope 0 j f g 1 (r + 1)

theorem averagedError_nonneg (j : ℕ) (f g : ℕ → ℝ) (r : ℕ) :
    0 ≤ averagedError j f g r := averagedEnvelope_nonneg _ _ _ _ _ _

/-- Separate the size and observation scales. -/
theorem averagedEnvelope_le_volume (d j : ℕ) (f g : ℕ → ℝ) (L r : ℕ) :
    averagedEnvelope d j f g L (r + 1) ≤ ((L : ℝ) + 1) ^ d * averagedError j f g r := by
  refine le_mul_averagedEnvelope (by positivity) fun K hK ↦ (averagedEnvelope_le hK).trans ?_
  simp only [averagedCost, pow_zero, mul_one]
  rw [mul_left_comm (((L : ℝ) + 1) ^ d), mul_add (((L : ℝ) + 1) ^ d)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · exact le_mul_of_one_le_left (cutoffPropagation_nonneg _ (abs_nonneg _) zero_le_one _)
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  rw [mul_left_comm (((L : ℝ) + 1) ^ d) 2, ← mul_assoc 2]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

/-- Cut off at a power of the first omitted distance, rounded
down and clamped to one. -/
noncomputable def propagationCutoff (b z : ℝ) (r : ℕ) : ℕ :=
  max 1 ⌊(((r : ℝ) + 1) / (1 + 2 * exp 1 * b)) ^ (1 + z)⁻¹⌋₊

theorem propagationCutoff_pos (b z : ℝ) (r : ℕ) :
    0 < propagationCutoff b z r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem le_mul_propagationCutoff (hb : 0 ≤ b) (z : ℝ) (r : ℕ) :
    ((r : ℝ) + 1) ^ (1 + z)⁻¹ ≤
      (2 * (1 + 2 * exp 1 * b) ^ (1 + z)⁻¹) * propagationCutoff b z r := by
  let A := 1 + 2 * exp 1 * b
  have hA : 0 < A := by unfold A; positivity
  set u := (1 + z)⁻¹
  set x := (((r : ℝ) + 1) / A) ^ u
  have hK : x ≤ 2 * (propagationCutoff b z r : ℝ) := by
    have h1 : (1 : ℝ) ≤ propagationCutoff b z r := by exact_mod_cast propagationCutoff_pos b z r
    have h2 : (⌊x⌋₊ : ℝ) ≤ propagationCutoff b z r := Nat.cast_le.mpr (le_max_right _ _)
    linarith [Nat.lt_floor_add_one x]
  rw [show x = ((r : ℝ) + 1) ^ u / A ^ u from Real.div_rpow (by positivity) hA.le u,
    div_le_iff₀ (by positivity), mul_right_comm] at hK
  exact hK

theorem propagationCutoff_rpow_le (hb : 0 ≤ b) (hz : 0 ≤ z)
    {r : ℕ} (hK : 1 < propagationCutoff b z r) :
    (propagationCutoff b z r : ℝ) ^ (1 + z) ≤ ((r : ℝ) + 1) / (1 + 2 * exp 1 * b) := by
  have hz' : 0 < 1 + z := by positivity
  unfold propagationCutoff at *
  rw [lt_max_iff] at hK
  rw [max_eq_right (hK.resolve_left (lt_irrefl _)).le]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) hz'.le).trans_eq ?_
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hz'.ne', Real.rpow_one]

/-- The propagation error at the chosen cutoff. The leading constant
is needed only when the cutoff was clamped to one. -/
theorem HasStrengthPower.cutoffPropagation_le (hg : HasStrengthPower g b κ) (hz : κ ≤ z)
    (r : ℕ) :
    let K := propagationCutoff b z r
    cutoffPropagation K |g K| 1 (r + 1) ≤ exp (1 + 2 * exp 1 * b) * exp (-((K : ℝ) ^ z)) := by
  intro K
  have hb := hg.coeff
  have hz₀ := hg.exponent.trans hz
  have hk : 0 < K := propagationCutoff_pos b z r
  have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have h2 : |g K| ≤ b * (K : ℝ) ^ z := (hg.bound K hk).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 hz) hb)
  refine (cutoffPropagation_le_exp _ _ _ _).trans ?_
  rw [← exp_add, exp_le_exp, mul_one, Nat.cast_add, Nat.cast_one, ← div_eq_inv_mul]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * exp 1)
  rcases eq_or_lt_of_le (show 1 ≤ K from hk) with h | h
  · rw [← h, Nat.cast_one, Real.one_rpow] at h3 ⊢
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hk' : (0 : ℝ) < K := by positivity
  have h4 := propagationCutoff_rpow_le hb hz₀ h
  change (K : ℝ) ^ (1 + z) ≤ _ at h4
  rw [Real.rpow_add hk', Real.rpow_one, le_div_iff₀ (by positivity)] at h4
  have h5 : (K : ℝ) ^ z * (1 + 2 * exp 1 * b) ≤ (r + 1 : ℝ) / K := by
    rw [le_div_iff₀ hk']
    exact le_of_eq_of_le (by ring) h4
  linarith [show 0 ≤ 2 * exp 1 * b by positivity]

end ManyBody
