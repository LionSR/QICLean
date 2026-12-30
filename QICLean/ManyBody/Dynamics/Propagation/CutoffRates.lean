/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.CutoffPower
public import QICLean.ManyBody.Dynamics.RateRescaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decay rates from a power bound on the truncated strength

The same infimum works for every target decay exponent. At a
given observation radius, the power loss for transport comes
from the cutoff, and the current pays one extra strength factor.
-/

public section

open Real Set

namespace ManyBody

variable {f g : ℕ → ℝ} {d j L R K q : ℕ} {t b p κ z α : ℝ}

private noncomputable def balancedCost (j : ℕ) (f : ℕ → ℝ) (b κ z : ℝ) (K : ℕ) : ℝ :=
  (1 + 2 * exp 1 * b) ^ j * (((K : ℝ) + 1) ^ (κ * j) *
    (exp (1 + 2 * exp 1 * b) * exp (-(1 * (K : ℝ) ^ z)) + 2 * |f K|))

private theorem strength_le (hg : HasStrengthPower g b κ) (hK : 0 < K) :
    (1 + 2 * exp 1 * |g K|) ^ j ≤
      (1 + 2 * exp 1 * b) ^ j * ((K : ℝ) + 1) ^ (κ * j) := by
  have hκ := hg.exponent
  have hb := hg.coeff
  rw [Real.rpow_mul_natCast (by positivity), ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ j
  rw [add_mul, one_mul, mul_assoc _ b]
  refine add_le_add (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg K)) hκ)
    (mul_le_mul_of_nonneg_left ((hg.bound K hK).trans ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right zero_le_one) hκ) hb

private theorem error_le (hg : HasStrengthPower g b κ) (hz : κ ≤ z) (r : ℕ) :
    |averagedError j f g r| ≤ |balancedCost j f b κ z (propagationCutoff b z r)| := by
  rw [abs_of_nonneg (averagedError_nonneg _ _ _ _)]
  have hk := propagationCutoff_pos b z r
  refine le_trans ((averagedEnvelope_le hk).trans ?_) (le_abs_self _)
  simp only [averagedCost, balancedCost, pow_zero, mul_one, one_mul]
  rw [← mul_assoc (_ ^ j : ℝ) (_ ^ (κ * j) : ℝ)]
  have h := cutoffPropagation_nonneg (propagationCutoff b z r)
    (abs_nonneg (g (propagationCutoff b z r))) zero_le_one (r + 1)
  exact mul_le_mul (strength_le hg hk) (add_le_add (hg.cutoffPropagation_le hz r) le_rfl)
    (by positivity) (by have := hg.coeff; positivity)

/-- For any `z ≥ κ`, `z > 0`, the power at observation radius `r`
is `(p-jκ)/(1+z)`. Take `z = κ` when the strength exponent is positive. -/
theorem HasStrengthPower.power_averagedError (hg : HasStrengthPower g b κ) (hf : HasPowerDecay f p)
    (hz : κ ≤ z) (hz₀ : 0 < z) (hp : κ * j ≤ p) :
    HasPowerDecay (averagedError j f g) ((p - κ * j) / (1 + z)) := by
  have he := hasRapidDecay_iff_forall_hasPowerDecay.mp (hasRapidDecay_exp_rpow zero_lt_one hz₀) p
  have hF : HasPowerDecay (balancedCost j f b κ z) (p - κ * j) :=
    ((((he.const_mul _).add (hf.abs.const_mul 2))).rpow_mul _).const_mul _
  rw [div_eq_inv_mul]
  refine (hF.comp_of_rpow_le (sub_nonneg.mpr hp) (φ := propagationCutoff b z)
    (K := 2 * (1 + 2 * exp 1 * b) ^ (1 + z)⁻¹) (by have := hg.coeff; positivity) ?_).mono
      (error_le hg hz)
  intro r
  exact (le_mul_propagationCutoff hg.coeff z r).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) (by have := hg.coeff; positivity))

/-- Every power is retained by one profile, without selecting
a sequence of cutoffs for each target. -/
theorem HasStrengthPower.rapid_averagedError (hg : HasStrengthPower g b κ) (hf : HasRapidDecay f)
    (j : ℕ) : HasRapidDecay (averagedError j f g) := by
  refine hasRapidDecay_iff_forall_hasPowerDecay.mpr fun p ↦ ?_
  have hk := hg.exponent
  have hz : 0 < 1 + κ := by positivity
  refine (hg.power_averagedError (hasRapidDecay_iff_forall_hasPowerDecay.mp hf
    (|p| * (1 + (1 + κ)) + κ * j)) (le_add_of_nonneg_left zero_le_one) hz
    (le_add_of_nonneg_left (by positivity))).of_le ?_
  rw [add_sub_cancel_right, mul_div_cancel_right₀ _ (by positivity)]
  exact le_abs_self p

/-- Balance exponential decay of the retained propagation with
the discarded tail. The exponent is independent of the current
prefactor and may be used for any positive input exponent. -/
theorem HasStrengthPower.stretched_averagedError (hg : HasStrengthPower g b κ)
    (hf : HasStretchedRate f α) (hα : 0 < α) (j : ℕ) :
    HasStretchedRate (averagedError j f g) (α / (1 + max α κ)) := by
  let z := max α κ
  have hz : α ≤ z := le_max_left _ _
  have he := (hasStretchedRate_exp_rpow zero_lt_one z).of_le_exponent hα hz
  have hF : HasStretchedRate (balancedCost j f b κ z) α :=
    (((he.const_mul _).add (hf.abs.const_mul 2)).rpow_mul hα _).const_mul _
  rw [div_eq_inv_mul]
  refine (hF.comp_of_rpow_le hα (φ := propagationCutoff b z)
    (C := 2 * (1 + 2 * exp 1 * b) ^ (1 + z)⁻¹) (by have := hg.coeff; positivity) ?_).mono
      (error_le hg (le_max_right _ _))
  intro r
  have hz₀ := hα.trans_le hz
  exact (Real.rpow_le_rpow (Nat.cast_nonneg r) (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ (1 + z)⁻¹)).trans (le_mul_propagationCutoff hg.coeff z r)

end ManyBody
