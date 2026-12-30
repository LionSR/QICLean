/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.CutoffRates
import Mathlib.Tactic.Ring

/-!
# Size dependence of averaged errors

Separate volume, observation radius and loss from the current.
The radius may grow sublinearly, for example as a fixed positive
power of the side length.
-/

@[expose] public section

open Real Set

namespace ManyBody

variable {f g : ℕ → ℝ} {d j L R K q : ℕ} {t b p κ z α : ℝ}
variable {v : ℕ} {ρ C : ℝ} {r : ℕ → ℕ}

/-- Error at a radius depending on size. Use `v = 0` for a local
observable, `v = d` for transport and currents. -/
noncomputable def scaledAveragedError (d j v : ℕ) (f g : ℕ → ℝ) (r : ℕ → ℕ) (L : ℕ) : ℝ :=
  (L : ℝ) ^ v * averagedEnvelope d j f g L (r L + 1)

theorem scaledAveragedError_nonneg (d j v : ℕ) (f g : ℕ → ℝ) (r : ℕ → ℕ) (L : ℕ) :
    0 ≤ scaledAveragedError d j v f g r L :=
  mul_nonneg (by positivity) (averagedEnvelope_nonneg _ _ _ _ _ _)

theorem scaledAveragedError_antitone (d j v : ℕ) (f g : ℕ → ℝ) (L : ℕ)
    {r r' : ℕ → ℕ} (hr : r L ≤ r' L) :
    scaledAveragedError d j v f g r' L ≤ scaledAveragedError d j v f g r L :=
  mul_le_mul_of_nonneg_left (averagedEnvelope_antitone _ _ _ _ _ (Nat.succ_le_succ hr))
    (by positivity)

private theorem scaled_bound (L : ℕ) :
    |scaledAveragedError d j v f g r L| ≤
      |((L : ℝ) + 1) ^ (v + d) * averagedError j f g (r L)| := by
  rw [abs_of_nonneg (scaledAveragedError_nonneg _ _ _ _ _ _ _), pow_add, mul_assoc]
  exact le_trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg L)
    (le_add_of_nonneg_right zero_le_one) v) (averagedEnvelope_le_volume d j f g L (r L))
    (averagedEnvelope_nonneg _ _ _ _ _ _) (by positivity)) (le_abs_self _)

/-- Power laws with explicit volume and radius losses. -/
theorem HasStrengthPower.power_scaled (hg : HasStrengthPower g b κ)
    (hf : HasPowerDecay f p) (hz : κ ≤ z) (hz₀ : 0 < z) (hp : κ * j ≤ p)
    (hC : 0 < C)
    (hr : ∀ L : ℕ, ((L : ℝ) + 1) ^ ρ ≤ C * ((r L : ℝ) + 1)) (v d : ℕ) :
    HasPowerDecay (scaledAveragedError d j v f g r)
      (ρ * ((p - κ * j) / (1 + z)) - (v + d : ℕ)) := by
  have h := hg.power_averagedError hf hz hz₀ hp
  have hd := div_nonneg (sub_nonneg.mpr hp) (by positivity : 0 ≤ 1 + z)
  exact ((h.comp_of_rpow_le hd hC.le hr).pow_mul (v + d)).mono scaled_bound

/-- Rapid decay for every polynomially growing observation radius. -/
theorem HasStrengthPower.rapid_scaled (hg : HasStrengthPower g b κ)
    (hf : HasRapidDecay f) (hC : 0 < C) (hρ : 0 < ρ)
    (hr : ∀ L : ℕ, ((L : ℝ) + 1) ^ ρ ≤ C * ((r L : ℝ) + 1)) (j v d : ℕ) :
    HasRapidDecay (scaledAveragedError d j v f g r) := by
  have h := (hg.rapid_averagedError hf j).comp_of_succ_rpow_le hC.le hρ hr
  exact (h.pow_mul (v + d)).mono scaled_bound

/-- The exponential rate loses the radius power and the cutoff power.
Neither multiplying by volume nor estimating a current changes it. -/
theorem HasStrengthPower.stretched_scaled (hg : HasStrengthPower g b κ)
    (hf : HasStretchedRate f α) (hα : 0 < α)
    (hC : 0 < C) (hρ : 0 < ρ)
    (hr : ∀ L : ℕ, ((L : ℝ) + 1) ^ ρ ≤ C * ((r L : ℝ) + 1)) (j v d : ℕ) :
    HasStretchedRate (scaledAveragedError d j v f g r) (ρ * (α / (1 + max α κ))) := by
  have h := (hg.stretched_averagedError hf hα j).comp_of_succ_rpow_le
    (by positivity) hC hρ.le hr
  exact (h.pow_mul_of_pos (by positivity) (v + d)).mono scaled_bound

/-- Rounding the width down to `L/q` is harmless even when `L < q`. -/
theorem radius_le_div_succ (hq : 0 < q) (L : ℕ) :
    ((L : ℝ) + 1) ^ (1 : ℝ) ≤ q * ((↑(L / q) : ℝ) + 1) := by
  rw [Real.rpow_one]
  exact_mod_cast Nat.lt_mul_div_succ L hq

/-- At any fixed fraction of the side length, no further rate is lost. -/
theorem HasStrengthPower.power_div (hg : HasStrengthPower g b κ)
    (hf : HasPowerDecay f p) (hz : κ ≤ z) (hz₀ : 0 < z) (hp : κ * j ≤ p)
    (hq : 0 < q) (v d : ℕ) :
    HasPowerDecay (scaledAveragedError d j v f g (· / q))
      ((p - κ * j) / (1 + z) - (v + d : ℕ)) := by
  simpa only [one_mul] using hg.power_scaled hf hz hz₀ hp (Nat.cast_pos.mpr hq)
    (radius_le_div_succ hq) v d

theorem HasStrengthPower.rapid_div (hg : HasStrengthPower g b κ)
    (hf : HasRapidDecay f) (hq : 0 < q) (j v d : ℕ) :
    HasRapidDecay (scaledAveragedError d j v f g (· / q)) :=
  hg.rapid_scaled hf (Nat.cast_pos.mpr hq) zero_lt_one (radius_le_div_succ hq) j v d

theorem HasStrengthPower.stretched_div (hg : HasStrengthPower g b κ)
    (hf : HasStretchedRate f α) (hα : 0 < α) (hq : 0 < q) (j v d : ℕ) :
    HasStretchedRate (scaledAveragedError d j v f g (· / q)) (α / (1 + max α κ)) := by
  simpa only [one_mul] using hg.stretched_scaled hf hα (Nat.cast_pos.mpr hq)
    zero_lt_one (radius_le_div_succ hq) j v d

end ManyBody
