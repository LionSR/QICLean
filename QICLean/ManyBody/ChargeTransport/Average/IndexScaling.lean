/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Average.Index
public import QICLean.ManyBody.Dynamics.Propagation.CutoffRates
import QICLean.ManyBody.ChargeTransport.Average.PowerCut
import QICLean.ManyBody.Dynamics.DecayProducts
import Mathlib.Tactic.Linarith

/-!
# Decay of the regional index error

For a target power `q` the state assumptions involve two
different powers. At linear observation radius, a tail of power
`p` suffices when `p ≥ (1 + z) (q + 2d)`, where `z > 0` bounds
the growth exponent of the truncated strength from above.
-/

public section

open Real

namespace ManyBody

variable {d n : ℕ} {t m a p q b z α ρ C : ℝ} {f g e ν κ ζ : ℕ → ℝ} {r : ℕ → ℕ}

/-- Propagate power bounds through the finite index estimate.
The standard deviation of the corrected charge enters quadratically. -/
theorem power_regionalIndexError (he : HasPowerDecay e q) (hq : 0 ≤ q)
    (hν : HasPowerDecay ν (q + d)) (hκ : HasPowerDecay κ (q / 2))
    (hζ : HasPowerDecay ζ (q + d))
    (m : ℝ) : HasPowerDecay (regionalIndexError d m e ν κ ζ) q := by
  have hν' := ((hν.nat_pow_mul d).of_le (by linarith : q ≤ q + d - d)).const_mul (10 * m)
  have hζ' := ((hζ.nat_pow_mul d).of_le (by linarith : q ≤ q + d - d)).const_mul (8 * m)
  refine (((he.add (hν.sq.of_le ?_)).add ((hκ.sq.of_le ?_).const_mul 90)).add hν').add
    (((hζ.of_le ?_).const_mul 2).add hζ') <;> linarith

/-- Rapid decay needs no specified power at any of the inputs. -/
theorem rapid_regionalIndexError (he : HasRapidDecay e)
    (hν : HasRapidDecay ν) (hκ : HasRapidDecay κ) (hζ : HasRapidDecay ζ) (d : ℕ) (m : ℝ) :
    HasRapidDecay (regionalIndexError d m e ν κ ζ) := by
  rw [hasRapidDecay_iff_forall_hasPowerDecay] at *
  intro q
  exact (power_regionalIndexError (he |q|) (abs_nonneg _) (hν _) (hκ _) (hζ _) m).of_le
    (le_abs_self q)

/-- The index retains a common stretched-exponential exponent. -/
theorem stretched_regionalIndexError (he : HasStretchedRate e α) (hα : 0 < α)
    (hν : HasStretchedRate ν α) (hκ : HasStretchedRate κ α) (hζ : HasStretchedRate ζ α)
    (d : ℕ) (m : ℝ) : HasStretchedRate (regionalIndexError d m e ν κ ζ) α := by
  exact (((he.add hν.sq).add (hκ.sq.const_mul 90)).add
    ((hν.nat_pow_mul hα d).const_mul (10 * m))).add
    ((hζ.const_mul 2).add ((hζ.nat_pow_mul hα d).const_mul (8 * m)))

/-- Power law at an arbitrary growing radius. -/
theorem HasStrengthPower.power_index (hg : HasStrengthPower g b a)
    (hf : HasPowerDecay f p) (hp : 0 ≤ p) (hz : a ≤ z) (hz₀ : 0 < z)
    (hC : 0 ≤ C) (hr : ∀ L : ℕ, ((L : ℝ) + 1) ^ ρ ≤ C * ((r L : ℝ) + 1))
    (h : q ≤ ρ * (p / (1 + z)) - 2 * d) (hq : 0 ≤ q)
    (hν : HasPowerDecay ν (q + d)) (hκ : HasPowerDecay κ (q / 2))
    (hζ : HasPowerDecay ζ (q + d))
    (m t : ℝ) : HasPowerDecay (averagedIndexError d m t f g r ν κ ζ) q := by
  have h₀ : HasPowerDecay (averagedError 0 f g) (p / (1 + z)) := by
    simpa only [Nat.cast_zero, mul_zero, sub_zero] using
      hg.power_averagedError hf hz hz₀ (j := 0) (by simpa using hp)
  have he := ((h₀.comp_of_rpow_le (by positivity) hC hr).nat_pow_mul d).nat_pow_mul d
  exact power_regionalIndexError (((he.of_le (by linarith)).const_mul (m * t)).const_mul 13)
    hq hν hκ hζ m

/-- In particular at a fixed fraction of the side length the
power loss is exactly the two volume factors in this estimate. -/
theorem HasStrengthPower.power_index_div (hg : HasStrengthPower g b a)
    (hf : HasPowerDecay f p) (hp : 0 ≤ p) (hz : a ≤ z) (hz₀ : 0 < z)
    (hn : 0 < n) (h : q ≤ p / (1 + z) - 2 * d) (hq : 0 ≤ q)
    (hν : HasPowerDecay ν (q + d)) (hκ : HasPowerDecay κ (q / 2))
    (hζ : HasPowerDecay ζ (q + d))
    (m t : ℝ) : HasPowerDecay (averagedIndexError d m t f g (· / n) ν κ ζ) q :=
  hg.power_index hf hp hz hz₀ (Nat.cast_nonneg _) (radius_le_div_succ hn)
    (by simpa using h) hq hν hκ hζ m t

/-- With a rapid tail every polynomially growing radius works. -/
theorem HasStrengthPower.rapid_index (hg : HasStrengthPower g b a) (hf : HasRapidDecay f)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hr : ∀ L : ℕ, ((L : ℝ) + 1) ^ ρ ≤ C * ((r L : ℝ) + 1))
    (hν : HasRapidDecay ν) (hκ : HasRapidDecay κ) (hζ : HasRapidDecay ζ)
    (d : ℕ) (m t : ℝ) : HasRapidDecay (averagedIndexError d m t f g r ν κ ζ) := by
  have h := (hg.rapid_averagedError hf 0).comp_of_succ_rpow_le hC hρ hr
  exact rapid_regionalIndexError
    ((((h.nat_pow_mul d).nat_pow_mul d).const_mul (m * t)).const_mul 13) hν hκ hζ d m

/-- No stretched-exponential exponent is lost at the index step. -/
theorem HasStrengthPower.stretched_index (hg : HasStrengthPower g b a)
    (hf : HasStretchedRate f α) (hα : 0 < α)
    (hC : 0 < C) (hρ : 0 < ρ) (hr : ∀ L : ℕ, ((L : ℝ) + 1) ^ ρ ≤ C * ((r L : ℝ) + 1))
    (hν : HasStretchedRate ν (ρ * (α / (1 + max α a))))
    (hκ : HasStretchedRate κ (ρ * (α / (1 + max α a))))
    (hζ : HasStretchedRate ζ (ρ * (α / (1 + max α a))))
    (d : ℕ) (m t : ℝ) :
    HasStretchedRate (averagedIndexError d m t f g r ν κ ζ) (ρ * (α / (1 + max α a))) := by
  have h := (hg.stretched_averagedError hf hα 0).comp_of_succ_rpow_le
    (by positivity) hC hρ.le hr
  have hβ : 0 < ρ * (α / (1 + max α a)) := by positivity
  exact stretched_regionalIndexError
    ((((h.nat_pow_mul hβ d).nat_pow_mul hβ d).const_mul (m * t)).const_mul 13) hβ hν hκ hζ d m

end ManyBody
