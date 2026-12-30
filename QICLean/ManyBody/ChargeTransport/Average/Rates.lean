/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Average.Profiles
public import QICLean.ManyBody.ChargeTransport.Average.PowerCut
import Mathlib.Tactic.Ring

/-!
# Averaged transport at a macroscopic observation radius

The locality and transport errors have different scaling in volume.
Only the current pays another factor of the strength. For the index
theorem the locality bound is needed only on a macroscopic scale.
-/

public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {d L w K : ℕ} {m b M t α δ ε η : ℝ} {j : Fin d}

variable [NeZero L] {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)}
  {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}

variable {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {Ua : ZMod L → ℝ → Matrix (Config X) (Config X) ℂ}
variable {n : ℕ} {f g : ℕ → ℝ} {κ z p : ℝ}

/-- An estimate uniform over all observation radii and disjoint strip
half widths at least `L/n`. The same functions work simultaneously for
power decay, rapid decay and stretched-exponential rates. -/
theorem IsChargeDrive.torus_of_averagedRadius
    (hΦ : IsChargeDrive Φ q U) (j : Fin d) (hw : w + w < L / 2)
    (hm : ∀ v, ‖q v‖ ≤ m) (hn : L / n ≤ w)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1,
      HasAveragedBound (torusGraph d L) T (Φ s).multiWeight f g)
    (hUa : ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
      IsRegionalFlow Φ (torusStrip j a w) (Ua a))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ S, ∀ A ∈ supportedOperators X S, ∀ l ≥ L / n,
      ‖(U t)ᴴ * A * U t - regionExpectation (graphNeighborhood (torusGraph d L) S l)
        ((U t)ᴴ * A * U t)‖ ≤ ‖A‖ * S.card * (2 * t * scaledAveragedError d 0 0 f g (· / n) L)) ∧
    ‖chargeIncrement q (halfTorus j) (U t) - chargeIncrement q (halfTorus j) (Ua 0 t) -
      chargeIncrement q (halfTorus j) (Ua ((L / 2 : ℕ) : ZMod L) t)‖ ≤
      m * t * scaledAveragedError d 0 d f g (· / n) L ∧
    ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
      ‖(Ua a t)ᴴ * regionalCurrent (Φ t) q (halfTorus j) (torusStrip j a w) * Ua a t -
        (U t)ᴴ * regionalCurrent (Φ t) q (halfTorus j) (torusStrip j a w) * U t‖ ≤
        m * scaledAveragedError d 1 d f g (· / n) L := by
  have h := hΦ.torus_of_averagedStrength j hw hm hb hUa ht
  have hm₀ := (norm_nonneg _).trans (hm 0)
  have ht₀ := ht.1
  refine ⟨?_, ?_, ?_⟩
  · intro S A hA l hl
    simp only [scaledAveragedError, pow_zero, one_mul]
    exact (h.locality S A hA l).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (averagedEnvelope_antitone _ _ _ _ _ (Nat.succ_le_succ hl))
        (by positivity)) (by positivity))
  · refine h.increment.trans ?_
    rw [scaledAveragedError, mul_right_comm m (_ ^ d), mul_assoc (m * t)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (averagedEnvelope_antitone _ _ _ _ _ (Nat.succ_le_succ hn)) (by positivity)) (by positivity)
  intro a ha
  refine (h.current a ha).trans ?_
  rw [scaledAveragedError, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (averagedEnvelope_antitone _ _ _ _ _ (Nat.succ_le_succ hn)) (by positivity)) (by positivity)

/-- Explicit exponents for the three errors, with the time, charge
and observable factors kept outside the profiles. -/
theorem HasStrengthPower.strip_powers (hg : HasStrengthPower g b κ) (hf : HasPowerDecay f p)
    (hp : κ ≤ p) (hz : κ ≤ z) (hz₀ : 0 < z) (hn : 0 < n) (d : ℕ) :
    HasPowerDecay (scaledAveragedError d 0 0 f g (· / n)) (p / (1 + z) - d) ∧
    HasPowerDecay (scaledAveragedError d 0 d f g (· / n)) (p / (1 + z) - 2 * d) ∧
    HasPowerDecay (scaledAveragedError d 1 d f g (· / n)) ((p - κ) / (1 + z) - 2 * d) := by
  have hp₀ : κ * (0 : ℕ) ≤ p := by simpa using hg.exponent.trans hp
  have hp₁ : κ * (1 : ℕ) ≤ p := by simpa using hp
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero, zero_add, mul_one,
    two_mul] using And.intro (hg.power_div hf hz hz₀ hp₀ hn 0 d)
      (And.intro (hg.power_div hf hz hz₀ hp₀ hn d d) (hg.power_div hf hz hz₀ hp₁ hn d d))

end ManyBody
