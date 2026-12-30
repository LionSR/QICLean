/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.TransportBound
public import QICLean.ManyBody.ChargeTransport.CircleCover
import QICLean.ManyBody.Dynamics.PowerDecay
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import Mathlib.Tactic.Ring

/-!
# Uniform propagation and transport errors on tori

Use the sharp sphere degree `d-1` and the full half width `L/8`.
The transport envelope costs one volume factor. Both envelopes
preserve every stretched exponent in `(0,1]` of the input.
-/

@[expose] public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {d L : ℕ} {F : ℕ∞ → ℝ} {b b₁ m t α : ℝ}

/-- The common one-site envelope for `d`-dimensional tori. -/
noncomputable def torusPropagation (d : ℕ) (F : ℕ∞ → ℝ) (b₁ : ℝ) : ℕ → ℝ :=
  rapidEnvelope (fun r : ℕ ↦ F r) (d - 1) (max 1 (2 * (d : ℝ))) (b₁ + 1 / 2)

/-- Transport costs the volume times the one-site profile at strip scale. -/
noncomputable def torusTransport (d : ℕ) (F : ℕ∞ → ℝ) (b₁ m : ℝ) (L : ℕ) : ℝ :=
  |m| * ((L : ℝ) ^ d * torusPropagation d F b₁ (L / 8))

theorem torusPropagation_nonneg (d : ℕ) (F : ℕ∞ → ℝ) (b₁ : ℝ) (l : ℕ) :
    0 ≤ torusPropagation d F b₁ l := rapidEnvelope_nonneg _ _ _ _ _

theorem torusTransport_nonneg (d : ℕ) (F : ℕ∞ → ℝ) (b₁ m : ℝ) (L : ℕ) :
    0 ≤ torusTransport d F b₁ m L :=
  mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (torusPropagation_nonneg _ _ _ _))

theorem hasRapidDecay_torusPropagation (hF : HasRapidDecay (fun r : ℕ ↦ F r)) (d : ℕ) (b₁ : ℝ) :
    HasRapidDecay (torusPropagation d F b₁) :=
  hF.rapidEnvelope _ _ _

theorem hasRapidDecay_torusTransport (hF : HasRapidDecay (fun r : ℕ ↦ F r)) (d : ℕ) (b₁ m : ℝ) :
    HasRapidDecay (torusTransport d F b₁ m) := by
  apply HasRapidDecay.const_mul
  have h : HasRapidDecay (fun n ↦ torusPropagation d F b₁ (n / 8)) :=
    (hasRapidDecay_torusPropagation hF d b₁).div_two_pow 3
  apply (h.pow_mul d).mono
  intro n
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ d),
    abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) ^ d)]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

theorem HasStretchedRate.div_two_pow {f : ℕ → ℝ} (hf : HasStretchedRate f α) (hα : 0 < α)
    (hα' : α ≤ 1) (n : ℕ) : HasStretchedRate (fun l ↦ f (l / 2 ^ n)) α := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    have h := ih.comp_of_le hα hα' (φ := fun r ↦ r / 2) (by intro r; omega)
    simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using h

theorem hasStretchedRate_torusPropagation
    (hF : HasStretchedRate (fun r : ℕ ↦ F r) α) (hα : 0 < α) (hα' : α ≤ 1)
    (d : ℕ) (b₁ : ℝ) : HasStretchedRate (torusPropagation d F b₁) α :=
  hF.rapidEnvelope hα hα' _ _ _

theorem hasStretchedRate_torusTransport
    (hF : HasStretchedRate (fun r : ℕ ↦ F r) α) (hα : 0 < α) (hα' : α ≤ 1)
    (d : ℕ) (b₁ m : ℝ) : HasStretchedRate (torusTransport d F b₁ m) α := by
  apply HasStretchedRate.const_mul
  have h : HasStretchedRate (fun n ↦ torusPropagation d F b₁ (n / 8)) α :=
    (hasStretchedRate_torusPropagation hF hα hα' d b₁).div_two_pow hα hα' 3
  apply (h.pow_mul hα hα' d).mono
  intro n
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ d),
    abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) ^ d)]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

/-- The coefficient in the stretched rate may be taken arbitrarily
close to that of the input at the full geometric separation scale. -/
theorem torusTransport_le_stretched {C c a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hac : a < c)
    (hα : 0 < α) (hα' : α ≤ 1)
    (hF : ∀ r : ℕ, |F r| ≤ C * exp (-(c * (r : ℝ) ^ α))) (d : ℕ) (b₁ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m : ℝ) (L : ℕ), torusTransport d F b₁ m L ≤
      |m| * ((L : ℝ) ^ d * (D * exp (-(a * ((L / 8 + 1 : ℕ) : ℝ) ^ α)))) := by
  obtain ⟨D, hD, h⟩ := rapidEnvelope_le_stretched (f := fun r : ℕ ↦ F r) hC ha hac hα hα'
    hF (d - 1) (max 1 (2 * (d : ℝ))) (b₁ + 1 / 2)
  exact ⟨D, hD, fun _ _ ↦ mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h _) (by positivity)) (abs_nonneg _)⟩

theorem hasStretchedRate_stretchedDecayFunction {c p : ℝ} (hc : 0 < c) (α : ℝ) (hp : 0 ≤ p) :
    HasStretchedRate (fun r : ℕ ↦ stretchedDecayFunction c α p r) α := by
  refine ⟨1, c, zero_le_one, hc, fun r ↦ ?_⟩
  rw [abs_of_nonneg (stretchedDecayFunction_nonneg _ _ _ _), stretchedDecayFunction_natCast,
    one_mul]
  exact div_le_self (exp_pos _).le (one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) hp)

end ManyBody
