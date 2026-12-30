/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.RapidDecay
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# An explicit exponential profile for the exchange wire

There are `2^(2r)` labels per edge and order `2^r` gates.
The spectator cost grows only linearly in `r`.
-/

@[expose] public section

open Real

namespace ManyBody.Wire

/-- A uniform majorant for the peak strength of a single labelled term. -/
noncomputable def cap (r : ℕ) : ℝ := 32 * π * (8 * r + 9) / (2 : ℝ) ^ r

theorem cap_nonneg (r : ℕ) : 0 ≤ cap r := by unfold cap; positivity

theorem cap_antitone : Antitone cap := by
  refine antitone_nat_of_succ_le fun r ↦ ?_
  rw [cap, cap, pow_succ, Nat.cast_succ]
  field_simp
  linarith

/-- Exponential decay up to a linear factor in the cutoff. -/
noncomputable def profile (R : ℕ) : ℝ := cap ((R - 5) / 2)

theorem cap_le_profile {r R : ℕ} (h : R ≤ 2 * r + 5) : cap r ≤ profile R :=
  cap_antitone (show (R - 5) / 2 ≤ r by omega)

theorem profile_rate : HasStretchedRate profile 1 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨C, c, hC, hc, h⟩ :=
    (((hasStretchedRate_exp_rpow h₂ 1).pow_mul zero_lt_one le_rfl 1).const_mul (288 * π))
  have hcap (r : ℕ) : cap r ≤ C * exp (-(c * r)) := by
    have he := h r
    simp only [rpow_one, pow_one, abs_mul, abs_exp, abs_of_pos (by positivity : 0 < 288 * π),
      abs_of_pos (by positivity : 0 < (r : ℝ) + 1)] at he
    refine le_trans ?_ he
    rw [cap, exp_neg, mul_comm (log 2), exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
    field_simp
    linarith
  refine ⟨C * exp (3 * c), c / 2, by positivity, by positivity, fun R ↦ ?_⟩
  rw [profile, abs_of_nonneg (cap_nonneg _), rpow_one]
  refine (hcap _).trans ?_
  rw [mul_assoc, ← exp_add]
  have hR : (R : ℝ) ≤ 2 * (((R - 5) / 2 : ℕ) : ℝ) + 6 := by
    exact_mod_cast (show R ≤ 2 * ((R - 5) / 2) + 6 by omega)
  gcongr
  nlinarith

theorem profile_rapid : HasRapidDecay profile := profile_rate.hasRapidDecay zero_lt_one

theorem speed_cap_le {n r : ℕ} (hn : n ≤ 2 ^ (r + 1)) :
    16 * (n : ℝ) * (π * (4 * (↑(2 * r : ℕ) + 2) + 1)) ≤ (2 : ℝ) ^ (2 * r) * cap r := by
  have h : (n : ℝ) ≤ 2 ^ (r + 1) := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by norm_num : (0 : ℝ) ≤ 16))
    (by positivity : 0 ≤ π * (4 * (↑(2 * r : ℕ) + 2) + 1))).trans_eq ?_
  rw [cap, two_mul r, pow_add, pow_succ]
  push_cast
  field_simp
  ring

end ManyBody.Wire
