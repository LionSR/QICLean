/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.RapidDecay
public import QICLean.ManyBody.Dynamics.Propagation.Weight
import Mathlib.Tactic.Ring

/-!
# Optimizing propagation over the available moments

One envelope works for all orders of decay simultaneously. For each
power, take a corresponding moment. Stretched exponential inputs
admit every strictly smaller coefficient of the same exponent.
-/

@[expose] public section

open Real

namespace ManyBody

variable {f : ℕ → ℝ} {k : ℕ} {K b c a α C : ℝ}

/-- A weight for which the weighted kernel, including the polynomial
sphere factor, admits a quadratic summable majorant. -/
structure RadialMoment (f : ℕ → ℝ) (k : ℕ) where
  W : ℕ → ℝ
  C : ℝ
  radial : IsRadialWeight W
  pos : 0 < C
  bound : ∀ r, |f r| * W r * ((r : ℝ) + 1) ^ (k + 2) ≤ C

namespace RadialMoment

theorem exists_pow (hf : HasRapidDecay f) (k q : ℕ) :
    ∃ m : RadialMoment f k, m.W = fun r : ℕ ↦ ((r : ℝ) + 1) ^ q := by
  obtain ⟨C, hc, hC⟩ := hf.exists_nonneg_bound (q + (k + 2))
  refine ⟨⟨_, C + 1, IsRadialWeight.pow q, by positivity, fun r ↦ ?_⟩, rfl⟩
  rw [mul_assoc, ← pow_add]
  exact ((le_div_iff₀ (by positivity)).mp (hC r)).trans (le_add_of_nonneg_right zero_le_one)

theorem exists_stretched (hC : 0 ≤ C) (ha : 0 < a) (hac : a < c) (hα : 0 < α) (hα' : α ≤ 1)
    (hf : ∀ r, |f r| ≤ C * exp (-(c * (r : ℝ) ^ α))) (k : ℕ) :
    ∃ m : RadialMoment f k, m.W = fun r : ℕ ↦ exp (a * (r : ℝ) ^ α) := by
  obtain ⟨D, hd, hD⟩ := (hasRapidDecay_exp_rpow (sub_pos.mpr hac) hα).exists_nonneg_bound (k + 2)
  refine ⟨⟨_, C * D + 1, IsRadialWeight.stretched ha.le hα hα', by positivity,
    fun r ↦ ?_⟩, rfl⟩
  have h := hD r
  rw [abs_exp, le_div_iff₀ (by positivity)] at h
  calc
    _ ≤ C * exp (-(c * (r : ℝ) ^ α)) * exp (a * (r : ℝ) ^ α) *
        ((r : ℝ) + 1) ^ (k + 2) := by gcongr; exact hf r
    _ = C * (exp (-((c - a) * (r : ℝ) ^ α)) * ((r : ℝ) + 1) ^ (k + 2)) := by
      rw [mul_assoc C, ← exp_add, show -(c * (r : ℝ) ^ α) + a * (r : ℝ) ^ α =
        -((c - a) * (r : ℝ) ^ α) by ring, mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h hC).trans (le_add_of_nonneg_right zero_le_one)

/-- Row bound for sphere growth `K (r+1)^k`. -/
noncomputable def mass (m : RadialMoment f k) (K : ℝ) : ℝ :=
  m.C * (2 * max 1 |K|)

theorem mass_pos (m : RadialMoment f k) (K : ℝ) : 0 < m.mass K :=
  mul_pos m.pos (mul_pos zero_lt_two (lt_max_of_lt_left zero_lt_one))

/-- Cost before dividing by the weight at the desired distance. -/
noncomputable def cost (m : RadialMoment f k) (K b : ℝ) : ℝ :=
  4 * m.mass K * exp (2 * b * m.mass K)

theorem cost_pos (m : RadialMoment f k) (K b : ℝ) : 0 < m.cost K b :=
  mul_pos (mul_pos (by norm_num) (m.mass_pos K)) (exp_pos _)

end RadialMoment

/-- Best localization bound among the available weights. -/
noncomputable def rapidEnvelope (f : ℕ → ℝ) (k : ℕ) (K b : ℝ) (l : ℕ) : ℝ :=
  ⨅ m : RadialMoment f k, m.cost K b / m.W (l + 1)

theorem rapidEnvelope_nonneg (f : ℕ → ℝ) (k : ℕ) (K b : ℝ) (l : ℕ) :
    0 ≤ rapidEnvelope f k K b l :=
  Real.iInf_nonneg fun m ↦ (div_pos (m.cost_pos _ _) (m.radial.pos _)).le

theorem rapidEnvelope_le (m : RadialMoment f k) (K b : ℝ) (l : ℕ) :
    rapidEnvelope f k K b l ≤ m.cost K b / m.W (l + 1) := by
  refine ciInf_le ⟨0, ?_⟩ m
  rintro _ ⟨u, rfl⟩
  exact (div_pos (u.cost_pos _ _) (u.radial.pos _)).le

theorem HasRapidDecay.rapidEnvelope (hf : HasRapidDecay f) (k : ℕ) (K b : ℝ) :
    HasRapidDecay (ManyBody.rapidEnvelope f k K b) := by
  intro q
  obtain ⟨m, hm⟩ := RadialMoment.exists_pow hf k q
  refine ⟨m.cost K b, fun r ↦ ?_⟩
  rw [abs_of_nonneg (rapidEnvelope_nonneg _ _ _ _ _)]
  refine (rapidEnvelope_le m K b r).trans
    (div_le_div_of_nonneg_left (m.cost_pos _ _).le (by positivity) ?_)
  rw [← show m.W r = ((r : ℝ) + 1) ^ q from congrFun hm r]
  exact m.radial.mono (Nat.le_succ _)

/-- Keep the exponent and any strictly smaller coefficient. -/
theorem rapidEnvelope_le_stretched (hC : 0 ≤ C) (ha : 0 < a) (hac : a < c) (hα : 0 < α)
    (hα' : α ≤ 1) (hf : ∀ r, |f r| ≤ C * exp (-(c * (r : ℝ) ^ α))) (k : ℕ) (K b : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ l, rapidEnvelope f k K b l ≤ D * exp (-(a * ((l + 1 : ℕ) : ℝ) ^ α)) := by
  obtain ⟨m, hm⟩ := RadialMoment.exists_stretched hC ha hac hα hα' hf k
  refine ⟨m.cost K b, m.cost_pos _ _, fun l ↦ (rapidEnvelope_le m K b l).trans_eq ?_⟩
  rw [hm, exp_neg, div_eq_mul_inv]

theorem HasStretchedRate.rapidEnvelope (hf : HasStretchedRate f α) (hα : 0 < α)
    (hα' : α ≤ 1) (k : ℕ) (K b : ℝ) :
    HasStretchedRate (ManyBody.rapidEnvelope f k K b) α := by
  obtain ⟨C, c, hC, hc, h⟩ := hf
  obtain ⟨D, hD, hd⟩ := rapidEnvelope_le_stretched hC (half_pos hc) (half_lt_self hc)
    hα hα' h k K b
  refine ⟨D, c / 2, hD.le, half_pos hc, fun l ↦ ?_⟩
  rw [abs_of_nonneg (rapidEnvelope_nonneg _ _ _ _ _)]
  exact (hd l).trans (by gcongr; exact Nat.le_succ l)

end ManyBody
