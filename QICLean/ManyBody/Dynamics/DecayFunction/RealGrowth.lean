/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction.Factor
public import QICLean.ManyBody.Dynamics.DecayFunction.StrictStretch
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

/-!
# Uniform decay functions for real sphere-growth exponents

Only the ordinary exponential endpoint needs the summable-power
hypothesis. Rounding up the dimension in an auxiliary bound does
not affect the power in the localization theorem.
-/

@[expose] public section

open Finset Real

namespace ManyBody

universe u

variable {c₀ α p₀ k : ℝ}

private theorem exists_isDecayFunction_of_real_power (K : ℝ)
    (hp₀ : 0 ≤ p₀) (hk : k + 1 < p₀) (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ N C : ℝ, 0 < N ∧ 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (∀ x (r : ℕ), ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
        K * ((r : ℝ) + 1) ^ k) →
      IsDecayFunction G (stretchedDecayFunction 0 α p₀) N C := by
  let f := fun r : ℕ ↦ 1 / ((r : ℝ) + 1) ^ (p₀ - k)
  have hs : Summable f := by
    have h := (summable_one_div_nat_add_rpow 1 (p₀ - k)).mpr (by linarith)
    simpa only [show ∀ n : ℕ, |(n : ℝ) + 1| = n + 1 from
      fun n ↦ abs_of_pos (by positivity)] using h
  have hf : ∀ n, 0 ≤ f n := fun _ ↦ by unfold f; positivity
  let N := |K| * ∑' r, f r
  have hN : 0 ≤ N := mul_nonneg (abs_nonneg _) (tsum_nonneg hf)
  refine ⟨N + 1, 2 ^ p₀ * (2 * (N + 1)), by positivity, by positivity,
    fun G hG ↦ isDecayFunction_stretchedDecayFunction_of_sum_le le_rfl hα hα' hp₀ fun x ↦ ?_⟩
  refine sum_edist_le_of_card_sphere_le (g := fun r ↦ |K| * f r)
    x (hG x) (stretchedDecayFunction_nonneg _ _ _) (stretchedDecayFunction_top _ _ _) ?_ ?_
  · intro r
    rw [stretchedDecayFunction_natCast, zero_mul, neg_zero, exp_zero]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)) (by positivity)) ?_
    unfold f
    rw [rpow_sub (by positivity), one_div_div, mul_assoc, mul_one_div]
  · intro n
    rw [← mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun i _ ↦ hf i) (abs_nonneg K))
      (le_add_of_nonneg_right zero_le_one)

/-- The constants depend on the lower rate and power, never on their excess.
The sphere dimension is real and the strict stretch permits `p₀ = 0`. -/
theorem exists_isDecayFunction_real_growth (K : ℝ) (hc₀ : 0 < c₀)
    (hα : 0 < α) (hα' : α ≤ 1) (hp₀ : 0 ≤ p₀) (hk : α < 1 ∨ k + 1 < p₀) :
    ∃ N C : ℝ, 0 < N ∧ 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (∀ x (r : ℕ), ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
        K * ((r : ℝ) + 1) ^ k) →
      ∀ {c p : ℝ}, c₀ ≤ c → p₀ ≤ p →
        IsDecayFunction G (stretchedDecayFunction c α p) N C := by
  rcases hk with ha | hk
  · obtain ⟨N, hN, h⟩ := exists_isDecayFunction_of_strict_stretch.{u} |K| ⌈k⌉₊ hc₀ hα ha
    refine ⟨N, 2 * N, hN, by positivity, fun G hG c p hc hp ↦
      h G (fun x r ↦ (hG x r).trans ?_) hc (hp₀.trans hp)⟩
    rw [← rpow_natCast]
    exact mul_le_mul (le_abs_self _) (rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil _))
      (by positivity) (abs_nonneg _)
  obtain ⟨N, C, hN, hC, h⟩ := exists_isDecayFunction_of_real_power.{u} K hp₀ hk hα hα'
  exact ⟨N, C, hN, hC, fun G hG _ _ hc hp ↦
    (h G hG).stretched_mono hα hα' (hc₀.le.trans hc) hp⟩

end ManyBody
