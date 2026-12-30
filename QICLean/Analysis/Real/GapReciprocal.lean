/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.DenomEstimate
public import QICLean.Analysis.Real.PowerSlope

/-!
# Two terms for the cycle excess

Translate the reciprocal estimates to an explicit error at most
`3 c / k³` for the forward response ratio. Only a maximizing ring
and one rounded even trial are needed.
-/

@[expose] public section

namespace Real

variable {p k : ℕ}

/-- First two terms of the worst relative excess at high order. -/
noncomputable def responseExpansion (k : ℕ) : ℝ :=
  cycleConstant / k + cycleRate * cycleConstant / (2 * (k : ℝ) ^ 2)

private theorem rescale (hk : 0 < k) (r : ℝ) :
    (k : ℝ) ^ 2 * (responseExpansion k + r * cycleConstant / (k : ℝ) ^ 3) =
      cycleConstant * (k + cycleRate / 2 + r / k) := by
  unfold responseExpansion
  field_simp

/-- The explicit rounded construction approaches the two-term
formula from within a cubic error. -/
theorem NearCycle.excess_lower (h : NearCycle p k) :
    responseExpansion k - 3 * cycleConstant / (k : ℝ) ^ 3 ≤ cycleExcess p k := by
  have hk : 0 < k := by have := h.order; omega
  have hd := cycleDenom_pos h.pos k
  rw [cycleExcess_eq, le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < k ^ 2)
  rw [← mul_assoc, mul_one, sub_eq_add_neg, ← neg_div, ← neg_mul, rescale hk]
  let D := cycleConstant * cycleDenom p k
  have hD : 0 < D := mul_pos cycleConstant_pos hd
  have hh := mul_le_mul_of_nonneg_right h.denom_upper hD.le
  change D * D ≤ _ at hh
  rw [neg_div, mul_right_comm]
  change D * _ ≤ _
  linarith only [hh, sq_nonneg ((k : ℝ) - D)]

private theorem upper_aux {K b D : ℝ} (hk : 16 ≤ K) (hb : 0 ≤ b) (hb' : b ≤ 2 / 3)
    (hd : K - b - 3 / 2 / K ≤ D) : K ^ 2 ≤ D * (K + b + 3 / K) := by
  have hk' : 0 < K := by linarith
  have hh : 3 / K ≤ 1 / 3 := (div_le_iff₀ hk').mpr (by linarith)
  have hl : 3 / 2 / K ≤ 1 / 3 := (div_le_iff₀ hk').mpr (by linarith)
  have h₁ : b + 3 / 2 / K ≤ 1 := by linarith
  have h₂ : b + 3 / K ≤ 1 := by linarith
  have h₃ := mul_le_mul h₁ h₂ (by positivity) zero_le_one
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (by positivity))
  have he : (K - b - 3 / 2 / K) * (K + b + 3 / K) =
      K ^ 2 + 3 / 2 - (b + 3 / 2 / K) * (b + 3 / K) := by
    field_simp
    ring
  rw [he]
  linarith only [h₃]

/-- The matching upper estimate for all half-lengths at least
half the derivative order. -/
theorem cycleExcess_upper (hk : 16 ≤ k) (hp : k ≤ 2 * p) :
    cycleExcess p k ≤ responseExpansion k + 3 * cycleConstant / (k : ℝ) ^ 3 := by
  have hk' : 0 < k := by omega
  have hd := cycleDenom_pos (by omega : 0 < p) k
  rw [cycleExcess_eq, div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < k ^ 2)
  rw [← mul_assoc, mul_one, rescale hk', mul_right_comm]
  exact upper_aux (by exact_mod_cast hk) (half_pos cycleRate_pos).le
    (by linarith only [cycleRate_le_four_thirds]) (cycleDenom_lower hk' hp)

/-- A ring attaining the global optimum lies in the valid range
of the upper estimate. -/
theorem cycleLoss_upper_of_dominates (hk : 16 ≤ k) (hp : 2 ≤ p)
    (hb : ∀ j, 0 < j → cycleExcess (2 * j) k ≤ cycleLoss p k) :
    cycleLoss p k ≤ responseExpansion k + 3 * cycleConstant / (k : ℝ) ^ 3 := by
  have hl := (cycle_critical hp (by omega) hb).1
  rw [lt_sub_comm, div_lt_iff₀ cycleRate_pos] at hl
  have hh := mul_le_mul_of_nonneg_left cycleRate_le_four_thirds
    (by positivity : 0 ≤ (p : ℝ) + 4)
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have h : (k : ℝ) ≤ 2 * p := by linarith only [hl, hh, hk']
  exact (cycleLoss_le _ _).trans (cycleExcess_upper hk (by exact_mod_cast h))

end Real
