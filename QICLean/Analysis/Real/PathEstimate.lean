/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.LocalityIntegral

/-!
# Consequences of a strip integral and an area bound

The same scalar argument applies to a free energy relaxation error,
a conditional mutual information and its excess over relative entropy.
-/

@[expose] public section

open MeasureTheory
open scoped Real

namespace Real

/-- An area bound and a strip integral majorant with a prescribed
cost `x`, boundary factor `b` and number of interaction steps `m`. -/
structure PathEstimate (y x b : ℝ) (m : ℕ) : Prop where
  rate_nonneg : 0 ≤ x
  boundary_nonneg : 0 ≤ b
  area : y ≤ b * x
  far : 2 ≤ m → ∃ g : ℝ → ℝ, LocalityEnvelope g x b m ∧ (∀ t, 0 ≤ g t) ∧
    y ≤ ∫ t : ℝ, π / sinh (π * t) ^ 2 * g t

namespace PathEstimate

variable {y y' x b d : ℝ} {m : ℕ} (h : PathEstimate y x b m)
include h

theorem mono (hle : y' ≤ y) : PathEstimate y' x b m where
  rate_nonneg := h.rate_nonneg
  boundary_nonneg := h.boundary_nonneg
  area := hle.trans h.area
  far hm := by
    obtain ⟨g, hg, hn, hi⟩ := h.far hm
    exact ⟨g, hg, hn, hle.trans hi⟩

/-- All-temperature decay with an additional factor `1 / m`. -/
theorem moment (hd : 0 < d) (hlt : d < π) (hm : 2 ≤ m) :
    y ≤ b * (exp 1 * x) ^ 2 / m * pathDecay d x ^ (m - 2) * ((π / (π - d)) ^ 3 / 3) := by
  obtain ⟨g, hg, hn, hi⟩ := h.far hm
  exact hi.trans (hg.integral_le hm hd hlt hn)

/-- The power is the full separation even in the factorial estimate. -/
theorem factorial (hm : 2 ≤ m) :
    y ≤ 2 * b * m.factorial * (exp 1 * x / (π * m)) ^ m *
        ∑' n : ℕ, 1 / (n : ℝ) ^ m := by
  obtain ⟨g, hg, hn, hi⟩ := h.far hm
  exact hi.trans (hg.integral_le_factorial hm hn)

/-- Uniform decay including small separations, with a free rate parameter. -/
theorem decay (hd : 0 < d) (hlt : d < π) :
    y ≤ max (exp 2) (exp 1 ^ 2 * d / 6 * (π / (π - d)) ^ 3) *
      (b * x) * pathDecay d x ^ (m - 1) :=
  pathDecay_of_area_and_moment h.rate_nonneg h.boundary_nonneg hd hlt h.area (h.moment hd hlt)

/-- Explicit uniform rate. The decay factor is less than one at
every finite temperature. -/
theorem half_pi : y ≤ 16 * (b * x) * pathDecay (π / 2) x ^ (m - 1) :=
  pathDecay_half_pi_of_area_and_moment h.rate_nonneg h.boundary_nonneg h.area
    (h.moment (half_pos pi_pos) (half_lt_self pi_pos))

omit h in
/-- If every finite separation is admissible with the same budgets,
the error cannot be positive. -/
theorem nonpos_of_forall (hall : ∀ m, PathEstimate y x b m) : y ≤ 0 := by
  have hx := (hall 0).rate_nonneg
  have hd := half_pos pi_pos
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (pathDecay_nonneg hd hx)
    (pathDecay_lt_one hd hx)
  have hlim := ht.const_mul (16 * (b * x))
  rw [mul_zero] at hlim
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ (hall (n + 1)).half_pi)

end PathEstimate
end Real
