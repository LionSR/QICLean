/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.ThermalResponseBond
public import QICLean.Analysis.Real.TiltCurvature

/-!
# Best robust decoupling constants at each coupling strength

The upper bounds apply to arbitrary finite systems. The converse
uses only two classical spins at two temperatures of the same
norm-one interaction.
-/

@[expose] public section

open Real

namespace ManyBody

variable {t a b c : ℝ}

/-- **Optimal cost at every slope.** The binary maximum cannot be
improved even for genuine thermal cuts with both marginals flat. -/
theorem thermalPair_affine_iff (ht : 0 ≤ t) (ha : 0 ≤ a) :
    (∀ d E : ℝ, IsThermalPair t d E → d * a - E ≤ c) ↔ tiltCost t a ≤ c := by
  constructor
  · intro h
    rcases ha.eq_or_lt with rfl | ha
    · simpa using h _ _ (SumBond.thermalPair_tilt ht le_rfl 1 0 (Nat.zero_le _))
    have hp := Set.Ioo_subset_Icc_self (tiltWeight_spec ht ha).1
    exact le_of_rational_degeneracies hp (continuousAt_tiltPenalty hp t a) fun n m _ hm ↦ by
      simpa only [sub_sub_cancel] using h _ _ (SumBond.thermalPair_tilt ht ha.le n m hm)
  exact fun h _ _ hd ↦ (hd.affine ha).trans h

/-- **Optimal square-root coefficient** at each field, including
zero. The intercept is the worst equilibrium distance. -/
theorem thermalPair_distance_iff (ht : 0 ≤ t) (hb : 0 ≤ b) :
    (∀ d E : ℝ, IsThermalPair t d E → d ≤ 2 * tanh (t / 2) + b * √(2 * E)) ↔
      1 / cosh (t / 2) ≤ b := by
  constructor
  · intro h
    refine (tiltCost_le_quadratic_iff ht hb).mp fun a ha ↦
      (thermalPair_affine_iff ht ha).mp fun d E hd ↦
        mul_sub_le_of_le_sqrt ha hd.bounds.2.2 (h d E hd)
  intro h d E hd
  refine hd.distance.trans (add_le_add le_rfl ?_)
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right h (sqrt_nonneg _)

end ManyBody
