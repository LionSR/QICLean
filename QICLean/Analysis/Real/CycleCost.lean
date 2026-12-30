/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Odd cycle constants

The power response on a cycle of length `2p+1` admits a loss of
at most `1/(p(1+(1+1/p)^k))` relative to an integral matching.
Bernoulli's inequality gives a convenient uniform majorant.
-/

@[expose] public section

namespace Real

variable {p k : ℕ} {c : ℝ}

/-- Relative excess allowed by the power mean estimate for an
odd cycle of length `2p+1`. -/
noncomputable def cycleExcess (p k : ℕ) : ℝ :=
  1 / (p * (1 + (1 + 1 / (p : ℝ)) ^ k))

theorem cycleExcess_nonneg (p k : ℕ) : 0 ≤ cycleExcess p k := by
  unfold cycleExcess
  positivity

theorem cycleExcess_le_iff (hp : 0 < p) :
    cycleExcess p k ≤ c ↔ 1 ≤ c * (p * (1 + (1 + 1 / (p : ℝ)) ^ k)) :=
  div_le_iff₀ (by positivity)

theorem cycleExcess_le (hp : 0 < p) (k : ℕ) :
    cycleExcess p k ≤ 1 / (2 * (p : ℝ) + k) := by
  have h₀ : (0 : ℝ) < p := by exact_mod_cast hp
  unfold cycleExcess
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc
    _ = p * (1 + (1 + (k : ℝ) * (1 / p))) := by field_simp; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / p by positivity]) k)) h₀.le

/-- A bound on the relative loss for all odd cycles of length at
least five. Shorter orbits have no loss. -/
def IsCycleBound (k : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ p : ℕ, 2 ≤ p → cycleExcess p k ≤ c

theorem isCycleBound_reciprocal (k : ℕ) : IsCycleBound k (1 / (k + 4 : ℝ)) := by
  refine ⟨by positivity, fun p hp ↦ (cycleExcess_le (by omega : 0 < p) k).trans ?_⟩
  exact one_div_le_one_div_of_le (by positivity) (by
    linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp])

end Real
