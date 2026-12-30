/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.KaluzaRemainder
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict sign and mass for the odd reciprocal sequence

The uniform measure on the unit interval has even moments `1/(2n+1)`.
Their reciprocal series has strictly negative nonconstant coefficients
whose absolute values sum to exactly one.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Real

/-- Strict sign for strictly increasing consecutive ratios. -/
theorem IsDecreasingLogConvex.kaluza_pos {a : ℕ → ℝ} (ha : IsDecreasingLogConvex a)
    (hs : ∀ k : ℕ, a (k + 1) * a (k + 1) < a k * a (k + 2)) (n : ℕ) :
    0 < kaluzaCoeff a n := by
  have hc : 0 < kaluzaCoeff a 0 := by rw [kaluzaCoeff_eq]; simpa using ha.pos 1
  cases n with
  | zero => exact hc
  | succ n =>
    rw [kaluzaCoeff_eq, sub_pos]
    apply lt_of_mul_lt_mul_right _ (ha.pos (n + 1)).le
    rw [sum_mul]
    calc
      _ < ∑ i ∈ range (n + 1), kaluzaCoeff a i * a (n - i) * a (n + 1 + 1) := by
        apply sum_lt_sum
        · intro i hi
          have := mem_range.mp hi
          rw [show n + 1 - i = n - i + 1 by omega, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (ha.ratio (by omega)) (ha.kaluza_nonneg i)
        · refine ⟨0, mem_range.mpr (by omega), ?_⟩
          rw [Nat.sub_zero, Nat.sub_zero, mul_assoc, mul_assoc]
          exact mul_lt_mul_of_pos_left (hs n) hc
      _ = _ := by rw [← sum_mul, ha.kaluza_convolution, mul_comm]

/-- The coefficients in the odd expansion of the log ratio after
extracting twice the argument. -/
noncomputable def oddMoment (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) + 1)

/-- The odd reciprocal sequence satisfies Kaluza's hypotheses. -/
theorem oddMoment_logConvex : IsDecreasingLogConvex oddMoment where
  initial := by norm_num [oddMoment]
  pos := fun i => by unfold oddMoment; positivity
  antitone := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  ratio := by
    intro i j hij
    have h : (i : ℝ) ≤ j := by exact_mod_cast hij
    unfold oddMoment
    push_cast
    field_simp
    nlinarith

/-- Every order gives a strict correction. -/
theorem oddMoment_kaluza_pos (n : ℕ) : 0 < kaluzaCoeff oddMoment n := by
  refine oddMoment_logConvex.kaluza_pos ?_ n
  intro i
  unfold oddMoment
  push_cast
  field_simp
  nlinarith

/-- Divergence at one follows from the harmonic series. -/
theorem not_summable_oddMoment : ¬ Summable oddMoment := by
  intro hs
  apply not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  apply (hs.mul_left 2).of_nonneg_of_le
  · intro i
    positivity
  · intro i
    unfold oddMoment
    push_cast
    field_simp
    linarith

/-- The total mass of all corrections is one. -/
theorem oddMoment_kaluza_tsum : ∑' i, kaluzaCoeff oddMoment i = 1 :=
  oddMoment_logConvex.kaluza_tsum_eq_one not_summable_oddMoment

/-- The first three correction coefficients. -/
theorem oddMoment_kaluza_first :
    kaluzaCoeff oddMoment 0 = 1 / 3 ∧ kaluzaCoeff oddMoment 1 = 4 / 45 ∧
      kaluzaCoeff oddMoment 2 = 44 / 945 := by
  have h₀ : kaluzaCoeff oddMoment 0 = 1 / 3 := by
    rw [kaluzaCoeff_eq]
    norm_num [oddMoment]
  have h₁ : kaluzaCoeff oddMoment 1 = 4 / 45 := by
    rw [kaluzaCoeff_eq]
    norm_num [h₀, oddMoment]
  refine ⟨h₀, h₁, ?_⟩
  rw [kaluzaCoeff_eq]
  norm_num [sum_range_succ, h₀, h₁, oddMoment]

end Real
