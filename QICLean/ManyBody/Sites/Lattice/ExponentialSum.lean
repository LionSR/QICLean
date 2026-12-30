/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.GeometricSum
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal uniform mass of an exponential kernel on tori

The infinite-lattice row mass is the least upper bound over
periods, even when testing only cubes of even side length.
-/

public section

open Real Finset Filter

namespace ManyBody

variable {q a : ℝ} {d : ℕ}

theorem cycleSum_even_eq (hq : q < 1) (k : ℕ) :
    cycleSum (2 * k) q = (1 + q) / (1 - q) * (1 - q ^ k) := by
  rw [cycleSum_even, geom_sum_eq hq.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  ring

theorem cycleSum_le (hq : 0 ≤ q) (h₁ : q < 1) (n : ℕ) :
    cycleSum n q ≤ (1 + q) / (1 - q) := by
  have ht : 1 ≤ (1 + q) / (1 - q) := by rw [le_div_iff₀ (by linarith)]; linarith
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, cycleSum_even_eq h₁]
    exact mul_le_of_le_one_right (zero_le_one.trans ht) (sub_le_self _ (by positivity))
  rw [hk, cycleSum_odd, ← cycleSum_even, cycleSum_even_eq h₁]
  nlinarith [mul_le_mul_of_nonneg_right ht (pow_nonneg hq k)]

/-- The uniform row bound is approached on even cubic tori. -/
theorem tendsto_cycleSum_pow (hq : 0 ≤ q) (h₁ : q < 1) (d : ℕ) :
    Tendsto (fun k : ℕ ↦ cycleSum (2 * k) q ^ d) atTop (nhds (((1 + q) / (1 - q)) ^ d)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hq h₁
  simpa only [cycleSum_even_eq h₁, sub_zero, mul_one] using
    (((tendsto_const_nhds (x := (1 + q) / (1 - q))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h)).pow d)

theorem cycleSum_exp_le (ha : 0 < a) (n : ℕ) :
    cycleSum n (exp (-a)) ≤ 1 + 2 / (exp a - 1) := by
  have h := one_lt_exp_iff.mpr ha
  refine (cycleSum_le (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)) n).trans_eq ?_
  rw [exp_neg]
  have hp := exp_pos a
  have hp' : 0 < exp a - 1 := by linarith
  field_simp
  ring

namespace rectangularTorusGraph

variable {L : Fin d → ℕ} [∀ i, NeZero (L i)]

/-- Exact row sum, including both parities and collapsed directions. -/
theorem sum_exp_neg_dist (x : ∀ i, ZMod (L i)) (a : ℝ) :
    ∑ y, exp (-(a * (rectangularTorusGraph L).dist x y)) =
      ∏ i, cycleSum (L i) (exp (-a)) := by
  rw [← sum_pow_edist x]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← exp_natCast_mul, mul_neg, mul_comm]
  rfl

theorem sum_exp_neg_dist_le (x : ∀ i, ZMod (L i)) (ha : 0 < a) :
    ∑ y, exp (-(a * (rectangularTorusGraph L).dist x y)) ≤ (1 + 2 / (exp a - 1)) ^ d := by
  rw [sum_exp_neg_dist]
  refine le_trans (b := ∏ _i : Fin d, (1 + 2 / (exp a - 1))) ?_ (by simp)
  refine prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ cycleSum_exp_le ha (L i)
  unfold cycleSum
  exact sum_nonneg fun _ _ ↦ by positivity

theorem sum_exp_neg_dist_le_pow (x : ∀ i, ZMod (L i)) (ha : 0 < a) :
    ∑ y, exp (-(a * (rectangularTorusGraph L).dist x y)) ≤ (1 + 2 / a) ^ d := by
  refine (sum_exp_neg_dist_le x ha).trans ?_
  have h : a ≤ exp a - 1 := by linarith [add_one_le_exp a]
  have he := ha.trans_le h
  gcongr

end rectangularTorusGraph

end ManyBody
