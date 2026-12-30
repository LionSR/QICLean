/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DiameterTail
public import QICLean.ManyBody.Dynamics.Propagation.Weight
import Mathlib.Tactic.Ring

/-!
# Summation by parts for diameter tails

The difference of two successive ball volumes is one dimension
smaller. This saves a full power of the cutoff when a bound is
given for a tail rather than for the terms in one diameter shell.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {V ι : Type*} [Fintype ι] {G : SimpleGraph V} {T : ι → Finset V}
  {a g : ι → ℝ} {w f : ℕ → ℝ} {K N : ℕ} {B : ℝ}

/-- Finite summation by parts, from diameter `K` up to cap `N`. -/
noncomputable def diameterSum (w f : ℕ → ℝ) (K N : ℕ) : ℝ :=
  w K * f K + ∑ r ∈ Ico K N, (w (r + 1) - w r) * f (r + 1)

theorem diameterSum_mono (hw : Monotone w) (hw₀ : 0 ≤ w K)
    {f' : ℕ → ℝ} (hf : ∀ r, K ≤ r → f r ≤ f' r) :
    diameterSum w f K N ≤ diameterSum w f' K N :=
  add_le_add (mul_le_mul_of_nonneg_left (hf _ le_rfl) hw₀) (sum_le_sum fun _ hr ↦
    mul_le_mul_of_nonneg_left (hf _ ((mem_Ico.mp hr).1.trans (Nat.le_succ _)))
      (sub_nonneg.mpr (hw (Nat.le_succ _))))

theorem diameterSum_const_mul (w f : ℕ → ℝ) (K N : ℕ) (B : ℝ) :
    diameterSum w (fun r ↦ B * f r) K N = B * diameterSum w f K N := by
  simp only [diameterSum, mul_left_comm _ B, ← mul_sum, mul_add]

theorem diameterTail_mul_capDistance (hKN : K ≤ N) :
    diameterTail G T (fun i ↦ a i * w (capDistance N (supportDiameter G (T i)))) K =
      diameterSum w (diameterTail G T a) K N := by
  induction N, hKN using Nat.le_induction with
  | base =>
    rw [diameterSum, Ico_self, sum_empty, add_zero, diameterTail, diameterTail, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [capDistance_of_le (mem_filter.mp hi).2, mul_comm]
  | succ N hN ih =>
    unfold diameterSum at ih
    rw [diameterSum, sum_Ico_succ_top hN, ← add_assoc, ← ih]
    simp only [diameterTail, sum_filter]
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    let d := supportDiameter G (T i)
    by_cases hd : ((N + 1 : ℕ) : ℕ∞) ≤ d
    · have hd' : (N : ℕ∞) ≤ d := (Nat.cast_le.mpr (Nat.le_succ _)).trans hd
      have hd₀ : (K : ℕ∞) ≤ d := (Nat.cast_le.mpr hN).trans hd'
      rw [ite_eq_left hd₀, ite_eq_left hd₀, ite_eq_left hd, capDistance_of_le hd,
        capDistance_of_le hd']
      ring
    have he : d ≤ (N : ℕ∞) := by
      have h := lt_of_not_ge hd
      rwa [Nat.cast_succ, ENat.lt_add_one_iff (ENat.natCast_ne_top N)] at h
    have he' : d ≤ ((N + 1 : ℕ) : ℕ∞) := he.trans (Nat.cast_le.mpr (Nat.le_succ _))
    rw [ite_eq_right hd, mul_zero, add_zero]
    rw [capDistance, capDistance, min_eq_left he, min_eq_left he']

/-- Price arbitrary costs by a monotone diameter majorant. -/
theorem diameterTail_mul_le_diameterSum (ha : ∀ i, 0 ≤ a i)
    (hw : Monotone w) (hw₀ : 0 ≤ w K) (hKN : K ≤ N)
    (hg : ∀ i, (K : ℕ∞) ≤ supportDiameter G (T i) →
      g i ≤ w (capDistance N (supportDiameter G (T i))))
    (hf : ∀ r, K ≤ r → diameterTail G T a r ≤ B * f r) :
    diameterTail G T (fun i ↦ a i * g i) K ≤ B * diameterSum w f K N := by
  rw [← diameterSum_const_mul]
  refine le_trans ?_ (diameterSum_mono hw hw₀ hf)
  rw [← diameterTail_mul_capDistance hKN]
  exact sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hg i (mem_filter.mp hi).2) (ha i)

end ManyBody
