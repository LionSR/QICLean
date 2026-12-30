/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.ProfileNull

/-!
# Sharp sitewise perturbation coefficient on a fixed family

The exact constant depends just on the largest even size inside any
one support. The same witness handles all positive orders, for any
optimization between the integral and fractional values.
-/

@[expose] public section

open Finset

namespace Incidence

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {b : V → ℝ} {k : ℕ} {F : (V → ℝ) → ℝ} {f g : V → ℝ}
variable [Fintype V] {n : ℕ}

theorem IsPowerProfile.le_arity (h : IsPowerProfile T 1 k F)
    (ht : ∀ i, 2 * ((T i).card / 2) ≤ n) (f : V → ℝ) (c : ℝ) :
    F f ≤ (n : ℝ) ^ (k - 1) * ∑ x, |f x - c| ^ k := by
  have hp := cover_of_arity (T := T) (r := fun _ ↦ n) (fun i _ _ ↦ ht i) h.1 f c
  simpa only [Pi.one_apply, one_mul, mul_sum] using
    h.le_on (fun i ↦ subset_univ (T i)) hp

theorem IsPowerProfile.stability_uniform (h : IsPowerProfile T 1 k F)
    (ht : ∀ i, 2 * ((T i).card / 2) ≤ n) (f g : V → ℝ) (c : ℝ) :
    |h.root f - h.root g| ^ k ≤ (n : ℝ) ^ (k - 1) * ∑ x, |f x - g x - c| ^ k := by
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_map_le_sub h.root _ _) k).trans ?_
  rw [h.root_pow]
  exact h.le_arity ht (f - g) c

/-- One perturbation optimizes both power profiles for every order,
irrespective of how all other supports intersect it. -/
theorem exists_profiles_extremizer (ht : ∀ i, 2 * ((T i).card / 2) ≤ n)
    (ha : ∃ i, 2 * ((T i).card / 2) = n) :
    ∃ f : V → ℝ, ∀ k : ℕ, 0 < k →
      (∑ x, |f x| ^ k) = n ∧ integralProfile T k f = (n : ℝ) ^ k ∧
        fractionalProfile T 1 k f = (n : ℝ) ^ k := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨f, hz, hf, he⟩ := (T i).exists_medianCost_power_extremizer
  rw [hi] at hf he
  refine ⟨f, fun k hk ↦ ?_⟩
  have hs : ∑ x, |f x| ^ k = n := by
    rw [← sum_subset (subset_univ (T i)) (fun x _ hx ↦ by
      rw [hz x hx, abs_zero, zero_pow hk.ne']), he k hk]
  have hl := medianCost_pow_le_integralProfile T hk f i
  rw [hf] at hl
  have hm := (integralProfile_optimal T hk).le_fractional f
  have hu := (fractionalProfile_optimal (b := 1) T (fun _ ↦ zero_le_one) hk).le_arity ht f 0
  simp only [sub_zero, hs, pow_sub_one_mul hk.ne'] at hu
  exact ⟨hs, le_antisymm (hm.trans hu) hl, le_antisymm hu (hl.trans hm)⟩

/-- Exact coefficient in the powered perturbation inequality. -/
theorem IsPowerProfile.stability_iff (h : IsPowerProfile T 1 k F)
    (hi : ∀ f, integralProfile T k f ≤ F f) (ht : ∀ i, 2 * ((T i).card / 2) ≤ n)
    (ha : ∃ i, 2 * ((T i).card / 2) = n) (hn : 0 < n) (C : ℝ) :
    (∀ (f g : V → ℝ) (c : ℝ), |h.root f - h.root g| ^ k ≤ C * ∑ x, |f x - g x - c| ^ k)
      ↔ (n : ℝ) ^ (k - 1) ≤ C := by
  constructor
  · intro hc
    obtain ⟨f, hf⟩ := exists_profiles_extremizer ht ha
    obtain ⟨hs, he, _⟩ := hf k h.1
    have hu := hc f 0 0
    simp only [map_zero, sub_zero, Pi.zero_apply, hs, abs_of_nonneg (apply_nonneg _ _),
      h.root_pow] at hu
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n by positivity)
    rw [pow_sub_one_mul h.1.ne', ← he]
    exact (hi f).trans hu
  intro hc f g c
  exact (h.stability_uniform ht f g c).trans
    (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ ↦ by positivity))

end Incidence
