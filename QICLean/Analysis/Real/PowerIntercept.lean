/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CycleTangent
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# First moment under a power budget above a unit baseline

Linearize the power at a reference height and count just a subset
of the entries. The intercept at height one increases with the
reference height. This controls unequal group sizes.
-/

@[expose] public section

open Finset

namespace Real

variable {V : Type*} {k : ℕ} {u v x a : ℝ} {s I : Finset V}

private noncomputable def derivativeFactor (k : ℕ) (u : ℝ) : ℝ := k * u ^ (k - 1)

/-- Abscissa at which the tangent to `x^k` at `u` reaches height one. -/
noncomputable def powerIntercept (k : ℕ) (u : ℝ) : ℝ :=
  u - (u ^ k - 1) / (k * u ^ (k - 1))

private theorem factor_pos (hk : 0 < k) (hu : 1 ≤ u) :
    0 < derivativeFactor k u := by unfold derivativeFactor; positivity

private theorem tangent (hk : 0 < k) (hu : 1 ≤ u) (hx : 0 ≤ x) :
    derivativeFactor k u * (x - u) ≤ x ^ k - u ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := cycle_power_tangent hx (zero_lt_one.trans_le hu) n
  unfold derivativeFactor
  simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ] at h ⊢
  linarith

/-- Slopes increase on the unit half-line, so the tangents cross
the unit level farther to the right. -/
theorem powerIntercept_mono (hk : 0 < k) (hu : 1 ≤ u) (hv : u ≤ v) :
    powerIntercept k u ≤ powerIntercept k v := by
  have hv' := hu.trans hv
  have h := tangent hk hv' (zero_le_one.trans hu)
  have h₁ : (v ^ k - u ^ k) / derivativeFactor k v ≤ v - u := by
    rw [div_le_iff₀' (factor_pos hk hv')]
    linarith
  have h₂ : (u ^ k - 1) / derivativeFactor k v ≤ (u ^ k - 1) / derivativeFactor k u :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr (one_le_pow₀ hu)) (factor_pos hk hu)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hu) hv _) (Nat.cast_nonneg _))
  change u - _ / derivativeFactor k u ≤ v - _ / derivativeFactor k v
  have h₃ := add_le_add h₁ h₂
  rw [← add_div, sub_add_sub_cancel] at h₃
  linarith

theorem one_le_powerIntercept (hk : 0 < k) (hu : 1 ≤ u) : 1 ≤ powerIntercept k u := by
  have h := powerIntercept_mono hk le_rfl hu
  simpa only [show powerIntercept k 1 = 1 by simp [powerIntercept]] using h

/-- Pointwise tangent estimates turn a power budget on `s` into
a length estimate on an arbitrary subfamily `I`. -/
theorem sum_lt_of_power_budget (hk : 0 < k) (hu : 1 ≤ u) {f : V → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) (hi : I ⊆ s)
    (h : ∑ i ∈ s, f i ^ k < s.card + a * (u ^ k - 1)) :
    ∑ i ∈ I, f i < a * u + (I.card - a) * powerIntercept k u := by
  have h₁ : ∑ i ∈ I, (f i ^ k - 1) < a * (u ^ k - 1) := by
    refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hi fun i he _ ↦
      sub_nonneg.mpr (one_le_pow₀ (hf i he))) ?_
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    linarith
  have h₂ := sum_le_sum (s := I) fun i he ↦ tangent hk hu (zero_le_one.trans (hf i (hi he)))
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_sub_distrib, sum_const,
    nsmul_eq_mul] at h₂
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h₁
  rw [show powerIntercept k u = u - (u ^ k - 1) / derivativeFactor k u from rfl]
  refine lt_of_mul_lt_mul_left ?_ (factor_pos hk hu).le
  have he := mul_div_cancel₀ (u ^ k - 1) (factor_pos hk hu).ne'
  linarith only [h₁, h₂, congrArg (fun y ↦ ((I.card : ℝ) - a) * y) he]

end Real
