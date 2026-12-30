/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.OffsetRate
public import QICLean.ManyBody.Dynamics.Propagation.RangeMoment

/-!
# Optimized exponential moments with a separate entry-site cost

For speed `2 (A exp(s) + B)` the normalized gap is `δ/(2A)` and
the offset is `B/A`. Either a single support-size budget or two
separate incidence budgets certify the required moment.
-/

@[expose] public section

open Real Finset SineStrip

namespace ManyBody

variable {V ι : Type*} {G : SimpleGraph V} {T : ι → Finset V}
  {A B J δ : ℝ} {R : ℕ} {a : ι → ℝ}

/-- Tilt per interaction range, selected for the given gap. -/
noncomputable def rangeTilt (δ A B : ℝ) := offsetTilt (δ / (2 * A)) (B / A)

/-- Radial weight at the optimizing tilt. -/
noncomputable def rangeWeight (δ A B : ℝ) (R n : ℕ) :=
  exp (rangeTilt δ A B / R * n)

/-- Upper bound on the weighted moment at the chosen tilt. -/
noncomputable def rangeCost (δ A B : ℝ) := A * exp (rangeTilt δ A B) + B

/-- Best analytic exponent per interaction range for this speed bound. -/
noncomputable def rangeRate (δ A B : ℝ) := offsetRate (δ / (2 * A)) (B / A)

theorem rangeCost_pos (δ : ℝ) (hA : 0 < A) (hB : 0 ≤ B) : 0 < rangeCost δ A B := by
  unfold rangeCost
  positivity

theorem rangeRate_pos (hδ : 0 < δ) (hA : 0 < A) (B : ℝ) : 0 < rangeRate δ A B :=
  offsetRate_pos (by positivity) _

theorem rangeRate_zero (hδ : 0 < δ) (hA : 0 < A) :
    rangeRate δ A 0 = optimalRate (δ / (2 * A)) := by
  rw [rangeRate, zero_div, offsetRate_zero (by positivity)]

theorem rangeWeight_radial (δ A B : ℝ) (R : ℕ) : IsRadialWeight (rangeWeight δ A B R) :=
  .exponential (div_nonneg (offsetTilt_pos _ _).le (Nat.cast_nonneg _))

theorem rangeWeight_self (hR : 0 < R) (δ A B : ℝ) :
    rangeWeight δ A B R R = exp (rangeTilt δ A B) := by
  rw [rangeWeight, div_mul_cancel₀ _ (by positivity)]

/-- Exact evaluation of the retained exponent, with any real rescaling. -/
theorem rangeWeight_pow (hA : 0 < A) (δ B κ : ℝ) (R n : ℕ) :
    (1 / rangeWeight δ A B R n) ^ (κ * stripPower δ (2 * rangeCost δ A B)) =
      exp (-(κ * rangeRate δ A B * (n / R))) := by
  have he : 2 * rangeCost δ A B = (2 * A) * exp (rangeTilt δ A B) + 2 * B := by
    unfold rangeCost
    ring
  rw [rangeWeight, he, stripPower_offset (by positivity : 0 < 2 * A),
    mul_div_mul_left B A (by norm_num : (2 : ℝ) ≠ 0), one_div, ← exp_neg, ← exp_mul]
  unfold rangeRate rangeTilt offsetRate
  congr 1
  ring

theorem rangeWeight_stripPower (hA : 0 < A) (δ B : ℝ) (R n : ℕ) :
    (1 / rangeWeight δ A B R n) ^ stripPower δ (2 * rangeCost δ A B) =
      exp (-(rangeRate δ A B * (n / R))) := by
  simpa only [one_mul] using rangeWeight_pow hA δ B 1 R n

variable [DecidableEq V] [Fintype ι]

theorem HasSiteMoment.range_split (δ : ℝ) (ha : ∀ i, 0 ≤ a i) (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (hA : ∀ x, ∑ i with x ∈ T i, ((T i).card - 1 : ℝ) * a i ≤ A)
    (hB : ∀ x, ∑ i with x ∈ T i, a i ≤ B) :
    HasSiteMoment G T a (rangeWeight δ A B R) (rangeCost δ A B) := by
  have h := HasSiteMoment.of_range_split (rangeWeight_radial δ A B R) ha hR hA hB
  rwa [rangeWeight_self hR₀] at h

theorem HasSiteMoment.range_total (δ : ℝ) (ha : ∀ i, 0 ≤ a i) (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (hJ : ∀ x, ∑ i with x ∈ T i, (T i).card * a i ≤ J) :
    HasSiteMoment G T a (rangeWeight δ J 0 R) (rangeCost δ J 0) := by
  have h := HasSiteMoment.of_range (rangeWeight_radial δ J 0 R) ha hR hJ
  rw [rangeWeight_self hR₀] at h
  rwa [rangeCost, add_zero]

theorem HasSiteMoment.range_arity (δ : ℝ) (ha : ∀ i, 0 ≤ a i) (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    {k : ℝ} (hk : 1 ≤ k) (hcard : ∀ i, 0 < a i → ((T i).card : ℝ) ≤ k)
    (hB : ∀ x, ∑ i with x ∈ T i, a i ≤ B) :
    HasSiteMoment G T a (rangeWeight δ ((k - 1) * B) B R) (rangeCost δ ((k - 1) * B) B) := by
  have h := HasSiteMoment.of_arity (rangeWeight_radial δ ((k - 1) * B) B R) ha hR hk hcard hB
  rwa [rangeWeight_self hR₀] at h

end ManyBody
