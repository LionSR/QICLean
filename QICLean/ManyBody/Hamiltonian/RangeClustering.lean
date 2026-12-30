/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.RangeRate
public import QICLean.ManyBody.Hamiltonian.OptimalGroundRate

/-!
# Clustering with finite-distance optimization

At separation `r` in range units, a source-size bound `exp(q r)`
enters the optimized rate by rescaling the propagation strength by
`exp q`. The entry-site strength is unaffected. This avoids fixing the
tilt before knowing the size and separation of the actual sources.
-/

@[expose] public section

open Matrix Real SineStrip
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ x, Fintype (X x)]
  [∀ x, DecidableEq (X x)] {ι : Type*} [Fintype ι] {T : ι → Finset V}
  {Φ : Interaction X T} {G : SimpleGraph V} {S Y : Finset V} {l R : ℕ}
  {A B P : Matrix (Config X) (Config X) ℂ} {a b γ w q η : ℝ}

/-- Supply the smallest source-size penalty at any positive distance. -/
theorem exists_size_tilt (C : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ log (max 1 C) / r ∧ C ≤ exp (log (max 1 C) / r * r) := by
  rw [div_mul_cancel₀ _ hr.ne', exp_log (lt_max_of_lt_left zero_lt_one)]
  exact ⟨div_nonneg (log_nonneg (le_max_left _ _)) hr.le, le_max_right _ _⟩

private theorem le_range {D z : ℝ} (hη : 0 < η)
    (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (ha : 0 < a) (hb : 0 ≤ b)
    (h₁ : ∀ x, ∑ i with x ∈ T i, ((T i).card - 1 : ℝ) * Φ.multiWeight i ≤ a)
    (h₂ : ∀ x, ∑ i with x ∈ T i, Φ.multiWeight i ≤ b)
    (hsep : IsGraphSeparated G S Y l)
    (hq : 0 ≤ q) (hsize : (min S.card Y.card : ℕ) ≤ exp (q * ((↑(l + 1) : ℝ) / R)))
    (hD : 0 ≤ D)
    (h : ∀ (W : ℕ → ℝ) (M : ℝ), IsRadialWeight W → 0 ≤ M →
      HasSiteMoment G T Φ.multiWeight W M →
      let C := min (boundaryWeight G W (l + 1) S Y) (boundaryWeight G W (l + 1) Y S)
      z ≤ D * C ^ stripPower η (2 * M)) :
    z ≤ D * exp (-(rangeRate η (a * exp q) b * ((↑(l + 1) : ℝ) / R))) := by
  unfold rangeRate
  rw [← mul_assoc 2 a, show b / (a * exp q) = 2 * b / (2 * a * exp q) by field_simp]
  refine le_shifted_offsetRate hη (by positivity) (by positivity) hq (by positivity)
    hD (by positivity) hsize fun s hs ↦ ?_
  let W (r : ℕ) := exp (s / R * r)
  have hW : IsRadialWeight W := IsRadialWeight.exponential (by positivity)
  have hm := HasSiteMoment.of_range_split hW (Interaction.multiWeight_nonneg Φ) hR h₁ h₂
  have he : W R = exp s := by unfold W; rw [div_mul_cancel₀ _ (by positivity)]
  rw [he] at hm
  rw [show 2 * a * exp s + 2 * b = 2 * (a * exp s + b) by ring]
  refine (h W _ hW (by positivity) hm).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (le_min (boundaryWeight_nonneg hW) (boundaryWeight_nonneg hW))
      ((hsep.min_boundaryWeight_le hW l.lt_succ_self).trans_eq ?_) (stripPower_pos hη _).le) hD)
  unfold W
  rw [exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div, mul_div_assoc]

/-- **Ordinary correlations at the full gap**, optimized after the source
size and separation are known. -/
theorem IsLowEnergyPatch.norm_excursion_le_range
    (hP : IsLowEnergyPatch Φ.hamiltonian P 0 γ) (hγ : 0 < γ)
    (hH : ∀ i, (Φ.term i).IsHermitian) (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (ha : 0 < a) (hb : 0 ≤ b)
    (h₁ : ∀ x, ∑ i with x ∈ T i, ((T i).card - 1 : ℝ) * Φ.multiWeight i ≤ a)
    (h₂ : ∀ x, ∑ i with x ∈ T i, Φ.multiWeight i ≤ b)
    (hA : A ∈ supportedOperators X S) (hB : B ∈ supportedOperators X Y)
    (hsep : IsGraphSeparated G S Y l)
    (hq : 0 ≤ q) (hsize : (min S.card Y.card : ℕ) ≤ exp (q * ((↑(l + 1) : ℝ) / R))) :
    ‖P * A * (1 - P) * B * P‖ ≤
      16 * (‖A‖ * ‖B‖) * exp (-(rangeRate γ (a * exp q) b * ((↑(l + 1) : ℝ) / R))) := by
  refine le_range hγ hR₀ hR ha hb h₁ h₂ hsep hq hsize (by positivity) ?_
  intro W M hW hM hm C
  rw [mul_right_comm 16]
  exact (hP.ground_bounds_of_moment hγ hH hW hM hm hA hB
    hsep.disjoint_of_separation (l + 1)).1

/-- Positive-width analogue. Only `w < γ` is required. -/
theorem IsLowEnergyPatch.norm_connected_le_range
    (hP : IsLowEnergyPatch Φ.hamiltonian P w γ) (hγ : w < γ)
    (hH : ∀ i, (Φ.term i).IsHermitian) (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (ha : 0 < a) (hb : 0 ≤ b)
    (h₁ : ∀ x, ∑ i with x ∈ T i, ((T i).card - 1 : ℝ) * Φ.multiWeight i ≤ a)
    (h₂ : ∀ x, ∑ i with x ∈ T i, Φ.multiWeight i ≤ b)
    (hA : A ∈ supportedOperators X S) (hB : B ∈ supportedOperators X Y)
    (hsep : IsGraphSeparated G S Y l)
    (hq : 0 ≤ q) (hsize : (min S.card Y.card : ℕ) ≤ exp (q * ((↑(l + 1) : ℝ) / R))) :
    ‖P * A * (1 - P) * B * P‖ ≤ 12 * (‖A‖ * ‖B‖) *
      exp (-(rangeRate ((γ - w) / 2) (a * exp q) b * ((↑(l + 1) : ℝ) / R))) := by
  refine le_range (half_pos (sub_pos.mpr hγ)) hR₀ hR ha hb h₁ h₂ hsep hq hsize
    (by positivity) ?_
  intro W M hW hM hm C
  rw [mul_right_comm 12]
  exact hP.norm_connected_le_moment_stripPower hγ hH hW hM hm hA hB
    hsep.disjoint_of_separation (l + 1)

end ManyBody
