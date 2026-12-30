/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A trigonometric polynomial with a two-term boundary identity

The coefficients are the first Dirichlet mode of a path. One frequency
shift acts on the polynomial by its path eigenvalue plus two boundary
terms, each having a nonnegative coefficient.
-/

@[expose] public section

open Real Finset

namespace Telegraph

namespace Sine

variable {n i j : ℕ} {T a ε γ : ℝ}

/-- Dirichlet angle of the path with `n` vertices. -/
noncomputable def angle (n : ℕ) := π / (n + 1)

/-- Sine coefficients, with zeros at `0` and `n+1`. -/
noncomputable def coeff (n j : ℕ) := sin (j * angle n)

/-- Equally spaced frequencies centered about zero. -/
noncomputable def freq (n : ℕ) (a : ℝ) (j : ℕ) := a * (j - (n + 1) / 2)

/-- The square of this polynomial will tilt the time distribution. -/
noncomputable def poly (n : ℕ) (a t : ℝ) :=
  ∑ i ∈ range n, coeff n (i + 1) * cos (freq n a (i + 1) * t)

theorem angle_pos (n : ℕ) : 0 < angle n := by unfold angle; positivity

theorem coeff_pos (hi : i ∈ range n) : 0 < coeff n (i + 1) := by
  refine sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) (angle_pos n)) ?_
  rw [angle, ← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm π]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ (mem_range.mp hi)) pi_pos

/-- The frequencies at the endpoints are just one step outside the
interior interval. -/
theorem freq_bound (ha : 0 ≤ a) (hj : j ≤ n + 1) :
    |freq n a j| ≤ a * ((n + 1) / 2) := by
  rw [freq, abs_mul, abs_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) ha
  · linarith [Nat.cast_nonneg (α := ℝ) j]
  · linarith [show (j : ℝ) ≤ n + 1 by exact_mod_cast hj]

theorem freq_bound_interior (ha : 0 ≤ a) (hi : i ∈ range n) :
    |freq n a (i + 1)| ≤ a * ((n - 1) / 2) := by
  rw [freq, abs_mul, abs_of_nonneg ha, Nat.cast_add, Nat.cast_one]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) ha
  · linarith [Nat.cast_nonneg (α := ℝ) i]
  · linarith [show (i : ℝ) + 1 ≤ n by exact_mod_cast mem_range.mp hi]

private theorem coeff_shift (n i : ℕ) :
    coeff n i + coeff n (i + 2) = 2 * cos (angle n) * coeff n (i + 1) := by
  simp only [coeff, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  set x := angle n
  rw [show (i : ℝ) * x = (i + 1) * x - x by ring,
    show ((i : ℝ) + 2) * x = (i + 1) * x + x by ring, sin_sub, sin_add]
  ring

private theorem freq_shift (n i : ℕ) (a t : ℝ) :
    cos (freq n a i * t) + cos (freq n a (i + 2) * t) =
      2 * cos (freq n a (i + 1) * t) * cos (a * t) := by
  rw [two_mul_cos_mul_cos]
  congr 2 <;> unfold freq <;> push_cast <;> ring

/-- **Discrete Green identity.** Averaging after multiplication by
`poly` keeps the boundary term nonnegative if the input window has
nonnegative transform across this band. -/
theorem boundary_identity (n : ℕ) (a t : ℝ) :
    2 * (cos (a * t) - cos (angle n)) * poly n a t =
      coeff n n * cos (freq n a (n + 1) * t) + coeff n 1 * cos (freq n a 0 * t) := by
  let W (i : ℕ) := coeff n i * cos (freq n a (i + 1) * t) -
    coeff n (i + 1) * cos (freq n a i * t)
  have he (i : ℕ) : 2 * (cos (a * t) - cos (angle n)) *
      (coeff n (i + 1) * cos (freq n a (i + 1) * t)) = W (i + 1) - W i := by
    unfold W
    linear_combination
      -coeff n (i + 1) * freq_shift n i a t + cos (freq n a (i + 1) * t) * coeff_shift n i
  have h₀ : coeff n 0 = 0 := by simp [coeff]
  have h₁ : coeff n (n + 1) = 0 := by
    rw [coeff, angle, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity), sin_pi]
  rw [poly, Finset.mul_sum]
  simp_rw [he]
  rw [sum_range_sub]
  simp [W, h₀, h₁]

/-- A simple pointwise upper bound for the taper. -/
theorem abs_poly_le (n : ℕ) (a t : ℝ) :
    |poly n a t| ≤ ∑ i ∈ range n, coeff n (i + 1) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, abs_of_pos (coeff_pos hi)]
  exact mul_le_of_le_one_right (coeff_pos hi).le (abs_cos_le_one _)

end Sine

end Telegraph
