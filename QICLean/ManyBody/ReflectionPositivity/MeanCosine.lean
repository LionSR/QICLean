/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.TorusFourier

/-!
# The mean of the cosines of the components of a wave vector

For a wave vector `k` of the torus `(ℤ/ℓ)^d` we study `u(k) = d⁻¹ ∑ⱼ cos kⱼ`. The dispersion
relation of the nearest-neighbour couplings is `2d(1 - u(k))`. On a torus of even side length,
`u` changes sign under translation of the wave vector by `(π, …, π)`.

## Main definitions

* `ManyBody.meanCos`, `ManyBody.antiferromagneticVector`

## Main results

* `ManyBody.meanCos_lt_one`: `u(k) < 1` for `k ≠ 0`.
* `ManyBody.meanCos_add_antiferromagneticVector`: `u(k + π) = -u(k)`.
* `ManyBody.sum_add_antiferromagneticVector`: sums over `k ≠ 0, π` are invariant under `k ↦ k + π`.
-/

@[expose] public section

namespace ManyBody

section

variable {d ℓ : ℕ} [NeZero ℓ]

/-- The mean `d⁻¹ ∑ⱼ cos kⱼ` of the cosines of the components of a wave vector. -/
noncomputable def meanCos (k : Torus d ℓ) : ℝ :=
  1 / (d : ℝ) * ∑ j, torusCos k (Pi.single j 1)

theorem meanCos_zero [NeZero d] : meanCos (0 : Torus d ℓ) = 1 := by
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp [meanCos, this]

theorem abs_torusCos_le_one (k x : Torus d ℓ) : |torusCos k x| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.mpr (by
    nlinarith [torusCos_sq_add_torusSin_sq k x, sq_nonneg (torusSin k x)])

theorem abs_meanCos_le_one (k : Torus d ℓ) : |meanCos k| ≤ 1 := by
  rw [meanCos, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (d : ℝ))]
  have h : |∑ j, torusCos k (Pi.single j 1)| ≤ d :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ abs_torusCos_le_one k _).trans (by simp)
  rcases eq_or_ne (d : ℝ) 0 with hd | hd
  · simp [hd]
  · calc 1 / (d : ℝ) * _ ≤ 1 / d * d := by gcongr
      _ = 1 := by field_simp

/-- `d⁻¹ ∑ⱼ cos kⱼ < 1` for `k ≠ 0`. -/
theorem meanCos_lt_one {k : Torus d ℓ} (hk : k ≠ 0) : meanCos k < 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr j.pos
  have hlt : torusCos k (Pi.single j 1) < 1 := by
    refine lt_of_le_of_ne (torusCos_le_one _ _) fun h ↦ hj ?_
    have hs : torusSin k (Pi.single j 1) = 0 := by
      have := torusCos_sq_add_torusSin_sq k (Pi.single j 1)
      rw [h] at this
      exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have hp : torusPhase k (Pi.single j 1) = 1 := Complex.ext h hs
    have hsum : ∑ i, k i * (Pi.single j 1 : Torus d ℓ) i = k j := by
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero])
        (fun h ↦ (h (Finset.mem_univ j)).elim), Pi.single_eq_same, mul_one]
    rw [torusPhase, hsum, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := ℓ))] at hp
    exact ZMod.injective_stdAddChar hp
  have h : ∑ i, torusCos k (Pi.single i 1) < d := by
    have h1 : ∑ i, torusCos k (Pi.single i 1) < ∑ _i : Fin d, (1 : ℝ) :=
      Finset.sum_lt_sum (fun i _ ↦ torusCos_le_one _ _) ⟨j, Finset.mem_univ j, hlt⟩
    simpa using h1
  calc meanCos k < 1 / d * d := by rw [meanCos]; gcongr
    _ = 1 := by field_simp

end

section

variable {d m : ℕ} [NeZero m]

/-- The wave vector `(π, …, π)`. -/
def antiferromagneticVector (d m : ℕ) : Torus d (2 * m) := fun _ ↦ m

omit [NeZero m] in
private theorem two_antiferromagneticVector :
    antiferromagneticVector d m + antiferromagneticVector d m = 0 := by
  funext j
  have : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
  push_cast at this
  simp only [Pi.add_apply, antiferromagneticVector, Pi.zero_apply]
  linear_combination this

private theorem torusCos_antiferromagneticVector (j : Fin d) :
    torusCos (antiferromagneticVector d m) (Pi.single j 1) = -1 := by
  have hm := NeZero.pos m
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [torusCos_single, antiferromagneticVector, ZMod.val_natCast_of_lt (by omega), ← Real.cos_pi]
  congr 1
  push_cast
  field_simp

/-- `cos(kⱼ + π) = -cos kⱼ`. -/
theorem meanCos_add_antiferromagneticVector (k : Torus d (2 * m)) :
    meanCos (k + antiferromagneticVector d m) = -meanCos k := by
  rw [meanCos, meanCos, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : torusSin (antiferromagneticVector d m) (Pi.single j 1) = 0 := by
    have h := torusCos_sq_add_torusSin_sq (antiferromagneticVector d m) (Pi.single j 1)
    rw [torusCos_antiferromagneticVector] at h
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have hs' : torusSin (Pi.single j 1) (antiferromagneticVector d m) = 0 := by
    rw [torusSin, torusPhase_comm]; exact hs
  rw [torusCos_comm, torusCos_add, hs', torusCos_comm _ (antiferromagneticVector d m),
    torusCos_antiferromagneticVector, torusCos_comm _ k]
  ring

/-- The mean of the cosines at `(π, …, π)`. -/
theorem meanCos_antiferromagneticVector [NeZero d] :
    meanCos (antiferromagneticVector d m) = -1 := by
  have := meanCos_add_antiferromagneticVector (0 : Torus d (2 * m))
  rwa [zero_add, meanCos_zero] at this

theorem antiferromagneticVector_ne_zero [NeZero d] : antiferromagneticVector d m ≠ 0 := fun h ↦ by
  have := meanCos_antiferromagneticVector (d := d) (m := m)
  rw [h, meanCos_zero] at this
  norm_num at this

omit [NeZero m] in
private theorem add_antiferromagneticVector_eq_zero {k : Torus d (2 * m)}
    (h : k + antiferromagneticVector d m = 0) : k = antiferromagneticVector d m := by
  rw [eq_neg_of_add_eq_zero_left h, neg_eq_of_add_eq_zero_left two_antiferromagneticVector]

/-- `-1 < u(k)` for `k ≠ (π, …, π)`. -/
theorem neg_one_lt_meanCos {k : Torus d (2 * m)} (hk : k ≠ antiferromagneticVector d m) :
    -1 < meanCos k := by
  have := meanCos_lt_one fun h ↦ hk (add_antiferromagneticVector_eq_zero h)
  rw [meanCos_add_antiferromagneticVector] at this
  linarith

/-- Sums over the wave vectors `k ≠ 0, π` are invariant under the translation by `π`. -/
theorem sum_add_antiferromagneticVector (f : Torus d (2 * m) → ℝ) :
    ∑ k with k ≠ antiferromagneticVector d m ∧ k ≠ 0, f (k + antiferromagneticVector d m) =
      ∑ k with k ≠ antiferromagneticVector d m ∧ k ≠ 0, f k := by
  have hππ := two_antiferromagneticVector (d := d) (m := m)
  have hmem : ∀ k ∈ Finset.univ.filter
      (fun k : Torus d (2 * m) ↦ k ≠ antiferromagneticVector d m ∧ k ≠ 0),
      k + antiferromagneticVector d m ∈ Finset.univ.filter
        (fun k : Torus d (2 * m) ↦ k ≠ antiferromagneticVector d m ∧ k ≠ 0) := fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨fun h ↦ hk.2 (by simpa using h),
      fun h ↦ hk.1 (add_antiferromagneticVector_eq_zero h)⟩
  exact Finset.sum_nbij' (· + antiferromagneticVector d m) (· + antiferromagneticVector d m)
    hmem hmem (fun k _ ↦ by rw [add_assoc, hππ, add_zero])
    (fun k _ ↦ by rw [add_assoc, hππ, add_zero]) (fun k _ ↦ rfl)

end

end ManyBody
