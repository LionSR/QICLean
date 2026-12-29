/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.IntervalSineWeights
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The finite-size threshold of the sine profile

The sine profile solves the difference equation with Dirichlet eigenvalue
`1 - cos (π / (m + 1))` for an interval of `m` interaction terms. Pointwise estimates
on the profile and its first difference will control the variational errors.
-/

@[expose] public section

open Real Filter Topology

namespace ProjectionGeometry

noncomputable section

variable {m n : ℕ}

/-- The gap threshold on a length-`m` interval of nearest-neighbor terms. -/
def intervalGapThreshold (m : ℕ) : ℝ :=
  1 - cos (π / (m + 1))

theorem intervalGapThreshold_nonneg (m : ℕ) : 0 ≤ intervalGapThreshold m :=
  sub_nonneg.mpr (cos_le_one _)

theorem one_sub_cos_interval (m : ℕ) :
    1 - cos (π / (m + 1)) = 2 * sin (π / (2 * (m + 1))) ^ 2 := by
  rw [show π / (m + 1) = 2 * (π / (2 * (m + 1))) by field_simp, cos_two_mul', cos_sq']
  ring

/-- Discrete sine equation, written for consecutive differences of the weights. -/
theorem intervalSineWeight_step (m n : ℕ) :
    let f := intervalSineWeight m
    (n + 4 : ℝ) * (f (n + 2) - f (n + 4)) =
      n * (f n - f (n + 2)) + 2 * (n + 2) * intervalGapThreshold m * f (n + 2) := by
  intro f
  let θ : ℝ := π / (2 * (m + 1))
  have he : sin ((n + 4 : ℝ) * θ) + sin ((n : ℝ) * θ) =
      2 * sin ((n + 2 : ℝ) * θ) * cos (2 * θ) := by
    rw [show (n + 4 : ℝ) * θ = (n + 2) * θ + 2 * θ by ring,
      show (n : ℝ) * θ = (n + 2) * θ - 2 * θ by ring, sin_add, sin_sub]
    ring
  have h₀ := length_mul_intervalSineWeight m n
  have h₂ := length_mul_intervalSineWeight m (n + 2)
  have h₄ := length_mul_intervalSineWeight m (n + 4)
  push_cast at h₂ h₄
  rw [intervalGapThreshold, show π / (m + 1) = 2 * θ by unfold θ; field_simp]
  linarith only [h₀, h₂, h₄, congrArg (fun x : ℝ ↦ x * cos (2 * θ)) h₂,
    congrArg (fun x : ℝ ↦ (m + 1 : ℝ) * x) he]

theorem intervalSineWeight_one (m : ℕ) :
    3 * (intervalSineWeight m 1 - intervalSineWeight m 3) =
      2 * intervalGapThreshold m * intervalSineWeight m 1 := by
  let θ : ℝ := π / (2 * (m + 1))
  have he : sin (3 * θ) - sin θ = 2 * sin θ * cos (2 * θ) := by
    rw [show 3 * θ = 2 * θ + θ by ring, sin_add]
    have h := sin_sub (2 * θ) θ
    rw [show 2 * θ - θ = θ by ring] at h
    linarith only [h]
  have h₁ := length_mul_intervalSineWeight m 1
  have h₃ := length_mul_intervalSineWeight m 3
  push_cast at h₁ h₃
  rw [one_mul, one_mul] at h₁
  rw [intervalGapThreshold, show π / (m + 1) = 2 * θ by unfold θ; field_simp]
  linarith only [h₁, h₃, congrArg (fun x : ℝ ↦ x * cos (2 * θ)) h₁,
    congrArg (fun x : ℝ ↦ (m + 1 : ℝ) * x) he]

/-- The sine profile is symmetric about the missing endpoint. -/
theorem intervalSineWeight_last (m : ℕ) :
    (m + 2 : ℝ) * (intervalSineWeight m m - intervalSineWeight m (m + 2)) =
      2 * intervalSineWeight m m := by
  have he := length_mul_intervalSineWeight m (m + 2)
  push_cast at he
  rw [show (m + 2 : ℝ) * (π / (2 * (m + 1))) = π - m * (π / (2 * (m + 1))) by
    field_simp; ring, sin_pi_sub] at he
  linarith only [he, length_mul_intervalSineWeight m m]

private theorem sin_lower_bound (hm : 2 ≤ m) : 3 / (2 * (m + 1 : ℝ)) ≤
    sin (π / (2 * (m + 1))) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have he : π / (2 * (m + 1)) ≤ π / 6 := by
    apply div_le_div_of_nonneg_left pi_pos.le (by norm_num)
    linarith
  have hs : sinc (π / 6) ≤ sinc (π / (2 * (m + 1))) := by
    rcases he.eq_or_lt with he | he
    · exact le_of_eq (congrArg sinc he.symm)
    exact sub_nonneg.mp (sinc_sub_sinc_bounds (by positivity) he (by linarith [pi_pos])).1
  rw [sinc_of_ne_zero (by positivity), sinc_of_ne_zero (by positivity), sin_pi_div_six] at hs
  field_simp at hs ⊢
  linarith only [hs]

/-- The Dirichlet eigenvalue alone controls the two-step variation. -/
theorem intervalGapThreshold_mul_sq_ge (hm : 2 ≤ m) :
    9 / 2 ≤ intervalGapThreshold m * (m + 1 : ℝ) ^ 2 := by
  rw [intervalGapThreshold, one_sub_cos_interval]
  have hs := sin_lower_bound hm
  have hpos : (0 : ℝ) ≤ 3 / (2 * (m + 1)) := by positivity
  have hs' := (sq_le_sq₀ hpos (hpos.trans hs)).mpr hs
  have he : 9 / 2 = 2 * (3 / (2 * (m + 1 : ℝ))) ^ 2 * (m + 1 : ℝ) ^ 2 := by
    field_simp
    norm_num
  rw [he]
  exact mul_le_mul_of_nonneg_right (by linarith only [hs']) (sq_nonneg _)

/-- A uniform bound on the difference of consecutive weights relative to the gap. -/
theorem intervalSineWeight_sub_sq_le (hn : n + 2 ≤ m) :
    9 / 16 * (intervalSineWeight m n - intervalSineWeight m (n + 2)) ^ 2 ≤
      intervalGapThreshold m / 2 := by
  have ht := intervalGapThreshold_mul_sq_ge (m := m) (by omega)
  obtain ⟨h₁, h₂⟩ := intervalSineWeight_sub_bounds hn
  refine (mul_le_mul_of_nonneg_left ((sq_le_sq₀ h₁ (h₁.trans h₂)).mpr h₂)
    (by norm_num : (0 : ℝ) ≤ 9 / 16)).trans ?_
  field_simp
  linarith only [ht]

theorem pi_sq_lt_ten : π ^ 2 < 10 := by nlinarith [pi_pos, pi_lt_d2]

/-- An elementary upper bound with the same leading constant. -/
theorem intervalGapThreshold_le (m : ℕ) :
    intervalGapThreshold m ≤ π ^ 2 / (2 * (m + 1 : ℝ) ^ 2) := by
  let x := π / (2 * (m + 1))
  have hx : 0 < x := by unfold x; positivity
  have hxp : x ≤ π := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith [pi_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) pi_pos.le]
  have hs := (sq_le_sq₀ (sin_nonneg_of_nonneg_of_le_pi hx.le hxp) hx.le).mpr (sin_le hx.le)
  rw [intervalGapThreshold, one_sub_cos_interval]
  refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  unfold x
  field_simp

/-- Strict improvement in the threshold over `6/(s(s+1))` for `s = m + 1 ≥ 4` sites. -/
theorem intervalGapThreshold_lt_six (hm : 3 ≤ m) :
    intervalGapThreshold m < 6 / ((m + 1 : ℝ) * (m + 2)) := by
  rcases hm.eq_or_lt with h | h
  · subst m
    norm_num [intervalGapThreshold, cos_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast show 4 ≤ m by omega
  refine (intervalGapThreshold_le m).trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right pi_sq_lt_ten
      (show 0 < (m + 1 : ℝ) * (m + 2) by positivity),
    sq_nonneg ((m : ℝ) - 4), hm']

/-- Large-volume behavior of the first nonzero energy of an open singlet chain. -/
theorem tendsto_intervalGapThreshold :
    Tendsto (fun m : ℕ ↦ (m + 1 : ℝ) ^ 2 * intervalGapThreshold m) atTop
      (𝓝 (π ^ 2 / 2)) := by
  have hM : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun m : ℕ ↦ π / (2 * (m + 1 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hM.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have he := ((continuous_sinc.tendsto 0).comp hx).pow 2
  rw [sinc_zero, one_pow] at he
  have hp := (tendsto_const_nhds (x := π ^ 2 / 2)).mul he
  rw [mul_one] at hp
  refine hp.congr fun m ↦ ?_
  simp only [Function.comp_apply, sinc_of_ne_zero (by positivity :
    π / (2 * (m + 1 : ℝ)) ≠ 0), intervalGapThreshold, one_sub_cos_interval]
  field_simp

end
end ProjectionGeometry
