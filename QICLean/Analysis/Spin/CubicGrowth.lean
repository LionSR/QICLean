/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.SinhBounds
import QICLean.Analysis.Real.IsingInformation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic correction to ballistic propagation

Subtracting motion at velocity two leaves a growth exponent with
leading coefficient `1/3`. A one-sided fifth-order remainder will
also be useful at the critical front.
-/

@[expose] public section

open Real Filter Topology

namespace SpinRotation

variable {s : ℝ}

private theorem cosh_upper (hs : 0 ≤ s) (h : s ≤ 1) :
    cosh s ≤ 1 + s ^ 2 / 2 + s ^ 4 / 12 := by
  apply sub_nonneg.mp
  refine nonneg_of_hasDerivAt_Icc (f := fun v ↦ 1 + v ^ 2 / 2 + v ^ 4 / 12 - cosh v)
    hs (by simp) (fun y ↦ ((((hasDerivAt_pow 2 y).div_const 2).const_add _).add
      ((hasDerivAt_pow 4 y).div_const 12)).sub (hasDerivAt_cosh y)) ?_
  intro y hy hy'
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linarith [sinh_upper hy (hy'.trans h)]

private theorem cosh_lower (hs : 0 ≤ s) :
    1 + s ^ 2 / 2 + s ^ 4 / 24 ≤ cosh s := by
  apply sub_nonneg.mp
  refine nonneg_of_hasDerivAt_Icc (f := fun v ↦ cosh v - (1 + v ^ 2 / 2 + v ^ 4 / 24))
    hs (by simp) (fun y ↦ (hasDerivAt_cosh y).sub
      ((((hasDerivAt_pow 2 y).div_const 2).const_add _).add ((hasDerivAt_pow 4 y).div_const 24))) ?_
  intro y hy _
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linarith [sinh_lower hy]

/-- Growth in the frame travelling with velocity two. -/
noncomputable def excess (s : ℝ) : ℝ := 2 * sinh s - 2 * s

theorem excess_lower (hs : 0 ≤ s) : s ^ 3 / 3 + s ^ 5 / 60 ≤ excess s := by
  apply sub_nonneg.mp
  refine nonneg_of_hasDerivAt_Icc (f := fun v ↦ excess v - (v ^ 3 / 3 + v ^ 5 / 60))
    hs (by simp [excess]) (fun y ↦ (((hasDerivAt_sinh y).const_mul 2).sub
      ((hasDerivAt_id' y).const_mul 2)).sub
        (((hasDerivAt_pow 3 y).div_const 3).add ((hasDerivAt_pow 5 y).div_const 60))) ?_
  intro y hy _
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  linarith [cosh_lower hy]

theorem excess_upper (hs : 0 ≤ s) (h : s ≤ 1) :
    excess s ≤ s ^ 3 / 3 + s ^ 5 / 30 := by
  apply sub_nonneg.mp
  refine nonneg_of_hasDerivAt_Icc (f := fun v ↦ v ^ 3 / 3 + v ^ 5 / 30 - excess v)
    hs (by simp [excess]) (fun y ↦ (((hasDerivAt_pow 3 y).div_const 3).add
      ((hasDerivAt_pow 5 y).div_const 30)).sub (((hasDerivAt_sinh y).const_mul 2).sub
        ((hasDerivAt_id' y).const_mul 2))) ?_
  intro y hy hy'
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  linarith [cosh_upper hy (hy'.trans h)]

/-- Critical cubic growth for a fixed multiple of a vanishing tilt. -/
theorem tendsto_excess {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hp : ∀ᶠ t in l, 0 < u t) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun t ↦ excess (b * u t) / u t ^ 3) l (𝓝 (b ^ 3 / 3)) := by
  have hu' := hu.const_mul b
  rw [mul_zero] at hu'
  have h : Tendsto (fun t ↦ b ^ 3 / 3 + b ^ 5 * u t ^ 2 / 30) l (𝓝 (b ^ 3 / 3)) := by
    simpa using (((hu.pow 2).const_mul (b ^ 5)).div_const 30).const_add (b ^ 3 / 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hp] with t ht
    rw [le_div_iff₀ (pow_pos ht 3)]
    unfold excess
    linarith [sinh_lower (mul_nonneg hb ht.le)]
  filter_upwards [hp, hu'.eventually (gt_mem_nhds zero_lt_one)] with t ht ht'
  rw [div_le_iff₀ (pow_pos ht 3)]
  linarith [excess_upper (mul_nonneg hb ht.le) ht'.le]

end SpinRotation
