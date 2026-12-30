/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.CubicGrowth
import QICLean.Analysis.Real.IsingInformation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fifth order of tilted growth

The first correction to the cubic approximation has a fixed positive
sign. Uniform convergence on small tilts allows the multiplier to
vary when estimating the position of a maximizing site.
-/

@[expose] public section

open Real Filter Topology

namespace SpinRotation

variable {s b α t a d : ℝ}

/-- Remaining growth after subtracting the ballistic and cubic terms. -/
noncomputable def fifth (s : ℝ) : ℝ := excess s - s ^ 3 / 3

private theorem cosh_upper (hs : 0 ≤ s) (h : s ≤ 1) :
    cosh s ≤ 1 + s ^ 2 / 2 + s ^ 4 / 24 + s ^ 6 / 360 := by
  apply sub_nonneg.mp
  refine nonneg_of_hasDerivAt_Icc
    (f := fun v ↦ 1 + v ^ 2 / 2 + v ^ 4 / 24 + v ^ 6 / 360 - cosh v)
    hs (by simp) (fun y ↦ (((((hasDerivAt_pow 2 y).div_const 2).const_add _).add
      ((hasDerivAt_pow 4 y).div_const 24)).add
        ((hasDerivAt_pow 6 y).div_const 360)).sub (hasDerivAt_cosh y)) ?_
  intro y hy hy'
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hh := excess_upper hy (hy'.trans h)
  unfold excess at hh
  linarith

theorem fifth_lower (hs : 0 ≤ s) : s ^ 5 / 60 ≤ fifth s := by
  unfold fifth
  linarith [excess_lower hs]

theorem fifth_upper (hs : 0 ≤ s) (h : s ≤ 1) : fifth s ≤ s ^ 5 / 60 + s ^ 7 / 1260 := by
  apply sub_nonneg.mp
  refine nonneg_of_hasDerivAt_Icc (f := fun v ↦ v ^ 5 / 60 + v ^ 7 / 1260 - fifth v)
    hs (by simp [fifth, excess]) (fun y ↦ (((hasDerivAt_pow 5 y).div_const 60).add
      ((hasDerivAt_pow 7 y).div_const 1260)).sub ((((hasDerivAt_sinh y).const_mul 2).sub
        ((hasDerivAt_id' y).const_mul 2)).sub ((hasDerivAt_pow 3 y).div_const 3))) ?_
  intro y hy hy'
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  linarith [cosh_upper hy (hy'.trans h)]

/-- The nonzero fifth-order constant persists under a converging
rescaling of the tilt. -/
theorem tendsto_fifth {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hp : ∀ᶠ t in l, 0 < u t)
    (hv : Tendsto v l (𝓝 b)) (hb : 0 < b) :
    Tendsto (fun t ↦ fifth (v t * u t) / u t ^ 5) l (𝓝 (b ^ 5 / 60)) := by
  have h₀ := hv.mul hu
  rw [mul_zero] at h₀
  have h₁ := (hv.pow 5).div_const 60
  have h₂ := h₁.add (((hv.pow 7).mul (hu.pow 2)).div_const 1260)
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, add_zero] at h₂
  have h₃ := hv.eventually (lt_mem_nhds hb)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hp, h₃] with t ht hv'
    rw [le_div_iff₀ (pow_pos ht 5)]
    linarith [fifth_lower (mul_pos hv' ht).le]
  filter_upwards [hp, h₃, h₀.eventually (gt_mem_nhds zero_lt_one)] with t ht hv' h
  rw [div_le_iff₀ (pow_pos ht 5)]
  linarith [fifth_upper (mul_pos hv' ht).le h.le]

end SpinRotation
