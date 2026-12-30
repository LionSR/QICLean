/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Power remainders on a real segment

A norm bound of order `|s|ᵐ` for a derivative on the segment from `0` to `t`
gives a displacement bound with the coefficient `1 / (m + 1)`. The parameter
`t` can have either sign.
-/

@[expose] public section

open Set

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve on `[0, T]` whose derivative is bounded by a continuous function `φ` moves by at most
the integral of `φ`. -/
theorem norm_sub_le_integral_of_hasDerivWithinAt_Icc {f f' : ℝ → E} {φ : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t) (hφ : Continuous φ)
    (hbound : ∀ t ∈ Icc 0 T, ‖f' t‖ ≤ φ t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f t - f 0‖ ≤ ∫ s in (0 : ℝ)..t, φ s := by
  have hB (s : ℝ) : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, φ u) (φ s) s :=
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 s)
      hφ.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
  have hc : ContinuousOn f (Icc 0 T) := fun s hs ↦ (hf s hs).continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivWithinAt (fun r ↦ f r - f 0) (f' s) (Ici s) s :=
    ((hf s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))).sub_const (f 0)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (hc.sub continuousOn_const) hd
    (by simp) hB (fun s hs ↦ hbound s ⟨hs.1, hs.2.le⟩) ht

end

/-- Integrate a power bound on the derivative along the segment from `0` to `t`.
No continuity assumption on the derivative is required. -/
theorem norm_sub_le_of_hasDerivAt_segment_pow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (hd : ∀ s, HasDerivAt f (f' s) s) (m : ℕ) (t : ℝ) {C : ℝ}
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖f' (t * u)‖ ≤ C * |t * u| ^ m) :
    ‖f t - f 0‖ ≤ C * |t| ^ (m + 1) / (m + 1 : ℝ) := by
  have hder (u : ℝ) : HasDerivAt (fun v ↦ f (t * v)) (t • f' (t * u)) u := by
    simpa only [Function.comp_def, mul_one] using
      (hd (t * u)).scomp u ((hasDerivAt_id' u).const_mul t)
  have hle (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      ‖t • f' (t * u)‖ ≤ C * |t| ^ (m + 1) * u ^ m := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (h u hu) (abs_nonneg _)).trans_eq ?_
    rw [abs_mul, abs_of_nonneg hu.1, mul_pow, pow_succ]
    ring
  have h' := norm_sub_le_integral_of_hasDerivWithinAt_Icc
    (fun u _ ↦ (hder u).hasDerivWithinAt) (by fun_prop) hle (Set.right_mem_Icc.mpr zero_le_one)
  rw [mul_one, mul_zero, intervalIntegral.integral_const_mul, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, ← mul_div_assoc, mul_one] at h'
  exact h'
