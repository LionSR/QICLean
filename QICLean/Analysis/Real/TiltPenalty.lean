/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.TiltResponse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Binary tilts relative to a pre-existing field

`tiltPenalty p t a` is the change in log partition function on
moving from field `t` to field `t+a`, centered at the untilted
expectation. This is the dual cost for the trace-norm response
of a system away from equilibrium.
-/

@[expose] public section

open Set

namespace Real

/-- Logarithmic moment cost in the presence of a field. -/
noncomputable def tiltPenalty (p t a : ℝ) :=
  log (binaryPartition p (2 * (t + a))) - log (binaryPartition p (2 * t)) - 2 * p * a

variable {p t a : ℝ}

@[simp]
theorem tiltPenalty_zero (p t : ℝ) : tiltPenalty p t 0 = 0 := by simp [tiltPenalty]

/-- The half angle is a rational function of the Boltzmann factor. -/
theorem tanh_half_eq_exp_sub_div (t : ℝ) :
    tanh (t / 2) = (exp t - 1) / (exp t + 1) := by
  rw [tanh_eq, exp_neg, show exp t = exp (t / 2) ^ 2 by rw [sq, ← exp_add, add_halves]]
  field_simp

variable (hp : p ∈ Icc (0 : ℝ) 1)

include hp

/-- Composition of tilts corresponds to addition of fields. -/
theorem binaryPartition_tilt (u v : ℝ) :
    binaryPartition (binaryTilt p u) v = binaryPartition p (u + v) / binaryPartition p u := by
  have h := binaryPartition_pos hp u
  rw [binaryPartition, binaryTilt]
  field_simp
  unfold binaryPartition
  rw [exp_add]
  ring

theorem binaryTilt_add (u v : ℝ) : binaryTilt (binaryTilt p u) v = binaryTilt p (u + v) := by
  have h := binaryPartition_pos hp u
  rw [binaryTilt, binaryPartition_tilt hp, binaryTilt, binaryTilt, exp_add]
  field_simp

theorem one_sub_binaryTilt (w : ℝ) :
    1 - binaryTilt p w = (1 - p) / binaryPartition p w := by
  have h := binaryPartition_pos hp w
  rw [binaryTilt]
  field_simp
  unfold binaryPartition
  ring

/-- Exact slack in the maximal binary displacement. -/
theorem tanh_sub_binaryTilt (t : ℝ) :
    tanh (t / 2) - (binaryTilt p (2 * t) - p) =
      (exp t - 1) * (1 - (exp t + 1) * p) ^ 2 /
        ((exp t + 1) * binaryPartition p (2 * t)) := by
  have h := binaryPartition_pos hp (2 * t)
  rw [tanh_half_eq_exp_sub_div, binaryTilt]
  field_simp
  unfold binaryPartition
  rw [two_mul t, exp_add]
  ring

/-- The maximal displacement of a binary tilt. -/
theorem binaryTilt_sub_le_tanh (ht : 0 ≤ t) :
    binaryTilt p (2 * t) - p ≤ tanh (t / 2) := by
  apply sub_nonneg.mp
  rw [tanh_sub_binaryTilt hp]
  have h := binaryPartition_pos hp (2 * t)
  have he := sub_nonneg.mpr (one_le_exp_iff.mpr ht)
  positivity

theorem continuousAt_tiltPenalty (t a : ℝ) : ContinuousAt (fun p ↦ tiltPenalty p t a) p := by
  have hc (u : ℝ) : ContinuousAt (fun q ↦ binaryPartition q u) p := by
    unfold binaryPartition
    fun_prop
  exact (((hc _).log (binaryPartition_pos hp _).ne').sub
    ((hc _).log (binaryPartition_pos hp _).ne')).sub (by fun_prop)

/-- Differentiate with respect to the additional field. -/
theorem hasDerivAt_tiltPenalty (t a : ℝ) :
    HasDerivAt (tiltPenalty p t) (2 * (binaryTilt p (2 * (t + a)) - p)) a := by
  have hd (w : ℝ) : HasDerivAt (binaryPartition p) (p * exp w) w :=
    ((hasDerivAt_exp w).const_mul p).const_add (1 - p)
  have h := ((hd _).log (binaryPartition_pos hp (2 * (t + a))).ne').comp a
    (((hasDerivAt_id' a).const_add t).const_mul 2)
  refine ((h.sub_const (log (binaryPartition p (2 * t)))).sub
    ((hasDerivAt_id' a).const_mul (2 * p))).congr_deriv ?_
  unfold binaryTilt
  ring

/-- Increasing a field can only raise the occupation of the favored level. -/
theorem monotone_binaryTilt : Monotone (binaryTilt p) := by
  intro u v huv
  rw [binaryTilt, binaryTilt, div_le_div_iff₀ (binaryPartition_pos hp u) (binaryPartition_pos hp v)]
  unfold binaryPartition
  linarith only [mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
    (sub_nonneg.mpr (exp_le_exp.mpr huv))]

/-- A nonnegative field raises occupation relative to the prior. -/
theorem le_binaryTilt {w : ℝ} (hw : 0 ≤ w) : p ≤ binaryTilt p w := by
  have h : binaryTilt p 0 = p := by simp [binaryTilt, binaryPartition]
  exact h.symm.trans_le (monotone_binaryTilt hp hw)

/-- Integrating the exact displacement bound gives a log-cosh estimate. -/
theorem tiltPenalty_le_log_cosh (ht : 0 ≤ t) (ha : 0 ≤ a) :
    tiltPenalty p t a ≤ 4 * (log (cosh ((t + a) / 2)) - log (cosh (t / 2))) := by
  have hd (x : ℝ) :
      HasDerivAt (fun y ↦ 4 * (log (cosh ((t + y) / 2)) - log (cosh (t / 2))))
        (2 * tanh ((t + x) / 2)) x := by
    refine ((((((hasDerivAt_id' x).const_add t).div_const 2).cosh.log
      (cosh_pos _).ne').sub_const _).const_mul _).congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]
    ring
  apply sub_nonneg.mp
  apply nonneg_of_hasDerivAt_Icc ha (by simp)
    (fun x ↦ (hd x).fun_sub (hasDerivAt_tiltPenalty hp t x))
  intro x hx _
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (binaryTilt_sub_le_tanh hp (add_nonneg ht hx)) (by norm_num))

end Real
