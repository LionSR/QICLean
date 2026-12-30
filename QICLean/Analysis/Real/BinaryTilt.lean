/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.Specht
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Two-level optimization of Specht's bound

Tilting a Bernoulli distribution by `exp w` on its first outcome gives
an explicit relative entropy. The optimizer is found by placing the
normalized partition function at the point of tangency of the logarithm.
-/

@[expose] public section

open Filter Topology Set

namespace Real

/-- Partition function of a two-level system, divided by its dimension.
The fraction `p` of low-energy levels receives relative weight `exp w`. -/
noncomputable def binaryPartition (p w : ℝ) := 1 - p + p * exp w

/-- Information relative to the original weights after a two-level tilt. -/
noncomputable def binaryTiltInformation (p w : ℝ) :=
  w * (p * exp w) / binaryPartition p w - log (binaryPartition p w)

variable {p w : ℝ}

/-- Positivity holds even at a degenerate mixing fraction. -/
theorem binaryPartition_pos (hp : p ∈ Icc (0 : ℝ) 1) (w : ℝ) :
    0 < binaryPartition p w := by
  unfold binaryPartition
  rcases hp.1.eq_or_lt with h | h
  · simp [← h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (mul_pos h (exp_pos _))

@[simp]
theorem binaryTiltInformation_zero (p : ℝ) : binaryTiltInformation p 0 = 0 := by
  simp [binaryTiltInformation, binaryPartition]

/-- Continuity in the fraction of levels, used for finite-dimensional approximation. -/
theorem continuousAt_binaryTiltInformation (hp : p ∈ Icc (0 : ℝ) 1) (w : ℝ) :
    ContinuousAt (fun q ↦ binaryTiltInformation q w) p := by
  have hz : ContinuousAt (fun q ↦ binaryPartition q w) p := by unfold binaryPartition; fun_prop
  have hn := (binaryPartition_pos hp w).ne'
  exact (ContinuousAt.div (by fun_prop) hz hn).sub (hz.log hn)

/-- The one-parameter entropy is increasing for nonnegative tilt, with
derivative at most `w/4`. -/
theorem hasDerivAt_binaryTiltInformation (hp : p ∈ Icc (0 : ℝ) 1) (w : ℝ) :
    HasDerivAt (binaryTiltInformation p)
      (w * (1 - p) * (p * exp w) / binaryPartition p w ^ 2) w := by
  have hz := (binaryPartition_pos hp w).ne'
  have hd : HasDerivAt (binaryPartition p) (p * exp w) w :=
    ((hasDerivAt_exp w).const_mul p).const_add (1 - p)
  convert (((hasDerivAt_id' w).fun_mul ((hasDerivAt_exp w).const_mul p)).div hd hz).fun_sub
    (hd.log hz) using 1
  · rfl
  field_simp
  unfold binaryPartition
  ring

/-- The quadratic bound from the maximum variance of a binary variable. -/
theorem binaryTiltInformation_le_sq (hp : p ∈ Icc (0 : ℝ) 1) (hw : 0 ≤ w) :
    binaryTiltInformation p w ≤ w ^ 2 / 8 := by
  refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc
    (f := fun t ↦ t ^ 2 / 8 - binaryTiltInformation p t) hw (by simp)
    (fun t ↦ (((hasDerivAt_id' t).fun_pow 2).div_const 8).fun_sub
      (hasDerivAt_binaryTiltInformation hp t)) ?_)
  intro t ht _
  rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos (binaryPartition_pos hp t))]
  norm_num
  unfold binaryPartition
  linarith only [mul_nonneg ht (sq_nonneg (1 - p - p * exp t))]

private theorem tilt_chord (hp : p ∈ Icc (0 : ℝ) 1) (hw : 0 ≤ w) :
    exp w / binaryPartition p w =
      1 + expSecant w * (w - w * (p * exp w) / binaryPartition p w) := by
  rcases hw.eq_or_lt with rfl | hw
  · simp [binaryPartition]
  have h := (binaryPartition_pos hp w).ne'
  rw [expSecant, ite_eq_right hw.ne']
  field_simp
  unfold binaryPartition
  ring

/-- Specht's bound on a binary tilt. -/
theorem binaryTiltInformation_le_logSpecht (hp : p ∈ Icc (0 : ℝ) 1) (hw : 0 ≤ w) :
    binaryTiltInformation p w ≤ logSpecht w := by
  have hz := binaryPartition_pos hp w
  have h := log_sub_le_logSpecht hw (div_pos (exp_pos w) hz) (tilt_chord hp hw).le
  rw [log_div (exp_pos w).ne' hz.ne', log_exp] at h
  unfold binaryTiltInformation
  linarith

/-- Exact maximum over the two-level probability simplex. -/
theorem exists_binaryTiltInformation_eq_logSpecht (hw : 0 ≤ w) :
    ∃ p ∈ Icc (0 : ℝ) 1, binaryTiltInformation p w = logSpecht w := by
  rcases hw.eq_or_lt with rfl | hw
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  let m := expSecant w
  obtain ⟨hl, hu⟩ := expSecant_bounds hw.le
  have hm : 0 < m := zero_lt_one.trans_le hl
  have he : 0 < exp w - 1 := by linarith [add_one_le_exp w]
  let p := (exp w / m - 1) / (exp w - 1)
  have hp : p ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr ((one_le_div hm).mpr hu)) he.le, (div_le_one he).mpr ?_⟩
    exact sub_le_sub (div_le_self (exp_pos _).le hl) le_rfl
  have hz : binaryPartition p w = exp w / m := by
    unfold binaryPartition p
    field_simp
    ring
  have heq : exp w / binaryPartition p w = m := by
    rw [hz, div_div_cancel₀ (exp_pos w).ne']
  have hd : 1 + m * (w - w * (p * exp w) / binaryPartition p w) = m :=
    (tilt_chord hp hw.le).symm.trans heq
  have hv : w - w * (p * exp w) / binaryPartition p w = 1 - m⁻¹ := by
    apply mul_left_cancel₀ hm.ne'
    rw [mul_sub m 1, mul_one, mul_inv_cancel₀ hm.ne']
    linarith
  have ht := congrArg log heq
  rw [log_div (exp_pos w).ne' (binaryPartition_pos hp w).ne', log_exp] at ht
  refine ⟨p, hp, ?_⟩
  change _ - log (binaryPartition p w) = log m + m⁻¹ - 1
  linarith only [ht, hv]

/-- The exact envelope always improves the quadratic estimate. -/
theorem logSpecht_le_sq (hw : 0 ≤ w) : logSpecht w ≤ w ^ 2 / 8 := by
  obtain ⟨p, hp, he⟩ := exists_binaryTiltInformation_eq_logSpecht hw
  exact he.symm.trans_le (binaryTiltInformation_le_sq hp hw)

/-- Monotonicity of the entropy envelope in spectral width. -/
theorem logSpecht_mono {v : ℝ} (hv : 0 ≤ v) (hw : v ≤ w) : logSpecht v ≤ logSpecht w := by
  obtain ⟨p, hp, he⟩ := exists_binaryTiltInformation_eq_logSpecht hv
  have h : MonotoneOn (binaryTiltInformation p) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ ↦ (hasDerivAt_binaryTiltInformation hp t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_binaryTiltInformation hp t).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    have := hp.1
    have := sub_nonneg.mpr hp.2
    rw [(hasDerivAt_binaryTiltInformation hp t).deriv]
    positivity
  exact (he.symm.trans_le (h hv (hv.trans hw) hw)).trans
    (binaryTiltInformation_le_logSpecht hp (hv.trans hw))

/-- Swapping the two energy levels reverses the sign of the tilt. -/
theorem binaryTiltInformation_one_sub (hp : p ∈ Icc (0 : ℝ) 1) (w : ℝ) :
    binaryTiltInformation (1 - p) (-w) = binaryTiltInformation p w := by
  have hz := (binaryPartition_pos hp w).ne'
  have he : binaryPartition (1 - p) (-w) = exp (-w) * binaryPartition p w := by
    rw [binaryPartition, binaryPartition, exp_neg]
    field_simp
    ring
  rw [binaryTiltInformation, binaryTiltInformation, he,
    log_mul (exp_pos _).ne' hz, log_exp]
  field_simp
  unfold binaryPartition
  ring

/-- Signed version of the optimal two-level tilt. -/
theorem exists_binaryTiltInformation_eq_logSpecht_abs (w : ℝ) :
    ∃ p ∈ Icc (0 : ℝ) 1, binaryTiltInformation p w = logSpecht |w| := by
  rcases le_total 0 w with h | h
  · rw [abs_of_nonneg h]
    exact exists_binaryTiltInformation_eq_logSpecht h
  obtain ⟨p, hp, he⟩ := exists_binaryTiltInformation_eq_logSpecht (neg_nonneg.mpr h)
  refine ⟨1 - p, ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩, ?_⟩
  simpa only [neg_neg, abs_of_nonpos h] using
    (binaryTiltInformation_one_sub hp (-w)).trans he

end Real
