/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.BinaryTilt
public import QICLean.Analysis.Real.Tanh
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Optimal response of a binary distribution

Tilting by `w` and by `-w` are inverse maps. Thus optimization of
relative entropy in either direction leads to the same envelope.
The maximal displacement occurs when the two probabilities are
complementary. Every bound on rational degeneracies extends to
all mixing fractions.
-/

@[expose] public section

open Set Filter Topology

namespace Real

/-- Probability of the first outcome after the tilt. -/
noncomputable def binaryTilt (p w : ℝ) := p * exp w / binaryPartition p w

variable {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)

include hp

/-- The tilt preserves the closed interval, including pure states. -/
theorem binaryTilt_mem (w : ℝ) : binaryTilt p w ∈ Icc (0 : ℝ) 1 := by
  have h := binaryPartition_pos hp w
  exact ⟨div_nonneg (mul_nonneg hp.1 (exp_pos _).le) h.le,
    (div_le_one h).mpr (le_add_of_nonneg_left (sub_nonneg.mpr hp.2))⟩

/-- Normalizations of inverse tilts cancel. -/
theorem binaryPartition_binaryTilt (w : ℝ) :
    binaryPartition (binaryTilt p w) (-w) = (binaryPartition p w)⁻¹ := by
  have h := binaryPartition_pos hp w
  rw [binaryPartition, binaryTilt, exp_neg]
  field_simp
  unfold binaryPartition
  ring

/-- Reversing the tilt restores the original probability. -/
theorem binaryTilt_neg (w : ℝ) : binaryTilt (binaryTilt p w) (-w) = p := by
  have h := binaryPartition_pos hp w
  rw [binaryTilt, binaryPartition_binaryTilt hp, binaryTilt, exp_neg]
  field_simp

/-- Relative entropy in the reverse direction. -/
theorem binaryTiltInformation_neg (w : ℝ) :
    binaryTiltInformation (binaryTilt p w) (-w) = log (binaryPartition p w) - w * p := by
  rw [binaryTiltInformation, mul_div_assoc, ← binaryTilt, binaryTilt_neg hp,
    binaryPartition_binaryTilt hp, log_inv]
  ring

/-- Continuous dependence on degeneracies. -/
theorem continuousAt_binaryTilt (w : ℝ) : ContinuousAt (fun x ↦ binaryTilt x w) p := by
  exact (continuousAt_id.mul continuousAt_const).div
    ((continuousAt_const.sub continuousAt_id).add (continuousAt_id.mul continuousAt_const))
    (binaryPartition_pos hp w).ne'

/-- Rational degeneracies suffice to test a continuous response function. -/
theorem le_of_rational_degeneracies {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f p)
    (h : ∀ (n m : ℕ) [NeZero n], m ≤ n → f (m / (n : ℝ)) ≤ c) : f p ≤ c := by
  apply le_of_tendsto (hf.tendsto.comp ((tendsto_nat_floor_mul_div_atTop hp.1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  exact h n _ (Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hp.2))

omit hp

/-- The symmetric displacement is attained at a complementary pair. -/
theorem exists_binaryTilt_sub_eq_tanh (β : ℝ) :
    ∃ p ∈ Icc (0 : ℝ) 1, binaryTilt p (2 * β) - p = tanh (β / 2) := by
  let p := (1 + exp β)⁻¹
  have he : exp (2 * β) = exp β ^ 2 := by rw [two_mul, exp_add, sq]
  have hz : binaryPartition p (2 * β) = exp β := by
    rw [binaryPartition, he]
    unfold p
    field_simp
    ring
  refine ⟨p, ⟨by unfold p; positivity,
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (exp_pos _).le)⟩, ?_⟩
  have hd : exp β = exp (β / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
  rw [binaryTilt, hz, he, tanh_eq, exp_neg]
  unfold p
  rw [hd]
  field_simp
  ring

/-- Oddness and monotonicity move absolute values through the response. -/
theorem abs_tanh_half (β : ℝ) : |tanh (β / 2)| = tanh (|β| / 2) := by
  rcases le_total 0 β with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    simpa using strictMono_tanh.monotone (show 0 ≤ β / 2 by positivity)
  rw [abs_of_nonpos h, neg_div, tanh_neg, abs_of_nonpos]
  simpa using strictMono_tanh.monotone (show β / 2 ≤ 0 by linarith)

end Real
