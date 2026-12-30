/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.EffectRelativeEntropy
public import QICLean.Analysis.Real.BinaryTilt

/-!
# Binary entropy duality and Pinsker's inequality

Testing with a log-likelihood offset `w` yields a family of affine lower
bounds. Optimizing the intercept uses the exponential secant. Replacing
it by its quadratic majorant recovers Pinsker's inequality.
-/

@[expose] public section

open Real Set

variable {a b w : ℝ}

private theorem log_test (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : b = 0 → a = 0) (u : ℝ) :
    a * u + a - b * exp u ≤ a * log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [mul_nonneg hb (exp_pos u).le]
  have hp := hb.lt_of_ne (fun h ↦ ha.ne' (h0 h.symm))
  have h := log_le_sub_one_of_pos (div_pos (mul_pos hp (exp_pos u)) ha)
  rw [log_div (by positivity) ha.ne', log_mul hp.ne' (exp_pos u).ne', log_exp] at h
  have hi := mul_le_mul_of_nonneg_right h ha.le
  rw [sub_mul _ 1, div_mul_cancel₀ _ ha.ne', one_mul] at hi
  rw [log_div ha.ne' hp.ne']
  linarith only [hi]

/-- The binary Gibbs variational inequality, including zero probabilities. -/
theorem binaryRelativeEntropy_lower (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (h0 : b = 0 → a = 0) (h1 : b = 1 → a = 1) (w : ℝ) :
    w * a - log (binaryPartition b w) ≤ binaryRelativeEntropy a b := by
  have hp := binaryPartition_pos hb w
  have h := log_test ha.1 hb.1 h0 (w - log (binaryPartition b w))
  have k := log_test (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
    (fun e ↦ sub_eq_zero.mpr (h1 (sub_eq_zero.mp e).symm).symm) (-log (binaryPartition b w))
  rw [exp_sub, exp_log hp] at h
  rw [exp_neg, exp_log hp] at k
  have he : b * (exp w / binaryPartition b w) + (1 - b) * (binaryPartition b w)⁻¹ = 1 := by
    field_simp
    unfold binaryPartition
    ring
  unfold binaryRelativeEntropy
  linarith only [h, k, he]

/-- Sharp affine minorants of the binary relative entropy as a function
of the probability difference. -/
theorem mul_sub_sub_logSpecht_le_binaryRelativeEntropy
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h0 : b = 0 → a = 0) (h1 : b = 1 → a = 1) (hw : 0 ≤ w) :
    w * (a - b) - logSpecht w ≤ binaryRelativeEntropy a b := by
  have he : binaryPartition b w = 1 + expSecant w * (w * b) := by
    rcases hw.eq_or_lt with rfl | hw
    · simp [binaryPartition]
    rw [binaryPartition, expSecant, ite_eq_right hw.ne']
    field_simp
    ring
  linarith only [binaryRelativeEntropy_lower ha hb h0 h1 w,
    log_sub_le_logSpecht hw (binaryPartition_pos hb w) he.le]

/-- **Pinsker's inequality for two outcomes.** The endpoint conditions
express absolute continuity of the first distribution in the second. -/
theorem two_mul_sub_sq_le_binaryRelativeEntropy (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (h0 : b = 0 → a = 0) (h1 : b = 1 → a = 1) :
    2 * (a - b) ^ 2 ≤ binaryRelativeEntropy a b := by
  have step {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
      (hz : y = 0 → x = 0) (ho : y = 1 → x = 1) (hle : y ≤ x) :
      2 * (x - y) ^ 2 ≤ binaryRelativeEntropy x y := by
    have hw : 0 ≤ 4 * (x - y) := by linarith
    linarith only [mul_sub_sub_logSpecht_le_binaryRelativeEntropy hx hy hz ho hw,
      logSpecht_le_sq hw]
  rcases le_total b a with h | h
  · exact step ha hb h0 h1 h
  have hc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 - x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have k := step (hc ha) (hc hb) (fun e ↦ by rw [h1 (by linarith)]; ring)
    (fun e ↦ by rw [h0 (by linarith)]; ring) (by linarith)
  simp only [binaryRelativeEntropy, sub_sub_cancel] at k ⊢
  linarith only [k]
