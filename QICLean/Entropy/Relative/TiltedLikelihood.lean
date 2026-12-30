/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.TiltDivergence
public import QICLean.Entropy.Relative.BinaryLikelihood

/-!
# Binary entropy identities under an applied field

Changing the reference in a Bernoulli experiment adds a term
affine in the test probability. This permits the same rounding
argument with an entropy correction.
-/

@[expose] public section

open Real Set

variable {p q d t : ℝ}

/-- Changing the reference in a binary experiment. -/
theorem binaryRelativeEntropy_binaryTilt (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    binaryRelativeEntropy p (binaryTilt q u) =
      binaryRelativeEntropy p q - p * u + log (binaryPartition q u) := by
  have ht := binaryTilt_mem_Ioo hq u
  have hz := binaryPartition_pos (Ioo_subset_Icc_self hq) u
  rw [binaryRelativeEntropy, binaryRelativeEntropy, log_div hp.1.ne' ht.1.ne',
    log_div (sub_pos.mpr hp.2).ne' (sub_pos.mpr ht.2).ne', log_div hp.1.ne' hq.1.ne',
    log_div (sub_pos.mpr hp.2).ne' (sub_pos.mpr hq.2).ne',
    one_sub_binaryTilt (Ioo_subset_Icc_self hq),
    log_div (sub_pos.mpr hq.2).ne' hz.ne', binaryTilt,
    log_div (mul_pos hq.1 (exp_pos _)).ne' hz.ne', log_mul hq.1.ne' (exp_pos _).ne', log_exp]
  ring

/-- Entropy paid by a tilted binary distribution. -/
theorem binaryRelativeEntropy_of_binaryTilt (hq : q ∈ Ioo (0 : ℝ) 1) (w : ℝ) :
    binaryRelativeEntropy (binaryTilt q w) q = binaryTiltInformation q w := by
  have hp := binaryTilt_mem_Ioo hq w
  have h := binaryRelativeEntropy_binaryTilt hp hq w
  have h0 : binaryRelativeEntropy (binaryTilt q w) (binaryTilt q w) = 0 := by
    rw [binaryRelativeEntropy, div_self hp.1.ne', div_self (sub_pos.mpr hp.2).ne']
    simp
  rw [h0] at h
  rw [binaryTiltInformation, mul_div_assoc, ← binaryTilt]
  linarith only [h]

/-- Approximate the tilted optimum with finite multiplicities at
*exactly* the given displacement. -/
theorem exists_rational_tiltDivergence (ht : 0 ≤ t) (hd : d ∈ Ico (0 : ℝ) 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ m < n ∧ ∃ s ∈ Icc (0 : ℝ) t, ∃ w : ℝ,
      let q := m / (n : ℝ)
      2 * |binaryTilt q w - q| = d ∧
      (w - 2 * s) * binaryTilt q w - log (binaryPartition q w) +
        log (binaryPartition q (2 * s)) < tiltDivergence t d + ε := by
  obtain ⟨b, hb, s, hs, v, he, hi⟩ := exists_tiltDivergence_model ht hd
  let f (q : ℝ) := log (binaryPartition q (2 * s)) - 2 * s * (q + d / 2)
  have hf : ContinuousAt f b := by
    have hz := (binaryPartition_pos (Ioo_subset_Icc_self hb) (2 * s)).ne'
    unfold f binaryPartition
    unfold binaryPartition at hz
    fun_prop (disch := exact hz)
  have hv : binaryTilt b v - b = d / 2 := by linarith only [he]
  obtain ⟨n, m, hn, hm, hmn, w, hw, hu⟩ := exists_rational_binaryTilt_add
    (binaryTilt_mem_Ioo hb v) hb hv hf hε
  refine ⟨n, m, hn, hm, hmn, s, hs, w, ?_, ?_⟩
  · rw [binaryTilt, hw, abs_of_nonneg (by linarith [hd.1])]
    ring
  rw [binaryRelativeEntropy_of_binaryTilt hb] at hu
  unfold binaryTiltInformation f at hu
  rw [mul_div_assoc, ← binaryTilt, mul_div_assoc v, ← binaryTilt] at hu
  rw [← binaryTilt] at hw
  rw [show b + d / 2 = binaryTilt b v by linarith only [hv],
    show m / (n : ℝ) + d / 2 = binaryTilt (m / (n : ℝ)) w by linarith only [hw]] at hu
  linarith only [hu, hi]
