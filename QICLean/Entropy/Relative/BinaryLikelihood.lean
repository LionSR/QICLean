/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.OptimalPinsker
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rational approximations to optimal binary experiments

A change of the log odds realizes any interior target. Rounding only
the reference probability and re-solving the tilt keeps trace distance
exact and permits a rational reference, as required by flat marginals
of a finite-rank projection.
-/

@[expose] public section

open Real Set Filter Topology

/-- A tilt realizes a prescribed target probability and relative entropy. -/
theorem exists_binaryTilt_of_target {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∃ w : ℝ, b * exp w / binaryPartition b w = a ∧
      binaryTiltInformation b w = binaryRelativeEntropy a b := by
  let w := log (a / b) - log ((1 - a) / (1 - b))
  have h0 := ha.1
  have h1 := hb.1
  have h2 := sub_pos.mpr ha.2
  have h3 := sub_pos.mpr hb.2
  have he : exp w = a / b / ((1 - a) / (1 - b)) := by
    unfold w
    rw [exp_sub, exp_log (by positivity), exp_log (by positivity)]
  have hz : binaryPartition b w = ((1 - a) / (1 - b))⁻¹ := by
    rw [binaryPartition, he]
    field_simp
    ring
  have ht : b * exp w / binaryPartition b w = a := by
    rw [hz, he]
    field_simp
  refine ⟨w, ht, ?_⟩
  rw [binaryTiltInformation, mul_div_assoc, ht, hz, log_inv, binaryRelativeEntropy]
  unfold w
  ring

/-- Round a binary experiment while preserving its displacement exactly.
The entropy may include any correction continuous at the given prior. -/
theorem exists_rational_binaryTilt_add {d a b ε : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (he : a - b = d / 2)
    {f : ℝ → ℝ} (hf : ContinuousAt f b) (hε : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ m < n ∧ ∃ w : ℝ,
      let q := m / (n : ℝ)
      q * exp w / binaryPartition q w - q = d / 2 ∧
        binaryTiltInformation q w + f q < binaryRelativeEntropy a b + f b + ε := by
  let q (n : ℕ) := (⌊b * n⌋₊ : ℝ) / n
  have hq : Tendsto q atTop (𝓝 b) := (tendsto_nat_floor_mul_div_atTop hb.1.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto (fun n ↦ q n + d / 2) atTop (𝓝 a) := by
    simpa only [show b + d / 2 = a by linarith] using hq.add_const (d / 2)
  have hh : Tendsto (fun n ↦ binaryRelativeEntropy (q n + d / 2) (q n)) atTop
      (𝓝 (binaryRelativeEntropy a b)) := by
    have hc := (tendsto_const_nhds (x := (1 : ℝ))).sub hu
    have hk := (tendsto_const_nhds (x := (1 : ℝ))).sub hq
    exact (hu.mul ((hu.div hq hb.1.ne').log (div_pos ha.1 hb.1).ne')).add
      (hc.mul ((hc.div hk (sub_pos.mpr hb.2).ne').log
        (div_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)).ne'))
  have hgood : ∀ᶠ n in atTop, 0 < n ∧ q n ∈ Ioo (0 : ℝ) 1 ∧
      q n + d / 2 ∈ Ioo (0 : ℝ) 1 ∧
      binaryRelativeEntropy (q n + d / 2) (q n) + f (q n) <
        binaryRelativeEntropy a b + f b + ε := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hq (isOpen_Ioo.mem_nhds hb),
      hu (isOpen_Ioo.mem_nhds ha),
      (hh.add (hf.tendsto.comp hq)) (Iio_mem_nhds (lt_add_of_pos_right _ hε))]
    exact fun n hn h1 h2 h3 ↦ ⟨hn, h1, h2, h3⟩
  obtain ⟨n, hn, h1, h2, h3⟩ := hgood.exists
  obtain ⟨w, hw, h⟩ := exists_binaryTilt_of_target h2 h1
  refine ⟨n, ⌊b * n⌋₊, hn, ?_, ?_, w, ?_, (congrArg (· + f (q n)) h).trans_lt h3⟩
  · have hz := (lt_div_iff₀ (show 0 < (n : ℝ) by positivity)).mp h1.1
    rw [zero_mul] at hz
    exact_mod_cast hz
  · exact_mod_cast (div_lt_one (show 0 < (n : ℝ) by positivity)).mp h1.2
  change q n * exp w / binaryPartition (q n) w - q n = d / 2
  rw [hw, add_sub_cancel_left]

/-- Approximate the information optimum by finite multiplicities to any
positive tolerance, keeping the trace norm exactly equal to `d`. -/
theorem exists_rational_binaryTilt (d : ℝ) (hd : d ∈ Ico (0 : ℝ) 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ m < n ∧ ∃ w : ℝ,
      2 * |(m / (n : ℝ)) * exp w / binaryPartition (m / (n : ℝ)) w - m / (n : ℝ)| = d ∧
        binaryTiltInformation (m / (n : ℝ)) w < vajda d + ε := by
  obtain ⟨a, b, ha, hb, he, hi⟩ := Matrix.exists_binary_pinsker_extremizer hd
  obtain ⟨n, m, hn, hm, hm', w, hw, hi'⟩ := exists_rational_binaryTilt_add ha hb he
    (f := fun _ ↦ 0) continuousAt_const hε
  refine ⟨n, m, hn, hm, hm', w, ?_, by simpa [hi] using hi'⟩
  rw [hw, abs_of_nonneg (by linarith [hd.1])]
  ring
