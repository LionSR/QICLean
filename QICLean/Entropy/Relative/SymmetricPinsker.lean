/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.Pinsker
public import QICLean.Analysis.Real.PolarizationBounds

/-!
# Sharp symmetric Pinsker inequality

Binary compression gives a lower bound on the sum of both relative
entropies. Inverting this estimate bounds the trace norm by a hyperbolic
tangent whenever the entropy production is at most linear in distance.
-/

@[expose] public section

open Matrix Real Set
open scoped Matrix ComplexOrder

/-- At fixed difference the sum of the two binary divergences is
smallest for probabilities symmetric about `1 / 2`. -/
theorem artanh_le_binaryRelativeEntropy_sum {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h0 : b = 0 → a = 0) (h1 : a = 1 → b = 1) (hab : b ≤ a) :
    a - b < 1 ∧ 4 * (a - b) * artanh (a - b) ≤
      binaryRelativeEntropy a b + binaryRelativeEntropy b a := by
  rcases hab.eq_or_lt with rfl | h
  · simp only [sub_self, zero_lt_one, mul_zero, zero_mul, true_and]
    rcases eq_or_ne b 0 with rfl | hb'
    · simp [binaryRelativeEntropy]
    rcases eq_or_ne b 1 with rfl | hb''
    · simp [binaryRelativeEntropy]
    simp [binaryRelativeEntropy, hb', sub_ne_zero.mpr (Ne.symm hb'')]
  have hb0 : 0 < b := hb.1.lt_of_ne (fun e ↦ h.ne (by rw [h0 e.symm, e.symm]))
  have ha1 : a < 1 := ha.2.lt_of_ne (fun e ↦ h.ne (by rw [h1 e, e]))
  have ha0 := hb0.trans h
  have hb1 := h.trans ha1
  have hd := sub_pos.mpr h
  have hu : a - b < 1 := by linarith
  refine ⟨hu, ?_⟩
  have hp := sub_pos.mpr ha1
  have hq := sub_pos.mpr hb1
  have hδ := sub_pos.mpr hu
  have hδ' : 0 < 1 + (a - b) := by positivity
  have hk : ((1 + (a - b)) / (1 - (a - b))) ^ 2 ≤ a * (1 - b) / (b * (1 - a)) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    apply sub_nonneg.mp
    convert mul_nonneg hd.le (sq_nonneg (a + b - 1)) using 1
    ring
  have ht := log_le_log (by positivity) hk
  rw [log_pow, log_div (mul_pos ha0 hq).ne' (mul_pos hb0 hp).ne', log_mul ha0.ne' hq.ne',
    log_mul hb0.ne' hp.ne'] at ht
  rw [artanh_eq_half_log ⟨by linarith, hu.le⟩, binaryRelativeEntropy,
    binaryRelativeEntropy, log_div ha0.ne' hb0.ne', log_div hb0.ne' ha0.ne',
    log_div hp.ne' hq.ne', log_div hq.ne' hp.ne']
  push_cast at ht
  linarith only [mul_le_mul_of_nonneg_left ht hd.le]

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}

/-- **Sharp symmetric Pinsker inequality**, also for two states of the
same non-full support. The trace norm is strictly less than two. -/
theorem traceNorm_sub_mul_artanh_le_quantumRelativeEntropy_sum
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hσ : σ.PosSemidef) (hu : σ.trace = 1)
    (hs : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0)
    (hr : ∀ v : n → ℂ, ρ *ᵥ v = 0 → σ *ᵥ v = 0) :
    traceNorm (ρ - σ) < 2 ∧
      2 * traceNorm (ρ - σ) * artanh (traceNorm (ρ - σ) / 2) ≤
        quantumRelativeEntropy ρ σ + quantumRelativeEntropy σ ρ := by
  obtain ⟨a, b, ha, hb, hd, h0, _, hle, hk⟩ := exists_binary_relativeEntropy hρ ht hσ hu hs
  obtain ⟨_, h1, kle⟩ := hk hr
  have hn : b ≤ a := sub_nonneg.mp
    ((div_nonneg (traceNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).trans hd.ge)
  obtain ⟨hlt, h⟩ := artanh_le_binaryRelativeEntropy_sum ha hb h0 h1 hn
  rw [hd] at hlt h
  exact ⟨by linarith only [hlt], by linarith only [h, hle, kle]⟩

/-- A linear upper bound on symmetric entropy production gives a
sharp, bounded trace-norm modulus. -/
theorem traceNorm_sub_le_tanh_of_quantumRelativeEntropy_sum_le
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hσ : σ.PosSemidef) (hu : σ.trace = 1)
    (hs : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0)
    (hr : ∀ v : n → ℂ, ρ *ᵥ v = 0 → σ *ᵥ v = 0)
    {t : ℝ} (ht' : 0 ≤ t)
    (h : quantumRelativeEntropy ρ σ + quantumRelativeEntropy σ ρ ≤ t * traceNorm (ρ - σ)) :
    traceNorm (ρ - σ) ≤ 2 * tanh (t / 2) := by
  have ⟨hlt, hb⟩ := traceNorm_sub_mul_artanh_le_quantumRelativeEntropy_sum hρ ht hσ hu hs hr
  rcases (traceNorm_nonneg (ρ - σ)).eq_or_lt with hd | hd
  · rw [← hd]
    exact mul_nonneg (by norm_num) (tanh_nonneg (by positivity))
  have k : artanh (traceNorm (ρ - σ) / 2) ≤ t / 2 := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hb, h]
  have hk := strictMono_tanh.monotone k
  rw [tanh_artanh ⟨by linarith only [hd], by linarith only [hlt]⟩] at hk
  linarith only [hk]

end Matrix
