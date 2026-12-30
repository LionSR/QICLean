/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.NoiseLifetime
public import QICLean.Analysis.Real.LogRatioBounds
import Mathlib.Tactic.Linarith

/-!
# All-order lifetime estimates in the weak-noise regime

The leading asymptotic holds for a varying threshold factor, hence
also when the system dimension diverges at an arbitrary rate.
-/

@[expose] public section

open Real Finset Filter
open scoped Topology

namespace Matrix

variable {K p : ℝ}

/-- Apply the full reciprocal logarithm enclosure to the universal reset time.
Only the upper bound needs a rounding allowance. -/
theorem attenuationTime_bounds (hK : 1 < K) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (attenuationTime K p : ℝ) ∈
      Set.Ioo (log K * (reciprocalLogApprox n p - logCoordinate p ^ (2 * n + 1) *
        ((1 - ∑ i ∈ range n, kaluzaCoeff oddMoment i) / 2)))
        (log K * (reciprocalLogApprox n p - logCoordinate p ^ (2 * n + 1) *
          (kaluzaCoeff oddMoment n / 2)) + 1) := by
  have h := reciprocalLogApprox_bounds hp n
  have hk := log_pos hK
  have h₀ := neg_pos.mpr (log_neg hp.1 hp.2)
  rw [attenuationTime, div_eq_mul_inv]
  refine ⟨lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hk) (Nat.le_ceil _),
    (Nat.ceil_lt_add_one (mul_pos hk (inv_pos.mpr h₀)).le).trans
      (add_lt_add_left (mul_lt_mul_of_pos_left ?_ hk) _)⟩
  · linarith [h.2]
  · linarith [h.1]

/-- The first-order relative estimate remains uniform for large `K`. -/
theorem attenuationTime_relative (hK : 1 < K) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (attenuationTime K p : ℝ) * (1 - p) / log K ∈
      Set.Ioo p (1 + (1 - p) / log K) := by
  have hk := log_pos hK
  have hδ := sub_pos.mpr hp.2
  have hz := logCoordinate_mem_Ioo hp
  have hl := inv_neg_log_leading hp
  have ha : p < (-log p)⁻¹ * (1 - p) := by
    rw [← div_lt_iff₀ hδ, show p / (1 - p) = 1 / (1 - p) - 1 by field_simp; ring]
    linarith [hl.2, hz.2]
  have hb : (-log p)⁻¹ * (1 - p) < 1 :=
    (lt_div_iff₀ hδ).mp (by linarith [hl.1, hz.1])
  have h₀ := neg_pos.mpr (log_neg hp.1 hp.2)
  rw [attenuationTime, div_eq_mul_inv (log K)]
  have ht := mul_le_mul_of_nonneg_right (Nat.le_ceil (log K * (-log p)⁻¹)) hδ.le
  have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (mul_pos hk (inv_pos.mpr h₀)).le) hδ
  rw [mul_assoc] at ht
  rw [add_mul, one_mul, mul_assoc] at hu
  refine ⟨(lt_div_iff₀ hk).mpr ?_, ?_⟩
  · rw [mul_comm p]
    exact (mul_lt_mul_of_pos_left ha hk).trans_le ht
  · rw [add_div' _ _ _ hk.ne', div_lt_div_iff_of_pos_right hk]
    linarith [mul_lt_mul_of_pos_left hb hk]

/-- Weak resets with varying threshold factors, including any
dimension schedule with `K = d+1 ≥ 3`. -/
theorem tendsto_attenuationTime_relative {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    {c : ℝ} (hc : 1 < c) (hu : ∀ᶠ i in l, c ≤ u i)
    (hv : ∀ᶠ i in l, v i ∈ Set.Ioo (0 : ℝ) 1) (ht : Tendsto v l (𝓝 1)) :
    Tendsto (fun i => (attenuationTime (u i) (v i) : ℝ) * (1 - v i) / log (u i)) l (𝓝 1) := by
  have hs := ((ht.const_sub 1).div_const (log c)).const_add 1
  rw [sub_self, zero_div, add_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hs
  · filter_upwards [hu, hv] with i hi hj
    exact (attenuationTime_relative (hc.trans_le hi) hj).1.le
  · filter_upwards [hu, hv] with i hi hj
    exact (attenuationTime_relative (hc.trans_le hi) hj).2.le.trans
      (add_le_add le_rfl (div_le_div_of_nonneg_left (sub_nonneg.mpr hj.2.le)
        (log_pos hc) (log_le_log (zero_lt_one.trans hc) hi)))

end Matrix
