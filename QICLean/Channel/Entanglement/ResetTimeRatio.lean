/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.NoiseLifetime
public import QICLean.Analysis.Real.DyadicLogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Uniform rational enclosure for integer reset times

An order-`n` estimate is a lower bound within a factor of
`(1-9^(-n-1))²`, independently of dimension, reset state
and noise level.
-/

@[expose] public section

open Real Finset Filter
open scoped Topology

namespace Matrix

variable {K p : ℝ}

/-- Real-valued lower estimate using only finite sums and dyadic exponents. -/
noncomputable def attenuationEstimate (K p : ℝ) (n : ℕ) : ℝ :=
  logPrecision n * dyadicLogApprox n K / dyadicLogApprox n p⁻¹

/-- Dimension-independent two-sided relative precision before rounding. -/
theorem attenuationEstimate_bounds (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    attenuationEstimate K p n ∈
      Set.Icc (logPrecision n ^ 2 * (log K / (-log p))) (log K / (-log p)) := by
  have hq := (one_lt_inv₀ hp.1).mpr hp.2
  have hk := dyadicLogApprox_bounds hK n
  have hb := dyadicLogApprox_bounds hq.le n
  rw [log_inv] at hb
  have hw := (logPrecision_mem n).1
  have ha := log_nonneg hK
  have hd := neg_pos.mpr (log_neg hp.1 hp.2)
  have hz := dyadicLogApprox_pos hq n
  unfold attenuationEstimate
  rw [Set.mem_Icc, ← mul_div_assoc, sq, mul_assoc]
  constructor
  · exact div_le_div₀ (mul_nonneg hw.le ((mul_nonneg hw.le ha).trans hk.1))
      (mul_le_mul_of_nonneg_left hk.1 hw.le) hz hb.2
  · apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk.2 hw.le) hz.le)
    apply le_trans (div_le_div_of_nonneg_left (mul_nonneg hw.le ha) (mul_pos hw hd) hb.1)
    exact (mul_div_mul_left (log K) (-log p) hw.ne').le

/-- Every rounded estimate is a certified lower bound. -/
theorem ceil_attenuationEstimate_le (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ⌈attenuationEstimate K p n⌉₊ ≤ attenuationTime K p :=
  Nat.ceil_mono (attenuationEstimate_bounds hK hp n).2

/-- The estimate converges from below, also at exact integer thresholds. -/
theorem tendsto_attenuationEstimate (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (attenuationEstimate K p) atTop (𝓝 (log K / (-log p))) := by
  have ht := (tendsto_logPrecision.pow 2).mul_const (log K / (-log p))
  rw [one_pow, one_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => (attenuationEstimate_bounds hK hp n).1)
    (fun n => (attenuationEstimate_bounds hK hp n).2)

/-- Rounding the lower estimates eventually gives the exact time.
The side of approximation is essential at equality `K p^t = 1`. -/
theorem eventually_ceil_attenuationEstimate (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, ⌈attenuationEstimate K p n⌉₊ = attenuationTime K p := by
  by_cases hz : attenuationTime K p = 0
  · exact Eventually.of_forall fun n =>
      (ceil_attenuationEstimate_le hK hp n).antisymm (hz.symm ▸ Nat.zero_le _)
  have ht : (↑(attenuationTime K p - 1) : ℝ) < log K / (-log p) :=
    Nat.lt_ceil.mp (show attenuationTime K p - 1 < attenuationTime K p by omega)
  filter_upwards [(tendsto_attenuationEstimate hK hp).eventually (lt_mem_nhds ht)] with n hn
  exact (Nat.ceil_eq_iff hz).mpr ⟨hn,
    (attenuationEstimate_bounds hK hp n).2.trans (Nat.le_ceil _)⟩

end Matrix
