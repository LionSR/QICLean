/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseCrossover
public import QICLean.Analysis.Real.LogCycleCorrection

/-!
# Sublinear system sizes and the square-root correction

Extract the leading power uniformly at every growing size below
linear. For an exponential written with inverse half-length in
the exponent, a correction factor survives at square-root size.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace ManyBody.Wire

variable {S : ℕ → ℕ} {x : ℝ}

/-- Largest half-length fitting the site budget. -/
def ringCap (N : ℕ) : ℕ := (N - 1) / 2

theorem ringCap_bounds (N : ℕ) :
    (N : ℝ) - 2 ≤ 2 * (ringCap N : ℝ) ∧ 2 * (ringCap N : ℝ) ≤ N := by
  unfold ringCap
  rw [sub_le_iff_le_add]
  constructor <;> exact_mod_cast (by omega)

private theorem ringCap_grows (hg : Tendsto (fun k ↦ (S k : ℝ)) atTop atTop) :
    Tendsto (fun k ↦ (ringCap (S k) : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [hg.eventually (eventually_ge_atTop (2 * b + 2))] with k hk
  linarith [(ringCap_bounds (S k)).1]

private theorem high_order_eventually
    (hs : Tendsto (fun k : ℕ ↦ (S k : ℝ) / k) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, 2 * ringCap (S k) + 2 < k := by
  filter_upwards [hs.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop 4] with k h hk
  rw [div_lt_iff₀ (by positivity)] at h
  have hk' : (4 : ℝ) < k := by exact_mod_cast hk
  have : 2 * (ringCap (S k) : ℝ) + 2 < k := by linarith [(ringCap_bounds (S k)).2]
  exact_mod_cast this

/-- The exact discrete power gives unit leading constant throughout
the sublinear regime, independently of parity. -/
theorem tendsto_finiteWorst_sublinear (hg : Tendsto (fun k ↦ (S k : ℝ)) atTop atTop)
    (hs : Tendsto (fun k : ℕ ↦ (S k : ℝ) / k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ringCap (S k) * cycleRatio (ringCap (S k)) ^ k
      * finiteWorst (S k) k) atTop (𝓝 1) := by
  have hp : Tendsto (fun k : ℕ ↦ (ringCap (S k) : ℝ) / k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ by positivity)
      (fun k ↦ div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (by unfold ringCap; omega)) (Nat.cast_nonneg _))
  refine (tendsto_cycleLoss_sublinear (ringCap_grows hg) hp).congr' ?_
  filter_upwards [high_order_eventually hs, hg.eventually (eventually_ge_atTop 5)] with k hk h
  have hN : 5 ≤ S k := by exact_mod_cast h
  rw [finiteWorst_high (p := ringCap (S k)) (by unfold ringCap; omega)
    (by unfold ringCap; omega) (by unfold ringCap; omega) hk]

private theorem correction_identity (N k : ℕ) :
    exp (k / (ringCap N : ℝ)) / cycleRatio (ringCap N) ^ k *
      (ringCap N * cycleRatio (ringCap N) ^ k * finiteWorst N k) =
    ringCap N * exp (k / (ringCap N : ℝ)) * finiteWorst N k := by
  have := cycleRatio_pos (ringCap N)
  field_simp

/-- If `k/p²` approaches a finite `x`, replacing `(1+1/p)^(-k)` by
`exp(-k/p)` requires a factor of `exp(x/2)` in the prefactor. -/
theorem tendsto_finiteWorst_corrected (hg : Tendsto (fun k ↦ (S k : ℝ)) atTop atTop)
    (hs : Tendsto (fun k : ℕ ↦ (S k : ℝ) / k) atTop (𝓝 0))
    (hx : Tendsto (fun k : ℕ ↦ (k : ℝ) / (ringCap (S k) : ℝ) ^ 2) atTop (𝓝 x)) :
    Tendsto (fun k : ℕ ↦ ringCap (S k) * exp (k / (ringCap (S k) : ℝ))
      * finiteWorst (S k) k) atTop (𝓝 (exp (x / 2))) := by
  have h := (tendsto_cycleRatio_correction (ringCap_grows hg) hx).mul
    (tendsto_finiteWorst_sublinear hg hs)
  rw [mul_one] at h
  exact h.congr fun k ↦ correction_identity (S k) k

/-- If `k/p²` diverges, the uncorrected continuous approximation
can be arbitrarily far below the optimum in relative terms. -/
theorem tendsto_finiteWorst_underestimate (hg : Tendsto (fun k ↦ (S k : ℝ)) atTop atTop)
    (hs : Tendsto (fun k : ℕ ↦ (S k : ℝ) / k) atTop (𝓝 0))
    (hx : Tendsto (fun k : ℕ ↦ (k : ℝ) / (ringCap (S k) : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun k : ℕ ↦ ringCap (S k) * exp (k / (ringCap (S k) : ℝ))
      * finiteWorst (S k) k) atTop atTop :=
  ((tendsto_cycleRatio_correction_atTop (ringCap_grows hg) hx).atTop_mul_pos
    zero_lt_one (tendsto_finiteWorst_sublinear hg hs)).congr fun k ↦ correction_identity (S k) k

end ManyBody.Wire
