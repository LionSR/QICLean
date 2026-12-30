/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ResetBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exact integer time for entanglement breaking under repeated resets

The logarithmic formula applies for nonzero transmission and nonzero
reset probability. The probability criterion also handles the two
endpoints. A singular reset has no finite universal time for positive
transmission.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
local notation "Paired" => Fin d × Fin d → ℝ

/-- First integer at which `K p^n ≤ 1`, for `K ≥ 1` and `0 < p < 1`. -/
noncomputable def attenuationTime (K p : ℝ) : ℕ := ⌈Real.log K / (-Real.log p)⌉₊

/-- An exact conversion with no rounding loss at equality. -/
theorem attenuationTime_le_iff {K p : ℝ} (hK : 0 < K) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) : attenuationTime K p ≤ n ↔ K * p ^ n ≤ 1 := by
  have hp' := hp.1
  rw [attenuationTime, Nat.ceil_le, div_le_iff₀ (neg_pos.mpr (Real.log_neg hp.1 hp.2)),
    ← Real.log_le_log_iff (mul_pos hK (pow_pos hp' n)) one_pos,
    Real.log_mul hK.ne' (pow_pos hp' n).ne', Real.log_one, Real.log_pow]
  constructor <;> intro h <;> linarith

/-- Exact least universal time for arbitrary repeated transmissions
when the reset strength is positive. -/
theorem forall_pow_withReset_iff_attenuationTime {ρ : Mat}
    (hρ : ρ ∈ densityMatrices d) (hd : 2 ≤ d) (hs : 0 < resetStrength hρ.1 hd)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (∀ T : Module.End ℂ Mat, IsChannel T → IsEntanglementBreaking ((withReset T ρ p) ^ n)) ↔
      attenuationTime (1 + (resetStrength hρ.1 hd)⁻¹) p ≤ n := by
  rw [forall_pow_withReset_iff hρ hd ⟨hp.1.le, hp.2.le⟩, attenuationTime_le_iff (by positivity) hp,
    ← div_le_iff₀ hs, add_mul, one_mul, inv_mul_eq_div]
  constructor <;> intro h <;> linarith

/-- No positive transmission probability can guarantee finite-time
entanglement breaking with a reset of zero strength. -/
theorem not_forall_pow_withReset_of_strength_zero {ρ : Mat}
    (hρ : ρ ∈ densityMatrices d) (hd : 2 ≤ d) (hs : resetStrength hρ.1 hd = 0)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    ¬ ∀ T : Module.End ℂ Mat, IsChannel T → IsEntanglementBreaking ((withReset T ρ p) ^ n) := by
  rw [forall_pow_withReset_iff hρ hd ⟨hp.1.le, hp.2⟩, hs, mul_zero]
  exact not_le_of_gt (pow_pos hp.1 n)

/-- Among all fixed reset states the optimal universal time is
`ceil(log (d+1) / (-log p))`. -/
theorem exists_reset_forall_pow_iff (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) :
    (∃ ρ ∈ densityMatrices d, ∀ T : Module.End ℂ Mat, IsChannel T →
      IsEntanglementBreaking ((withReset T ρ p) ^ n)) ↔
      attenuationTime (d + 1 : ℝ) p ≤ n := by
  have : NeZero d := ⟨by omega⟩
  have hr : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hm : maximallyMixedOn (dA := d) ∈ densityMatrices d :=
    ⟨maximallyMixedOn_posSemidef, maximallyMixedOn_trace⟩
  rw [attenuationTime_le_iff (by positivity) hp, ← forall_pow_uniformReset_iff hd hr]
  refine ⟨?_, fun h => ⟨_, hm, h⟩⟩
  rintro ⟨ρ, hρ, h⟩
  rw [forall_pow_withReset_iff hm hd hr, resetStrength_maximallyMixedOn d hd]
  exact ((forall_pow_withReset_iff hρ hd hr n).mp h).trans
    (mul_le_mul_of_nonneg_left (resetStrength_le_inv hρ hd)
      (sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2)))

end Matrix
