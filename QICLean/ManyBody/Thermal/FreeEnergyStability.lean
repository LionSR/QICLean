/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.GibbsStability
import QICLean.Entropy.Relative.OptimalPinsker
import QICLean.Analysis.Real.BinaryTilt

/-!
# Stability of free-energy excess away from equilibrium

The square root of twice the free-energy excess is one-Lipschitz
in the dimensionless Hamiltonian modulo addition of a scalar.
The state being evaluated may have arbitrary rank.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ H K : Matrix n n ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian) (β γ : ℝ)
local notation "Mat" => Matrix n n ℂ

variable (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)

include hH hK hρ ht

/-- Change of free-energy excess with separate equilibrium and
off-equilibrium terms. -/
theorem abs_quantumRelativeEntropy_gibbsState_change_le (c : ℝ) :
    let R := ‖γ • K - β • H - c • (1 : Mat)‖
    |quantumRelativeEntropy ρ (gibbsState γ K) - quantumRelativeEntropy ρ (gibbsState β H) -
      quantumRelativeEntropy (gibbsState β H) (gibbsState γ K)| ≤
        R * traceNorm (ρ - gibbsState β H) := by
  rw [quantumRelativeEntropy_gibbsState_change hH hK β γ hρ ht, add_sub_right_comm,
    add_sub_cancel_left, add_sub_cancel_left]
  exact abs_re_trace_mul_sub_le (ht.trans (gibbsState_trace β hH).symm) _ c

private theorem sqrt_freeEnergy_one_sided (c : ℝ) :
    √(2 * quantumRelativeEntropy ρ (gibbsState γ K)) ≤
      √(2 * quantumRelativeEntropy ρ (gibbsState β H)) +
        ‖γ • K - β • H - c • (1 : Mat)‖ := by
  let R := ‖γ • K - β • H - c • (1 : Mat)‖
  have hr : 0 ≤ R := norm_nonneg _
  have h := abs_le.mp (abs_quantumRelativeEntropy_gibbsState_change_le hH hK β γ hρ ht c)
  have he := (quantumRelativeEntropy_gibbsState_le_logSpecht hH hK β γ c).trans
    (Real.logSpecht_le_sq (by positivity))
  have hs := gibbsState_posDef β hH
  have hp := half_mul_traceNorm_sub_sq_le_quantumRelativeEntropy hρ ht
    hs.posSemidef (gibbsState_trace β hH) (hs.ker_le_any ρ)
  have hd : traceNorm (ρ - gibbsState β H) ≤ √(2 * quantumRelativeEntropy ρ (gibbsState β H)) :=
    Real.le_sqrt_of_sq_le (by linarith only [hp])
  have hz : 0 ≤ 2 * quantumRelativeEntropy ρ (gibbsState β H) := by
    linarith only [hp, sq_nonneg (traceNorm (ρ - gibbsState β H))]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  linarith only [h.2, he, Real.sq_sqrt hz, mul_le_mul_of_nonneg_left hd hr]

/-- The square root of twice the relative entropy is one-Lipschitz
as a function of `β H` in operator norm modulo scalars. -/
theorem abs_sqrt_freeEnergy_sub_le (c : ℝ) :
    |√(2 * quantumRelativeEntropy ρ (gibbsState γ K)) -
      √(2 * quantumRelativeEntropy ρ (gibbsState β H))| ≤
        ‖γ • K - β • H - c • (1 : Mat)‖ := by
  have hh := sqrt_freeEnergy_one_sided hK hH γ β hρ ht (-c)
  have he : β • H - γ • K - (-c) • (1 : Mat) = -(γ • K - β • H - c • (1 : Mat)) := by
    rw [neg_smul]
    abel
  rw [he, norm_neg] at hh
  exact abs_sub_le_iff.mpr ⟨by linarith only [sqrt_freeEnergy_one_sided hH hK β γ hρ ht c],
    by linarith only [hh]⟩

end ManyBody.GlobalMarkov
