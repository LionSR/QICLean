/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.UniformReset
public import QICLean.Channel.Entanglement.SharpNoiseThreshold

/-!
# Uniform replacement and exact attenuation

For uniform resets the entire scheduling dependence is through the
survival probability. The sharp uniform survival threshold is `1/(d+1)`.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
local notation "Paired" => Fin d × Fin d → ℝ

/-- The maximally mixed reset attains the reciprocal dimension. -/
theorem resetStrength_maximallyMixedOn (d : ℕ) (hd : 2 ≤ d) :
    resetStrength (maximallyMixedOn_posSemidef (dA := d)) hd = (d : ℝ)⁻¹ := by
  have : NeZero d := ⟨by omega⟩
  have hρ : maximallyMixedOn (dA := d) ∈ densityMatrices d :=
    ⟨maximallyMixedOn_posSemidef, maximallyMixedOn_trace⟩
  refine le_antisymm (resetStrength_le_inv hρ hd) ?_
  have he : maximallyMixedOn (dA := d) =
      diagonal (fun _ : Fin d => (((d : ℝ)⁻¹ : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [maximallyMixedOn, h]
  have hE : IsEntanglementBreaking (resetLine (maximallyMixedOn (dA := d)) (d : ℝ)⁻¹ 1) := by
    rw [he]
    apply (isEntanglementBreaking_resetLine_diagonal_iff (fun _ => by positivity)
      (by positivity) zero_le_one).mpr
    intro i j _
    simp only [one_mul, sq, le_refl]
  have h := (isEntanglementBreaking_resetLine_iff_strength hρ.1 hd
    (by positivity : 0 ≤ (d : ℝ)⁻¹) zero_le_one).mp hE
  rwa [one_mul] at h

/-- At a fixed reset rate the maximally mixed state is the unique
optimizer of the strength parameter. -/
theorem resetStrength_eq_inv_iff {ρ : Mat} (hρ : ρ ∈ densityMatrices d) (hd : 2 ≤ d) :
    resetStrength hρ.1 hd = (d : ℝ)⁻¹ ↔ ρ = maximallyMixedOn := by
  refine ⟨eq_maximallyMixedOn_of_resetStrength hρ hd, fun h => ?_⟩
  subst ρ
  exact resetStrength_maximallyMixedOn d hd

/-- Uniform replacement after each step. The condition is necessary
even when all transmissions are identities. -/
theorem forall_channelTimeWindow_uniformReset_iff (hd : 2 ≤ d)
    {n : ℕ} {r : ℤ → ℝ} {s : ℤ}
    (hr : ∀ j < n, r (s + (j : ℤ)) ∈ Set.Icc (0 : ℝ) 1) :
    (∀ T : ℤ → Module.End ℂ Mat, (∀ j < n, IsChannel (T (s + (j : ℤ)))) →
      IsEntanglementBreaking (channelTimeWindow
        (fun t => withReset (T t) maximallyMixedOn (r t)) s n)) ↔
      (d + 1 : ℝ) * noResetProbability r s n ≤ 1 := by
  have : NeZero d := ⟨by omega⟩
  have hρ : maximallyMixedOn (dA := d) ∈ densityMatrices d :=
    ⟨maximallyMixedOn_posSemidef, maximallyMixedOn_trace⟩
  rw [forall_channelTimeWindow_withReset_iff hρ hd hr, resetStrength_maximallyMixedOn d hd,
    ← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast (by omega : 0 < d))]
  constructor <;> intro h <;> linarith

/-- Sharp power law with a fixed, possibly nonunital, transmitted channel. -/
theorem forall_pow_uniformReset_iff (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) :
    (∀ T : Module.End ℂ Mat, IsChannel T →
      IsEntanglementBreaking ((withReset T maximallyMixedOn p) ^ n)) ↔
      (d + 1 : ℝ) * p ^ n ≤ 1 := by
  have : NeZero d := ⟨by omega⟩
  have hρ : maximallyMixedOn (dA := d) ∈ densityMatrices d :=
    ⟨maximallyMixedOn_posSemidef, maximallyMixedOn_trace⟩
  rw [forall_pow_withReset_iff hρ hd hp, resetStrength_maximallyMixedOn d hd,
    ← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast (by omega : 0 < d))]
  constructor <;> intro h <;> linarith

end Matrix
