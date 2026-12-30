/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ResetPair
import Mathlib.Tactic.Module

/-!
# Replacement noise along a quantum channel

Each transmission is followed by an independent reset with probability
`1-r`. The input and output dimensions may differ and the transmitted
channel need not preserve the maximally mixed state.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- Mixture of a transmitted map and a fixed output replacement.
The scalar `r` is the probability of transmission. -/
noncomputable def withReset (E : Mat a →ₗ[ℂ] Mat b) (ρ : Mat b) (r : ℝ) :
    Mat a →ₗ[ℂ] Mat b :=
  (r : ℂ) • E + ((1 - r : ℝ) : ℂ) • tracePrepareMap ρ

/-- The two contributions to the output on an arbitrary operator. -/
theorem withReset_apply (ρ : Mat b) (r : ℝ) (X : Mat a) :
    withReset E ρ r X = (r : ℂ) • E X + ((1 - r : ℝ) : ℂ) • X.trace • ρ := by
  rw [withReset, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    tracePrepareMap_apply]

/-- Resetting after a channel produces a channel. -/
theorem withReset_isChannel (hE : IsChannel E) {ρ : Mat b}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsChannel (withReset E ρ r) := by
  refine ⟨(hE.cp.smul_nonneg hr.1).add
    ((tracePrepareMap_isCPMap _ hρ).smul_nonneg (sub_nonneg.mpr hr.2)), fun X => ?_⟩
  rw [withReset_apply, trace_add, trace_smul, trace_smul, trace_smul, ht, hE.tp]
  simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- At fixed reset state the sharp reset threshold controls every
trace-preserving channel, including rectangular ones. -/
theorem isEntanglementBreaking_resetLine_comp (hE : IsChannel E) {ρ : Mat b}
    {p q : ℝ} (he : IsEntanglementBreaking (resetLine ρ p q)) :
    IsEntanglementBreaking ((p : ℂ) • E + (q : ℂ) • tracePrepareMap ρ) := by
  convert he.comp_isCPMap hE.cp using 1
  apply LinearMap.ext
  intro X
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, tracePrepareMap_apply,
    LinearMap.comp_apply, resetLine_apply, hE.tp]

/-- A guarantee uniform over all input dimensions and channels is sharp
on the identity channel. -/
theorem forall_withReset_isEntanglementBreaking_iff {ρ : Mat b}
    (hρ : ρ.PosSemidef) (hb : 2 ≤ b) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (∀ (n : ℕ) (S : Mat n →ₗ[ℂ] Mat b), IsChannel S →
      IsEntanglementBreaking (withReset S ρ r)) ↔ r ≤ (1 - r) * resetStrength hρ hb := by
  rw [← isEntanglementBreaking_resetLine_iff_strength hρ hb hr.1 (sub_nonneg.mpr hr.2)]
  exact ⟨fun h => h b _ isChannel_id, fun h _ _ hs => isEntanglementBreaking_resetLine_comp hs h⟩

/-- A closed interval of coefficients in the entanglement-breaking cone. -/
theorem isEntanglementBreaking_of_segment {S : Mat a →ₗ[ℂ] Mat b} {p w : ℝ}
    (h₀ : IsEntanglementBreaking (S - (p : ℂ) • E))
    (h₁ : IsEntanglementBreaking (S + ((w - p : ℝ) : ℂ) • E))
    (hp : 0 ≤ p) (hpw : p ≤ w) : IsEntanglementBreaking S := by
  by_cases hw : w = 0
  · have he : p = 0 := by linarith
    simpa [he] using h₀
  have he : IsEntanglementBreaking ((w : ℂ) • S) := by
    convert (h₀.smul_nonneg (sub_nonneg.mpr hpw)).add (h₁.smul_nonneg hp) using 1
    rw [Complex.ofReal_sub]
    module
  have hi := he.smul_nonneg (inv_nonneg.mpr (hp.trans hpw))
  rwa [Complex.ofReal_inv, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hw)] at hi

end Matrix
