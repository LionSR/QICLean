/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.DepolarizingMixture
import QICLean.Channel.Entanglement.EntanglementBreakingLimit
import Mathlib.Tactic.Module

/-!
# Exact boundary on a line of replacement mixtures

For a specified channel the universal reset bound can be conservative.
The set of transmission probabilities producing entanglement breaking
is a closed initial interval. A faithful reset state puts the right
endpoint strictly above zero, and gives a lower bound in terms of its
two smallest eigenvalues.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {a b : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ} {ρ : Mat b}

/-- Faithful reset states have a strictly positive reset strength. -/
theorem resetStrength_pos (hρ : ρ.PosDef) (hb : 2 ≤ b) :
    0 < resetStrength hρ.posSemidef hb := by
  have h (i : Fin (Fintype.card (Fin b))) : 0 < hρ.isHermitian.eigenvalues₀ i := by
    simpa [IsHermitian.eigenvalues] using hρ.eigenvalues_pos
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin b)))) i)
  exact Real.sqrt_pos.mpr (mul_pos (h _) (h _))

/-- Reducing transmission cannot restore entanglement. -/
theorem isEntanglementBreaking_withReset_of_le {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hρ : ρ.PosSemidef) (hq : IsEntanglementBreaking (withReset E ρ q)) :
    IsEntanglementBreaking (withReset E ρ p) := by
  apply isEntanglementBreaking_of_segment (E := E - tracePrepareMap ρ) _ _ hp hpq
  · convert tracePrepareMap_isEntanglementBreaking (a := a) hρ using 1
    simp only [withReset, Complex.ofReal_sub, Complex.ofReal_one]
    module
  · convert hq using 1
    simp only [withReset, Complex.ofReal_sub, Complex.ofReal_one]
    module

/-- The breaking region along the reset line is closed, including its endpoints. -/
theorem isClosed_setOf_isEntanglementBreaking_withReset
    (E : Mat a →ₗ[ℂ] Mat b) (ρ : Mat b) :
    IsClosed {r : ℝ | IsEntanglementBreaking (withReset E ρ r)} := by
  have hc : Continuous fun r : ℝ => choiMatrix (withReset E ρ r) := by
    simp only [withReset, choiMatrix_add, choiMatrix_smul]
    exact (Complex.continuous_ofReal.smul continuous_const).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const)
  simp only [isEntanglementBreaking_iff_isSeparable_choiMatrix]
  exact isClosed_setOf_isSeparable.preimage hc

/-- For a nonbreaking channel and a faithful preparation, the precise
threshold is attained and lies strictly between zero and one. -/
theorem exists_withReset_threshold (hE : IsChannel E) (hn : ¬ IsEntanglementBreaking E)
    (hρ : ρ.PosDef) (hb : 2 ≤ b) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1, resetStrength hρ.posSemidef hb /
      (1 + resetStrength hρ.posSemidef hb) ≤ u ∧
      ∀ p : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → (IsEntanglementBreaking (withReset E ρ p) ↔ p ≤ u) := by
  let w := resetStrength hρ.posSemidef hb
  have hw : 0 < w := resetStrength_pos hρ hb
  have hw' : 0 < 1 + w := by positivity
  have hp : w / (1 + w) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos hw hw').le, (div_le_iff₀ hw').mpr (by linarith)⟩
  have he : IsEntanglementBreaking (withReset E ρ (w / (1 + w))) := by
    apply (forall_withReset_isEntanglementBreaking_iff hρ.posSemidef hb hp).mpr _ a E hE
    change w / (1 + w) ≤ (1 - w / (1 + w)) * w
    apply le_of_eq
    field_simp
    ring
  obtain ⟨u, ⟨hu, he'⟩, hm⟩ := (isCompact_Icc.inter_right
    (isClosed_setOf_isEntanglementBreaking_withReset E ρ)).exists_isGreatest
      ⟨w / (1 + w), hp, he⟩
  have hle := hm ⟨hp, he⟩
  have hlt : u < 1 := hu.2.lt_of_ne fun h => hn (by
    change IsEntanglementBreaking (withReset E ρ u) at he'
    simpa [h, withReset] using he')
  exact ⟨u, ⟨(div_pos hw hw').trans_le hle, hlt⟩, hle, fun p hp =>
    ⟨fun h => hm ⟨hp, h⟩, fun h => isEntanglementBreaking_withReset_of_le hp.1 h
      hρ.posSemidef he'⟩⟩

end Matrix
