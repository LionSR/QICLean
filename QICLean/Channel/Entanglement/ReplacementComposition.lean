/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.DepolarizingMixture
public import QICLean.Channel.Entanglement.PPTChannelSquare

/-!
# Composing replacement noise through rectangular channels

Without keeping track of every reset history, propagate the weight
of the no-reset contribution and one further scalar. The latter records
how much of the unperturbed map the entanglement-breaking remainder can
absorb.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- The difference `S - p E` is entanglement breaking and stays so
when we add `w E`. Its action on traceless matrices vanishes. -/
def IsResetDecomposition (S E : Mat a →ₗ[ℂ] Mat b) (p w : ℝ) : Prop :=
  IsChannel S ∧ IsChannel E ∧ 0 ≤ p ∧
    (∀ X, X.trace = 0 → S X = (p : ℂ) • E X) ∧
    IsEntanglementBreaking (S - (p : ℂ) • E) ∧
    IsEntanglementBreaking (S + ((w - p : ℝ) : ℂ) • E)

variable {S : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ} {p w : ℝ}

/-- With no reset yet the survival probability is one. -/
theorem _root_.IsChannel.isResetDecomposition (h : IsChannel E) :
    IsResetDecomposition E E 1 0 := by
  refine ⟨h, h, zero_le_one, fun X _ => by simp, ?_, ?_⟩ <;>
    simpa using (isEntanglementBreaking_zero (a := a) (b := b))

/-- Once the remainder absorbs the surviving contribution, the map
breaks entanglement. -/
theorem IsResetDecomposition.isEntanglementBreaking
    (h : IsResetDecomposition S E p w) (hwp : p ≤ w) : IsEntanglementBreaking S := by
  obtain ⟨_, _, hp, _, h₀, h₁⟩ := h
  exact isEntanglementBreaking_of_segment h₀ h₁ hp hwp

/-- Appending a noisy transmission of strength `r` multiplies the
surviving weight by `r` and updates `w` by a single affine operation. -/
theorem IsResetDecomposition.step (h : IsResetDecomposition S E p w)
    (hF : IsChannel F) {ρ : Mat c} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    {r v : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hv : IsEntanglementBreaking (resetLine ρ v 1)) :
    IsResetDecomposition ((withReset F ρ r).comp S) (F.comp E) (r * p)
      (r * w + (1 - r) * v) := by
  obtain ⟨hS, hE, hp, hx, h₀, h₁⟩ := h
  have hy : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  refine ⟨isChannel_comp hS (withReset_isChannel hF hρ ht hr), isChannel_comp hE hF,
    mul_nonneg hr.1 hp, ?_, ?_, ?_⟩
  · intro X hX
    rw [LinearMap.comp_apply, withReset_apply, hS.tp, hX, zero_smul, smul_zero, add_zero,
      hx X hX, map_smul, smul_smul, Complex.ofReal_mul, LinearMap.comp_apply]
  · convert ((hF.cp.isPositiveMap.comp_isEntanglementBreaking h₀).smul_nonneg hr.1).add
      ((tracePrepareMap_isEntanglementBreaking hρ).smul_nonneg hy) using 1
    apply LinearMap.ext
    intro X
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, withReset_apply,
      LinearMap.smul_apply, hS.tp X, tracePrepareMap_apply, map_sub, map_smul, Complex.ofReal_mul]
    module
  · have he := isEntanglementBreaking_resetLine_comp (isChannel_comp hE hF) hv
    convert ((hF.cp.isPositiveMap.comp_isEntanglementBreaking h₁).smul_nonneg hr.1).add
      (he.smul_nonneg hy) using 1
    apply LinearMap.ext
    intro X
    simp only [LinearMap.add_apply, LinearMap.comp_apply, withReset_apply, LinearMap.smul_apply,
      hS.tp X, tracePrepareMap_apply, map_add, map_smul, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_add]
    module

end Matrix
