/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Basic
public import QICLean.Channel.Semigroup.Basic
public import QICLean.Channel.Semigroup.CPClosure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Lindblad Form — Trace-preserving semigroups and trace-annihilating generators

This file proves the equivalence between trace-annihilating generators and
trace-preserving semigroups.

## Main results

* `isTracePreservingMap_expSemigroup_of_isTraceAnnihilating` — TA → TP semigroup.
* `isTraceAnnihilating_of_isTracePreservingMap_semigroup` — TP semigroup → TA.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators NNReal MatrixOrder TNOperatorSpace
open Matrix

noncomputable section

variable {D : ℕ}

-- Supply the native normability witness for the already chosen matrix operator topology.
local instance : IsNormableSpace ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  ⟨⟨normSeminorm ℂ (Matrix (Fin D) (Fin D) ℂ),
    norm_withSeminorms ℂ (Matrix (Fin D) (Fin D) ℂ)⟩⟩

section LindbladForms

/-! ## Equivalence: trace-annihilating ↔ trace-preserving semigroup -/

/-- If `L` is trace-annihilating, then `exp(tL)` is trace-preserving for all `t`: the trace
satisfies `tr ∘ (tL) = 0`, hence `tr ∘ exp(tL) = tr`. -/
theorem isTracePreservingMap_expSemigroup_of_isTraceAnnihilating
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hTA : IsTraceAnnihilating L)
    (t : ℝ) :
    IsTracePreservingMap (expSemigroup L t) := by
  intro ρ
  have h := ContinuousLinearMap.apply_exp_of_forall_apply_eq_smul ((t : ℂ) • endEquiv L)
    (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin D) ℂ ℂ)) (c := 0)
    (fun X ↦ (show trace ((t : ℂ) • L X) = 0 by rw [trace_smul, hTA, smul_zero]).trans
      (zero_smul ℂ _).symm) ρ
  rwa [Complex.exp_zero, one_smul] at h

/-- If `exp(tL)` is trace-preserving for all `t ≥ 0`, then `L` is trace-annihilating: `tr(L(ρ))` is
the right derivative at `t = 0` of the constant function `t ↦ tr(exp(tL)(ρ))`. -/
theorem isTraceAnnihilating_of_isTracePreservingMap_semigroup
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hTP : ∀ t : ℝ, 0 ≤ t → IsTracePreservingMap (expSemigroup L t)) :
    IsTraceAnnihilating L := by
  intro ρ
  have hderiv : HasDerivAt (fun t : ℝ ↦ trace (expSemigroup L t ρ))
      (trace (expSemigroup L 0 (L ρ))) 0 :=
    ((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin D) ℂ ℂ)).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expSemigroup_apply L ρ 0)
  rw [expSemigroup_zero, LinearMap.id_apply] at hderiv
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hderiv.hasDerivWithinAt
    ((hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (trace ρ)).congr
      (fun t ht ↦ hTP t ht ρ) (hTP 0 le_rfl ρ))

end LindbladForms

end -- noncomputable section
