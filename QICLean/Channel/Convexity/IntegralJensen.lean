/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
public import QICLean.Channel.Convexity.OperatorConvexJensen
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Integral assembly for operator Jensen inequalities

The integral step in Wolf Theorem 5.12 applies to any measurable parameter space,
and the measure need not be finite; integrability is required at both matrices.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

attribute [local instance] Matrix.instL2OpNormedAddCommGroup
attribute [local instance] Matrix.instL2OpNormedRing
attribute [local instance] Matrix.instL2OpNormedAlgebra

namespace Matrix

variable {n m : Type*} {α : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable [MeasurableSpace α] {μ : Measure α}

/-- Integrating almost-everywhere matrix inequalities commutes with a linear map.
This is the ordered integral step in Wolf Theorem 5.12, allowing different input
and output dimensions and arbitrary measures. Positivity of the map is needed to
establish the pointwise inequality, not to integrate it. -/
theorem integral_le_map_integral
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    {F : α → Matrix n n ℂ} {G : α → Matrix m m ℂ}
    (hF : Integrable F μ) (hG : Integrable G μ)
    (h : ∀ᵐ t ∂μ, G t ≤ T (F t)) :
    (∫ t, G t ∂μ) ≤ T (∫ t, F t ∂μ) := by
  have hTF : Integrable (fun t => T (F t)) μ := by
    simpa [LinearMap.coe_toContinuousLinearMap'] using
      (LinearMap.toContinuousLinearMap T).integrable_comp hF
  have hcomm : (∫ t, T (F t) ∂μ) = T (∫ t, F t ∂μ) := by
    simpa [LinearMap.coe_toContinuousLinearMap'] using
      (LinearMap.toContinuousLinearMap T).integral_comp_comm hF
  rw [← hcomm]
  exact integral_mono_ae hG hTF h

/-- An integral of operator-monotone functions is operator monotone, when the integrand is
integrable at every point of `I`. -/
theorem isOperatorMonotoneOn_integral {I : Set ℝ} {K : α → ℝ → ℝ}
    (hK : ∀ᵐ y ∂μ, IsOperatorMonotoneOn I (K y))
    (hint : ∀ x ∈ I, Integrable (fun y => K y x) μ) :
    IsOperatorMonotoneOn I (fun x => ∫ y, K y x ∂μ) := by
  intro d A B hA hB hspA hspB hAB
  have hk : ∀ {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian), spectrum ℝ M ⊆ I →
      ∀ i, Integrable (fun y => K y (hM.eigenvalues i)) μ :=
    fun hM hsp i => hint _ (hsp (hM.eigenvalues_mem_spectrum_real i))
  rw [hA.cfc_integral_of_eigenvalues K (hk hA hspA),
    hB.cfc_integral_of_eigenvalues K (hk hB hspB)]
  exact integral_le_map_integral LinearMap.id (hB.integrable_cfc_of_eigenvalues K (hk hB hspB))
    (hA.integrable_cfc_of_eigenvalues K (hk hA hspA))
    (hK.mono fun y hy => hy d A B hA hB hspA hspB hAB)

end Matrix
