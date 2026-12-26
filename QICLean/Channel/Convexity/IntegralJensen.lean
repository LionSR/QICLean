/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
public import QICLean.Channel.Basic
public import QICLean.Channel.Convexity.OperatorConvexJensen
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.Resolvent.FunctionalCalculus
import QICLean.Channel.Convexity.OperatorMonotoneDual

/-!
# Integral assembly for operator Jensen inequalities

The integral step in Wolf Theorem 5.12 applies to any measurable parameter space,
not just the measures representing real powers. Integrability is required at both
matrices; no finiteness assumption on the measure is imposed. This is a prerequisite
for the general theorem, not a characterization of operator-convex functions.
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

/-- Jensen passes from an almost-everywhere family of scalar functional-calculus
kernels to a represented function. The representation is required only at the
input and its image. This is the integral assembly in Wolf Theorem 5.12; it does
not assert the integral characterization in Theorem 5.8. -/
theorem cfc_jensen_of_integral_representation
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (A : Matrix n n ℂ) (f : ℝ → ℝ) (k : α → ℝ → ℝ)
    (hA : Integrable (fun t => cfc (k t) A) μ)
    (hTA : Integrable (fun t => cfc (k t) (T A)) μ)
    (hfA : cfc f A = ∫ t, cfc (k t) A ∂μ)
    (hfTA : cfc f (T A) = ∫ t, cfc (k t) (T A) ∂μ)
    (hk : ∀ᵐ t ∂μ, cfc (k t) (T A) ≤ T (cfc (k t) A)) :
    cfc f (T A) ≤ T (cfc f A) := by
  rw [hfA, hfTA]
  exact integral_le_map_integral T hA hTA hk

section PositiveMapResolvent

variable {D : ℕ}

local notation "MatD" => Matrix (Fin D) (Fin D) ℂ

/-- Resolvent form of Jensen's inequality for a positive subunital map: for positive
semidefinite `A` and `t > 0`,
`((T A) + t • 1)⁻¹ ≤ T ((A + t • 1)⁻¹) + t⁻¹ • (1 - T 1)`.

This is the subunital Jensen inequality with defect term
(`IsOperatorConvexOn.jensen_subunital_add_defect`) for the operator-convex function
`x ↦ (x + t)⁻¹` on `[0, ∞)`. -/
lemma positiveMap_resolvent_inv_le
    {T : MatD →ₗ[ℂ] MatD} (hT : IsPositiveMap T)
    (hSub : T 1 ≤ (1 : MatD)) {A : MatD} (hA : A.PosSemidef)
    {t : ℝ} (ht : 0 < t) :
    ((T A) + t • (1 : MatD))⁻¹ ≤
      T ((A + t • (1 : MatD))⁻¹) + t⁻¹ • (1 - T 1) := by
  have hconv : IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ (x + t)⁻¹) := by
    simpa only [neg_neg] using (isOperatorMonotoneOn_neg_inv_add (I := Set.Ici (0 : ℝ)) (c := t)
      fun x hx ↦ by linarith [show (0 : ℝ) ≤ x from hx]).isOperatorConvexOn_neg
  have hpos {M : MatD} (hM : M.PosSemidef) : ∀ x ∈ spectrum ℝ M, x + t ≠ 0 := fun x hx ↦
    (by linarith [spectrum_nonneg_of_nonneg hM.nonneg hx] : 0 < x + t).ne'
  have hTA := hT A hA
  have h := hconv.jensen_subunital_add_defect Set.self_mem_Ici hT hSub hA.isHermitian
    fun _ hx ↦ spectrum_nonneg_of_nonneg hA.nonneg hx
  rwa [hA.isHermitian.cfc_inv_add_smul_one (hpos hA),
    hTA.isHermitian.cfc_inv_add_smul_one (hpos hTA), zero_add, Complex.coe_smul] at h

/-- Jensen's inequality for a single convex Löwner-integral real-power integrand
under a positive subunital map.

For every real `p` and `t > 0`, this proves the pointwise inequality
`cfc (Real.rpowIntegrand₁₂ p t) (T A) ≤ T (cfc (Real.rpowIntegrand₁₂ p t) A)`.
The inequality direction is reversed relative to the concave integrand, since
`Real.rpowIntegrand₁₂` is operator convex. -/
lemma positiveMap_rpowIntegrand₁₂_jensen
    {T : MatD →ₗ[ℂ] MatD} (hT : IsPositiveMap T)
    (hSub : T 1 ≤ (1 : MatD)) {A : MatD} (hA : A.PosSemidef)
    {p t : ℝ} (ht : 0 < t) :
    cfc (Real.rpowIntegrand₁₂ p t) (T A) ≤
      T (cfc (Real.rpowIntegrand₁₂ p t) A) := by
  classical
  have hTA : (T A).PosSemidef := hT A hA
  have hAeq := cfc_rpowIntegrand₁₂_eq_resolvent (p := p) hA ht
  have hTAeq := cfc_rpowIntegrand₁₂_eq_resolvent (p := p) hTA ht
  rw [hAeq, hTAeq]
  have hres := positiveMap_resolvent_inv_le hT hSub hA ht
  have hscale_nonneg : 0 ≤ t ^ p := Real.rpow_nonneg (le_of_lt ht) p
  have hsub :
      0 ≤ (T ((A + t • (1 : MatD))⁻¹) + t⁻¹ • (1 - T 1)) - ((T A) + t • (1 : MatD))⁻¹ :=
    sub_nonneg.mpr hres
  have hscaled :
      (0 : MatD) ≤ t ^ p •
        ((T ((A + t • (1 : MatD))⁻¹) + t⁻¹ • (1 - T 1)) - ((T A) + t • (1 : MatD))⁻¹) := by
    rw [Matrix.le_iff] at hsub ⊢
    simpa using hsub.smul hscale_nonneg
  have ht_powR : t ^ (p - 1) = t ^ p * t⁻¹ := by
    rw [Real.rpow_sub_one ht.ne']
    ring
  have hgoal :
      (T (t ^ (p - 2) • A + t ^ p • ((t • (1 : MatD)) + A)⁻¹ - t ^ (p - 1) • (1 : MatD))) -
          (t ^ (p - 2) • (T A) + t ^ p • ((t • (1 : MatD)) + T A)⁻¹ -
            t ^ (p - 1) • (1 : MatD)) =
        t ^ p • ((T ((A + t • (1 : MatD))⁻¹) + t⁻¹ • (1 - T 1)) -
          ((T A) + t • (1 : MatD))⁻¹) := by
    simp only [map_sub, map_add, LinearMap.map_smul_of_tower]
    rw [add_comm (t • (1 : MatD)) A, add_comm (t • (1 : MatD)) (T A)]
    rw [smul_sub, smul_add, smul_smul, smul_sub,
      show (t : ℝ) ^ (p - 1) = t ^ p * t⁻¹ from ht_powR]
    match_scalars <;> ring
  rw [Matrix.le_iff]
  rw [hgoal]
  rw [Matrix.le_iff] at hscaled
  simpa using hscaled

end PositiveMapResolvent

/-- Any integrable positive mixture of resolvent kernels satisfies subunital
Jensen. This supplies the measure assembly needed in Wolf Theorem 5.12 without
assuming a finite representing measure or restricting the mixture to powers.
The kernel exponent is an arbitrary fixed real number. -/
theorem cfc_jensen_of_resolvent_representation
    {D : ℕ}
    {T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ} (hT : IsPositiveMap T)
    (hSub : T 1 ≤ (1 : Matrix (Fin D) (Fin D) ℂ))
    {A : Matrix (Fin D) (Fin D) ℂ} (hA : A.PosSemidef)
    (f : ℝ → ℝ) {p : ℝ}
    (t : α → ℝ) (ht : ∀ᵐ i ∂μ, 0 < t i)
    (hAint : Integrable (fun i => cfc (Real.rpowIntegrand₁₂ p (t i)) A) μ)
    (hTAint : Integrable (fun i => cfc (Real.rpowIntegrand₁₂ p (t i)) (T A)) μ)
    (hfA : cfc f A = ∫ i, cfc (Real.rpowIntegrand₁₂ p (t i)) A ∂μ)
    (hfTA : cfc f (T A) = ∫ i, cfc (Real.rpowIntegrand₁₂ p (t i)) (T A) ∂μ) :
    cfc f (T A) ≤ T (cfc f A) := by
  apply cfc_jensen_of_integral_representation T A f
    (fun i => Real.rpowIntegrand₁₂ p (t i)) hAint hTAint hfA hfTA
  filter_upwards [ht] with i hi
  exact Matrix.positiveMap_rpowIntegrand₁₂_jensen hT hSub hA hi

/-- Scalar spectral representations suffice for integral Jensen. Unlike the
operator-valued assembly theorem, all integrability assumptions here concern
real functions at finitely many eigenvalues. No continuity is required. -/
theorem cfc_jensen_of_scalar_integral
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (hTA : (T A).IsHermitian)
    (k : α → ℝ → ℝ)
    (hkA : ∀ i, Integrable (fun t => k t (hA.eigenvalues i)) μ)
    (hkTA : ∀ i, Integrable (fun t => k t (hTA.eigenvalues i)) μ)
    (hk : ∀ᵐ t ∂μ, cfc (k t) (T A) ≤ T (cfc (k t) A)) :
    cfc (fun x => ∫ t, k t x ∂μ) (T A) ≤
      T (cfc (fun x => ∫ t, k t x ∂μ) A) := by
  exact cfc_jensen_of_integral_representation T A _ k
    (hA.integrable_cfc_of_eigenvalues k hkA)
    (hTA.integrable_cfc_of_eigenvalues k hkTA)
    (hA.cfc_integral_of_eigenvalues k hkA)
    (hTA.cfc_integral_of_eigenvalues k hkTA) hk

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
