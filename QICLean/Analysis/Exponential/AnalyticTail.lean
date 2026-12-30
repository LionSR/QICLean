/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.Constructions

/-!
# Analytic remainders for Banach algebra exponentials

The remainder after extracting the first `k` coefficients, divided by
`t ^ k`, extends analytically through zero. The identity holds on the
entire line and does not require a nonzero scalar.
-/

@[expose] public section

open Finset

/-- Extract a finite Taylor polynomial, retaining the analytic tail
and its constant coefficient. -/
theorem HasFPowerSeriesAt.exists_analytic_tail {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E}
    {p : FormalMultilinearSeries 𝕜 𝕜 E} (hp : HasFPowerSeriesAt f p 0) (k : ℕ) :
    ∃ g : 𝕜 → E, AnalyticAt 𝕜 g 0 ∧ g 0 = p.coeff k ∧
      ∀ t, f t = (∑ i ∈ range k, t ^ i • p.coeff i) + t ^ k • g t := by
  induction k generalizing f p with
  | zero =>
    exact ⟨f, hp.analyticAt, (hp.coeff_zero fun _ ↦ 1).symm, by simp⟩
  | succ k ih =>
    obtain ⟨g, hg, h0, ht⟩ := ih hp.dslope_fslope
    refine ⟨g, hg, h0.trans FormalMultilinearSeries.coeff_fslope, fun t ↦ ?_⟩
    have h := sub_smul_dslope f 0 t
    rw [sub_zero, ht] at h
    rw [sum_range_succ', ← eq_sub_iff_add_eq.mp h]
    simp only [FormalMultilinearSeries.coeff_fslope, smul_add, Finset.smul_sum, smul_smul,
      pow_succ', pow_zero, one_smul]
    change _ + f 0 = _ + p.coeff 0 + _
    rw [show p.coeff 0 = f 0 from hp.coeff_zero fun _ ↦ 1]
    abel

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The exponential on a ray has an analytic remainder at every order,
including the explicit leading coefficient. -/
theorem exists_exp_analytic_tail (A : 𝔸) (k : ℕ) :
    ∃ g : ℝ → 𝔸, AnalyticAt ℝ g 0 ∧ g 0 = (k.factorial : ℝ)⁻¹ • A ^ k ∧
      ∀ t, exp (t • A) =
        (∑ i ∈ range k, (t ^ i / i.factorial : ℝ) • A ^ i) + t ^ k • g t := by
  let u := ContinuousLinearMap.toSpanSingleton ℝ A
  have hp : HasFPowerSeriesAt exp (expSeries ℝ 𝔸) (u 0) := by
    rw [map_zero]
    exact exp_hasFPowerSeriesAt_zero
  have hc (i : ℕ) : ((expSeries ℝ 𝔸).compContinuousLinearMap u).coeff i =
      (i.factorial : ℝ)⁻¹ • A ^ i := by
    simp only [FormalMultilinearSeries.coeff, FormalMultilinearSeries.compContinuousLinearMap_apply,
      Function.comp_def, Pi.one_apply, u, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, expSeries_apply_eq]
  obtain ⟨g, hg, h0, he⟩ := hp.compContinuousLinearMap.exists_analytic_tail k
  refine ⟨g, hg, h0.trans (hc k), fun t ↦ ?_⟩
  simpa only [hc, smul_smul, div_eq_mul_inv, Function.comp_apply, u,
    ContinuousLinearMap.toSpanSingleton_apply] using he t

/-- Second-order expansion with the remainder evaluated continuously
at zero. The form `1 + t • (A + t • g t)` avoids division in applications. -/
theorem exists_exp_second_order (A : 𝔸) :
    ∃ g : ℝ → 𝔸, ContinuousAt g 0 ∧ g 0 = (2 : ℝ)⁻¹ • A ^ 2 ∧
      ∀ t, exp (t • A) = 1 + t • (A + t • g t) := by
  obtain ⟨g, hg, h0, he⟩ := exists_exp_analytic_tail A 2
  refine ⟨g, hg.continuousAt, by simpa using h0, fun t ↦ ?_⟩
  simpa [sum_range_succ, sq, smul_add, smul_smul, add_assoc] using he t

end NormedSpace
