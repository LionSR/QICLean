/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.ExponentialWindowError
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Stability for the optimal exponential moment outside a window

A probability law nearly attaining the optimal negative exponential moment
is close to the three contact points in the mean square of the change in
the square root of the weight. The same estimate charges excess tail mass,
slack in the mean bound, and mass in the left tail before balance.
-/

@[expose] public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ} {r p z : ℝ}

/-- The error in replacing the half exponential by its value at the
contact point of the region containing the observation. -/
noncomputable def expWindowAmplitudeError (r z y : ℝ) : ℝ :=
  (exp (-y / 2) - exp (-expWindowAtom r z y / 2)) ^ 2

private noncomputable def expWindowLine (r z y : ℝ) : ℝ :=
  exp z * (1 - z - y + if y ≤ -r ∨ r ≤ y then expForwardCost (r + z) else 0) +
    if y ≤ -r then expWindowLeftCost r z else 0

private theorem integral_expWindowLine (r z : ℝ) (hm : Measurable Y) (hy : Integrable Y μ) :
    Integrable (fun ω ↦ expWindowLine r z (Y ω)) μ ∧
    (∫ ω, expWindowLine r z (Y ω) ∂μ) =
      exp z * (1 - z - (∫ ω, Y ω ∂μ) +
        μ.real {ω | Y ω ≤ -r ∨ r ≤ Y ω} * expForwardCost (r + z)) +
      μ.real {ω | Y ω ≤ -r} * expWindowLeftCost r z := by
  let S := {ω | Y ω ≤ -r ∨ r ≤ Y ω}
  let T := {ω | Y ω ≤ -r}
  have ht : MeasurableSet T := measurableSet_le hm measurable_const
  have hu : MeasurableSet {ω | r ≤ Y ω} := measurableSet_le measurable_const hm
  have hs : MeasurableSet S := ht.union hu
  let A := fun ω ↦ exp z * (1 - z - Y ω + S.indicator (fun _ ↦ expForwardCost (r + z)) ω) +
      T.indicator (fun _ ↦ expWindowLeftCost r z) ω
  have hc : Integrable (fun _ : Ω ↦ 1 - z) μ := integrable_const _
  have hcy : Integrable (fun ω ↦ 1 - z - Y ω) μ := hc.sub hy
  have hf := (integrable_const (μ := μ) (expForwardCost (r + z))).indicator hs
  have hg := (integrable_const (μ := μ) (expWindowLeftCost r z)).indicator ht
  have ha : Integrable A μ := (((hc.sub hy).add hf).const_mul _).add hg
  have he : (fun ω ↦ expWindowLine r z (Y ω)) = A := by
    funext ω
    simp only [A, S, T, Set.indicator, Set.mem_ofPred_eq, expWindowLine]
  rw [he]
  refine ⟨ha, ?_⟩
  unfold A
  rw [integral_add _ hg, integral_const_mul, integral_add hcy hf,
    integral_sub hc hy, integral_const, integral_indicator_const _ hs,
    integral_indicator_const _ ht]
  · simp only [probReal_univ, one_mul, smul_eq_mul, S, T]
  · exact ((hc.sub hy).add hf).const_mul _

/-- Integrated supporting line with its two nonnegative error terms. -/
theorem integral_expWindow_error (hr : 0 < r) (hz : 0 ≤ z)
    (hk : z ≤ expWindowBalance r) (hm : Measurable Y) (hy : Integrable Y μ)
    (he : Integrable (fun ω ↦ exp (-Y ω)) μ) :
    Integrable (fun ω ↦ expWindowAmplitudeError r z (Y ω)) μ ∧
    exp z * (1 - z - (∫ ω, Y ω ∂μ) +
        μ.real {ω | Y ω ≤ -r ∨ r ≤ Y ω} * expForwardCost (r + z)) +
      μ.real {ω | Y ω ≤ -r} * expWindowLeftCost r z +
      (∫ ω, expWindowAmplitudeError r z (Y ω) ∂μ) ≤ ∫ ω, exp (-Y ω) ∂μ := by
  let A := fun ω ↦ expWindowLine r z (Y ω)
  let R := fun ω ↦ expWindowAmplitudeError r z (Y ω)
  obtain ⟨ha, ha'⟩ := integral_expWindowLine r z hm hy
  have ht : MeasurableSet {ω | Y ω ≤ -r} := measurableSet_le hm measurable_const
  have hu : MeasurableSet {ω | r ≤ Y ω} := measurableSet_le measurable_const hm
  have hR : Measurable R := by
    have hq : Measurable (fun ω ↦ expWindowAtom r z (Y ω)) :=
      Measurable.ite ht measurable_const (Measurable.ite hu measurable_const measurable_const)
    unfold R expWindowAmplitudeError
    fun_prop
  have hh (ω : Ω) : A ω + R ω ≤ exp (-Y ω) := expWindow_error hr hz hk (Y ω)
  have hi : Integrable R μ := by
    refine (he.sub ha).mono' hR.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    change ‖R ω‖ ≤ exp (-Y ω) - A ω
    rw [Real.norm_of_nonneg (show 0 ≤ R ω from sq_nonneg _)]
    exact le_sub_iff_add_le'.mpr (hh ω)
  refine ⟨hi, ?_⟩
  have h := integral_mono (ha.add hi) he hh
  rw [← ha', ← integral_add ha hi]
  exact h

/-- Optimal lower bound on the negative exponential moment under a mean
and a two-sided tail constraint. The amplitude error is also bounded by
the difference from the optimum. -/
theorem expWindowBound_add_error_le_integral (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hm : Measurable Y) (hy : Integrable Y μ) (he : Integrable (fun ω ↦ exp (-Y ω)) μ)
    (hmean : (∫ ω, Y ω ∂μ) ≤ 0) (htail : p ≤ μ.real {ω | Y ω ≤ -r ∨ r ≤ Y ω}) :
    expWindowBound r p + (∫ ω, expWindowAmplitudeError r (expWindowShift r p) (Y ω) ∂μ) ≤
      ∫ ω, exp (-Y ω) ∂μ := by
  obtain ⟨hz, hk, _, _⟩ := expWindowShift_spec hr hp.1
  refine le_trans (add_le_add ?_ le_rfl) (integral_expWindow_error hr hz hk hm hy he).2
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg measureReal_nonneg (expWindowLeftCost_nonneg hr hk))
  exact mul_le_mul_of_nonneg_left (add_le_add (by linarith only [hmean])
    (mul_le_mul_of_nonneg_right htail (expForwardCost_nonneg _))) (exp_pos _).le

/-- Equality requires the prescribed mean and tail probability, zero
mass on the left ray unless the endpoints balance, and agreement with
the contact point almost surely. These four conditions also suffice. -/
theorem integral_exp_neg_eq_expWindowBound_iff (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hm : Measurable Y) (hy : Integrable Y μ) (he : Integrable (fun ω ↦ exp (-Y ω)) μ)
    (hmean : (∫ ω, Y ω ∂μ) ≤ 0) (htail : p ≤ μ.real {ω | Y ω ≤ -r ∨ r ≤ Y ω}) :
    let z := expWindowShift r p
    (∫ ω, exp (-Y ω) ∂μ) = expWindowBound r p ↔
      (∫ ω, Y ω ∂μ) = 0 ∧ μ.real {ω | Y ω ≤ -r ∨ r ≤ Y ω} = p ∧
      (μ.real {ω | Y ω ≤ -r} = 0 ∨ z = expWindowBalance r) ∧
      ∀ᵐ ω ∂μ, Y ω = expWindowAtom r z (Y ω) := by
  let z := expWindowShift r p
  let R := fun ω ↦ expWindowAmplitudeError r z (Y ω)
  let m := ∫ ω, Y ω ∂μ
  let a := μ.real {ω | Y ω ≤ -r ∨ r ≤ Y ω}
  let b := μ.real {ω | Y ω ≤ -r}
  obtain ⟨hz, hk, _, _⟩ := expWindowShift_spec hr hp.1
  have hf : 0 < expForwardCost (r + z) :=
    expForwardCost_pos (ne_of_gt (add_pos_of_pos_of_nonneg hr hz))
  have hl : 0 ≤ b * expWindowLeftCost r z :=
    mul_nonneg measureReal_nonneg (expWindowLeftCost_nonneg hr hk)
  constructor
  · intro h
    obtain ⟨hi, hh⟩ := integral_expWindow_error hr hz hk hm hy he
    rw [h] at hh
    change exp z * (1 - z - m + a * expForwardCost (r + z)) + b * expWindowLeftCost r z +
      (∫ ω, R ω ∂μ) ≤ exp z * (1 - z + p * expForwardCost (r + z)) at hh
    have hR : 0 ≤ᵐ[μ] R := Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
    have h0 := integral_nonneg_of_ae hR
    have h1 : 0 ≤ exp z * (-m) := mul_nonneg (exp_pos _).le (neg_nonneg.mpr hmean)
    have h2 : 0 ≤ exp z * expForwardCost (r + z) * (a - p) :=
      mul_nonneg (mul_pos (exp_pos _) hf).le (sub_nonneg.mpr htail)
    have hz1 : exp z * (-m) = 0 := by linarith only [h1, h2, h0, hl, hh]
    have hz2 : exp z * expForwardCost (r + z) * (a - p) = 0 := by
      linarith only [h1, h2, h0, hl, hh]
    have hz3 : b * expWindowLeftCost r z = 0 := by linarith only [h1, h2, h0, hl, hh]
    have hz4 : (∫ ω, R ω ∂μ) = 0 := by linarith only [h1, h2, h0, hl, hh]
    rw [mul_eq_zero, or_iff_right (exp_pos z).ne', neg_eq_zero] at hz1
    rw [mul_eq_zero, or_iff_right (mul_pos (exp_pos z) hf).ne', sub_eq_zero] at hz2
    rw [mul_eq_zero, expWindowLeftCost_eq_zero_iff hr] at hz3
    refine ⟨hz1, hz2, hz3, ?_⟩
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hR hi).mp hz4] with ω hw
    change (exp (-Y ω / 2) - exp (-expWindowAtom r z (Y ω) / 2)) ^ 2 = 0 at hw
    have hh' := exp_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hw))
    change Y ω = expWindowAtom r z (Y ω)
    linarith
  · rintro ⟨h1, h2, h3, h4⟩
    have hL : b * expWindowLeftCost r z = 0 := by
      rw [mul_eq_zero, expWindowLeftCost_eq_zero_iff hr]
      exact h3
    have h := (integral_expWindowLine r z hm hy).2
    rw [h1, h2, hL, add_zero, sub_zero] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [h4] with ω hw
    exact (expWindow_eq_at_atom hw).symm


end ProbabilityTheory
