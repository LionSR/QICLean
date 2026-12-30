/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QICLean.Analysis.Calculus.IntegralGronwall
import QICLean.Analysis.Calculus.VolterraComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Weighted Volterra comparison for finitely many generators

The observation index can be infinite. Compare on the finite set of
generators and integrate one last time at an arbitrary observation.
This retains the initial data and avoids division by either a weight
or the growth rate. In particular the theorem applies directly to empty
supports. The finite-system versions follow by specialization.

Source context: Hastings–Koma, arXiv:math-ph/0507008, Appendix A, (A.14)–(A.16).
The finite-system statements are from TNLean,
`TNLean/Circuit/LiebRobinson/Volterra.lean` at commit
`71c1185e9352a3b5237b37a6840640751da6ca2d`.
-/

@[expose] public section

open Set

/-- **Weighted Volterra comparison with the initial term retained.**
There can be arbitrarily many observables `i`. Only the generator index `j`
has to be finite. Several generators may act on the same component `e j`.
Neither positivity of the weights, nonnegativity of `f`, nor a strictly
positive growth rate is needed. -/
theorem rectangular_volterra_le_add_weight_mul_exp_sub_one
    {ι κ : Type*} [Fintype κ]
    (f : ℝ → ι → ℝ) (hf : Continuous f) (e : κ → ι) (a : ι → κ → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (w b : ι → ℝ) (c v T : ℝ) (hc : 0 ≤ c)
    (hb : ∀ i, b i ≤ c * w i)
    (hRow : ∀ i, ∑ j, a i j * w (e j) ≤ v * w i)
    (hBound : ∀ t ∈ Icc 0 T, ∀ i,
      f t i ≤ b i + ∑ j, a i j * ∫ s in (0 : ℝ)..t, f s (e j)) :
    ∀ t ∈ Icc 0 T, ∀ i, f t i ≤ b i + c * w i * (Real.exp (v * t) - 1) := by
  let φ (s : ℝ) (i : ι) := c * w i * Real.exp (v * s)
  have hφ (i : ι) : Continuous fun s ↦ φ s i := by unfold φ; fun_prop
  have hsup (t : ℝ) (ht : 0 ≤ t) (i : ι) :
      ∑ j, a i j * ∫ s in (0 : ℝ)..t, φ s (e j) ≤ c * w i * (Real.exp (v * t) - 1) := by
    have hExp : v * (∫ s in (0 : ℝ)..t, Real.exp (v * s)) = Real.exp (v * t) - 1 := by
      by_cases hv : v = 0
      · simp [hv]
      rw [intervalIntegral.integral_comp_mul_left Real.exp hv, integral_exp,
        mul_zero, Real.exp_zero, smul_eq_mul, mul_inv_cancel_left₀ hv]
    let R := c * ∫ s in (0 : ℝ)..t, Real.exp (v * s)
    have hR : 0 ≤ R := mul_nonneg hc
      (intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le)
    calc
      _ = (∑ j, a i j * w (e j)) * R := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        unfold φ R
        rw [intervalIntegral.integral_const_mul]
        ring
      _ ≤ v * w i * R := mul_le_mul_of_nonneg_right (hRow i) hR
      _ = _ := by unfold R; rw [← hExp]; ring
  have hc' (t : ℝ) (ht : t ∈ Icc 0 T) (j : κ) : f t (e j) ≤ φ t (e j) := by
    have hf' : Continuous fun s k ↦ f s (e k) :=
      continuous_pi fun k ↦ (continuous_apply (e k)).comp hf
    have hφ' : Continuous fun s k ↦ φ s (e k) := continuous_pi fun k ↦ hφ (e k)
    refine finite_volterra_le_of_supersolution hf' hφ'
      (a := fun i k ↦ a (e i) k) (fun i ↦ ha (e i))
      (γ := fun _ _ ↦ 1) continuous_const (b := fun i ↦ b (e i))
      (fun _ _ _ ↦ zero_le_one) Set.univ (by simp) ?_ ?_ t ht j
    · intro s hs i _
      simpa only [one_mul] using hBound s hs (e i)
    · intro s hs i _
      simp only [one_mul]
      exact (add_le_add (hb _) (hsup s hs.1 (e i))).trans_eq (by unfold φ; ring)
  intro t ht i
  refine (hBound t ht i).trans (add_le_add le_rfl (le_trans ?_ (hsup t ht.1 i)))
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (ha i j)
  exact intervalIntegral.integral_mono_on ht.1
    (((continuous_apply (e j)).comp hf).intervalIntegrable _ _)
    ((hφ _).intervalIntegrable _ _) fun s hs ↦ hc' s ⟨hs.1, hs.2.trans ht.2⟩ j

/-- A finite system of nonnegative Volterra inequalities admits a uniform
exponential bound after multiplication by positive weights. The weighted row
bound is the incidence estimate in the Lieb–Robinson path expansion. -/
theorem finite_volterra_le_weight_mul_exp
    {ι : Type*} [Fintype ι]
    (f : ℝ → ι → ℝ) (hf : Continuous f) (a : ι → ι → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (c v T : ℝ) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hRow : ∀ i, ∑ j, a i j * w j ≤ v * w i)
    (hNonneg : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ f t i)
    (hBound : ∀ t ∈ Icc 0 T, ∀ i,
      f t i ≤ c * w i + ∑ j, a i j * ∫ s in (0 : ℝ)..t, f s j) :
    ∀ t ∈ Icc 0 T, ∀ i, f t i ≤ c * w i * Real.exp (v * t) := by
  -- Keep the original argument names for callers using named arguments.
  have _ := And.intro hw (And.intro hv hNonneg)
  intro t ht i
  exact (rectangular_volterra_le_add_weight_mul_exp_sub_one f hf id a ha w
    (fun j ↦ c * w j) c v T hc (fun _ ↦ le_rfl) hRow hBound t ht i).trans_eq (by ring)

/-- When an initial component vanishes, the weighted Volterra estimate retains
the factor `exp (v * t) - 1`. This cancellation at time zero is needed in the
Gaussian spectral-filter integral. -/
theorem finite_volterra_zero_le_weight_mul_exp_sub_one
    {ι : Type*} [Fintype ι]
    (f : ℝ → ι → ℝ) (hf : Continuous f) (a : ι → ι → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (b : ι → ℝ) (c v T : ℝ) (hc : 0 ≤ c) (hv : 0 < v)
    (hb : ∀ i, b i ≤ c * w i)
    (hRow : ∀ i, ∑ j, a i j * w j ≤ v * w i)
    (hNonneg : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ f t i)
    (hBound : ∀ t ∈ Icc 0 T, ∀ i,
      f t i ≤ b i + ∑ j, a i j * ∫ s in (0 : ℝ)..t, f s j) :
    ∀ t ∈ Icc 0 T, ∀ i, b i = 0 →
      f t i ≤ c * w i * (Real.exp (v * t) - 1) := by
  -- Keep the original argument names for callers using named arguments.
  have _ := And.intro hw (And.intro hv hNonneg)
  intro t ht i hi
  simpa only [hi, zero_add] using rectangular_volterra_le_add_weight_mul_exp_sub_one
    f hf id a ha w b c v T hc hb hRow hBound t ht i

/-- The weighted Volterra comparison permits the local generators to have a
separate index set. Repeated generators with the same support are counted with
their full weight, as required for the two oriented bonds of a two-site ring. -/
theorem finite_rectangular_volterra_zero_le_weight_mul_exp_sub_one
    {ι κ : Type*} [Finite ι] [Fintype κ]
    (f : ℝ → ι → ℝ) (hf : Continuous f) (e : κ → ι) (a : ι → κ → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (b : ι → ℝ) (c v T : ℝ) (hc : 0 ≤ c) (hv : 0 < v)
    (hb : ∀ i, b i ≤ c * w i)
    (hRow : ∀ i, ∑ j, a i j * w (e j) ≤ v * w i)
    (hNonneg : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ f t i)
    (hBound : ∀ t ∈ Icc 0 T, ∀ i,
      f t i ≤ b i + ∑ j, a i j * ∫ s in (0 : ℝ)..t, f s (e j)) :
    ∀ t ∈ Icc 0 T, ∀ i, b i = 0 →
      f t i ≤ c * w i * (Real.exp (v * t) - 1) := by
  -- Keep the original argument names for callers using named arguments.
  have _ := And.intro hw (And.intro hv hNonneg)
  intro t ht i hi
  simpa only [hi, zero_add] using rectangular_volterra_le_add_weight_mul_exp_sub_one
    f hf e a ha w b c v T hc hb hRow hBound t ht i
