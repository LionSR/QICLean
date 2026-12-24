/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import QICLean.Analysis.Calculus.Volterra

/-!
# Comparison of a Volterra system with a supersolution

A finite system of linear Volterra inequalities `f i ≤ b i + ∑ j, a i j ∫ f j` with nonnegative
coefficients is bounded by every `φ` with `b i + ∑ j, a i j ∫ φ j ≤ φ i`. The weighted bounds of
`Volterra.lean` are the case `φ i = c w i e^{v t}`; here `φ` may combine several functions of
time, as in the propagation bound for interactions of unbounded range.
-/

@[expose] public section

open Set
open scoped Topology

/-- **Comparison with a supersolution.** Nonnegativity is assumed of the coefficients only. -/
theorem finite_volterra_le_of_supersolution {ι : Type*} [Fintype ι] {f φ : ℝ → ι → ℝ}
    (hf : Continuous f) (hφ : Continuous φ) {a : ι → ι → ℝ} (ha : ∀ i j, 0 ≤ a i j) {b : ι → ℝ}
    {T : ℝ} (h : ∀ t ∈ Icc 0 T, ∀ i, f t i ≤ b i + ∑ j, a i j * ∫ s in (0 : ℝ)..t, f s j)
    (h' : ∀ t ∈ Icc 0 T, ∀ i, b i + ∑ j, a i j * ∫ s in (0 : ℝ)..t, φ s j ≤ φ t i) :
    ∀ t ∈ Icc 0 T, ∀ i, f t i ≤ φ t i := by
  have hfi (i : ι) : Continuous fun s ↦ f s i := (continuous_apply i).comp hf
  have hφi (i : ι) : Continuous fun s ↦ φ s i := (continuous_apply i).comp hφ
  set m : ℝ → ℝ := fun t ↦ ∑ i, max (f t i - φ t i) 0 with hm
  have hmc : Continuous m :=
    continuous_finsetSum _ fun i _ ↦ ((hfi i).sub (hφi i)).max continuous_const
  have hm0 (t : ℝ) : 0 ≤ m t := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hle (t : ℝ) (i : ι) : f t i - φ t i ≤ m t :=
    (le_max_left _ _).trans (Finset.single_le_sum
      (f := fun i ↦ max (f t i - φ t i) 0) (fun i _ ↦ le_max_right _ _) (Finset.mem_univ i))
  have hrec : ∀ t ∈ Icc 0 T, m t ≤ 0 + (∑ i, ∑ j, a i j) * ∫ s in (0 : ℝ)..t, m s := by
    intro t ht
    have hint : 0 ≤ ∫ s in (0 : ℝ)..t, m s :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hm0 s
    rw [zero_add, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ max_le ?_
      (mul_nonneg (Finset.sum_nonneg fun j _ ↦ ha i j) hint)
    calc f t i - φ t i ≤ (b i + ∑ j, a i j * ∫ s in (0 : ℝ)..t, f s j) -
          (b i + ∑ j, a i j * ∫ s in (0 : ℝ)..t, φ s j) := sub_le_sub (h t ht i) (h' t ht i)
      _ = ∑ j, a i j * ∫ s in (0 : ℝ)..t, (f s j - φ s j) := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_sub, intervalIntegral.integral_sub ((hfi j).intervalIntegrable _ _)
            ((hφi j).intervalIntegrable _ _)]
      _ ≤ ∑ j, a i j * ∫ s in (0 : ℝ)..t, m s := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (ha i j)
          exact intervalIntegral.integral_mono_on ht.1
            (((hfi j).sub (hφi j)).intervalIntegrable _ _) (hmc.intervalIntegrable _ _)
            fun s _ ↦ hle s j
      _ = _ := (Finset.sum_mul _ _ _).symm
  intro t ht i
  have hz := le_mul_exp_of_le_const_add_integral m hmc 0 (∑ i, ∑ j, a i j) T le_rfl
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ha i j) (fun t _ ↦ hm0 t) hrec t ht
  rw [zero_mul] at hz
  linarith [hle t i]
