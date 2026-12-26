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

A finite system of linear Volterra inequalities `f i ≤ b i + ∑ j, a i j ∫ γ j f j` with nonnegative
coefficients `a i j` and nonnegative continuous functions `γ j` of time is bounded by every `φ` with
`b i + ∑ j, a i j ∫ γ j φ j ≤ φ i`. The weighted bounds of
`Volterra.lean` are the case `φ i = c w i e^{v t}`; here `φ` may combine several functions of
time, as in the propagation bound for interactions of unbounded range.
-/

@[expose] public section

open Set
open scoped Topology

/-- **Comparison with a supersolution.** The inequalities are needed for the indices in `p` only;
for the others `f i ≤ φ i` is assumed. Nonnegativity is assumed of the coefficients only. -/
theorem finite_volterra_le_of_supersolution {ι : Type*} [Fintype ι] {f φ γ : ℝ → ι → ℝ}
    (hf : Continuous f) (hφ : Continuous φ) {a : ι → ι → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    (hγ : Continuous γ) {b : ι → ℝ} {T : ℝ} (hγ0 : ∀ t ∈ Icc 0 T, ∀ j, 0 ≤ γ t j)
    (p : Set ι) (hp : ∀ t ∈ Icc 0 T, ∀ i ∉ p, f t i ≤ φ t i)
    (h : ∀ t ∈ Icc 0 T, ∀ i ∈ p, f t i ≤ b i + ∑ j, a i j * ∫ s in (0 : ℝ)..t, γ s j * f s j)
    (h' : ∀ t ∈ Icc 0 T, ∀ i ∈ p, b i + ∑ j, a i j * ∫ s in (0 : ℝ)..t, γ s j * φ s j ≤ φ t i) :
    ∀ t ∈ Icc 0 T, ∀ i, f t i ≤ φ t i := by
  have hfi (i : ι) : Continuous fun s ↦ f s i := (continuous_apply i).comp hf
  have hφi (i : ι) : Continuous fun s ↦ φ s i := (continuous_apply i).comp hφ
  have hγi (i : ι) : Continuous fun s ↦ γ s i := (continuous_apply i).comp hγ
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hγ.continuousOn
  set m : ℝ → ℝ := fun t ↦ ∑ i, max (f t i - φ t i) 0 with hm
  have hmc : Continuous m :=
    continuous_finsetSum _ fun i _ ↦ ((hfi i).sub (hφi i)).max continuous_const
  have hm0 (t : ℝ) : 0 ≤ m t := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hle (t : ℝ) (i : ι) : f t i - φ t i ≤ m t :=
    (le_max_left _ _).trans (Finset.single_le_sum
      (f := fun i ↦ max (f t i - φ t i) 0) (fun i _ ↦ le_max_right _ _) (Finset.mem_univ i))
  intro t ht i
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK t ht)
  have hrec : ∀ t ∈ Icc 0 T, m t ≤ 0 + (∑ i, ∑ j, a i j * K) * ∫ s in (0 : ℝ)..t, m s := by
    intro t ht
    have hint : 0 ≤ ∫ s in (0 : ℝ)..t, m s :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hm0 s
    rw [zero_add, Finset.sum_mul]
    have h0 (i : ι) : 0 ≤ (∑ j, a i j * K) * ∫ s in (0 : ℝ)..t, m s :=
      mul_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha i j) hK0) hint
    refine Finset.sum_le_sum fun i _ ↦ max_le ?_ (h0 i)
    by_cases hi : i ∈ p
    swap
    · exact (sub_nonpos.mpr (hp t ht i hi)).trans (h0 i)
    calc f t i - φ t i ≤ (b i + ∑ j, a i j * ∫ s in (0 : ℝ)..t, γ s j * f s j) -
          (b i + ∑ j, a i j * ∫ s in (0 : ℝ)..t, γ s j * φ s j) := 
          sub_le_sub (h t ht i hi) (h' t ht i hi)
      _ = ∑ j, a i j * ∫ s in (0 : ℝ)..t, γ s j * (f s j - φ s j) := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [mul_sub (γ _ _)]
          rw [← mul_sub]
          exact congrArg _ (intervalIntegral.integral_sub
            (((hγi j).mul (hfi j)).intervalIntegrable _ _)
            (((hγi j).mul (hφi j)).intervalIntegrable _ _)).symm
      _ ≤ ∑ j, a i j * ∫ s in (0 : ℝ)..t, K * m s := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (ha i j)
          refine intervalIntegral.integral_mono_on ht.1
            (((hγi j).mul ((hfi j).sub (hφi j))).intervalIntegrable _ _)
            ((hmc.const_mul K).intervalIntegrable _ _) fun s hs ↦ ?_
          have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          exact (mul_le_mul_of_nonneg_left (hle s j) (hγ0 s hsT j)).trans
            (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
              ((norm_le_pi_norm (γ s) j).trans (hK s hsT))) (hm0 s))
      _ = _ := by simp only [intervalIntegral.integral_const_mul, ← mul_assoc, Finset.sum_mul]
  have hz := le_mul_exp_of_le_const_add_integral m hmc 0 (∑ i, ∑ j, a i j * K) T le_rfl
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha i j) hK0)
    (fun t _ ↦ hm0 t) hrec t ht
  rw [zero_mul] at hz
  linarith [hle t i]
