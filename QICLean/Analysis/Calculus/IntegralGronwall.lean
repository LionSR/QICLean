/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Grönwall inequality for an integrable function

An integrable function `g` with `g s ≤ c + ∫₀ˢ φ g`, where `φ` is continuous and nonnegative, is at
most `c exp (∫₀ᵀ φ)` at `T`. Neither continuity nor boundedness of `g` is assumed. Used in Isaac H.
Kim, *Global Markov property of quantum Gibbs states*, Sections 3–5.
-/

public section

open Set MeasureTheory

/-- **Grönwall for signed, integrable data and any real initial bound.**
The right side `k` of the inequality is
continuous and satisfies the same inequality, so `w = c + ∫ φ k` is differentiable with
`w' = φ k ≤ φ w`, and `w exp (-∫ φ)` is antitone. -/
theorem le_mul_exp_integral_of_le_add_integral (c : ℝ) {T : ℝ} (hT : 0 ≤ T) {g φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 T)) (hφ0 : ∀ s ∈ Icc 0 T, 0 ≤ φ s)
    (hg : IntervalIntegrable g volume 0 T)
    (h : ∀ s ∈ Icc 0 T, g s ≤ c + ∫ u in (0 : ℝ)..s, φ u * g u) :
    g T ≤ c * Real.exp (∫ u in (0 : ℝ)..T, φ u) := by
  have hprim {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T) :
      ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, f u) (Icc 0 T) := by
    simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have hderiv {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) {s : ℝ} (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, f u) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hf.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hφg : IntervalIntegrable (fun u ↦ φ u * g u) volume 0 T :=
    hg.continuousOn_mul (by rwa [uIcc_of_le hT])
  -- `k` is continuous and satisfies the same inequality; `w` is differentiable
  set k : ℝ → ℝ := fun s ↦ c + ∫ u in (0 : ℝ)..s, φ u * g u
  set w : ℝ → ℝ := fun s ↦ c + ∫ u in (0 : ℝ)..s, φ u * k u
  have hk : ContinuousOn k (Icc 0 T) := (hprim hφg).const_add c
  have hφk : ContinuousOn (fun u ↦ φ u * k u) (Icc 0 T) := hφ.mul hk
  have hkw : ∀ s ∈ Icc 0 T, k s ≤ w s := fun s hs ↦ by
    have hsub : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2
    refine add_le_add_right (intervalIntegral.integral_mono_on hs.1 (hφg.mono_set hsub)
      ((hφk.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1) fun u hu ↦ ?_) _
    have hu' : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans hs.2⟩
    exact mul_le_mul_of_nonneg_left (h u hu') (hφ0 u hu')
  set Φ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, φ u
  have hanti : AntitoneOn (fun s ↦ w s * Real.exp (-Φ s)) (Icc 0 T) := by
    have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (fun s ↦ w s * Real.exp (-Φ s))
        (φ s * k s * Real.exp (-Φ s) + w s * (Real.exp (-Φ s) * -φ s)) s :=
      ((hderiv hφk hs).const_add c).mul (hderiv hφ hs).neg.exp
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (((hprim (hφk.intervalIntegrable_of_Icc hT)).const_add c).mul
        (hprim (hφ.intervalIntegrable_of_Icc hT)).neg.rexp)
      (fun s hs ↦ (hd s (by simpa using hs)).hasDerivWithinAt) fun s hs ↦ ?_
    have hs' : s ∈ Icc 0 T := interior_subset hs
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hkw s hs') (hφ0 s hs'))
      (Real.exp_pos (-Φ s)).le
    linarith
  have h1 := hanti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [w, Φ, intervalIntegral.integral_same, neg_zero, Real.exp_zero, add_zero,
    mul_one] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
  exact ((h T (right_mem_Icc.2 hT)).trans (hkw T (right_mem_Icc.2 hT))).trans h1

/-- **Grönwall's inequality for an integrable function.** The right side `k` of the inequality is
continuous and satisfies the same inequality, so `w = 1 + ∫ φ k` is differentiable with
`w' = φ k ≤ φ w`, and `w exp (-∫ φ)` is antitone. -/
theorem le_exp_integral_of_le_one_add_integral {T : ℝ} (hT : 0 ≤ T) {g φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 T)) (hφ0 : ∀ s ∈ Icc 0 T, 0 ≤ φ s)
    (hg : IntervalIntegrable g volume 0 T)
    (h : ∀ s ∈ Icc 0 T, g s ≤ 1 + ∫ u in (0 : ℝ)..s, φ u * g u) :
    g T ≤ Real.exp (∫ u in (0 : ℝ)..T, φ u) := by
  simpa only [one_mul] using le_mul_exp_integral_of_le_add_integral 1 hT hφ hφ0 hg h

/-- The integral form of Grönwall's inequality. This is the scalar comparison
used after weighting the finite-volume commutator recursion. -/
theorem le_mul_exp_of_le_const_add_integral
    (f : ℝ → ℝ) (hf : Continuous f) (c v T : ℝ)
    (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hNonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hBound : ∀ t ∈ Icc 0 T, f t ≤ c + v * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Icc 0 T, f t ≤ c * Real.exp (v * t) := by
  intro t ht
  -- The integral comparison also applies to signed data.
  have _ := And.intro hc hNonneg
  have h := le_mul_exp_integral_of_le_add_integral c ht.1 (φ := fun _ ↦ v)
    continuousOn_const (fun _ _ ↦ hv) (hf.intervalIntegrable 0 t) (fun s hs ↦ by
      rw [intervalIntegral.integral_const_mul]
      exact hBound s ⟨hs.1, hs.2.trans ht.2⟩)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t v] using h
