/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import QICLean.Init.EmptyIndex

/-!
# Operator norm of a separated tail multiplier

Between ordered sets of energies a decreasing density gives a Schur multiplier whose
operator norm is bounded by its largest tail. Split the gap at the largest column energy.
At time `s` one diagonal factor keeps the rows already reached, while the other evaluates
the density a nonnegative distance to the right of `s`. Integrating this factorization
avoids any count of the rows or columns.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise Bochner integration, in the spectral norm topology. -/
theorem integral_apply_of_integrable_entries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Matrix n n ℂ}
    (hf : ∀ i j, Integrable (fun t ↦ f t i j) μ) (i j : n) :
    (∫ t, f t ∂μ) i j = ∫ t, f t i j ∂μ := by
  have hint : Integrable f μ := by
    have h : f = fun t ↦ ∑ k, ∑ l, f t k l • (single k l 1 : Matrix n n ℂ) := by
      funext t
      simp only [smul_single, smul_eq_mul, mul_one]
      exact matrix_eq_sum_single _
    rw [h]
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      (hf k l).smul_const _
  exact ((entryLinearMap ℂ ℂ i j).toContinuousLinearMap.integral_comp_comm hint).symm

private theorem integral_Ici_step_add {k : ℝ → ℝ} {η x : ℝ} (hx : η ≤ x) (y : ℝ) :
    (∫ s in Ici η, (Ici x).indicator (fun t ↦ k (t + y)) s) =
      ∫ s in Ici (x + y), k s := by
  rw [setIntegral_indicator measurableSet_Ici, Ici_inter_Ici, sup_eq_right.mpr hx,
    ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
  conv_rhs => rw [← integral_add_right_eq_self _ y]
  congr 1
  ext s
  simp [indicator]

/-- A decreasing right tail applied entrywise on separated rows and columns. The norm
bound is the tail at the minimum separation, independent of both block sizes. -/
theorem norm_tail_schur_le {η : ℝ} {k : ℝ → ℝ} (hint : Integrable k)
    (hk : ∀ s, 0 ≤ k s) (hanti : AntitoneOn k (Ici η)) (R C : n → Prop)
    [DecidablePred R] [DecidablePred C] (a b : n → ℝ)
    (hsep : ∀ i j, R i → C j → η ≤ a i - b j) (A F : Matrix n n ℂ)
    (hF : ∀ i j, F i j = if R i ∧ C j then
      ((∫ t in Ici (a i - b j), k t : ℝ) : ℂ) * A i j else 0) :
    ‖F‖ ≤ (∫ s in Ici η, k s) * ‖A‖ := by
  by_cases hex : (Finset.univ.filter C).Nonempty
  · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image _ b hex
    let x := fun i ↦ a i - b j₀
    let y := fun j ↦ b j₀ - b j
    have hx (i) (hi : R i) : η ≤ x i := hsep i j₀ hi (Finset.mem_filter.mp hj₀).2
    have hy (j) (hj : C j) : 0 ≤ y j :=
      sub_nonneg.mpr (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    let d : ℝ → n → ℂ := fun s i ↦ if R i ∧ x i ≤ s then 1 else 0
    let e : ℝ → n → ℂ := fun s j ↦ if C j then (k (s + y j) : ℂ) else 0
    let M := fun s ↦ diagonal (d s) * A * diagonal (e s)
    have hM (i j : n) : (fun s ↦ M s i j) = fun s ↦
        if R i ∧ C j then (Ici (x i)).indicator (fun t ↦ k (t + y j)) s • A i j else 0 := by
      funext s
      simp only [M, mul_diagonal, diagonal_mul, d, e]
      by_cases hi : R i <;> by_cases hj : C j <;> by_cases hs : x i ≤ s <;>
        simp [hi, hj, indicator, hs, Complex.real_smul, mul_comm]
    have hMi (i j) : Integrable (fun s ↦ M s i j) := by
      rw [hM]
      by_cases h : R i ∧ C j
      · simp only [ite_eq_left h]
        exact ((hint.comp_add_right (y j)).indicator measurableSet_Ici).smul_const _
      · simp [h]
    have hrep : F = ∫ s in Ici η, M s := by
      ext i j
      rw [integral_apply_of_integrable_entries (fun i j ↦ (hMi i j).integrableOn),
        hM, hF]
      by_cases h : R i ∧ C j
      · simp only [ite_eq_left h]
        rw [integral_smul_const, integral_Ici_step_add (hx i h.1), Complex.real_smul,
          show x i + y j = a i - b j by dsimp [x, y]; abel]
      · simp [h]
    rw [hrep, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hint.mul_const _).integrableOn
      ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦ ?_)
    have hd : ‖diagonal (d s)‖ ≤ 1 := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      unfold d
      split <;> simp
    have he : ‖diagonal (e s)‖ ≤ k s := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (hk s)]
      intro j
      unfold e
      split
      next hj =>
        rw [Complex.norm_real, Real.norm_of_nonneg (hk _)]
        have hsy : s ≤ s + y j := le_add_of_nonneg_right (hy j hj)
        exact hanti hs (mem_Ici.mpr ((mem_Ici.mp hs).trans hsy)) hsy
      next => simpa using hk s
    calc ‖M s‖ ≤ ‖diagonal (d s)‖ * ‖A‖ * ‖diagonal (e s)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖A‖ * k s := by gcongr
      _ = _ := by rw [one_mul, mul_comm]
  have hzero : F = 0 := by
    ext i j
    have hj : ¬C j := fun h ↦ hex ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    simp [hF, hj]
  rw [hzero, norm_zero]
  exact mul_nonneg (integral_nonneg hk) (norm_nonneg _)

end Matrix
