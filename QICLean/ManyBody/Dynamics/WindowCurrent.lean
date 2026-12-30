/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.TimeWindow
public import QICLean.Analysis.Exponential.Telegraph.Reweight
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Exponential.TransportPhase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Averaging a time integral of the current

Write a commutator as a sum of sources and integrate the evolution
of each source separately. This avoids any norm bound on the observable
which generated the current. Real linear constraints are preserved.
-/

@[expose] public section

open Matrix ManyBody Real
open scoped Matrix.Norms.L2Operator

namespace Telegraph.Window

variable {T v C : ℝ} {n : Type*} [Fintype n] [DecidableEq n]
  {H K A : Matrix n n ℂ}
local notation "M" => Matrix n n ℂ

/-- Negative primitive of the Heisenberg evolution averaged on the window. -/
noncomputable def integrated (μ : Window T) (H A : M) : M :=
  -μ.avg fun t ↦ ∫ s in (0 : ℝ)..t, heisenbergEvolution H s A

variable (μ : Window T)

theorem integrated_current (H Q : M) :
    μ.integrated H (Complex.I • (H * Q - Q * H)) = Q - μ.evolve H Q := by
  simp only [integrated, ← heisenbergEvolution_sub_eq_integral, avg_sub, avg_const, neg_sub,
    evolve]

theorem integrated_sum {ι : Type*} (H : M) (s : Finset ι) (J : ι → M) :
    μ.integrated H (∑ i ∈ s, J i) = ∑ i ∈ s, μ.integrated H (J i) := by
  have h (t : ℝ) :
      (∫ u in (0 : ℝ)..t, heisenbergEvolution H u (∑ i ∈ s, J i)) =
        ∑ i ∈ s, ∫ u in (0 : ℝ)..t, heisenbergEvolution H u (J i) := by
    rw [← intervalIntegral.integral_finsetSum (f := fun i u ↦ heisenbergEvolution H u (J i))
      (fun _ _ ↦ (continuous_heisenbergEvolution H _).intervalIntegrable _ _)]
    simp only [heisenbergEvolution, Matrix.mul_sum, Matrix.sum_mul]
  simp only [integrated, h, avg_sum, Finset.sum_neg_distrib]

theorem norm_integrated_le (hH : H.IsHermitian) (A : M) :
    ‖μ.integrated H A‖ ≤ μ.avg (fun t ↦ |t|) * ‖A‖ := by
  rw [integrated, norm_neg, mul_comm, ← avg_mul]
  refine μ.norm_avg_le_avg fun t _ ↦ ?_
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (C := ‖A‖) (fun s _ ↦ (norm_heisenbergEvolution hH s A).le)

/-- Every real linear constraint on the orbit holds for the integrated current. -/
theorem integrated_mem (V : Submodule ℝ M) (h : ∀ s, heisenbergEvolution H s A ∈ V) :
    μ.integrated H A ∈ V := by
  refine V.neg_mem (V.sum_mem fun i _ ↦ V.smul_mem _ ?_)
  by_contra hc
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hc
  have ht (s : ℝ) : φ.toContinuousLinearMap (heisenbergEvolution H s A) = 0 :=
    LinearMap.mem_ker.mp (hker (h s))
  refine hφ ((φ.toContinuousLinearMap.intervalIntegral_comp_comm
    ((continuous_heisenbergEvolution H A).intervalIntegrable (μ := MeasureTheory.volume)
      0 (μ.time i))).symm.trans ?_)
  simp only [ht, intervalIntegral.integral_zero]

theorem isHermitian_integrated (hH : H.IsHermitian) (hA : A.IsHermitian) :
    (μ.integrated H A).IsHermitian := by
  apply μ.integrated_mem (selfAdjoint.submodule ℝ M)
  intro t
  change (heisenbergEvolution H t A)ᴴ = _
  simp only [heisenbergEvolution, conjTranspose_mul, hA.eq,
    SpectralFilter.hermitianUnitaryPath_conjTranspose hH, neg_neg, Matrix.mul_assoc]

theorem integrated_mem_starSubalgebra (𝓐 : StarSubalgebra ℂ M)
    (hH : H ∈ 𝓐) (hA : A ∈ 𝓐) : μ.integrated H A ∈ 𝓐 := by
  apply μ.integrated_mem (𝓐.toSubalgebra.toSubmodule.restrictScalars ℝ)
  intro t
  exact 𝓐.mul_mem (𝓐.mul_mem (hermitianUnitaryPath_mem 𝓐 hH t) hA)
    (hermitianUnitaryPath_mem 𝓐 hH (-t))

theorem commute_integrated {B : M} (hH : Commute H B) (hA : Commute A B) :
    Commute (μ.integrated H A) B := by
  let V : Submodule ℝ M :=
    { carrier := {C | Commute C B}
      zero_mem' := Commute.zero_left _
      add_mem' := fun h₁ h₂ ↦ Commute.add_left h₁ h₂
      smul_mem' := fun r _ h ↦ Commute.smul_left h r }
  have hu (s : ℝ) : Commute (hermitianUnitaryPath H s) B :=
    ((hH.smul_left Complex.I).smul_left s).exp_left
  exact μ.integrated_mem (H := H) (A := A) V fun s ↦ ((hu s).mul_left hA).mul_left (hu (-s))

private theorem integral_growth (hv : 0 < v) (t : ℝ) :
    |∫ s in 0..t, exp (v * |s|) - 1| = (exp (v * |t|) - 1) / v - |t| := by
  have he (u : ℝ) (hu : 0 ≤ u) :
      (∫ s in 0..u, exp (v * |s|) - 1) = (exp (v * u) - 1) / v - u := by
    have h : (∫ s in 0..u, exp (v * |s|)) = ∫ s in 0..u, exp (v * s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hu] at hs
      rw [abs_of_nonneg hs.1]
    rw [intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      (f := fun s ↦ exp (v * |s|)) (g := fun _ ↦ (1 : ℝ))
      (by apply Continuous.intervalIntegrable; fun_prop)
      (continuous_const.intervalIntegrable _ _), h,
      intervalIntegral.integral_comp_mul_left exp hv.ne', mul_zero, integral_exp, exp_zero,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, mul_one, sub_zero, div_eq_inv_mul]
  have ha : |∫ s in 0..t, exp (v * |s|) - 1| = |∫ s in 0..|t|, exp (v * |s|) - 1| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    have hi := intervalIntegral.integral_comp_neg (a := 0) (b := t)
      (fun s ↦ exp (v * |s|) - 1)
    simp only [abs_neg, neg_zero] at hi
    rw [hi, intervalIntegral.integral_symm, abs_neg]
  rw [ha, abs_of_nonneg (intervalIntegral.integral_nonneg (abs_nonneg t)
    fun s _ ↦ sub_nonneg.mpr (one_le_exp (by positivity)))]
  exact he _ (abs_nonneg t)

/-- Integrating an exponentially growing error loses a factor `1/v`.
Retaining the linear subtraction gives a quadratic estimate at short times. -/
theorem norm_integrated_sub_le (hv : 0 < v) (hC : 0 ≤ C)
    (h : ∀ s, ‖heisenbergEvolution H s A - heisenbergEvolution K s A‖ ≤
      C * (exp (v * |s|) - 1)) :
    ‖μ.integrated H A - μ.integrated K A‖ ≤ C *
      (μ.avg (fun t ↦ exp (v * |t|) - 1) / v - μ.avg (fun t ↦ |t|)) := by
  rw [integrated, integrated, neg_sub_neg, norm_sub_rev, ← avg_sub, div_eq_inv_mul, ← avg_mul,
    ← avg_sub, ← avg_mul]
  refine μ.norm_avg_le_avg fun t _ ↦ ?_
  rw [← intervalIntegral.integral_sub
    ((continuous_heisenbergEvolution H A).intervalIntegrable _ _)
    ((continuous_heisenbergEvolution K A).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le
    (g := fun s ↦ C * (exp (v * |s|) - 1)) (Filter.Eventually.of_forall h)
    (by apply Continuous.intervalIntegrable; fun_prop)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hC, integral_growth hv,
    div_eq_inv_mul]

end Telegraph.Window
