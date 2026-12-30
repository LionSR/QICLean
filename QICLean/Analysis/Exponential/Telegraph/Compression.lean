/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.Telegraph.Window
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Compression of a positive time rule

Finitely many complex observations can be preserved while using at
most twice their number plus one sample times. Two additional real
observations fit into the same complex coordinate.
-/

@[expose] public section

open Real Finset

namespace Telegraph

namespace Window

variable {T v γ D : ℝ} (μ : Window T)

variable {ι : Type*} [Fintype ι]

/-- Reduce any finite rule to positive nodes in its support, preserving
the selected observations. No continuity hypothesis is required. -/
theorem exists_reduction (f : ι → ℝ → ℂ) :
    ∃ ν : Window T, ν.size ≤ 2 * Fintype.card ι + 1 ∧
      (∀ j, ν.time j ∈ Set.range μ.time) ∧ ∀ i, ν.avg (f i) = μ.avg (f i) := by
  let F (t : ℝ) (i : ι) := f i t
  have hm : μ.avg F ∈ convexHull ℝ (Set.range (F ∘ μ.time)) :=
    mem_convexHull_of_exists_fintype μ.weight (F ∘ μ.time) μ.nonneg μ.total
      (fun i ↦ Set.mem_range_self i) rfl
  obtain ⟨κ, hκ, v, w, hv, ha, hw, hw', he⟩ := eq_pos_convex_span_of_mem_convexHull hm
  have ht (j : κ) : ∃ k, F (μ.time k) = v j := hv ⟨j, rfl⟩
  choose k hk using ht
  let e := (Fintype.equivFin κ).symm
  refine ⟨⟨Fintype.card κ, μ.time ∘ k ∘ e, w ∘ e, fun j ↦ μ.bound _,
    fun j ↦ (hw _).le, (e.sum_comp w).trans hw'⟩, ?_, fun j ↦ ⟨_, rfl⟩, ?_⟩
  · have hl : Fintype.card κ ≤ Module.finrank ℝ (ι → ℂ) + 1 :=
      ha.card_le_finrank_succ.trans (by gcongr; exact Submodule.finrank_le _)
    simpa [Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm] using hl
  intro i
  refine (e.sum_comp fun j ↦ w j • f i (μ.time (k j))).trans ?_
  have hh := congrFun he i
  simp only [avg, Finset.sum_apply, Pi.smul_apply] at hh
  refine Eq.trans ?_ hh
  exact sum_congr rfl fun j _ ↦ by rw [← hk j]

theorem avg_exp (z : ℂ) :
    μ.avg (fun t ↦ Complex.exp (z * t)) = μ.laplace z := by
  simp only [avg, laplace, Complex.real_smul]

theorem re_avg (f : ℝ → ℂ) : (μ.avg f).re = μ.avg (fun t ↦ (f t).re) := by
  simp only [avg, Complex.re_sum, Complex.smul_re, smul_eq_mul]

theorem im_avg (f : ℝ → ℂ) : (μ.avg f).im = μ.avg (fun t ↦ (f t).im) := by
  simp only [avg, Complex.im_sum, Complex.smul_im, smul_eq_mul]

/-- Preserve the transform on `m` complex frequencies and two real
statistics, using at most `2m+3` times. -/
theorem exists_match (z : ι → ℂ) (f g : ℝ → ℝ) :
    ∃ ν : Window T, ν.size ≤ 2 * Fintype.card ι + 3 ∧
      (∀ i, ν.laplace (z i) = μ.laplace (z i)) ∧ ν.avg f = μ.avg f ∧ ν.avg g = μ.avg g := by
  let h : Option ι → ℝ → ℂ
    | none => fun t ↦ ⟨f t, g t⟩
    | some i => fun t ↦ Complex.exp (z i * t)
  obtain ⟨ν, hν, -, he⟩ := μ.exists_reduction h
  rw [Fintype.card_option] at hν
  refine ⟨ν, by omega, fun i ↦ ?_, ?_, ?_⟩
  · simpa only [h, avg_exp] using he (some i)
  · simpa only [re_avg, h] using congrArg Complex.re (he none)
  · simpa only [im_avg, h] using congrArg Complex.im (he none)

end Window

end Telegraph
