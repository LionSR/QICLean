/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.Telegraph.LaplaceSum
import QICLean.Analysis.Convexity.ConvexHullCompact
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Exact positive quadrature for finitely many exponential moments

A pointwise limit of positive Laplace sums on a fixed time interval can
be sampled exactly at any finite list of complex arguments. The normalized
moment vector lies in a compact convex hull. Carathéodory's theorem gives
a positive quadrature with at most twice the list length plus one nodes.
-/

@[expose] public section

open Set Filter Topology Module

namespace Telegraph

/-- A probability distribution on finitely many times of modulus at most `T`. -/
structure Window (T : ℝ) where
  /-- Number of nodes. -/
  size : ℕ
  /-- Time of each node. -/
  time : Fin size → ℝ
  /-- Probability of each node. -/
  weight : Fin size → ℝ
  /-- All times lie in the window. -/
  bound : ∀ i, |time i| ≤ T
  /-- Positivity prevents loss when taking norms. -/
  nonneg : ∀ i, 0 ≤ weight i
  /-- Constants are preserved. -/
  total : ∑ i, weight i = 1

variable {T : ℝ} {ι : Type*} [Fintype ι]

/-- Complex Laplace transform of a window. -/
noncomputable def Window.laplace (μ : Window T) (z : ℂ) : ℂ :=
  ∑ i, (μ.weight i : ℂ) * Complex.exp (z * μ.time i)

private noncomputable def curve (z : ι → ℂ) (t : ℝ) (i : ι) : ℂ :=
  Complex.exp (z i * t)

omit [Fintype ι] in
private theorem moment_mem {F : ℂ → ℂ} (h : IsLaplaceSum T F) (h0 : F 0 ≠ 0) (z : ι → ℂ) :
    (fun i ↦ F (z i) / F 0) ∈ convexHull ℝ (curve z '' Icc (-T) T) := by
  obtain ⟨κ, hκ, w, t, hw, ht, he⟩ := h
  have hm : F 0 = ↑(∑ j, w j) := by simp [he, Complex.ofReal_sum]
  have hm' : 0 < ∑ j, w j := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ hw _) ?_
    intro hz
    exact h0 (by rw [hm, ← hz, Complex.ofReal_zero])
  refine mem_convexHull_of_exists_fintype (fun j ↦ w j / ∑ l, w l) (fun j ↦ curve z (t j))
    (fun j ↦ div_nonneg (hw j) hm'.le) (by rw [← Finset.sum_div, div_self hm'.ne'])
    (fun j ↦ ⟨_, abs_le.mp (ht j), rfl⟩) ?_
  funext i
  rw [Finset.sum_apply, hm, he, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_div, curve, div_mul_eq_mul_div]

/-- **Finite exponential quadrature.** The same nodes and probabilities work for
all the prescribed complex arguments, including arbitrary real and imaginary tilts. -/
theorem exists_window {G : ℕ → ℂ → ℂ} {F : ℂ → ℂ} (hG : ∀ n, IsLaplaceSum T (G n))
    (h : ∀ z, Tendsto (fun n ↦ G n z) atTop (𝓝 (F z))) (h0 : F 0 ≠ 0) (z : ι → ℂ) :
    ∃ μ : Window T, μ.size ≤ 2 * Fintype.card ι + 1 ∧
      ∀ i, μ.laplace (z i) = F (z i) / F 0 := by
  have hc : Continuous (curve z) := continuous_pi fun i ↦ by unfold curve; fun_prop
  have hv : (fun i ↦ F (z i) / F 0) ∈ convexHull ℝ (curve z '' Icc (-T) T) := by
    have hl : Tendsto (fun n i ↦ G n (z i) / G n 0) atTop (𝓝 (fun i ↦ F (z i) / F 0)) :=
      tendsto_pi_nhds.mpr fun i ↦ (h _).div (h 0) h0
    refine (isCompact_Icc.image hc).convexHull.isClosed.mem_of_tendsto hl ?_
    filter_upwards [(h 0).eventually_ne h0] with n hn using moment_mem (hG n) hn z
  obtain ⟨κ, hκ, v, w, hv, ha, hw, hw', he⟩ := eq_pos_convex_span_of_mem_convexHull hv
  have ht (j : κ) : ∃ t ∈ Icc (-T) T, curve z t = v j := hv ⟨_, rfl⟩
  choose t ht he' using ht
  let e := (Fintype.equivFin κ).symm
  refine ⟨⟨Fintype.card κ, t ∘ e, w ∘ e, fun j ↦ abs_le.mpr (ht _),
    fun j ↦ (hw _).le, (e.sum_comp w).trans hw'⟩, ?_, ?_⟩
  · have hl : Fintype.card κ ≤ finrank ℝ (ι → ℂ) + 1 :=
      ha.card_le_finrank_succ.trans (by gcongr; exact Submodule.finrank_le _)
    simpa [finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm] using hl
  intro i
  refine (e.sum_comp fun j ↦ (w j : ℂ) * Complex.exp (z i * t j)).trans ?_
  have hh := congrFun he i
  rw [Finset.sum_apply] at hh
  refine Eq.trans ?_ hh
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, ← he' j, Complex.real_smul]
  rfl

end Telegraph
