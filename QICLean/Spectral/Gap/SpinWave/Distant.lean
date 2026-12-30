/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.CyclicMoments
import Mathlib.Tactic.Linarith

/-!
# Distant correlations

At fixed bond energy, the two-point form consists of a tridiagonal part
and a symmetric matrix of nonnegative distant correlations. A local
second-moment deficit controls its entire row sum, uniformly in the ring.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open LinearMap Finset

namespace ProjectionGeometry.SpinWave

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {h : ZMod N → E →ₗ[ℂ] E} {x : E} {μ ε ρ ν : ℝ} {F : ZMod N → ℝ}

/-- The three bonds at distance at most one from a given bond. -/
def neighbors (i : ZMod N) : Finset (ZMod N) := {i, i - 1, i + 1}

omit [NeZero N] in
theorem neighbors_symm {i j : ZMod N} : i ∈ neighbors j ↔ j ∈ neighbors i := by
  simp only [neighbors, mem_insert, mem_singleton]
  simp only [eq_sub_iff_add_eq]
  grind

/-- The correlation matrix with the diagonal and both neighboring entries removed. -/
def distant (h : ZMod N → E →ₗ[ℂ] E) (x : E) (i j : ZMod N) : ℝ :=
  if j ∈ neighbors i then 0 else (⟪h i x, h j x⟫_ℂ).re

omit [NeZero N] in
theorem distant_symm (h : ZMod N → E →ₗ[ℂ] E) (x : E) (i j : ZMod N) :
    distant h x i j = distant h x j i := by
  rw [distant, distant]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (neighbors_symm.mp h₁)).elim
  · exact (h₁ (neighbors_symm.mp h₂)).elim
  exact inner_re_symm (𝕜 := ℂ) _ _

theorem Chain.distant_commute (p : Chain h) {i j : ZMod N} (hn : j ∉ neighbors i) :
    Commute (h i) (h j) := by
  simp only [neighbors, mem_insert, mem_singleton, not_or] at hn
  exact p.commute_of_ne i j hn.2.1 hn.2.2

theorem Chain.distant_nonneg [FiniteDimensional ℂ E] (p : Chain h) (x : E) (i j : ZMod N) :
    0 ≤ distant h x i j := by
  rw [distant]
  split_ifs with hn
  · exact le_rfl
  have hp := nonneg_iff_isPositive.mp (mul_nonneg_of_commute (p.nonneg i)
    (p.nonneg j) (p.distant_commute hn))
  rw [(nonneg_iff_isPositive.mp (p.nonneg i)).isSymmetric]
  exact hp.re_inner_nonneg_right x

theorem Moments.split_pair (w : Moments h x 1 μ F) (hN : 3 ≤ N) (a : ZMod N → ℝ)
    (i : ZMod N) :
    ∑ j, a j * (⟪h i x, h j x⟫_ℂ).re = a i * F 0 + (a (i - 1) + a (i + 1)) * F 1 +
      ∑ j, a j * distant h x i j := by
  have he : ∀ j, (⟪h i x, h j x⟫_ℂ).re =
      (if j ∈ neighbors i then (⟪h i x, h j x⟫_ℂ).re else 0) + distant h x i j := by
    intro j
    simp only [distant]
    split <;> simp
  have hl : (⟪h i x, h (i - 1) x⟫_ℂ).re = F 1 := by
    refine (show (⟪h i x, h (i - 1) x⟫_ℂ).re = (⟪h (i - 1) x, h i x⟫_ℂ).re from
      inner_re_symm (𝕜 := ℂ) _ _).trans ?_
    simpa using w.pair (i - 1) 1
  have hd : (⟪h i x, h i x⟫_ℂ).re = F 0 := by simpa using w.pair i 0
  have hn : (1 : ZMod N) ≠ 0 := by
    intro h1
    exact left_ne_right hN i (by rw [h1, sub_zero, add_zero])
  have hi : i ∉ ({i - 1, i + 1} : Finset (ZMod N)) := by
    rw [mem_insert, mem_singleton, not_or]
    exact ⟨fun q ↦ hn (by simpa using sub_eq_self.mp q.symm),
      fun q ↦ hn (add_eq_left.mp q.symm)⟩
  conv_lhs =>
    arg 2
    ext j
    rw [he j, mul_add, mul_ite, mul_zero]
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, neighbors,
    sum_insert hi, sum_pair (left_ne_right hN i), hl, hd, w.pair, add_mul]

theorem Moments.distant_sum (w : Moments h x 1 μ F) (hN : 3 ≤ N) (i : ZMod N) :
    ∑ j, distant h x i j = μ - F 0 - 2 * F 1 := by
  have hs := w.split_pair hN (fun _ ↦ 1) i
  simp only [one_mul, ← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply, w.eigen,
    inner_smul_right, Complex.re_ofReal_mul, w.mean] at hs
  linarith

end ProjectionGeometry.SpinWave
