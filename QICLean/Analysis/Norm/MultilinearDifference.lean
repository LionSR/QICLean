/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Two-endpoint perturbation of a multilinear diagonal

Each summand uses one difference direction. The other factors
retain their original radii, including at zero endpoints.
-/

@[expose] public section

open Finset

namespace MultilinearMap

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : ℕ}

omit [AddCommGroup E] [Module ℝ E] in
private theorem prod_step (a b d : ℝ) (i : Fin k) :
    (∏ j, if j < i then a else if i = j then d else b) =
      d * (a ^ (i : ℕ) * b ^ (k - 1 - i)) := by
  rw [prod_ite, prod_ite]
  have h₁ : univ.filter (fun j ↦ j < i) = Iio i := by ext; simp
  have h₂ : (univ.filter (fun j ↦ ¬j < i)).filter (fun j ↦ i = j) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, not_lt, mem_singleton]
    exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h.ge, h.symm⟩⟩
  have h₃ : (univ.filter (fun j ↦ ¬j < i)).filter (fun j ↦ ¬i = j) = Ioi i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, not_lt, mem_Ioi]
    exact lt_iff_le_and_ne.symm
  rw [h₁, h₂, h₃, prod_singleton, prod_const, prod_const, Fin.card_Iio, Fin.card_Ioi]
  ring

/-- A bound for mixed arguments gives the divided-difference
bound on the diagonal, including coincident radii. -/
theorem norm_diagonal_sub_le (M : (Fin k → E) →ₘₗ[ℝ] F) (p : E → ℝ)
    {C : ℝ} (h : ∀ z, ‖M z‖ ≤ C * ∏ j, p (z j)) (x y : E) :
    ‖M (fun _ ↦ x) - M (fun _ ↦ y)‖ ≤
      C * p (x - y) * ∑ j ∈ Finset.range k, p x ^ j * p y ^ (k - 1 - j) := by
  have he := M.map_sub_map_piecewise (fun _ ↦ x) (fun _ ↦ y) univ
  simp only [piecewise_univ, mem_univ, true_implies] at he
  rw [he, ← Fin.sum_univ_eq_sum_range (fun j ↦ p x ^ j * p y ^ (k - 1 - j)), mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ (h _).trans_eq ?_)
  simp only [apply_ite p, prod_step, mul_assoc]

/-- Uniform estimate on a ball for nonnegative costs. -/
theorem norm_diagonal_sub_le_of_le (M : (Fin k → E) →ₘₗ[ℝ] F) (p : E → ℝ)
    {C R : ℝ} (hC : 0 ≤ C) (hp : ∀ x, 0 ≤ p x)
    (h : ∀ z, ‖M z‖ ≤ C * ∏ j, p (z j))
    {x y : E} (hx : p x ≤ R) (hy : p y ≤ R) :
    ‖M (fun _ ↦ x) - M (fun _ ↦ y)‖ ≤ C * p (x - y) * (k * R ^ (k - 1)) := by
  refine (M.norm_diagonal_sub_le p h x y).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (hp _)))
  have hr := (hp x).trans hx
  calc
    _ ≤ ∑ _j ∈ Finset.range k, R ^ (k - 1) := by
      refine sum_le_sum fun j hj ↦ ?_
      have := mem_range.mp hj
      refine (mul_le_mul (pow_le_pow_left₀ (hp _) hx _)
        (pow_le_pow_left₀ (hp _) hy _) (pow_nonneg (hp _) _) (pow_nonneg hr _)).trans_eq ?_
      rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
    _ = _ := by simp

end MultilinearMap
