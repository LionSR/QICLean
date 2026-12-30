/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Tactic.Linarith

/-!
# Fractional packing and covering on finite supports

A term `i` earns `d i` per unit of weight, subject to capacities `b x` at
sites. The dual problem puts prices on sites. A term is covered when
the sum of its site prices pays for its entire demand. No integrality
of the coefficients or uniformity of the supports is needed.
-/

@[expose] public section

open Finset

namespace Incidence

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {b c : V → ℝ} {w d : ι → ℝ}

/-- A feasible distribution of weights among the terms. -/
def Packing (T : ι → Finset V) (b : V → ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ x, ∑ i with x ∈ T i, w i ≤ b x

/-- Nonnegative prices that cover the demands of all the supports. -/
def Cover (T : ι → Finset V) (d : ι → ℝ) (c : V → ℝ) : Prop :=
  (∀ x, 0 ≤ c x) ∧ ∀ i, d i ≤ ∑ x ∈ T i, c x

omit [Fintype ι] in
/-- Double count the weighted incidences. -/
theorem sum_exchange (T : ι → Finset V) (I : Finset ι) (w : ι → ℝ) (c : V → ℝ) :
    ∑ i ∈ I, w i * ∑ x ∈ T i, c x = ∑ x, (∑ i ∈ I with x ∈ T i, w i) * c x := by
  simp only [sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm (γ := V)]
  simp only [sum_ite_mem, univ_inter, mul_sum]

/-- The gap is the sum of the two weighted slacks. -/
theorem gap_eq (T : ι → Finset V) (w d : ι → ℝ) (b c : V → ℝ) :
    ∑ x, b x * c x - ∑ i, w i * d i =
      (∑ x, (b x - ∑ i with x ∈ T i, w i) * c x) +
      ∑ i, w i * ((∑ x ∈ T i, c x) - d i) := by
  simp only [sub_mul, mul_sub, sum_sub_distrib, sum_exchange]
  exact (sub_add_sub_cancel _ _ _).symm

/-- Weak duality for arbitrary site capacities. -/
theorem Packing.le (hw : Packing T b w) (hc : Cover T d c) :
    ∑ i, w i * d i ≤ ∑ x, b x * c x := by
  rw [← sub_nonneg, gap_eq T]
  exact add_nonneg
    (sum_nonneg fun x _ ↦ mul_nonneg (sub_nonneg.mpr (hw.2 x)) (hc.1 x))
    (sum_nonneg fun i _ ↦ mul_nonneg (hw.1 i) (sub_nonneg.mpr (hc.2 i)))

/-- Equality holds precisely when every positive price is on a saturated
site and each positive weight is on an exactly covered term. -/
theorem Packing.eq_iff (hw : Packing T b w) (hc : Cover T d c) :
    ∑ i, w i * d i = ∑ x, b x * c x ↔
      (∀ x, c x ≠ 0 → (∑ i with x ∈ T i, w i) = b x) ∧
      (∀ i, w i ≠ 0 → d i = ∑ x ∈ T i, c x) := by
  have h₁ (x : V) (_ : x ∈ univ) :=
    mul_nonneg (sub_nonneg.mpr (hw.2 x)) (hc.1 x)
  have h₂ (i : ι) (_ : i ∈ univ) :=
    mul_nonneg (hw.1 i) (sub_nonneg.mpr (hc.2 i))
  rw [eq_comm, ← sub_eq_zero, gap_eq T, add_eq_zero_iff_of_nonneg
    (sum_nonneg h₁) (sum_nonneg h₂), sum_eq_zero_iff_of_nonneg h₁,
    sum_eq_zero_iff_of_nonneg h₂]
  simp only [mem_univ, forall_true_left, mul_eq_zero, sub_eq_zero]
  constructor
  · exact fun h ↦ ⟨fun x hx ↦ ((h.1 x).resolve_right hx).symm,
      fun i hi ↦ ((h.2 i).resolve_left hi).symm⟩
  · exact fun h ↦ ⟨fun x ↦ or_iff_not_imp_right.mpr fun hx ↦ (h.1 x hx).symm,
      fun i ↦ or_iff_not_imp_left.mpr fun hi ↦ (h.2 i hi).symm⟩

end Incidence
