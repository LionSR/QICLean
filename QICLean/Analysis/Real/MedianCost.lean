/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.MedianReversal
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Total absolute deviation at a median

On a finite support the smallest sum of absolute deviations from one
number is half the largest displacement by a permutation of that support.
One reversal attains both bounds, even after applying any monotone function.
-/

@[expose] public section

open Equiv

namespace Finset

variable {V : Type*} {D S : Finset V} {f g : V → ℝ} {m a b : ℝ} {π : Perm V}

/-- Total absolute deviation from an optimal constant on `S`. -/
noncomputable def medianCost (S : Finset V) (f : V → ℝ) : ℝ :=
  sInf {z | ∃ a : ℝ, ∑ x ∈ S, |f x - a| = z}

private theorem sum_reindex (h : ∀ x ∉ S, π x = x) (u : V → ℝ) :
    ∑ x ∈ S, u (π x) = ∑ x ∈ S, u x := by
  refine sum_equiv π ?_ (fun _ _ ↦ rfl)
  intro x
  by_cases hx : π x ∈ S
  · exact iff_of_true (by by_contra he; exact he (h x he ▸ hx)) hx
  rw [π.injective (h _ hx)]

/-- A bound for every center and every permutation supported in `S`. -/
theorem sum_displacement_le (h : ∀ x ∉ S, π x = x) (f : V → ℝ) (a : ℝ) :
    ∑ x ∈ S, |f (π x) - f x| ≤ 2 * ∑ x ∈ S, |f x - a| := by
  rw [two_mul]
  conv_rhs => lhs; rw [← sum_reindex h (fun x ↦ |f x - a|)]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  exact (abs_sub_le _ a _).trans_eq (by rw [abs_sub_comm a])

theorem IsMedianReversal.displacement (h : IsMedianReversal S f m π) :
    ∑ x ∈ S, |f (π x) - f x| = 2 * ∑ x ∈ S, |f x - m| := by
  rw [two_mul]
  conv_rhs => lhs; rw [← sum_reindex h.fix (fun x ↦ |f x - m|)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx ↦ ?_
  rcases h.between x hx with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (hl.trans hr)),
      abs_of_nonneg (sub_nonneg.mpr hr), abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (hl.trans hr)),
      abs_of_nonpos (sub_nonpos.mpr hl), abs_of_nonneg (sub_nonneg.mpr hr)]
    linarith

theorem IsMedianReversal.isLeast (h : IsMedianReversal S f m π) :
    IsLeast {z | ∃ a : ℝ, ∑ x ∈ S, |f x - a| = z} (∑ x ∈ S, |f x - m|) := by
  refine ⟨⟨m, rfl⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact le_of_mul_le_mul_left (h.displacement.ge.trans (sum_displacement_le h.fix f a))
    zero_lt_two

theorem IsMedianReversal.medianCost_eq (h : IsMedianReversal S f m π) :
    S.medianCost f = ∑ x ∈ S, |f x - m| := h.isLeast.csInf_eq

theorem medianCost_nonneg (S : Finset V) (f : V → ℝ) : 0 ≤ S.medianCost f := by
  obtain ⟨m, _, h⟩ := exists_medianReversal S f
  rw [h.medianCost_eq]
  exact sum_nonneg fun _ _ ↦ abs_nonneg _

theorem medianCost_le (S : Finset V) (f : V → ℝ) (a : ℝ) :
    S.medianCost f ≤ ∑ x ∈ S, |f x - a| := by
  obtain ⟨m, _, h⟩ := exists_medianReversal S f
  rw [h.medianCost_eq]
  exact h.isLeast.2 ⟨a, rfl⟩

/-- The optimal constant in the displacement bound, attained even by
an involution with the additional bracket property. -/
theorem isGreatest_displacement (S : Finset V) (f : V → ℝ) :
    IsGreatest {z | ∃ π : Perm V, (∀ x ∉ S, π x = x) ∧
      ∑ x ∈ S, |f (π x) - f x| = z} (2 * S.medianCost f) := by
  obtain ⟨m, π, h⟩ := exists_medianReversal S f
  rw [h.medianCost_eq]
  refine ⟨⟨π, h.fix, h.displacement⟩, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact sum_displacement_le hτ f m

theorem IsMedianReversal.total_displacement [Fintype V] (h : IsMedianReversal S f m π) :
    ∑ x, |f (π x) - f x| = 2 * S.medianCost f := by
  rw [h.medianCost_eq, ← h.displacement]
  exact (sum_subset (subset_univ _) (fun x _ hx ↦ by rw [h.fix x hx, sub_self, abs_zero])).symm

/-- The cost of a sum is bounded by the sum of costs. -/
theorem medianCost_add_le (S : Finset V) (f g : V → ℝ) :
    S.medianCost (f + g) ≤ S.medianCost f + S.medianCost g := by
  obtain ⟨a, _, h⟩ := exists_medianReversal S f
  obtain ⟨b, _, h'⟩ := exists_medianReversal S g
  rw [h.medianCost_eq, h'.medianCost_eq, ← sum_add_distrib]
  refine (medianCost_le _ _ (a + b)).trans (sum_le_sum fun x _ ↦ ?_)
  rw [Pi.add_apply, add_sub_add_comm]
  exact abs_add_le _ _

/-- For comonotone profiles both optima are compatible, including ties. -/
theorem medianCost_add_eq_of_monotone (S : Finset V) (f : V → ℝ)
    {u v : ℝ → ℝ} (hu : Monotone u) (hv : Monotone v) :
    S.medianCost (u ∘ f + v ∘ f) = S.medianCost (u ∘ f) + S.medianCost (v ∘ f) := by
  obtain ⟨m, π, h⟩ := exists_medianReversal S f
  have ht : IsMedianReversal S (u ∘ f + v ∘ f) (u m + v m) π := h.map (hu.add hv)
  rw [ht.medianCost_eq, (h.map hu).medianCost_eq, (h.map hv).medianCost_eq,
    ← sum_add_distrib]
  refine sum_congr rfl fun x hx ↦ ?_
  simp only [Pi.add_apply, Function.comp_apply, add_sub_add_comm]
  rcases h.between x hx with ⟨h₁, -⟩ | ⟨-, h₂⟩
  · have ha := sub_nonpos.mpr (hu h₁)
    have hb := sub_nonpos.mpr (hv h₁)
    rw [abs_of_nonpos (add_nonpos ha hb), abs_of_nonpos ha, abs_of_nonpos hb, neg_add]
  · have ha := sub_nonneg.mpr (hu h₂)
    have hb := sub_nonneg.mpr (hv h₂)
    rw [abs_of_nonneg (add_nonneg ha hb), abs_of_nonneg ha, abs_of_nonneg hb]

end Finset
