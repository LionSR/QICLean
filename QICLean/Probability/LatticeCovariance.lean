/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.MTP2
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covariances of signed observations on a lattice

For a log-supermodular mass let `u` and `v` be increasing functions. If the
absolute increments of `f` and `g` on ordered pairs are bounded respectively
by the increments of `u` and `v`, then the absolute covariance of `f` and `g`
is bounded by the covariance of `u` and `v`.

This is the covariance comparison used in the proof of Theorem 2 of
[the compact QED problem](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md).
Here the lattice may have infinitely many elements. Local finiteness of
the order suffices. In particular the result applies to finitely many
integer heights without a cutoff.
-/

@[expose] public section

open Finset Filter Topology

namespace ProbabilityTheory

variable {α : Type*} [DistribLattice α] {p f g u v : α → ℝ}

section Finite

variable [Fintype α]

/-- The FKG inequality for increasing functions of either sign on a finite
lattice. The mass need not be normalized. -/
theorem IsMTP2.sum_mul_sum_le (hp : IsMTP2 p) (hf : Monotone f) (hg : Monotone g) :
    (∑ x, p x * f x) * ∑ x, p x * g x ≤
      (∑ x, p x) * ∑ x, p x * (f x * g x) := by
  obtain ⟨a, ha⟩ := (Set.finite_range f).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range g).bddBelow
  have hf' : 0 ≤ fun x ↦ f x - a := fun x ↦ sub_nonneg.mpr (ha (Set.mem_range_self x))
  have hg' : 0 ≤ fun x ↦ g x - b := fun x ↦ sub_nonneg.mpr (hb (Set.mem_range_self x))
  have h := fkg _ _ _ hp.1 hf' hg' (fun _ _ h ↦ sub_le_sub (hf h) le_rfl)
    (fun _ _ h ↦ sub_le_sub (hg h) le_rfl) hp.2
  have e (x : α) : p x * ((f x - a) * (g x - b)) =
      p x * (f x * g x) - p x * f x * b - p x * g x * a + p x * (a * b) := by ring
  simp_rw [e] at h
  simp only [mul_sub, sum_sub_distrib, sum_add_distrib, ← sum_mul] at h
  linarith

/-- Covariance comparison on a finite lattice. Each bound on an increment
is needed only on comparable elements. Multiplication by the squared total
mass removes all denominators. -/
theorem IsMTP2.abs_cov_le (hp : IsMTP2 p)
    (hu : ∀ ⦃x y⦄, x ≤ y → |f y - f x| ≤ u y - u x)
    (hv : ∀ ⦃x y⦄, x ≤ y → |g y - g x| ≤ v y - v x) :
    |(∑ x, p x) * (∑ x, p x * (f x * g x)) - (∑ x, p x * f x) * (∑ x, p x * g x)| ≤
      (∑ x, p x) * (∑ x, p x * (u x * v x)) - (∑ x, p x * u x) * (∑ x, p x * v x) := by
  have ha : Monotone fun x ↦ u x + f x := by
    intro x y h
    linarith [(abs_le.mp (hu h)).1]
  have hb : Monotone fun x ↦ u x - f x := by
    intro x y h
    linarith [(abs_le.mp (hu h)).2]
  have hc : Monotone fun x ↦ v x + g x := by
    intro x y h
    linarith [(abs_le.mp (hv h)).1]
  have hd : Monotone fun x ↦ v x - g x := by
    intro x y h
    linarith [(abs_le.mp (hv h)).2]
  have h₁ := hp.sum_mul_sum_le ha hc
  have h₂ := hp.sum_mul_sum_le hb hd
  have h₃ := hp.sum_mul_sum_le ha hd
  have h₄ := hp.sum_mul_sum_le hb hc
  simp only [add_mul, sub_mul, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    at h₁ h₂ h₃ h₄
  exact abs_le.mpr ⟨by linarith only [h₁, h₂], by linarith only [h₃, h₄]⟩

end Finite

section LocallyFinite

/-- The order on a closed interval inherits distributivity. Used locally
so that a linearly ordered interval retains its usual instances. -/
abbrev distribLatticeIcc (a b : α) : DistribLattice (Set.Icc a b) where
  le_sup_inf _ _ _ := le_sup_inf

attribute [local instance] distribLatticeIcc

/-- Restrict a log-supermodular mass to a closed interval. -/
private theorem IsMTP2.restrict_Icc (hp : IsMTP2 p) (a b : α) :
    IsMTP2 (fun x : Set.Icc a b ↦ p x) :=
  ⟨fun x ↦ hp.1 x, fun x y ↦ hp.2 x y⟩

variable [LocallyFiniteOrder α]

/-- Exhaustion by finite order intervals, also for vector-valued sums. -/
theorem tendsto_sum_Icc_of_summable {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {r : α → E} (hr : Summable r) :
    Tendsto (fun b : α × α ↦ ∑ x : Set.Icc b.1 b.2, r x)
      (atBot ×ˢ atTop) (𝓝 (∑' x, r x)) := by
  have H : Tendsto (fun s : Finset α ↦ ∑ x ∈ s, r x)
      (SummationFilter.conditional α).filter (𝓝 (∑' x, r x)) :=
    (show Tendsto _ atTop _ from hr.hasSum).mono_left SummationFilter.LeAtTop.le_atTop
  rw [SummationFilter.conditional_filter, tendsto_map'_iff] at H
  refine H.congr' (.of_forall fun b ↦ ?_)
  exact Finset.sum_subtype (Icc b.1 b.2) (fun _ ↦ Finset.mem_Icc) r

/-- FKG on a locally finite distributive lattice for signed, summable tests
with a summable product. In particular no common lower bound on the tests
is required. -/
theorem IsMTP2.tsum_mul_tsum_le (hp : IsMTP2 p) (hf : Monotone f) (hg : Monotone g)
    (h₀ : Summable p) (h₁ : Summable fun x ↦ p x * f x)
    (h₂ : Summable fun x ↦ p x * g x) (h₃ : Summable fun x ↦ p x * (f x * g x)) :
    (∑' x, p x * f x) * ∑' x, p x * g x ≤
      (∑' x, p x) * ∑' x, p x * (f x * g x) := by
  cases isEmpty_or_nonempty α with
  | inl h => simp
  | inr h =>
    refine le_of_tendsto_of_tendsto' ((tendsto_sum_Icc_of_summable h₁).mul
      (tendsto_sum_Icc_of_summable h₂)) ((tendsto_sum_Icc_of_summable h₀).mul
      (tendsto_sum_Icc_of_summable h₃)) fun b ↦ ?_
    exact (hp.restrict_Icc b.1 b.2).sum_mul_sum_le (α := Set.Icc b.1 b.2)
      (f := fun x : Set.Icc b.1 b.2 ↦ f x) (g := fun x : Set.Icc b.1 b.2 ↦ g x)
      (fun _ _ h ↦ hf h) (fun _ _ h ↦ hg h)

/-- Covariance comparison on a locally finite lattice. Mixed moments such
as `f v` need not be summable. Only the seven sums in the statement enter
the exhaustion by intervals. -/
theorem IsMTP2.abs_tsum_cov_le (hp : IsMTP2 p)
    (hu : ∀ ⦃x y⦄, x ≤ y → |f y - f x| ≤ u y - u x)
    (hv : ∀ ⦃x y⦄, x ≤ y → |g y - g x| ≤ v y - v x)
    (h₀ : Summable p) (hf : Summable fun x ↦ p x * f x)
    (hg : Summable fun x ↦ p x * g x) (hfg : Summable fun x ↦ p x * (f x * g x))
    (h₁ : Summable fun x ↦ p x * u x) (h₂ : Summable fun x ↦ p x * v x)
    (h₃ : Summable fun x ↦ p x * (u x * v x)) :
    |(∑' x, p x) * (∑' x, p x * (f x * g x)) - (∑' x, p x * f x) * (∑' x, p x * g x)| ≤
      (∑' x, p x) * (∑' x, p x * (u x * v x)) - (∑' x, p x * u x) * (∑' x, p x * v x) := by
  cases isEmpty_or_nonempty α with
  | inl h => simp
  | inr h =>
    have hmass := tendsto_sum_Icc_of_summable h₀
    exact le_of_tendsto_of_tendsto'
      (((hmass.mul (tendsto_sum_Icc_of_summable hfg)).sub
        ((tendsto_sum_Icc_of_summable hf).mul (tendsto_sum_Icc_of_summable hg))).abs)
      ((hmass.mul (tendsto_sum_Icc_of_summable h₃)).sub
        ((tendsto_sum_Icc_of_summable h₁).mul (tendsto_sum_Icc_of_summable h₂)))
      fun b ↦ (hp.restrict_Icc b.1 b.2).abs_cov_le (α := Set.Icc b.1 b.2)
        (f := fun x : Set.Icc b.1 b.2 ↦ f x) (g := fun x : Set.Icc b.1 b.2 ↦ g x)
        (u := fun x : Set.Icc b.1 b.2 ↦ u x) (v := fun x : Set.Icc b.1 b.2 ↦ v x)
        (fun _ _ h ↦ hu h) (fun _ _ h ↦ hv h)

end LocallyFinite

end ProbabilityTheory
