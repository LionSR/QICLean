/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.LatticeCovariance
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Detecting dependence by two increasing ranks

On a product of lattices with log-supermodular joint law, one covariance
bounds the departure from independence of *every* pair of events. Each
rank has to increase by at least one on a strictly ordered pair. For a
finite list of integer coordinates their sum has this property.

In the setting of [LGTLean, *The gap of compact QED in 2+1 dimensions*,
Theorem 2](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md)
the two coordinates represent two times. The joint probability at a
diagonal pair is the probability of the configuration times its conditional
return probability. Passing to the latter requires division by its mass.
-/

@[expose] public section

open Finset

namespace ProbabilityTheory

/-- A rank which increases by at least one controls the increments of
any observation taking values in the unit interval. -/
theorem abs_sub_le_of_rank {α : Type*} [PartialOrder α] {r f : α → ℝ}
    (hr : ∀ x y, x < y → r x + 1 ≤ r y) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {x y : α} (h : x ≤ y) : |f y - f x| ≤ r y - r x := by
  rcases h.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨hx, hx'⟩ := hf x
  obtain ⟨hy, hy'⟩ := hf y
  have := hr x y hxy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {α β : Type*} [DistribLattice α] [DistribLattice β]

omit [DistribLattice α] in
private theorem summable_test {p f : α → ℝ} (hp : 0 ≤ p) (h : Summable p)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : Summable fun x ↦ p x * f x :=
  Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hp x) (hf x).1)
    (fun x ↦ mul_le_of_le_one_right (hp x) (hf x).2) h

variable [LocallyFiniteOrder α] [LocallyFiniteOrder β] {P : α × β → ℝ}
  {r : α → ℝ} {s : β → ℝ}

private theorem remove_mass {a b c d e f m : ℝ} (hm : m = 1)
    (h : |m * a - b * c| ≤ m * d - e * f) : |a - b * c| ≤ d - e * f := by
  rwa [hm, one_mul, one_mul] at h

/-- The covariance of two observations with values in the unit interval
is bounded in absolute value by the covariance of any two ranks. This
includes the indicators of arbitrary events in the two coordinates. -/
theorem IsMTP2.abs_cov_le_rank (hp : IsMTP2 P) (h : Summable P) (h₁ : ∑' z, P z = 1)
    (hr : ∀ x y, x < y → r x + 1 ≤ r y) (hs : ∀ x y, x < y → s x + 1 ≤ s y)
    (hX : Summable fun z ↦ P z * r z.1) (hY : Summable fun z ↦ P z * s z.2)
    (hXY : Summable fun z ↦ P z * (r z.1 * s z.2))
    {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) :
    |(∑' z, P z * (f z.1 * g z.2)) - (∑' z, P z * f z.1) * (∑' z, P z * g z.2)| ≤
      (∑' z, P z * (r z.1 * s z.2)) - (∑' z, P z * r z.1) * (∑' z, P z * s z.2) := by
  classical
  have hfg (z : α × β) : f z.1 * g z.2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hf z.1).1 (hg z.2).1,
      (mul_le_of_le_one_right (hf z.1).1 (hg z.2).2).trans (hf z.1).2⟩
  have hL : Summable (fun z ↦ P z * f z.1) :=
    @summable_test (α × β) P (fun z ↦ f z.1) hp.1 h fun z ↦ hf z.1
  have hR : Summable (fun z ↦ P z * g z.2) :=
    @summable_test (α × β) P (fun z ↦ g z.2) hp.1 h fun z ↦ hg z.2
  have hLR : Summable (fun z ↦ P z * (f z.1 * g z.2)) :=
    @summable_test (α × β) P (fun z ↦ f z.1 * g z.2) hp.1 h hfg
  have H := hp.abs_tsum_cov_le (α := α × β) (f := fun z ↦ f z.1) (g := fun z ↦ g z.2)
    (u := fun z ↦ r z.1) (v := fun z ↦ s z.2)
    (fun _ _ hxy ↦ abs_sub_le_of_rank hr hf hxy.1)
    (fun _ _ hxy ↦ abs_sub_le_of_rank hs hg hxy.2) h
    hL hR hLR hX hY hXY
  exact remove_mass h₁ H

/-- Two point masses suffice to test a specified entry of the joint law.
The bound is uniform in the locations of the points. -/
theorem IsMTP2.abs_sub_prod_le_rank (hp : IsMTP2 P) (h : Summable P) (h₁ : ∑' z, P z = 1)
    (hr : ∀ x y, x < y → r x + 1 ≤ r y) (hs : ∀ x y, x < y → s x + 1 ≤ s y)
    (hX : Summable fun z ↦ P z * r z.1) (hY : Summable fun z ↦ P z * s z.2)
    (hXY : Summable fun z ↦ P z * (r z.1 * s z.2)) (x : α) (y : β) :
    |P (x, y) - (∑' b, P (x, b)) * (∑' a, P (a, y))| ≤
      (∑' z, P z * (r z.1 * s z.2)) - (∑' z, P z * r z.1) * (∑' z, P z * s z.2) := by
  classical
  let f (a : α) : ℝ := if a = x then 1 else 0
  let g (b : β) : ℝ := if b = y then 1 else 0
  have hf (a : α) : f a ∈ Set.Icc (0 : ℝ) 1 := by unfold f; split <;> simp
  have hg (b : β) : g b ∈ Set.Icc (0 : ℝ) 1 := by unfold g; split <;> simp
  have H := hp.abs_cov_le_rank h h₁ hr hs hX hY hXY hf hg
  have hfg : (∑' z, P z * (f z.1 * g z.2)) = P (x, y) := by
    rw [tsum_eq_single (x, y)]
    · simp [f, g]
    · rintro ⟨a, b⟩ hne
      by_cases ha : a = x
      · have hb : b ≠ y := fun hb ↦ hne (Prod.ext ha hb)
        simp [g, hb]
      · simp [f, ha]
  have hleft : (∑' z, P z * f z.1) = ∑' b, P (x, b) := by
    rw [(@summable_test (α × β) P (fun z ↦ f z.1) hp.1 h fun z ↦ hf z.1).tsum_prod]
    rw [tsum_eq_single x]
    · simp [f]
    · intro a ha
      simp [f, ha]
  have hright : (∑' z, P z * g z.2) = ∑' a, P (a, y) := by
    rw [(@summable_test (α × β) P (fun z ↦ g z.2) hp.1 h fun z ↦ hg z.2).tsum_prod]
    refine tsum_congr fun a ↦ ?_
    rw [tsum_eq_single y]
    · simp [g]
    · intro b hb
      simp [g, hb]
  rwa [hfg, hleft, hright] at H

/-- The error of a conditional probability at a positive row is bounded
by the rank covariance divided by the row mass. -/
theorem IsMTP2.abs_cond_sub_le_rank (hp : IsMTP2 P) (h : Summable P) (h₁ : ∑' z, P z = 1)
    (hr : ∀ x y, x < y → r x + 1 ≤ r y) (hs : ∀ x y, x < y → s x + 1 ≤ s y)
    (hX : Summable fun z ↦ P z * r z.1) (hY : Summable fun z ↦ P z * s z.2)
    (hXY : Summable fun z ↦ P z * (r z.1 * s z.2))
    (x : α) (y : β) (hx : 0 < ∑' b, P (x, b)) :
    |P (x, y) / (∑' b, P (x, b)) - ∑' a, P (a, y)| ≤
      ((∑' z, P z * (r z.1 * s z.2)) - (∑' z, P z * r z.1) * (∑' z, P z * s z.2)) /
        (∑' b, P (x, b)) := by
  rw [div_sub' hx.ne', abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right (hp.abs_sub_prod_le_rank h h₁ hr hs hX hY hXY x y) hx.le

/-- Vanishing covariance of a single pair of ranks implies factorization
of the full joint mass. -/
theorem IsMTP2.eq_prod_of_rank (hp : IsMTP2 P) (h : Summable P) (h₁ : ∑' z, P z = 1)
    (hr : ∀ x y, x < y → r x + 1 ≤ r y) (hs : ∀ x y, x < y → s x + 1 ≤ s y)
    (hX : Summable fun z ↦ P z * r z.1) (hY : Summable fun z ↦ P z * s z.2)
    (hXY : Summable fun z ↦ P z * (r z.1 * s z.2))
    (he : (∑' z, P z * (r z.1 * s z.2)) = (∑' z, P z * r z.1) * (∑' z, P z * s z.2))
    (x : α) (y : β) :
    P (x, y) = (∑' b, P (x, b)) * (∑' a, P (a, y)) := by
  have H := hp.abs_sub_prod_le_rank h h₁ hr hs hX hY hXY x y
  rwa [he, sub_self, abs_nonpos_iff, sub_eq_zero] at H

/-- The sum of the coordinates is an increasing rank on a finite product
of copies of the integers. -/
theorem sum_int_add_one_le_of_lt {ι : Type*} [Fintype ι] (x y : ι → ℤ) (h : x < y) :
    (∑ i, (x i : ℝ)) + 1 ≤ ∑ i, (y i : ℝ) := by
  have hne : ∃ i, x i ≠ y i := by
    by_contra! h'
    exact h.ne (funext h')
  obtain ⟨i, hi⟩ := hne
  have hsum : ∑ i, x i < ∑ i, y i :=
    sum_lt_sum (fun j _ ↦ h.le j)
      ⟨i, mem_univ i, lt_of_le_of_ne (h.le i) hi⟩
  exact_mod_cast Int.add_one_le_of_lt hsum

end ProbabilityTheory
