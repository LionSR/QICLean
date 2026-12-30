/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.BoundarySmoothing
public import QICLean.ManyBody.Sites.Cut

/-!
# Moments of the cut multiplicity

The second moment with weights `w` costs at most half the first
moment with weights `|S| w`. Balanced supports attain this comparison.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] {T : ι → Finset V}

/-- Surface weight with integer multiplicity to an arbitrary power.
The choices one and two control the current and the variance, respectively. -/
noncomputable def cutMoment [Fintype ι] (T : ι → Finset V) (D : Finset V)
    (w : ι → ℝ) (p : ℕ) : ℝ :=
  ∑ i ∈ crossingTerms T D, w i * (cutMultiplicity D (T i) : ℝ) ^ p

theorem cutMoment_eq_sum [Fintype ι] (T : ι → Finset V) (D : Finset V)
    (w : ι → ℝ) {p : ℕ} (hp : 0 < p) :
    cutMoment T D w p = ∑ i, w i * (cutMultiplicity D (T i) : ℝ) ^ p := by
  refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
  have ht : cutMultiplicity D (T i) = 0 := Nat.eq_zero_of_not_pos fun h ↦
    hi (mem_crossingTerms.mpr ((cutMultiplicity_pos D _).mp h))
  rw [ht, Nat.cast_zero, zero_pow hp.ne', mul_zero]

theorem cutMoment_nonneg [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (D : Finset V) (p : ℕ) : 0 ≤ cutMoment T D w p :=
  sum_nonneg fun i _ ↦ mul_nonneg (hw i) (by positivity)

theorem cutMoment_mono [Fintype ι] {w b : ι → ℝ} (h : ∀ i, w i ≤ b i)
    (D : Finset V) (p : ℕ) : cutMoment T D w p ≤ cutMoment T D b p :=
  sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (by positivity)

theorem cutMoment_one_le_two [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (D : Finset V) : cutMoment T D w 1 ≤ cutMoment T D w 2 := by
  refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
  have hp : 1 ≤ cutMultiplicity D (T i) :=
    (cutMultiplicity_pos D _).mpr (mem_crossingTerms.mp hi)
  exact pow_le_pow_right₀ (show (1 : ℝ) ≤ cutMultiplicity D (T i) by exact_mod_cast hp)
    (by decide)

/-- A support has at least twice as many sites as disjoint crossing pairs. -/
theorem two_mul_cutMultiplicity_le (D S : Finset V) :
    2 * cutMultiplicity D S ≤ S.card := by
  rw [cutMultiplicity]
  have := card_inter_add_card_sdiff S D
  omega

variable [Fintype ι] (T : ι → Finset V) (D : Finset V) (w : ι → ℝ)

theorem cutMoment_one :
    cutMoment T D w 1 = ∑ i ∈ univ.filter
      (fun i ↦ (∃ x ∈ T i, x ∈ D) ∧ (∃ y ∈ T i, y ∉ D)), w i * cutMultiplicity D (T i) := by
  have he : crossingTerms T D = univ.filter
      (fun i ↦ (∃ x ∈ T i, x ∈ D) ∧ (∃ y ∈ T i, y ∉ D)) := by
    ext
    simp [mem_crossingTerms]
  simp only [cutMoment, he, pow_one]

theorem two_mul_cutMoment_two_le (hw : ∀ i, 0 ≤ w i) :
    2 * cutMoment T D w 2 ≤ cutMoment T D (fun i ↦ (T i).card * w i) 1 := by
  unfold cutMoment
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [pow_one, sq]
  have he : (2 : ℝ) * cutMultiplicity D (T i) ≤ (T i).card := by
    exact_mod_cast two_mul_cutMultiplicity_le D (T i)
  calc _ = (2 * cutMultiplicity D (T i)) * w i * (cutMultiplicity D (T i) : ℝ) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (hw i))
          (Nat.cast_nonneg _)

end ManyBody
