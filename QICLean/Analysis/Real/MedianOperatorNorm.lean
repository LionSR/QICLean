/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.MedianBalance
public import QICLean.Analysis.Real.FinitePower

/-!
# Sharp sitewise power bound for median cost

Only twice the smaller half of a support can contribute. Opposite
unit entries on two equal halves attain the constant simultaneously
at every order, with the remaining site at zero in odd cardinality.
-/

@[expose] public section

namespace Finset

variable {V : Type*} {S : Finset V} {k : ℕ}

/-- An arbitrary reference may be used, including one shared by
a whole family of supports. -/
theorem medianCost_pow_le (S : Finset V) (f : V → ℝ) (hk : 0 < k) (c : ℝ) :
    S.medianCost f ^ k ≤ ((2 * (S.card / 2) : ℕ) : ℝ) ^ (k - 1) *
      ∑ x ∈ S, |f x - c| ^ k := by
  obtain ⟨A, ha, ⟨r, hr⟩, he⟩ := S.exists_even_medianCost f
  have hh : A.card ≤ 2 * (S.card / 2) := by
    have := card_le_card ha
    omega
  have hu := Real.abs_sum_pow_le_card A (fun x ↦ |f x - c|) hk
  rw [abs_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)] at hu
  simp only [abs_abs] at hu
  rw [← he]
  refine (pow_le_pow_left₀ (medianCost_nonneg _ _) (medianCost_le A f c) k).trans (hu.trans ?_)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hh) _)
    (sum_le_sum_of_subset_of_nonneg ha fun _ _ _ ↦ by positivity)
    (sum_nonneg fun _ _ ↦ by positivity) (by positivity)

/-- Equal positive and negative halves give a witness independent
of the order, including on empty and singleton supports. -/
theorem exists_medianCost_power_extremizer (S : Finset V) :
    ∃ f : V → ℝ, (∀ x ∉ S, f x = 0) ∧ S.medianCost f = ((2 * (S.card / 2) : ℕ) : ℝ) ∧
      ∀ k : ℕ, 0 < k → ∑ x ∈ S, |f x| ^ k = ((2 * (S.card / 2) : ℕ) : ℝ) := by
  classical
  obtain ⟨D, hd, hD⟩ := exists_subset_card_eq (Nat.div_le_self S.card 2)
  obtain ⟨E, he, hE⟩ := exists_subset_card_eq (s := S \ D)
    (show S.card / 2 ≤ (S \ D).card by rw [card_sdiff_of_subset hd, hD]; omega)
  have hh : Disjoint D E := disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_sdiff.mp (he h₂)).2 h₁
  have hes : E ⊆ S := he.trans sdiff_subset
  let f (x) : ℝ := if x ∈ D then 1 else if x ∈ E then -1 else 0
  have hp (x) (hx : x ∈ D) : f x = 1 := ite_eq_left hx
  have hn (x) (hx : x ∈ E) : f x = -1 := by
    simp [f, (mem_sdiff.mp (he hx)).2, hx]
  have hz (x) (hx : x ∉ D ∪ E) : f x = 0 := by
    simp only [mem_union, not_or] at hx
    simp [f, hx]
  have hs (k : ℕ) (hk : 0 < k) : ∑ x ∈ S, |f x| ^ k = ((2 * (S.card / 2) : ℕ) : ℝ) := by
    rw [← sum_subset (union_subset hd hes) (fun x _ hx ↦ by rw [hz x hx, abs_zero,
      zero_pow hk.ne']), sum_union hh, sum_congr rfl (s₁ := D) (g := fun _ ↦ (1 : ℝ))
      (fun x hx ↦ by simp [hp x hx]), sum_congr rfl (s₁ := E) (g := fun _ ↦ (1 : ℝ))
      (fun x hx ↦ by simp [hn x hx])]
    simp [hD, hE, two_mul]
  refine ⟨f, fun x hx ↦ hz x (fun he ↦ hx (union_subset hd hes he)), le_antisymm ?_ ?_, hs⟩
  · simpa using (medianCost_le S f 0).trans_eq (by simpa using hs 1 one_pos)
  refine le_trans ?_ (balanced_le_medianCost hd hes hh (hD.trans hE.symm) f)
  rw [sum_congr rfl hp, sum_congr rfl hn]
  simp [hD, hE, two_mul]

/-- The best coefficient on any fixed nontrivial support. -/
theorem medianCost_pow_bound_iff (hs : 2 ≤ S.card) (hk : 0 < k) (C : ℝ) :
    (∀ f : V → ℝ, S.medianCost f ^ k ≤ C * ∑ x ∈ S, |f x| ^ k) ↔
      ((2 * (S.card / 2) : ℕ) : ℝ) ^ (k - 1) ≤ C := by
  constructor
  · intro h
    obtain ⟨f, _, he, ha⟩ := S.exists_medianCost_power_extremizer
    have hu := h f
    rw [he, ha k hk, ← pow_sub_one_mul hk.ne'] at hu
    exact le_of_mul_le_mul_right hu (by exact_mod_cast (show 0 < 2 * (S.card / 2) by omega))
  intro h f
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ ↦ by positivity))
  simpa using S.medianCost_pow_le f hk 0

end Finset
