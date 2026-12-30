/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.Cycle.Rounding
public import QICLean.Analysis.Real.BalancedPowers
public import QICLean.Analysis.Real.CycleLoss

/-!
# Exact odd rounding for cycles with an uneven split

For length 4m+3, delete an edge outside the shorter sign class and
compare the power budgets of the resulting alternating matchings.
Independently deleting a minimum edge bounds the rounding loss.
-/

@[expose] public section

open Finset Real

namespace Equiv.Perm

variable {V : Type*} {σ : Perm V} {s J : Finset V} {m k : ℕ} {c : ℝ}

namespace IsOrbitBlock

theorem twice_card_le (h : IsOrbitBlock σ s) (hj : J ⊆ s) (hf : ∀ x ∈ J, σ x ∉ J) :
    2 * J.card ≤ s.card := by
  classical
  have hd : Disjoint J (J.image σ) := by
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
    exact hf y hy' hx
  have ha : J.image σ ⊆ s := image_subset_iff.mpr fun x hx ↦ h.closed x (hj hx)
  have hc := card_le_card (union_subset hj ha)
  rwa [card_union_of_disjoint hd, card_image_of_injective _ σ.injective, ← two_mul] at hc

/-- The optimal matching pays at least the balanced cost scaled
by any common lower bound for the absolute changes. -/
theorem matched_lower (h : IsOrbitBlock σ s) (hs : s.card = 4 * m + 3)
    (f : V → ℝ) (hk : 0 < k) (q : OddSlopes m k)
    {M t : ℝ} (ht : 0 < t) (hl : ∀ x ∈ s, t ≤ |f x - f (σ x)|)
    (hn : ∀ I ⊆ s, (∀ x ∈ I, σ x ∉ I) → ∑ x ∈ I, |f x - f (σ x)| ^ k ≤ M) :
    q.matched * t ^ k ≤ M := by
  classical
  have hp : s.card = 2 * (2 * m + 1) + 1 := by omega
  obtain ⟨D, E, hD, hE, hc, he, hlen, _⟩ := split_signs hp (h.sum_changes f)
  obtain ⟨y, hy, hd⟩ := exists_mem_notMem_of_card_lt_card (show D.card < s.card by omega)
  obtain ⟨A, B, ha, hb, h₁, h₂, hdis, hu⟩ := h.split_odd hp hy
  have hda : D ⊆ A ∪ B := by
    rw [hu]
    exact fun x hx ↦ mem_erase.mpr ⟨fun hxy ↦ hd (hxy ▸ hx), hD hx⟩
  have hcard : A.card + B.card = 2 * (2 * m + 1) := by
    rw [← card_union_of_disjoint hdis, hu, card_erase_of_mem hy, hp, Nat.add_sub_cancel]
  have ha' := h.twice_card_le ha h₁
  have hb' := h.twice_card_le hb h₂
  refine (q.matched_mul_le (f := fun x ↦ |f x - f (σ x)|) hk (by omega) (by omega)
    hdis hda hc ht (fun x hx ↦ hl _ (union_subset ha hb hx)) ?_).trans
      (max_le (hn A ha h₁) (hn B hb h₂))
  rw [hlen]
  refine le_trans ?_ (sum_le_sum fun x hx ↦ hl x (hE hx))
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ ht.le
  exact_mod_cast (show 2 * m + 2 ≤ E.card by omega)

/-- **Sharp odd-length estimate.** The two deletions may involve
different edges. The maximizing matching works for both estimates. -/
theorem exists_balanced_rounding (h : IsOrbitBlock σ s) (hs : s.card = 4 * m + 3)
    (f : V → ℝ) (hk : 0 < k) (q : OddSlopes m k) (hc : q.excess ≤ c) :
    ∃ J ⊆ s, (∀ x ∈ J, σ x ∉ J) ∧
      ∑ x ∈ s, |f x - f (σ x)| ^ k ≤ 2 * (1 + c) * ∑ x ∈ J, |f x - f (σ x)| ^ k := by
  let w (x) := |f x - f (σ x)| ^ k
  obtain ⟨J, hj, he, hn⟩ := exists_best σ s w
  let M := ∑ x ∈ J, w x
  have hM : 0 ≤ M := sum_nonneg fun x _ ↦ by unfold w; positivity
  refine ⟨J, hj, he, ?_⟩
  obtain ⟨x, hx, hmin⟩ := exists_min_image s (fun x ↦ |f x - f (σ x)|) h.nonempty
  have h₁ := h.erase_bound (p := 2 * m + 1) (by omega) hn x hx
  have h₂ : q.matched * |f x - f (σ x)| ^ k ≤ M := by
    rcases (abs_nonneg (f x - f (σ x))).eq_or_lt with h₀ | h₀
    · rw [← h₀, zero_pow hk.ne', mul_zero]
      exact hM
    exact h.matched_lower hs f hk q h₀ hmin hn
  have h₃ := mul_le_mul_of_nonneg_left h₂ q.excess_pos.le
  rw [← mul_assoc, q.excess_mul_matched] at h₃
  change _ ≤ 2 * (1 + c) * M
  change ∑ y ∈ s, w y ≤ 2 * M + |f x - f (σ x)| ^ k at h₁
  linarith only [h₁, h₃, mul_le_mul_of_nonneg_right hc hM]

/-- Only the coefficient for this orbit length is required. -/
theorem exists_sharp_rounding (h : IsOrbitBlock σ s) (f : V → ℝ) (hk : 0 < k) (hc : 0 ≤ c)
    (hb : ∀ p : ℕ, 2 ≤ p → s.card = 2 * p + 1 → cycleLoss p k ≤ c) :
    ∃ J ⊆ s, (∀ x ∈ J, σ x ∉ J) ∧
      ∑ x ∈ s, |f x - f (σ x)| ^ k ≤ 2 * (1 + c) * ∑ x ∈ J, |f x - f (σ x)| ^ k := by
  by_cases he : ∃ m : ℕ, 0 < m ∧ s.card = 4 * m + 3
  · obtain ⟨m, hm, hs⟩ := he
    obtain ⟨q⟩ := exists_oddSlopes hm hk
    apply h.exists_balanced_rounding hs f hk q
    rw [← cycleLoss_odd hm hk q]
    exact hb _ (by omega) (by omega)
  refine h.exists_rounding f hk hc fun p hp hs ↦ ?_
  have hp' : p = 2 * (p / 2) := by
    by_contra hn
    exact he ⟨p / 2, by omega, by omega⟩
  have ht := hb p hp hs
  rw [hp', cycleLoss_even (by omega) hk] at ht
  rwa [hp']

end IsOrbitBlock

end Equiv.Perm
