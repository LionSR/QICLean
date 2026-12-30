/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CycleCost
public import QICLean.Analysis.Real.FinitePower

/-!
# Signed variation of odd cycles

In a list of `2p+1` signed changes summing to zero, the two signs
have equal total length. The side with at most `p` entries therefore
pays an extra factor `(1+1/p)^k` in its mean power when every length
is bounded below.
-/

@[expose] public section

open Finset

namespace Real

variable {V : Type*} {s a b : Finset V} {f : V → ℝ} {k p : ℕ} {M c t : ℝ}

/-- Split the signed list into two equal sums of absolute values,
placing the smaller cardinality first. -/
theorem split_signs (hs : s.card = 2 * p + 1) (hf : ∑ i ∈ s, f i = 0) :
    ∃ a b : Finset V, a ⊆ s ∧ b ⊆ s ∧ a.card ≤ p ∧ p + 1 ≤ b.card ∧
      (∑ i ∈ a, |f i|) = ∑ i ∈ b, |f i| ∧
      ∀ g : V → ℝ, ∑ i ∈ s, g i = ∑ i ∈ a, g i + ∑ i ∈ b, g i := by
  classical
  let a := s.filter fun i ↦ 0 ≤ f i
  let b := s.filter fun i ↦ ¬ 0 ≤ f i
  have he (g : V → ℝ) : ∑ i ∈ a, g i + ∑ i ∈ b, g i = ∑ i ∈ s, g i :=
    sum_filter_add_sum_filter_not _ _ _
  have hc : a.card + b.card = s.card := card_filter_add_card_filter_not _
  have hab : ∑ i ∈ a, |f i| = ∑ i ∈ b, |f i| := by
    calc
      _ = ∑ i ∈ a, f i := sum_congr rfl fun i hi ↦ abs_of_nonneg (mem_filter.mp hi).2
      _ = -(∑ i ∈ b, f i) := eq_neg_of_add_eq_zero_left ((he f).trans hf)
      _ = _ := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun i hi ↦ (abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)).symm
  by_cases h : a.card ≤ p
  · exact ⟨a, b, filter_subset _ _, filter_subset _ _, h, by omega, hab, fun g ↦ (he g).symm⟩
  exact ⟨b, a, filter_subset _ _, filter_subset _ _, by omega, by omega, hab.symm,
    fun g ↦ by rw [add_comm, he]⟩

private theorem sum_abs_pow_le_pow (a : Finset V) (f : V → ℝ) (hk : 0 < k) :
    ∑ i ∈ a, |f i| ^ k ≤ (∑ i ∈ a, |f i|) ^ k := by
  rw [← pow_sub_one_mul hk.ne' (∑ i ∈ a, |f i|), mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← pow_sub_one_mul hk.ne']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (single_le_sum (fun j _ ↦ abs_nonneg (f j)) hi) _) (abs_nonneg _)

private theorem power_single (ha : a.card ≤ 1) (hk : 0 < k) (hM : 0 ≤ M)
    (hm : ∀ i ∈ a, |f i| ^ k ≤ M) :
    (∑ i ∈ a, |f i|) ^ k ≤ M := by
  rcases a.eq_empty_or_nonempty with rfl | h
  · simpa [zero_pow hk.ne'] using hM
  obtain ⟨i, rfl⟩ := card_eq_one.mp (show a.card = 1 from le_antisymm ha (card_pos.mpr h))
  simpa using hm i (mem_singleton_self _)

private theorem short_side (hp : 0 < p) (hk : 0 < k) (ha : a.card ≤ p)
    (ht : 0 ≤ t) (hs : (p + 1 : ℝ) * t ≤ ∑ i ∈ a, |f i|) :
    (p : ℝ) * (1 + 1 / (p : ℝ)) ^ k * t ^ k ≤ ∑ i ∈ a, |f i| ^ k := by
  have h₀ : (0 : ℝ) < p := by exact_mod_cast hp
  have hu : (∑ i ∈ a, |f i|) ^ k ≤
      (a.card : ℝ) ^ (k - 1) * ∑ i ∈ a, |f i| ^ k := by
    have h := abs_sum_pow_le_card a (fun i ↦ |f i|) hk
    simpa only [abs_abs, abs_of_nonneg (sum_nonneg fun i _ ↦ abs_nonneg (f i))] using h
  refine le_of_mul_le_mul_left ?_ (pow_pos h₀ (k - 1))
  calc
    _ = ((p + 1 : ℝ) * t) ^ k := by
      rw [← mul_assoc, ← mul_assoc, pow_sub_one_mul hk.ne', ← mul_pow, ← mul_pow,
        mul_add, mul_div_cancel₀ _ h₀.ne', mul_one]
    _ ≤ (∑ i ∈ a, |f i|) ^ k := pow_le_pow_left₀ (by positivity) hs k
    _ ≤ _ := hu.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr ha) _)
      (sum_nonneg fun _ _ ↦ by positivity))

/-- **Odd variation estimate.** Each entry is bounded by `M` in
power, and removing any one entry leaves total power at most `2M`.
The signed zero sum sharpens the ordinary odd cycle estimate, with
no loss for triangles. -/
theorem odd_variation_le (hs : s.card = 2 * p + 1) (hf : ∑ i ∈ s, f i = 0)
    (hk : 0 < k) (hM : 0 ≤ M) (hm : ∀ i ∈ s, |f i| ^ k ≤ M)
    (hl : ∀ i ∈ s, ∑ j ∈ s, |f j| ^ k ≤ 2 * M + |f i| ^ k)
    (hc : 0 ≤ c) (hc' : 2 ≤ p → cycleExcess p k ≤ c) :
    ∑ i ∈ s, |f i| ^ k ≤ 2 * (1 + c) * M := by
  obtain ⟨a, b, ha, hb, h₁, h₂, he, hsum⟩ := split_signs hs hf
  by_cases hp : p ≤ 1
  · have h := power_single (h₁.trans hp) hk hM (fun i hi ↦ hm i (ha hi))
    have h' := (sum_abs_pow_le_pow b f hk).trans (he.symm ▸ h)
    rw [hsum]
    linarith [mul_nonneg hc hM, (sum_abs_pow_le_pow a f hk).trans h]
  have hp' : 2 ≤ p := by omega
  obtain ⟨i, hi, hmin⟩ := exists_min_image s (fun j ↦ |f j|) (card_pos.mp (by omega))
  have h₃ : (p + 1 : ℝ) * |f i| ≤ ∑ j ∈ a, |f j| := by
    rw [he]
    refine le_trans ?_ (sum_le_sum fun j hj ↦ hmin j (hb hj))
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) (abs_nonneg _)
  have h₄ : (p + 1 : ℝ) * |f i| ^ k ≤ ∑ j ∈ b, |f j| ^ k := by
    refine le_trans ?_ (sum_le_sum fun j hj ↦ pow_le_pow_left₀
      (abs_nonneg _) (hmin j (hb hj)) k)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) (by positivity)
  have h₅ := short_side (by omega : 0 < p) hk h₁ (abs_nonneg _) h₃
  let N := (p : ℝ) * (1 + (1 + 1 / (p : ℝ)) ^ k)
  have hn : 1 ≤ c * N := (cycleExcess_le_iff (by omega)).mp (hc' hp')
  have h₆ : N * |f i| ^ k ≤ 2 * M := by
    have h := hl i hi
    rw [hsum] at h
    unfold N
    linarith only [h, h₄, h₅]
  have h₇ : |f i| ^ k ≤ c * (2 * M) := by
    refine le_trans (le_mul_of_one_le_left (by positivity) hn) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₆ hc
  linarith only [hl i hi, h₇]

end Real
