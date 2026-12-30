/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.OddSlopes
public import QICLean.Analysis.Real.PowerIntercept
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Field

/-!
# Balancing two alternating power budgets

Within two equal-sized matchings, keep a combined subfamily of at
most one matching's size. One of its parts contains at most `m` entries.
Apply the two distinct tangents at the balanced heights and allocate
the larger intercept to that smaller part.
-/

@[expose] public section

open Finset

namespace Real.OddSlopes

variable {V : Type*} {m k : ℕ} (q : OddSlopes m k)
  {J K A B D : Finset V} {f : V → ℝ} {t : ℝ}

private theorem length_aux (hk : 0 < k)
    (hj : J.card = 2 * m + 1) (hl : K.card = 2 * m + 1)
    (hf : ∀ i ∈ J, 1 ≤ f i) (hg : ∀ i ∈ K, 1 ≤ f i)
    (hu : ∑ i ∈ J, f i ^ k < q.matched) (hv : ∑ i ∈ K, f i ^ k < q.matched)
    (ha : A ⊆ J) (hb : B ⊆ K) (hc : A.card + B.card ≤ 2 * m + 1)
    (hs : B.card ≤ m) :
    ∑ i ∈ A, f i + ∑ i ∈ B, f i < 2 * (m : ℝ) + 2 := by
  have h₁ := sum_lt_of_power_budget hk q.one_le hf ha (a := m + 1) (by
    rw [hj, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← q.bonus_eq]
    exact hu)
  have h₂ := sum_lt_of_power_budget hk q.one_le_v hg hb (a := m) (by
    rw [hl, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    exact hv)
  have hn : 0 ≤ powerIntercept k q.u := zero_le_one.trans (one_le_powerIntercept hk q.one_le)
  have hp := powerIntercept_mono hk q.one_le q.ordered
  have h₃ := mul_le_mul_of_nonneg_right
    (show (A.card : ℝ) + B.card ≤ 2 * m + 1 by exact_mod_cast hc) hn
  have h₄ := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hs : (B.card : ℝ) ≤ m))
    (sub_nonneg.mpr hp)
  linarith only [h₁, h₂, h₃, h₄, q.total]

/-- If neither matching can pay the balanced amount, the length on
any combined subfamily of at most `2m+1` falls short of `2m+2`. -/
theorem length_lt (hk : 0 < k)
    (hj : J.card = 2 * m + 1) (hl : K.card = 2 * m + 1)
    (hf : ∀ i ∈ J, 1 ≤ f i) (hg : ∀ i ∈ K, 1 ≤ f i)
    (hu : ∑ i ∈ J, f i ^ k < q.matched) (hv : ∑ i ∈ K, f i ^ k < q.matched)
    (ha : A ⊆ J) (hb : B ⊆ K) (hc : A.card + B.card ≤ 2 * m + 1) :
    ∑ i ∈ A, f i + ∑ i ∈ B, f i < 2 * (m : ℝ) + 2 := by
  by_cases h : B.card ≤ m
  · exact q.length_aux hk hj hl hf hg hu hv ha hb hc h
  rw [add_comm]
  exact q.length_aux hk hl hj hg hf hv hu hb ha (by omega) (by omega)

/-- A pair of matchings covering the shorter sign class must pay
the claimed optimum after scaling by the minimum absolute jump. -/
theorem matched_mul_le [DecidableEq V] (hk : 0 < k)
    (hj : J.card = 2 * m + 1) (hl : K.card = 2 * m + 1) (hd : Disjoint J K)
    (hs : D ⊆ J ∪ K) (hc : D.card ≤ 2 * m + 1)
    (ht : 0 < t) (hf : ∀ i ∈ J ∪ K, t ≤ f i)
    (hu : (2 * (m : ℝ) + 2) * t ≤ ∑ i ∈ D, f i) :
    q.matched * t ^ k ≤ max (∑ i ∈ J, f i ^ k) (∑ i ∈ K, f i ^ k) := by
  classical
  by_contra! hn
  rw [max_lt_iff] at hn
  let g (i : V) := f i / t
  have he : (D ∩ J) ∪ (D ∩ K) = D := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hs]
  have hdis : Disjoint (D ∩ J) (D ∩ K) := hd.mono inter_subset_right inter_subset_right
  have h₀ : (D ∩ J).card + (D ∩ K).card ≤ 2 * m + 1 := by
    rw [← card_union_of_disjoint hdis, he]
    exact hc
  have h := q.length_lt (f := g) hk hj hl
    (fun i hi ↦ (one_le_div ht).mpr (hf i (mem_union_left _ hi)))
    (fun i hi ↦ (one_le_div ht).mpr (hf i (mem_union_right _ hi)))
    (by simp only [g, div_pow, ← sum_div]; exact (div_lt_iff₀ (pow_pos ht k)).mpr hn.1)
    (by simp only [g, div_pow, ← sum_div]; exact (div_lt_iff₀ (pow_pos ht k)).mpr hn.2)
    inter_subset_right inter_subset_right h₀
  rw [← sum_union hdis, he] at h
  unfold g at h
  rw [← sum_div, div_lt_iff₀ ht] at h
  exact h.not_ge hu

end Real.OddSlopes
