/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.DisjointTerms
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching certificates on a cycle

After removing the final edge, parity gives two matchings.
Conversely, if every vertex price is at least half the last edge's
reward, a matching on an odd cycle leaves that much money unspent.
-/

@[expose] public section

open Finset

namespace Incidence.CyclicPairs

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "rot" => finRotate (n + 1)

/-- Consecutive pairs, including the closing edge. -/
def edge (n : ℕ) (i : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  {i, finRotate _ i}

theorem rotate_ne (hm : 0 < n) (i : Site) : rot i ≠ i := by
  by_cases hi : i = Fin.last _
  · rw [hi, finRotate_last]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  intro h
  have := coe_finRotate_of_ne_last hi
  rw [h] at this
  omega

theorem edge_card (hm : 0 < n) (i : Site) : (edge n i).card = 2 :=
  card_pair (rotate_ne hm i).symm

private theorem parity_matching {J : Finset (Fin (n + 1))}
    (hn : ∀ i ∈ J, i ≠ Fin.last _) (hp : ∀ i ∈ J, ∀ j ∈ J, i.val % 2 = j.val % 2) :
    IsMatching (edge n) J := by
  have hs (i) (hi : i ∈ J) (j) (hj : j ∈ J) : rot i ≠ j := by
    intro he
    have hu := coe_finRotate_of_ne_last (hn i hi)
    rw [he] at hu
    have := hp i hi j hj
    omega
  refine ⟨by simp [edge], ?_⟩
  intro x hx y hy hxy
  simp [-finRotate_apply, edge, disjoint_left, (hs y hy x hx).symm, hs x hx y hy, hxy]

/-- The value on a path after one cut is at most twice the optimum. -/
theorem cut_le (w : Site → ℝ) :
    ∑ i, w i - w (Fin.last n) ≤ 2 * matchingValue (edge n) w := by
  let D := univ.erase (Fin.last n)
  let P (i : Site) := i.val % 2 = 0
  have h₁ : IsMatching (edge n) (D.filter P) := by
    refine parity_matching (fun _ hi ↦ (mem_erase.mp (mem_filter.mp hi).1).1) ?_
    exact fun _ hi _ hj ↦ Eq.trans (mem_filter.mp hi).2 (Eq.symm (mem_filter.mp hj).2)
  have h₂ : IsMatching (edge n) (D.filter fun i ↦ ¬P i) := by
    refine parity_matching (fun _ hi ↦ (mem_erase.mp (mem_filter.mp hi).1).1) ?_
    intro i hi j hj
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    unfold P at hi' hj'
    omega
  have h := add_le_add (h₁.sum_le w) (h₂.sum_le w)
  rw [sum_filter_add_sum_filter_not, ← two_mul] at h
  simpa only [D, sum_erase_eq_sub (mem_univ _)] using h

/-- Uniform half weights saturate every site. -/
theorem half_load (hm : 0 < n) (x : Site) :
    ∑ i with x ∈ edge n i, (1 / 2 : ℝ) = 1 := by
  have he : univ.filter (fun i ↦ x ∈ edge n i) = {x, (rot).symm x} := by
    ext i
    simp only [edge, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      Equiv.eq_symm_apply]
    simp [eq_comm]
  have hn : x ≠ (rot).symm x := fun h ↦ rotate_ne hm x ((rot).eq_symm_apply.mp h)
  rw [he, sum_pair hn]
  norm_num

theorem half_packing (hm : 0 < n) :
    Packing (edge n) 1 (fun _ ↦ 1 / 2) :=
  ⟨by simp, fun x ↦ (half_load hm x).le⟩

/-- On odd cycles an optimal price certificate with a common floor
and a tight closing edge determines both optima exactly. -/
theorem sharp (hn : 0 < n) (ho : n % 2 = 0) {w z : Site → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hz : ∀ x, a ≤ z x) (hw : ∀ i, w i = ∑ x ∈ edge n i, z x)
    (hl : w (Fin.last n) = 2 * a) :
    (∑ i, (1 / 2 : ℝ) * w i) = ∑ x, z x ∧
    matchingValue (edge n) w + a = ∑ x, z x := by
  have hc : Cover (edge n) w z := ⟨fun x ↦ ha.trans (hz x), fun i ↦ (hw i).le⟩
  have hf := ((half_packing hn).eq_iff hc).mpr
    ⟨fun x _ ↦ half_load hn x, fun i _ ↦ hw i⟩
  simp only [Pi.one_apply, one_mul] at hf
  refine ⟨hf, le_antisymm ?_ ?_⟩
  · have hc' : Cover (edge n) (fun i ↦ w i - 2 * a) (fun x ↦ z x - a) := by
      refine ⟨fun x ↦ sub_nonneg.mpr (hz x), fun i ↦ ?_⟩
      rw [sum_sub_distrib, sum_const, edge_card hn, nsmul_eq_mul, Nat.cast_ofNat, ← hw]
    obtain ⟨I, hi, hv⟩ := exists_matchingValue (edge n) w
    have h := (packing_of_disjoint hi.disjoint zero_le_one).le hc'
    simp only [ite_mul, zero_mul, one_mul, sum_ite_mem, univ_inter, sum_sub_distrib, sum_const,
      nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, hv] at h
    have hi' := hi.card_mul_le (n := 2) (fun i _ ↦ (edge_card hn i).ge)
    rw [Fintype.card_fin] at hi'
    have hb : 2 * (I.card : ℝ) ≤ n := by exact_mod_cast (show 2 * I.card ≤ n by omega)
    linarith only [h, mul_le_mul_of_nonneg_right hb ha]
  have h := cut_le w
  rw [hl] at h
  rw [← mul_sum] at hf
  linarith only [h, hf]

end Incidence.CyclicPairs
