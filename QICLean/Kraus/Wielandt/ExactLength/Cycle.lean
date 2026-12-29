/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Heads
import QICLean.Kraus.Wielandt.Shitov.PrefixSpans
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Exact length from the rank of a cycle

Consider `m` persistent heads of length `h < m`. A head reaches a cycle of length `r`
after `t ≤ m - r` steps. The ranks along the cycle have the same value `d`.
The cycle uses `r * d` dimensions, and the other heads each use at least one.
The length `h + t + r * (n * d - 1)` thus never exceeds `n² - 1`, and is at most
`n² - n + 1` when the cycle omits at least one head.
-/

@[expose] public section

namespace Wielandt

open Module Function

section Orbit

variable {α : Type*} [Fintype α] (f : α → α)

private theorem first_repeat (x : α) :
    ∃ t r : ℕ, 0 < r ∧ t + r ≤ Fintype.card α ∧ f^[r] (f^[t] x) = f^[t] x ∧
      Set.InjOn (fun i ↦ f^[i] (f^[t] x)) ↑(Finset.range r) := by
  classical
  let g (i : ℕ) := f^[i] x
  have he : ∃ j, ∃ i < j, g i = g j := by
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card α + 1) ↦ g i.val) (by simp)
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨j.val, i.val, h, heq⟩
    · exact ⟨i.val, j.val, h, heq.symm⟩
  let n := Nat.find he
  have hlt (i j : ℕ) (hij : i < j) (hj : j < n) : g i ≠ g j :=
    fun h ↦ Nat.find_min he hj ⟨i, hij, h⟩
  have hinj : Set.InjOn g ↑(Finset.range n) := by
    intro i hi j hj h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (hlt i j h' (Finset.mem_range.mp hj) h).elim
    · exact h'
    · exact (hlt j i h' (Finset.mem_range.mp hi) h.symm).elim
  have hn : n ≤ Fintype.card α := by
    have hh := ((Finset.range n).image g).card_le_univ
    rwa [Finset.card_image_iff.mpr hinj, Finset.card_range] at hh
  obtain ⟨t, ht, ht'⟩ := Nat.find_spec he
  change t < n at ht
  change g t = g n at ht'
  refine ⟨t, n - t, by omega, by omega, ?_, ?_⟩
  · rw [← iterate_add_apply, Nat.sub_add_cancel ht.le]
    exact ht'.symm
  · intro i hi j hj heq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    dsimp only at heq
    rw [← iterate_add_apply, ← iterate_add_apply] at heq
    exact Nat.add_right_cancel
      (hinj (x₁ := i + t) (x₂ := j + t) (Finset.mem_range.mpr (by omega))
        (Finset.mem_range.mpr (by omega)) heq)

private theorem cycle_weight_le (d : α → ℕ) (hd : ∀ y, 0 < d y)
    (hstep : ∀ y i, d y ≤ d (f^[i] y)) (y : α) {r : ℕ}
    (hinj : Set.InjOn (fun i ↦ f^[i] y) ↑(Finset.range r)) :
    Fintype.card α + r * (d y - 1) ≤ ∑ x, d x := by
  classical
  let g (i : ℕ) := f^[i] y
  calc
    _ = Fintype.card α + ∑ _i ∈ Finset.range r, (d y - 1) := by simp
    _ ≤ Fintype.card α + ∑ i ∈ Finset.range r, (d (g i) - 1) :=
      Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ Nat.sub_le_sub_right (hstep y i) _) _
    _ = Fintype.card α + ∑ z ∈ (Finset.range r).image g, (d z - 1) :=
      congrArg (Fintype.card α + ·) (Finset.sum_image (f := fun z ↦ d z - 1) hinj).symm
    _ ≤ Fintype.card α + ∑ z, (d z - 1) :=
      Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) _
    _ = ∑ z, d z := by
      rw [← show ∑ _z : α, (1 : ℕ) = Fintype.card α by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ Nat.add_sub_of_le (hd z)

private theorem reach_of_full_cycle {y : α} {r : ℕ}
    (hret : f^[r] y = y)
    (hinj : Set.InjOn (fun i ↦ f^[i] y) ↑(Finset.range r)) (hcard : r = Fintype.card α) :
    ∀ x z : α, ∃ i, f^[i + 1] x = z := by
  classical
  let g (i : ℕ) := f^[i] y
  have heq : (Finset.range r).image g = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_iff.mpr hinj, Finset.card_range, hcard]
  intro x z
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (heq.symm ▸ Finset.mem_univ x :
    x ∈ (Finset.range r).image g)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (heq.symm ▸ Finset.mem_univ z :
    z ∈ (Finset.range r).image g)
  have hi' := Finset.mem_range.mp hi
  refine ⟨j + r - i - 1, ?_⟩
  unfold g
  rw [← iterate_add_apply, show j + r - i - 1 + 1 + i = j + r by omega,
    iterate_add_apply, hret]

end Orbit

private theorem cycle_length_bound {n h t r d m : ℕ} (hn : 2 ≤ n) (hh : h ≤ m - 1)
    (hr : 0 < r) (hd : 0 < d) (ht : t + r ≤ m) (hw : m + r * (d - 1) ≤ n) :
    h + (t + r * (n * d - 1)) ≤ n ^ 2 - 1 ∧
      (r < m → h + (t + r * (n * d - 1)) ≤ n ^ 2 - n + 1) := by
  have hpos := Nat.le_mul_of_pos_right r hd
  have hnd := hpos.trans (Nat.le_mul_of_pos_left _ (show 0 < n by omega))
  rw [Nat.mul_sub, Nat.mul_one] at hw
  rw [Nat.mul_sub, Nat.mul_one, mul_left_comm r n d, pow_two]
  have hmain : n * (m - r) + n * (r * d) ≤ n * n := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left n (by omega)
  have hextra := Nat.mul_le_mul_right (m - r) hn
  have hsharp (hl : r < m) : n + 2 * (m - r - 1) ≤ n * (m - r) := by
    have hh' := Nat.mul_le_mul_right (m - r - 1) hn
    rw [Nat.mul_sub n (m - r) 1, Nat.mul_one] at hh'
    have hge := Nat.le_mul_of_pos_right n (show 0 < m - r by omega)
    omega
  constructor
  · omega
  · intro hl
    specialize hsharp hl
    omega

section Endomorphisms

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  [LinearOrder ι] [WellFoundedLT ι] {A : ι → End F V} {h k N : ℕ}

omit [WellFoundedLT ι] [Module.Finite F V] in
private theorem transition_iterate (f : PersistentHead A h → PersistentHead A h)
    (hstep : ∀ w, RowTransition (Submodule.span F (Set.range A)) 1
      (headMap A w.val) (headMap A (f w).val)) (x : PersistentHead A h) (i : ℕ) :
    RowTransition (Submodule.span F (Set.range A)) i
      (headMap A x.val) (headMap A (f^[i] x).val) := by
  induction i with
  | zero =>
    exact ⟨1, by rw [pow_zero]; exact Submodule.one_le.mp le_rfl, LinearMap.id, rfl, rfl⟩
  | succ i ih =>
    rw [iterate_succ_apply']
    exact ih.trans (hstep _)

/-- If `m` persistent heads of length `h < m` admit row transitions of length one,
`n² - 1` letters suffice. If the heads do not form a single cycle, `n² - n + 1` suffice. -/
theorem pow_eq_top_of_head_transitions [Finite (PersistentHead A h)]
    (hn : 2 ≤ finrank F V) (hN : 0 < N) (hfull : Submodule.span F (Set.range A) ^ N = ⊤)
    (hh : h ≤ Nat.card (PersistentHead A h) - 1) (f : PersistentHead A h → PersistentHead A h)
    (hstep : ∀ w, RowTransition (Submodule.span F (Set.range A)) 1
      (headMap A w.val) (headMap A (f w).val))
    (hk : finrank F V ^ 2 - 1 ≤ k ∨
      ((¬ ∀ x y, ∃ i, f^[i + 1] x = y) ∧ finrank F V ^ 2 - finrank F V + 1 ≤ k)) :
    Submodule.span F (Set.range A) ^ k = ⊤ := by
  classical
  let := Fintype.ofFinite (PersistentHead A h)
  rw [Nat.card_eq_fintype_card] at hh
  let S := Submodule.span F (Set.range A)
  let d (w : PersistentHead A h) := finrank F (LinearMap.range (headMap A w.val))
  have hd (w : PersistentHead A h) : 0 < d w := by
    have hne := IsPersistentPrefix.headMap_ne_zero w.property.2
    have hpos := Submodule.finrank_lt_finrank_of_lt
      (bot_lt_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hne))
    rwa [finrank_bot] at hpos
  apply pow_eq_top_of_spanning_head_quotients (h := h) hN hfull
  intro w hw hp
  let x : PersistentHead A h := ⟨w, hw, hp⟩
  obtain ⟨t, r, hr, ht, hret, hinj⟩ := first_repeat f x
  let y := f^[t] x
  have hwgt := (cycle_weight_le f d hd
    (fun z i ↦ (transition_iterate f hstep z i).finrank_le) y hinj).trans
      (sum_finrank_headMap_le A h Finset.univ)
  have hb := cycle_length_bound hn hh hr (hd y) ht hwgt
  let l := t + r * (finrank F V * d y - 1)
  have hl : h + l ≤ k := by
    rcases hk with hlarge | ⟨hmiss, hsmall⟩
    · exact hb.1.trans hlarge
    · exact (hb.2 (lt_of_le_of_ne (by omega)
        (fun heq ↦ hmiss (reach_of_full_cycle f hret hinj heq)))).trans hsmall
  have hcy := transition_iterate f hstep y r
  rw [show f^[r] y = y from hret] at hcy
  have hspan := hcy.map_pow_eq_range hr
    (IsPersistentPrefix.headMap_ne_zero y.property.2) hN hfull
  have hs : (S ^ l).map (postcomp V (headMap A w)) = LinearMap.range (postcomp V (headMap A w)) :=
    (transition_iterate f hstep x t).map_eq_range hspan
  have hpad := map_pow_add_eq_range _ S hN hfull hs (k - (h + l))
  rw [show l + (k - (h + l)) = k - h by omega] at hpad
  change LinearMap.range (postcomp V (headMap A w)) ≤ _
  rw [← hpad]
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨wordEval A w * g, ?_, rfl⟩
  have hx : wordEval A w ∈ S ^ h := hw ▸ wordEval_mem_pow A w
  have hm := Submodule.mul_mem_mul hx hg
  rwa [← pow_add, Nat.add_sub_of_le (by omega : h ≤ k)] at hm

/-- The exact word span of a family in dimension `n ≥ 2` that spans the full algebra
at some positive length is full at every length at least `n² - 1`. -/
theorem wordSpan_eq_top_of_sq_sub_one (A : ι → End F V)
    (hn : 2 ≤ finrank F V) (hN : 0 < N) (hfull : Submodule.span F (Set.range A) ^ N = ⊤)
    (hk : finrank F V ^ 2 - 1 ≤ k) :
    Submodule.span F (Set.range A) ^ k = ⊤ := by
  obtain ⟨_, _, hh, f, hstep⟩ := exists_head_transitions (by omega) hN hfull
  exact pow_eq_top_of_head_transitions hn hN hfull hh f (fun w ↦ (hstep w).rowTransition)
    (Or.inl hk)

end Endomorphisms

end Wielandt
