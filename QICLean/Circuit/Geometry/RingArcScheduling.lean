/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Finset.Image
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Order.SuccPred.Nat

/-!
# Circular-arc layer scheduling on the ring

This file defines consecutive arcs on the ring of `N` sites (`QuantumCircuit.ringArc`) and proves
greedy interval-graph / circular-arc layer-scheduling bounds independent of any circuit or gate
model.

Given a finite list of arcs `a g, a g + 1, …, a g + sep g` on `Fin N` such that every site lies in
at most `k` arcs:

* `QuantumCircuit.exists_disjoint_arc_layers_of_notMem_zero` partitions any non-wrapping family
  (no arc contains `0`) into at most `k` pairwise-disjoint layers;
* `QuantumCircuit.exists_disjoint_arc_layers` partitions an arbitrary family on the ring into at
  most `2k` pairwise-disjoint layers (at most `k` singleton layers for arcs containing `0` plus at
  most `k` layers for the remaining non-wrapping arcs).

## Main definitions

* `QuantumCircuit.ringArc` — the arc `a, a + 1, …, a + sep` on the ring of `N` sites.

## Main results

* `QuantumCircuit.mem_ringArc`, `QuantumCircuit.start_mem_ringArc`,
  `QuantumCircuit.val_add_lt_of_zero_notMem_ringArc`,
  `QuantumCircuit.mem_ringArc_iff_of_val_add_lt` — membership and non-wrapping interval
  characterizations of `ringArc`.
* `QuantumCircuit.exists_disjoint_arc_layers_of_notMem_zero`,
  `QuantumCircuit.exists_disjoint_arc_layers` — partitioning bounded-multiplicity ring arcs into
  at most `k` (non-wrapping) or `2k` (general) pairwise-disjoint layers.
-/

@[expose] public section

namespace QuantumCircuit

open Fin.NatCast

section ArcScheduling

variable {N : ℕ} [NeZero N]

/-- The arc `a, a + 1, …, a + sep` on the ring of `N` sites. -/
def ringArc (a : Fin N) (sep : ℕ) : Finset (Fin N) :=
  (Finset.range (sep + 1)).image fun j : ℕ ↦ a + (j : Fin N)

theorem mem_ringArc {a : Fin N} {sep : ℕ} {i : Fin N} :
    i ∈ ringArc a sep ↔ ∃ j ≤ sep, i = a + (j : Fin N) := by
  simp only [ringArc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, by omega, h.symm⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, by omega, h.symm⟩⟩

theorem start_mem_ringArc (a : Fin N) (sep : ℕ) : a ∈ ringArc a sep :=
  mem_ringArc.mpr ⟨0, Nat.zero_le _, by simp⟩

/-- A ring arc that does not contain `0` does not wrap around modulo `N`. -/
theorem val_add_lt_of_zero_notMem_ringArc {a : Fin N} {sep : ℕ}
    (h0 : (0 : Fin N) ∉ ringArc a sep) : a.val + sep < N := by
  by_contra h
  push Not at h
  have ha0 : a.val ≠ 0 := by
    intro ha
    have : a = 0 := Fin.ext ha
    exact h0 (this ▸ start_mem_ringArc a sep)
  have hlt : N - a.val ≤ sep := by omega
  refine h0 (mem_ringArc.mpr ⟨N - a.val, hlt, ?_⟩)
  apply Fin.ext
  have hN : 0 < N := NeZero.pos N
  have hsub : N - a.val < N := by omega
  simp only [Fin.val_add, Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt hsub]
  have heq : a.val + (N - a.val) = N := by omega
  rw [heq, Nat.mod_self]

/-- Membership in a non-wrapping ring arc is an interval condition on `Fin.val`. -/
theorem mem_ringArc_iff_of_val_add_lt {a : Fin N} {sep : ℕ} (h : a.val + sep < N) {i : Fin N} :
    i ∈ ringArc a sep ↔ a.val ≤ i.val ∧ i.val ≤ a.val + sep := by
  rw [mem_ringArc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hjN : j < N := by omega
    have hsum : a.val + j < N := by omega
    simp only [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hjN, Nat.mod_eq_of_lt hsum]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨i.val - a.val, by omega, ?_⟩
    apply Fin.ext
    have hsub : i.val - a.val < N := by omega
    have hsum : a.val + (i.val - a.val) = i.val := by omega
    simp only [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hsub, hsum,
      Nat.mod_eq_of_lt i.isLt]

private theorem start_mem_of_not_disjoint_ringArc {a₁ a₂ : Fin N} {s₁ s₂ : ℕ}
    (h₁ : (0 : Fin N) ∉ ringArc a₁ s₁) (h₂ : (0 : Fin N) ∉ ringArc a₂ s₂)
    (hle : a₂.val ≤ a₁.val) (hov : ¬ Disjoint (ringArc a₁ s₁) (ringArc a₂ s₂)) :
    a₁ ∈ ringArc a₂ s₂ := by
  have h1 := val_add_lt_of_zero_notMem_ringArc h₁
  have h2 := val_add_lt_of_zero_notMem_ringArc h₂
  rw [Finset.not_disjoint_iff] at hov
  obtain ⟨i, hi₁, hi₂⟩ := hov
  rw [mem_ringArc_iff_of_val_add_lt h1] at hi₁
  rw [mem_ringArc_iff_of_val_add_lt h2] at hi₂
  rw [mem_ringArc_iff_of_val_add_lt h2]
  omega

private theorem perm_flatMap_update_cons {α β : Type*} [DecidableEq α]
    {l : List α} (hnodup : l.Nodup) (B : α → List β) {c₀ : α} (hc₀ : c₀ ∈ l) (x : β) :
    (l.flatMap (Function.update B c₀ (x :: B c₀))).Perm (x :: l.flatMap B) := by
  induction l with
  | nil => simp at hc₀
  | cons c cs ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.flatMap_cons, List.flatMap_cons]
    by_cases hcc : c = c₀
    · subst hcc
      have hcongr : cs.flatMap (Function.update B c (x :: B c)) = cs.flatMap B :=
        List.flatMap_congr fun a ha ↦
          Function.update_of_ne (fun heq : a = c ↦ hnodup.1 (heq ▸ ha)) _ _
      rw [Function.update_self, hcongr, List.cons_append]
    · have hc₀' : c₀ ∈ cs := (List.mem_cons.mp hc₀).resolve_left (Ne.symm hcc)
      rw [Function.update_of_ne hcc]
      exact ((ih hnodup.2 hc₀').append_left (B c)).trans List.perm_middle

private theorem exists_buckets_of_sorted_notMem_zero {ι : Type*} (a : ι → Fin N) (sep : ι → ℕ)
    {k : ℕ} {l : List ι}
    (h0 : ∀ g ∈ l, (0 : Fin N) ∉ ringArc (a g) (sep g))
    (hcov : ∀ i : Fin N, (l.filter fun g ↦ decide (i ∈ ringArc (a g) (sep g))).length ≤ k)
    (hsorted : l.Pairwise fun g₁ g₂ ↦ (a g₂).val ≤ (a g₁).val) :
    ∃ B : Fin k → List ι,
      (∀ c, (B c).Pairwise fun g g' ↦ Disjoint (ringArc (a g) (sep g)) (ringArc (a g') (sep g'))) ∧
      ((List.finRange k).flatMap B).Perm l := by
  induction l with
  | nil =>
    exact ⟨fun _ ↦ [], fun _ ↦ List.Pairwise.nil, by simp⟩
  | cons g rest ih =>
    rw [List.pairwise_cons] at hsorted
    have h0_g : (0 : Fin N) ∉ ringArc (a g) (sep g) := h0 g List.mem_cons_self
    have h0_rest : ∀ g' ∈ rest, (0 : Fin N) ∉ ringArc (a g') (sep g') :=
      fun g' hg' ↦ h0 g' (List.mem_cons_of_mem _ hg')
    have hcov_rest : ∀ i : Fin N,
        (rest.filter fun g' ↦ decide (i ∈ ringArc (a g') (sep g'))).length ≤ k := fun i ↦ by
      have hi := hcov i
      rw [List.filter_cons] at hi
      split_ifs at hi
      · simp_all; omega
      · exact hi
    obtain ⟨B, hB_disj, hB_perm⟩ := ih h0_rest hcov_rest hsorted.2
    classical
    let bad : Finset (Fin k) :=
      Finset.univ.filter fun c ↦ ∃ g' ∈ B c, ¬ Disjoint (ringArc (a g) (sep g))
        (ringArc (a g') (sep g'))
    have hbad_le : ∀ c ∈ bad,
        1 ≤ ((B c).filter fun g' ↦ decide (a g ∈ ringArc (a g') (sep g'))).length := by
      intro c hc
      obtain ⟨g', hg'B, hov⟩ := (Finset.mem_filter.mp hc).2
      have hg'rest : g' ∈ rest :=
        hB_perm.subset (List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hg'B⟩)
      have hmem : a g ∈ ringArc (a g') (sep g') :=
        start_mem_of_not_disjoint_ringArc h0_g (h0_rest g' hg'rest) (hsorted.1 g' hg'rest) hov
      have hne : ((B c).filter fun g' ↦ decide (a g ∈ ringArc (a g') (sep g'))) ≠ [] := by
        intro hemp
        have : g' ∈ (B c).filter fun g' ↦ decide (a g ∈ ringArc (a g') (sep g')) :=
          List.mem_filter.mpr ⟨hg'B, decide_eq_true hmem⟩
        rw [hemp] at this
        simp at this
      exact List.length_pos_iff.mpr hne
    have hcard_lt : bad.card < Fintype.card (Fin k) := by
      have hcov_ag := hcov (a g)
      rw [List.filter_cons, decide_eq_true (start_mem_ringArc (a g) (sep g)), ite_eq_left rfl,
        List.length_cons] at hcov_ag
      have hperm_len :
          (((List.finRange k).flatMap B).filter
            fun g' ↦ decide (a g ∈ ringArc (a g') (sep g'))).length =
          (rest.filter fun g' ↦ decide (a g ∈ ringArc (a g') (sep g'))).length :=
        (hB_perm.filter _).length_eq
      have hsum_le : bad.card ≤
          ∑ c : Fin k, ((B c).filter fun g' ↦ decide (a g ∈ ringArc (a g') (sep g'))).length := by
        calc bad.card = ∑ _c ∈ bad, 1 := by simp
          _ ≤ ∑ c ∈ bad, ((B c).filter fun g' ↦ decide (a g ∈ ringArc (a g') (sep g'))).length :=
            Finset.sum_le_sum hbad_le
          _ ≤ ∑ c : Fin k, ((B c).filter fun g' ↦ decide (a g ∈ ringArc (a g') (sep g'))).length :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hlen_eq :
          ∑ c : Fin k, ((B c).filter fun g' ↦ decide (a g ∈ ringArc (a g') (sep g'))).length =
          (((List.finRange k).flatMap B).filter
            fun g' ↦ decide (a g ∈ ringArc (a g') (sep g'))).length := by
        rw [List.filter_flatMap, List.length_flatMap, ← Fin.sum_univ_def]
      rw [Fintype.card_fin]
      omega
    have hne_univ : bad ≠ Finset.univ := fun heq ↦ by
      rw [heq, Finset.card_univ] at hcard_lt
      exact lt_irrefl _ hcard_lt
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin k, c₀ ∉ bad := by
      by_contra hall
      push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    have hdisj_c₀ : ∀ g' ∈ B c₀, Disjoint (ringArc (a g) (sep g)) (ringArc (a g') (sep g')) := by
      intro g' hg'
      by_contra hov
      exact hc₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, g', hg', hov⟩)
    refine ⟨Function.update B c₀ (g :: B c₀), fun c ↦ ?_, ?_⟩
    · by_cases hcc : c = c₀
      · subst hcc
        rw [Function.update_self, List.pairwise_cons]
        exact ⟨hdisj_c₀, hB_disj c⟩
      · rw [Function.update_of_ne hcc]
        exact hB_disj c
    · exact (perm_flatMap_update_cons (List.nodup_finRange k) B (List.mem_finRange c₀) g).trans
        (hB_perm.cons g)

/-- **Interval-graph scheduling on the ring (non-wrapping case).** Any list of arcs not containing
`0` such that every site lies in at most `k` arcs partitions into at most `k` pairwise-disjoint
layers. -/
theorem exists_disjoint_arc_layers_of_notMem_zero {ι : Type*} (a : ι → Fin N) (sep : ι → ℕ)
    {k : ℕ} (gs : List ι)
    (h0 : ∀ g ∈ gs, (0 : Fin N) ∉ ringArc (a g) (sep g))
    (hcov : ∀ i : Fin N, (gs.filter fun g ↦ decide (i ∈ ringArc (a g) (sep g))).length ≤ k) :
    ∃ layers : List (List ι),
      layers.length ≤ k ∧
      (∀ L ∈ layers,
        L.Pairwise fun g g' ↦ Disjoint (ringArc (a g) (sep g)) (ringArc (a g') (sep g'))) ∧
      layers.flatten.Perm gs := by
  let sorted := gs.mergeSort fun g₁ g₂ ↦ decide ((a g₂).val ≤ (a g₁).val)
  have hperm : sorted.Perm gs := List.mergeSort_perm gs _
  have hsorted : sorted.Pairwise fun g₁ g₂ ↦ (a g₂).val ≤ (a g₁).val := by
    have h := List.pairwise_mergeSort (le := fun g₁ g₂ ↦ decide ((a g₂).val ≤ (a g₁).val))
      (fun _ _ _ h₁ h₂ ↦ decide_eq_true (le_trans (of_decide_eq_true h₂) (of_decide_eq_true h₁)))
      (fun x y ↦ by
        rw [Bool.or_eq_true]
        rcases le_total (a y).val (a x).val with hxy | hyx
        · exact Or.inl (decide_eq_true hxy)
        · exact Or.inr (decide_eq_true hyx))
      gs
    exact h.imp fun hxy ↦ of_decide_eq_true hxy
  have h0' : ∀ g ∈ sorted, (0 : Fin N) ∉ ringArc (a g) (sep g) :=
    fun g hg ↦ h0 g (hperm.subset hg)
  have hcov' : ∀ i : Fin N,
      (sorted.filter fun g ↦ decide (i ∈ ringArc (a g) (sep g))).length ≤ k := fun i ↦ by
    rw [(hperm.filter _).length_eq]
    exact hcov i
  obtain ⟨B, hB_disj, hB_perm⟩ := exists_buckets_of_sorted_notMem_zero a sep h0' hcov' hsorted
  refine ⟨(List.finRange k).map B, by simp, ?_, ?_⟩
  · intro L hL
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hL
    exact hB_disj c
  · rw [← List.flatMap_def]
    exact hB_perm.trans hperm

private theorem perm_filter_append_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p ++ l.filter fun x ↦ !p x).Perm l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x <;> simp only [List.filter_cons, hpx, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true]
    · exact List.perm_middle.trans (ih.cons x)
    · rw [List.cons_append]
      exact ih.cons x

/-- **Circular-arc scheduling on the ring.** Any list of arcs on the ring such that every site
lies in at most `k` arcs partitions into at most `2k` pairwise-disjoint layers: at most `k`
singleton layers for the arcs containing `0`, and at most `k` layers for the remaining non-wrapping
arcs. -/
theorem exists_disjoint_arc_layers {ι : Type*} (a : ι → Fin N) (sep : ι → ℕ)
    {k : ℕ} (gs : List ι)
    (hcov : ∀ i : Fin N, (gs.filter fun g ↦ decide (i ∈ ringArc (a g) (sep g))).length ≤ k) :
    ∃ layers : List (List ι),
      layers.length ≤ 2 * k ∧
      (∀ L ∈ layers,
        L.Pairwise fun g g' ↦ Disjoint (ringArc (a g) (sep g)) (ringArc (a g') (sep g'))) ∧
      layers.flatten.Perm gs := by
  let wrap := gs.filter fun g ↦ decide ((0 : Fin N) ∈ ringArc (a g) (sep g))
  let nonwrap := gs.filter fun g ↦ !decide ((0 : Fin N) ∈ ringArc (a g) (sep g))
  have hwrap_len : wrap.length ≤ k := hcov 0
  have h0_nw : ∀ g ∈ nonwrap, (0 : Fin N) ∉ ringArc (a g) (sep g) := by
    intro g hg
    have := (List.mem_filter.mp hg).2
    simpa using this
  have hcov_nw : ∀ i : Fin N,
      (nonwrap.filter fun g ↦ decide (i ∈ ringArc (a g) (sep g))).length ≤ k := fun i ↦ by
    have hsub : (nonwrap.filter fun g ↦ decide (i ∈ ringArc (a g) (sep g))).Sublist
        (gs.filter fun g ↦ decide (i ∈ ringArc (a g) (sep g))) :=
      (List.filter_sublist).filter _
    exact hsub.length_le.trans (hcov i)
  obtain ⟨nwLayers, hnw_len, hnw_disj, hnw_perm⟩ :=
    exists_disjoint_arc_layers_of_notMem_zero a sep nonwrap h0_nw hcov_nw
  refine ⟨wrap.map (fun g ↦ [g]) ++ nwLayers, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_map]
    omega
  · intro L hL
    rcases List.mem_append.mp hL with hL | hL
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hL
      exact List.pairwise_singleton _ _
    · exact hnw_disj L hL
  · rw [List.flatten_append, ← List.flatMap_def, List.flatMap_singleton']
    exact (hnw_perm.append_left wrap).trans
      (perm_filter_append_filter_not gs fun g ↦ decide ((0 : Fin N) ∈ ringArc (a g) (sep g)))

end ArcScheduling

end QuantumCircuit
