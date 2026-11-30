/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Protocol.Teleportation.LongRangeGates

/-!
# Long-range gates at arbitrary separations and circular-arc scheduling

This file lifts the odd-separation restriction of
`QICLean/Circuit/Protocol/Teleportation/LongRangeGates.lean` and proves the circular-arc
layer-scheduling lemma used for overlapping stretches.

A *general long-range gate* (`QuantumCircuit.GeneralLongRangeGate`) is a two-site unitary `u` on
the sites `a` and `a + sep` of the ring of `N` sites, for any separation `1 ≤ sep < N` (odd or
even). For a list of gates on pairwise disjoint stretches `a, a + 1, …, a + sep`, each gate of even
separation is reduced to an odd-separation `QuantumCircuit.LongRangeGate` on `a + 1` and `a + sep`
by swapping the neighbouring pair `{a, a + 1}` before and after
`QuantumCircuit.LongRangeGate.rounds` (`QuantumCircuit.GeneralLongRangeGate.rounds`). The
resulting measurement circuit has depth at most `7`
(`QuantumCircuit.GeneralLongRangeGate.depth_rounds_le`), independent of the separations and of
the number of gates, and implements the product of the gates on vectors carrying `|0⟩` at the
interior sites `a + 1, …, a + sep - 1` of every gate
(`QuantumCircuit.GeneralLongRangeGate.isImplementationOn_rounds`).

A sequence of pairwise-disjoint-stretch layers composes sequentially
(`QuantumCircuit.GeneralLongRangeGate.layerRounds`) in depth at most `7` times the number of layers,
whenever no earlier layer's endpoints meet a later layer's interior — covering both nested
(tree-RG) stretches run outer-to-inner and endpoint-sharing stretches.

For arbitrary bounded-multiplicity families of arcs on the ring (`QuantumCircuit.ringArc`), where
every site belongs to at most `k` arcs, the circular-arc partitioning lemmas
`QuantumCircuit.exists_disjoint_arc_layers_of_notMem_zero` and
`QuantumCircuit.exists_disjoint_arc_layers` schedule the arcs into at most `k` (when no arc
contains `0`) or at most `2k` pairwise-disjoint layers. These scheduling lemmas are reused in
`QICLean/Circuit/Protocol/Teleportation/OverlappingLongRangeGates.lean` to implement arbitrarily
crossing and nested layers of long-range gates in constant depth with two ancillas per data site.

## Main definitions

* `QuantumCircuit.ringArc` — the arc `a, a + 1, …, a + sep` on the ring of `N` sites.
* `QuantumCircuit.GeneralLongRangeGate`, `QuantumCircuit.GeneralLongRangeGate.far`,
  `QuantumCircuit.GeneralLongRangeGate.span`, `QuantumCircuit.GeneralLongRangeGate.interior`,
  `QuantumCircuit.GeneralLongRangeGate.op`, `QuantumCircuit.GeneralLongRangeGate.oddGate`.
* `QuantumCircuit.GeneralLongRangeGate.swapOf`, `QuantumCircuit.GeneralLongRangeGate.swapPerm`,
  `QuantumCircuit.GeneralLongRangeGate.swapLayer`,
  `QuantumCircuit.GeneralLongRangeGate.swapCircuit`.
* `QuantumCircuit.GeneralLongRangeGate.rounds` — constant-depth (`≤ 7`) circuit for a layer of
  disjoint-stretch gates at arbitrary separations.
* `QuantumCircuit.GeneralLongRangeGate.layerRounds` — sequential composition of disjoint-stretch
  layers.

## Main results

* `QuantumCircuit.exists_disjoint_arc_layers_of_notMem_zero`,
  `QuantumCircuit.exists_disjoint_arc_layers` — partitioning bounded-multiplicity ring arcs into
  at most `k` (non-wrapping) or `2k` (general) pairwise-disjoint layers.
* `QuantumCircuit.GeneralLongRangeGate.depth_rounds_le`,
  `QuantumCircuit.GeneralLongRangeGate.forall_rounds`,
  `QuantumCircuit.GeneralLongRangeGate.isImplementationOn_rounds` — arbitrary-separation gates on
  pairwise disjoint stretches in depth at most `7`.
* `QuantumCircuit.GeneralLongRangeGate.depth_layerRounds_le`,
  `QuantumCircuit.GeneralLongRangeGate.forall_layerRounds`,
  `QuantumCircuit.GeneralLongRangeGate.isImplementationOn_layerRounds` — sequential composition of
  disjoint-stretch layers.

## References

* arXiv:2307.01696 (Malz, Styliaris, Wei, Cirac), eq. (16) and paragraph "Tree-RG circuit with
  measurements".
-/

open Matrix ManyBody

namespace QuantumCircuit

open Fin.NatCast

/-! ### Circular-arc layer scheduling -/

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

/-! ### General long-range gates (odd and even separations) -/

variable {d N : ℕ} [NeZero N]

/-- A *general long-range gate*: a two-site unitary `u` acting on the sites `a` and `a + sep` of
the ring of `N` sites, for any separation `1 ≤ sep < N` (odd or even).

Source: arXiv:2307.01696, paragraph "Tree-RG circuit with measurements" (isometries acting on
"a constant number of sites which, although spatially separated, can be teleported at
neighboring registers"). -/
structure GeneralLongRangeGate (d N : ℕ) [NeZero N] where
  /-- The first site of the gate. -/
  a : Fin N
  /-- The separation between the two sites, `1 ≤ sep < N`. -/
  sep : ℕ
  sep_pos : 1 ≤ sep
  sep_lt : sep < N
  /-- The two-site unitary, acting on the sites `a` and `a + sep`. -/
  u : Matrix (Config (Qudits (Fin 2) d)) (Config (Qudits (Fin 2) d)) ℂ
  u_mem_unitaryGroup : u ∈ unitaryGroup (Config (Qudits (Fin 2) d)) ℂ

namespace GeneralLongRangeGate

variable (g : GeneralLongRangeGate d N)

/-- The far site `a + sep` of the gate. -/
def far : Fin N := g.a + (g.sep : Fin N)

/-- The stretch `a, a + 1, …, a + sep` of the gate. -/
def span : Finset (Fin N) := ringArc g.a g.sep

/-- The `sep - 1` sites `a + 1, …, a + sep - 1` strictly between the two sites of the gate. -/
def interior : Finset (Fin N) :=
  (Finset.Icc 1 (g.sep - 1)).image fun j : ℕ ↦ g.a + (j : Fin N)

theorem mem_span {i : Fin N} : i ∈ g.span ↔ ∃ j ≤ g.sep, i = g.a + (j : Fin N) :=
  mem_ringArc

theorem mem_interior {i : Fin N} :
    i ∈ g.interior ↔ ∃ j, 1 ≤ j ∧ j ≤ g.sep - 1 ∧ i = g.a + (j : Fin N) := by
  simp only [interior, Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj.1, hj.2, h.symm⟩, fun ⟨j, h1, h2, h⟩ ↦ ⟨j, ⟨h1, h2⟩, h.symm⟩⟩

theorem a_ne_far : g.a ≠ g.far := by
  intro h
  refine add_natCast_ne g.a (j := 0) (k := g.sep) (by have := g.sep_lt; omega) g.sep_lt
    (by have := g.sep_pos; omega) ?_
  rw [Nat.cast_zero, add_zero]
  exact h

omit [NeZero N] in
private theorem map_embFinTwo {k k' : Fin N} (h : k ≠ k') :
    Finset.univ.map (Function.Embedding.embFinTwo h) = {k, k'} := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.exists_fin_two,
    Function.Embedding.embFinTwo_apply_zero, Function.Embedding.embFinTwo_apply_one,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The gate on the ring: `u` at the sites `a` and `a + sep`. -/
noncomputable def op : Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ :=
  placeAlong (Function.Embedding.embFinTwo g.a_ne_far) g.u

theorem op_mem_unitaryGroup : g.op ∈ unitaryGroup (Config (Qudits (Fin N) d)) ℂ :=
  placeAlong_mem_unitaryGroup _ g.u_mem_unitaryGroup

/-- The gate acts on its two sites `a` and `a + sep`. -/
theorem op_mem_supportedOperators :
    g.op ∈ supportedOperators (Qudits (Fin N) d) {g.a, g.far} := by
  rw [← map_embFinTwo g.a_ne_far]
  exact placeAlong_mem_supportedOperators _ _

theorem a_mem_span : g.a ∈ g.span :=
  start_mem_ringArc g.a g.sep

theorem far_mem_span : g.far ∈ g.span :=
  g.mem_span.mpr ⟨g.sep, le_rfl, rfl⟩

theorem cell_a_subset_span : (Geometry.ring N).cell g.a ⊆ g.span := by
  intro i hi
  rw [Geometry.ring_cell, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact g.a_mem_span
  · exact g.mem_span.mpr ⟨1, g.sep_pos, by simp⟩

/-- Reduction of an arbitrary-separation gate to an odd-separation `LongRangeGate`: unchanged when
`sep` is odd, and shifted to start at `a + 1` (with separation `sep - 1`) when `sep` is even. -/
def oddGate : LongRangeGate d N :=
  if h : g.sep % 2 = 1 then
    ⟨g.a, (g.sep - 1) / 2, by have := g.sep_lt; omega, g.u, g.u_mem_unitaryGroup⟩
  else
    ⟨g.a + 1, (g.sep - 2) / 2, by have := g.sep_pos; have := g.sep_lt; omega, g.u,
      g.u_mem_unitaryGroup⟩

theorem oddGate_span_subset : g.oddGate.span ⊆ g.span := by
  intro i hi
  rw [LongRangeGate.mem_span] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  rw [mem_span]
  by_cases h : g.sep % 2 = 1
  · simp only [oddGate, h, ↓reduceDIte] at hj ⊢
    exact ⟨j, by omega, rfl⟩
  · simp only [oddGate, h, ↓reduceDIte] at hj ⊢
    refine ⟨j + 1, by have := g.sep_pos; omega, ?_⟩
    simp only [Nat.cast_add, Nat.cast_one]
    abel

theorem oddGate_interior_subset : g.oddGate.interior ⊆ g.interior := by
  intro i hi
  rw [LongRangeGate.mem_interior] at hi
  obtain ⟨j, h1, h2, rfl⟩ := hi
  rw [mem_interior]
  by_cases h : g.sep % 2 = 1
  · simp only [oddGate, h, ↓reduceDIte] at h2 ⊢
    exact ⟨j, h1, by omega, rfl⟩
  · simp only [oddGate, h, ↓reduceDIte] at h2 ⊢
    refine ⟨j + 1, by omega, by have := g.sep_pos; omega, ?_⟩
    simp only [Nat.cast_add, Nat.cast_one]
    abel

/-- The neighbouring swap at the left end of the stretch: `(a, a + 1)` when `sep` is even, and
the identity when `sep` is odd. -/
def swapOf : Equiv.Perm (Fin N) :=
  if g.sep % 2 = 0 then Equiv.swap g.a (g.a + 1) else 1

theorem swapOf_mul_self : g.swapOf * g.swapOf = 1 := by
  unfold swapOf
  split_ifs
  · exact Equiv.swap_mul_self _ _
  · exact one_mul 1

theorem swapOf_apply_of_notMem_cell {i : Fin N} (hi : i ∉ (Geometry.ring N).cell g.a) :
    g.swapOf i = i := by
  rw [Geometry.ring_cell, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  unfold swapOf
  split_ifs
  · exact Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
  · rfl

theorem swapOf_apply_of_notMem_span {i : Fin N} (hi : i ∉ g.span) : g.swapOf i = i :=
  g.swapOf_apply_of_notMem_cell fun h ↦ hi (g.cell_a_subset_span h)

theorem sitePermOp_swapOf_mem_supportedOperators :
    sitePermOp (α := Fin d) g.swapOf ∈
      supportedOperators (Qudits (Fin N) d) ((Geometry.ring N).cell g.a) :=
  sitePermOp_mem_supportedOperators fun _ hv ↦ g.swapOf_apply_of_notMem_cell hv

theorem swapOf_oddGate_a : g.swapOf g.oddGate.a = g.a := by
  unfold swapOf oddGate
  by_cases h : g.sep % 2 = 1
  · simp [h]
  · simp [(by omega : g.sep % 2 = 0)]

theorem swapOf_oddGate_far : g.swapOf g.oddGate.far = g.far := by
  have hfar : g.oddGate.far = g.far := by
    unfold oddGate LongRangeGate.far far
    split_ifs with h
    · congr 1
      have : 2 * ((g.sep - 1) / 2) + 1 = g.sep := by omega
      rw [this]
    · have : 2 * ((g.sep - 2) / 2) + 1 = g.sep - 1 := by have := g.sep_pos; omega
      rw [this, add_assoc]
      congr 1
      rw [← Nat.cast_one, ← Nat.cast_add]
      congr 1
      have := g.sep_pos; omega
  rw [hfar]
  unfold swapOf
  split_ifs with he
  · have hsep2 : 2 ≤ g.sep := by have := g.sep_pos; omega
    have hne0 : g.far ≠ g.a := g.a_ne_far.symm
    have hne1 : g.far ≠ g.a + 1 := by
      intro h
      refine add_natCast_ne g.a (j := 1) (k := g.sep) (by have := g.sep_lt; omega) g.sep_lt
        (by omega) ?_
      rw [Nat.cast_one]
      exact h.symm
    exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
  · rfl

theorem swapOf_apply_of_mem_oddGate_interior {i : Fin N} (hi : i ∈ g.oddGate.interior) :
    g.swapOf i = i := by
  unfold swapOf
  split_ifs with he
  · have hodd : ¬ g.sep % 2 = 1 := by omega
    rw [LongRangeGate.mem_interior] at hi
    obtain ⟨j, h1, h2, rfl⟩ := hi
    simp only [oddGate, hodd, ↓reduceDIte] at h2 ⊢
    have hj : 2 ≤ j + 1 ∧ j + 1 < g.sep := by have := g.sep_pos; omega
    have hlt := g.sep_lt
    have heq : g.a + 1 + (j : Fin N) = g.a + ((j + 1 : ℕ) : Fin N) := by
      simp only [Nat.cast_add, Nat.cast_one]; abel
    rw [heq]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
    · intro h
      refine add_natCast_ne g.a (j := 0) (k := j + 1) (by omega) (by omega) (by omega) ?_
      rw [Nat.cast_zero, add_zero]
      exact h.symm
    · intro h
      refine add_natCast_ne g.a (j := 1) (k := j + 1) (by omega) (by omega) (by omega) ?_
      rw [Nat.cast_one]
      exact h.symm
  · rfl

/-! ### Layers of general long-range gates -/

variable {g}

section Layer

variable {gs : List (GeneralLongRangeGate d N)}
  (hgs : gs.Pairwise fun g g' ↦ Disjoint g.span g'.span)

/-- The product of the left-end swaps for a list of general long-range gates. -/
def swapPerm (gs : List (GeneralLongRangeGate d N)) : Equiv.Perm (Fin N) :=
  (gs.map swapOf).prod

include hgs in
theorem pairwise_disjoint_oddGate :
    (gs.map oddGate).Pairwise fun g g' ↦ Disjoint g.span g'.span :=
  List.pairwise_map.mpr (hgs.imp fun {g g'} h ↦ h.mono g.oddGate_span_subset g'.oddGate_span_subset)

include hgs in
theorem pairwise_disjoint_cell_a :
    gs.Pairwise fun g g' ↦
      Disjoint ((Geometry.ring N).cell g.a) ((Geometry.ring N).cell g'.a) :=
  hgs.imp fun {g g'} h ↦ h.mono g.cell_a_subset_span g'.cell_a_subset_span

theorem swapPerm_apply_of_notMem {i : Fin N} (hi : ∀ g ∈ gs, i ∉ g.span) :
    swapPerm gs i = i := by
  induction gs with
  | nil => rfl
  | cons g₀ gs ih =>
    change (g₀.swapOf * swapPerm gs) i = i
    rw [Equiv.Perm.mul_apply, ih fun g hg ↦ hi g (List.mem_cons_of_mem _ hg)]
    exact g₀.swapOf_apply_of_notMem_span (hi g₀ List.mem_cons_self)

include hgs in
theorem swapPerm_apply_of_mem {g : GeneralLongRangeGate d N} (hg : g ∈ gs) {i : Fin N}
    (hi : i ∈ g.span) : swapPerm gs i = g.swapOf i := by
  induction gs with
  | nil => simp at hg
  | cons g₀ gs ih =>
    rw [List.pairwise_cons] at hgs
    change (g₀.swapOf * swapPerm gs) i = g.swapOf i
    rw [Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hg with rfl | hg
    · have hfix : swapPerm gs i = i :=
        swapPerm_apply_of_notMem fun g' hg' ↦ Finset.disjoint_left.mp (hgs.1 g' hg') hi
      rw [hfix]
    · rw [ih hgs.2 hg]
      have hmem : g.swapOf i ∈ g.span :=
        Equiv.Perm.apply_mem_of_forall_notMem (S := (g.span : Set (Fin N)))
          (fun j hj ↦ g.swapOf_apply_of_notMem_span hj) hi
      exact g₀.swapOf_apply_of_notMem_span (Finset.disjoint_right.mp (hgs.1 g hg) hmem)

include hgs in
theorem swapPerm_mul_self : swapPerm gs * swapPerm gs = 1 := by
  refine Equiv.ext fun i ↦ ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hi : ∃ g ∈ gs, i ∈ g.span
  · obtain ⟨g, hg, hi⟩ := hi
    have hmem : g.swapOf i ∈ g.span :=
      Equiv.Perm.apply_mem_of_forall_notMem (S := (g.span : Set (Fin N)))
        (fun j hj ↦ g.swapOf_apply_of_notMem_span hj) hi
    rw [swapPerm_apply_of_mem hgs hg hi, swapPerm_apply_of_mem hgs hg hmem]
    have := Equiv.congr_fun g.swapOf_mul_self i
    simpa [Equiv.Perm.mul_apply] using this
  · push Not at hi
    rw [swapPerm_apply_of_notMem hi, swapPerm_apply_of_notMem hi]

include hgs in
theorem swapPerm_inv : (swapPerm gs)⁻¹ = swapPerm gs :=
  inv_eq_of_mul_eq_one_right (swapPerm_mul_self hgs)

/-- The single-layer swap reducing all even-separation gates of a disjoint-stretch layer to
odd-separation gates. -/
noncomputable def swapLayer :
    Layer (Geometry.ring N) KrausGate (Qudits (Fin N) d) (Qudits (Fin N) d) :=
  Layer.ofList gs GeneralLongRangeGate.a (fun g ↦ sitePermOp (α := Fin d) g.swapOf)
    (pairwise_disjoint_cell_a hgs) fun g _ ↦ g.sitePermOp_swapOf_mem_supportedOperators

theorem kraus_swapLayer (i : (swapLayer (d := d) hgs).Index) :
    (swapLayer hgs).kraus KrausGate.ev i = sitePermOp (α := Fin d) (swapPerm gs) := by
  refine (Layer.kraus_ofList _ _ _ _
    (fun g _ ↦ by rw [Geometry.ring_cell]; exact Finset.insert_nonempty _ _) _ i).trans ?_
  rw [show (gs.map fun g ↦ sitePermOp (α := Fin d) g.swapOf) =
      (gs.map swapOf).map (sitePermOp (α := Fin d)) by rw [List.map_map]; rfl,
    list_prod_map_sitePermOp, swapPerm]

theorem forall_isUnitary_swapLayer [NeZero d] :
    (swapLayer (d := d) hgs).Forall KrausGate.ev KrausFamily.IsUnitary :=
  Layer.forall_isUnitary_ofList _ _ _ _ _ fun g _ ↦ sitePermOp_mem_unitary g.swapOf

/-- The depth-at-most-`1` unitary circuit implementing the left-end swaps of a layer. -/
noncomputable def swapCircuit [NeZero d] :
    UnitaryCircuit (Geometry.ring N) (Qudits (Fin N) d) :=
  UnitaryCircuit.ofLayer (swapLayer hgs) (forall_isUnitary_swapLayer hgs)

theorem op_swapCircuit [NeZero d] :
    (swapCircuit (d := d) hgs).op = sitePermOp (α := Fin d) (swapPerm gs) := by
  obtain ⟨i⟩ := (Layer.nonempty_unique_index_of_forall_isUnitary
    (forall_isUnitary_swapLayer (d := d) hgs)).map fun u ↦ u.default
  rw [swapCircuit, UnitaryCircuit.op_ofLayer _ _ i, kraus_swapLayer]

theorem depth_swapCircuit_le [NeZero d] : (swapCircuit (d := d) hgs).depth ≤ 1 := by
  rw [swapCircuit, UnitaryCircuit.depth_ofLayer]
  exact Layer.depth_le_one _

/-- **Constant-depth measurement circuit for arbitrary-separation long-range gates.** Swaps the
left end of every even-separation gate, runs the odd-separation teleportation rounds, and swaps
back. Total depth is at most `7`.

Source: arXiv:2307.01696, paragraph "Tree-RG circuit with measurements". -/
noncomputable def rounds [NeZero d] :
    Circuit (Geometry.ring N) KrausGate (Qudits (Fin N) d) (Qudits (Fin N) d) :=
  (swapCircuit hgs).toCircuit.comp
    ((LongRangeGate.rounds (pairwise_disjoint_oddGate hgs)).comp (swapCircuit hgs).toCircuit)

/-- The measurement circuit for a layer of arbitrary-separation gates has depth at most `7`. -/
theorem depth_rounds_le [NeZero d] : (rounds (d := d) hgs).depth ≤ 7 := by
  refine (Circuit.depth_comp _ _).trans ?_
  have h1 : (swapCircuit (d := d) hgs).toCircuit.depth ≤ 1 := depth_swapCircuit_le hgs
  have h2 : ((LongRangeGate.rounds (pairwise_disjoint_oddGate hgs)).comp
      (swapCircuit (d := d) hgs).toCircuit).depth ≤ 6 := by
    refine (Circuit.depth_comp _ _).trans ?_
    have hr := LongRangeGate.depth_rounds_le (d := d) (pairwise_disjoint_oddGate hgs)
    omega
  omega

/-- The circuit `rounds` is a measurement circuit. -/
theorem forall_rounds [NeZero d] :
    (rounds (d := d) hgs).Forall KrausGate.ev KrausFamily.IsUnitaryOrMeasurement :=
  ((swapCircuit hgs).forall_isUnitary.mono fun _ hK ↦ Or.inl hK).comp _
    ((LongRangeGate.forall_rounds _).comp _
      ((swapCircuit hgs).forall_isUnitary.mono fun _ hK ↦ Or.inl hK))

include hgs in
/-- Conjugating the odd-separation gate product by the left-end swaps recovers the product of the
arbitrary-separation gates. -/
theorem sitePermOp_swapPerm_mul_oddGates_mul :
    sitePermOp (α := Fin d) (swapPerm gs) * ((gs.map oddGate).map LongRangeGate.op).prod *
      sitePermOp (α := Fin d) (swapPerm gs) = (gs.map op).prod := by
  set σ := swapPerm gs
  have hmul : sitePermOp (α := Fin d) σ * sitePermOp σ = 1 := by
    rw [sitePermOp_mul, swapPerm_mul_self hgs, sitePermOp_one]
  rw [List.mul_prod_mul_of_mul_eq_one hmul hmul, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun g hg ↦ ?_)
  have hconj : sitePermOp (α := Fin d) σ = (sitePermOp σ)ᴴ := by
    rw [conjTranspose_sitePermOp, swapPerm_inv hgs]
  simp only [Function.comp_apply, LongRangeGate.op]
  conv_lhs => rhs; rw [hconj]
  rw [sitePermOp_mul_placeAlong_mul_conjTranspose, op]
  have hσ : ∀ t, ((Function.Embedding.embFinTwo g.oddGate.a_ne_far).trans (Equiv.toEmbedding σ)) t =
      Function.Embedding.embFinTwo g.a_ne_far t := by
    intro t
    fin_cases t
    · change σ g.oddGate.a = g.a
      have ha : g.oddGate.a ∈ g.span :=
        g.oddGate_span_subset (g.oddGate.mem_span.mpr ⟨0, by omega, by simp⟩)
      rw [swapPerm_apply_of_mem hgs hg ha, g.swapOf_oddGate_a]
    · change σ g.oddGate.far = g.far
      have hf : g.oddGate.far ∈ g.span := g.oddGate_span_subset g.oddGate.far_mem_span
      rw [swapPerm_apply_of_mem hgs hg hf, g.swapOf_oddGate_far]
  have hu : g.oddGate.u = g.u := by unfold oddGate; split_ifs <;> rfl
  rw [Function.Embedding.ext hσ, hu]

/-- **A layer of arbitrary-separation long-range gates in depth at most `7`.** For two-site gates at
arbitrary separations `1 ≤ sep < N` (odd or even) on pairwise disjoint stretches, `rounds`
implements `(gs.map op).prod` on vectors carrying `|0⟩` on every gate's interior, without
postselection.

Source: arXiv:2307.01696, paragraph "Tree-RG circuit with measurements". -/
theorem isImplementationOn_rounds [NeZero d] :
    (rounds (d := d) hgs).IsImplementationOn KrausGate.ev
      {v | ∀ g ∈ gs, IsZeroOn g.interior v} (gs.map op).prod := by
  have hswap1 := (swapCircuit (d := d) hgs).isImplementationOn
    {v | ∀ g ∈ gs, IsZeroOn g.interior v}
  have hmid := LongRangeGate.isImplementationOn_rounds (d := d) (pairwise_disjoint_oddGate hgs)
  have hswap2 := (swapCircuit (d := d) hgs).isImplementationOn Set.univ
  rw [op_swapCircuit] at hswap1 hswap2
  have hstep2 := hmid.comp hswap2 (fun _ _ ↦ Set.mem_univ _)
  have hzero : ∀ v ∈ {v | ∀ g ∈ gs, IsZeroOn g.interior v},
      sitePermOp (α := Fin d) (swapPerm gs) *ᵥ v ∈
        {w | ∀ g' ∈ gs.map oddGate, IsZeroOn g'.interior w} := by
    intro v hv g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    refine (hv g hg).sitePermOp_mulVec_of_mapsTo fun x hx hmem ↦ hx ?_
    have hfix : swapPerm gs (swapPerm gs x) = swapPerm gs x := by
      have hspan : swapPerm gs x ∈ g.span :=
        g.oddGate_span_subset (g.oddGate.interior_subset_span hmem)
      rw [swapPerm_apply_of_mem hgs hg hspan]
      exact g.swapOf_apply_of_mem_oddGate_interior hmem
    have hx_eq : x = swapPerm gs x := by
      have hsq := Equiv.congr_fun (swapPerm_mul_self hgs) x
      simpa [Equiv.Perm.mul_apply] using hsq.symm.trans hfix
    rw [hx_eq]
    exact g.oddGate_interior_subset hmem
  have hcomp := hswap1.comp hstep2 hzero
  rw [sitePermOp_swapPerm_mul_oddGates_mul hgs] at hcomp
  exact hcomp

end Layer

/-! ### Sequential composition of disjoint-stretch layers -/

section SequentialLayers

variable [NeZero d]

/-- Sequential composition of pairwise-disjoint-stretch layers, executing the tail before the head
so that the implemented operator is `(layers.flatten.map op).prod`. -/
noncomputable def layerRounds :
    (layers : List (List (GeneralLongRangeGate d N))) →
    (∀ L ∈ layers, L.Pairwise fun g g' ↦ Disjoint g.span g'.span) →
    Circuit (Geometry.ring N) KrausGate (Qudits (Fin N) d) (Qudits (Fin N) d)
  | [], _ => Circuit.done _
  | L :: rest, hl =>
      (layerRounds rest fun L' hL' ↦ hl L' (List.mem_cons_of_mem _ hL')).comp
        (rounds (hl L List.mem_cons_self))

/-- The sequential composition of `m` layers has depth at most `7m`. -/
theorem depth_layerRounds_le (layers : List (List (GeneralLongRangeGate d N)))
    (hl : ∀ L ∈ layers, L.Pairwise fun g g' ↦ Disjoint g.span g'.span) :
    (layerRounds (d := d) layers hl).depth ≤ 7 * layers.length := by
  induction layers with
  | nil => exact Nat.zero_le _
  | cons L rest ih =>
    refine (Circuit.depth_comp _ _).trans ?_
    have h1 := ih fun L' hL' ↦ hl L' (List.mem_cons_of_mem _ hL')
    have h2 := depth_rounds_le (d := d) (hl L List.mem_cons_self)
    rw [List.length_cons]
    omega

/-- The sequential composition of layers is a measurement circuit. -/
theorem forall_layerRounds (layers : List (List (GeneralLongRangeGate d N)))
    (hl : ∀ L ∈ layers, L.Pairwise fun g g' ↦ Disjoint g.span g'.span) :
    (layerRounds (d := d) layers hl).Forall KrausGate.ev KrausFamily.IsUnitaryOrMeasurement := by
  induction layers with
  | nil => trivial
  | cons L rest ih =>
    exact (ih fun L' hL' ↦ hl L' (List.mem_cons_of_mem _ hL')).comp _ (forall_rounds _)

/-- **Sequential layers of arbitrary-separation long-range gates.** Whenever no earlier layer's
endpoints meet a later layer's interior (in `L :: rest`, `rest` runs before `L`), `layerRounds`
implements `(layers.flatten.map op).prod` on vectors carrying `|0⟩` on every gate's interior.

This covers both nested (tree-RG) stretches run outer-to-inner and stretches that overlap only at
shared endpoints. -/
theorem isImplementationOn_layerRounds (layers : List (List (GeneralLongRangeGate d N)))
    (hl : ∀ L ∈ layers, L.Pairwise fun g g' ↦ Disjoint g.span g'.span)
    (hdisj : layers.Pairwise fun L L' ↦
      ∀ g ∈ L, ∀ g' ∈ L', Disjoint ({g'.a, g'.far} : Finset (Fin N)) g.interior) :
    (layerRounds (d := d) layers hl).IsImplementationOn KrausGate.ev
      {v | ∀ g ∈ layers.flatten, IsZeroOn g.interior v} (layers.flatten.map op).prod := by
  induction layers with
  | nil =>
    simpa [layerRounds] using Circuit.isImplementationOn_done (Γ := Geometry.ring N)
      (G := KrausGate) (ev := KrausGate.ev) (X := Qudits (Fin N) d)
      {v | ∀ g ∈ ([] : List (GeneralLongRangeGate d N)), IsZeroOn g.interior v}
  | cons L rest ih =>
    rw [List.pairwise_cons] at hdisj
    have hrest := ih (fun L' hL' ↦ hl L' (List.mem_cons_of_mem _ hL')) hdisj.2
    have hL := isImplementationOn_rounds (d := d) (hl L List.mem_cons_self)
    have hmono : (layerRounds (d := d) rest _).IsImplementationOn KrausGate.ev
        {v | ∀ g ∈ (L :: rest).flatten, IsZeroOn g.interior v} (rest.flatten.map op).prod :=
      hrest.mono fun v hv g hg ↦ hv g (List.mem_flatten.mpr
        (let ⟨L', hL', hg'⟩ := List.mem_flatten.mp hg; ⟨L', List.mem_cons_of_mem _ hL', hg'⟩))
    have hpres : ∀ v ∈ {v | ∀ g ∈ (L :: rest).flatten, IsZeroOn g.interior v},
        (rest.flatten.map op).prod *ᵥ v ∈ {w | ∀ g ∈ L, IsZeroOn g.interior w} := by
      intro v hv g hg
      have hvg : IsZeroOn g.interior v :=
        hv g (List.mem_flatten.mpr ⟨L, List.mem_cons_self, hg⟩)
      refine hvg.mulVec_of_mem_supportedOperators disjoint_compl_right
        (list_prod_mem fun A hA ↦ ?_)
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hA
      obtain ⟨L', hL', hg'L'⟩ := List.mem_flatten.mp hg'
      refine supportedOperators_mono ?_ g'.op_mem_supportedOperators
      exact Finset.subset_compl_iff_disjoint_right.mpr (hdisj.1 L' hL' g hg g' hg'L')
    have hcomp := hmono.comp hL hpres
    simpa [layerRounds, List.flatten_cons, List.map_append, List.prod_append] using hcomp

end SequentialLayers

end GeneralLongRangeGate

end QuantumCircuit
