/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Complex.Exponential
public import QICLean.Init.EmptyIndex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Connected vertex sets of a graph of bounded degree

At most `Δ ^ (2 (n - 1))` connected vertex sets of size `n` contain a given vertex of a graph of
degree at most `Δ`: every such set is the vertex set of a closed walk of length `2 (n - 1)`
from the vertex, built by adding one vertex at a time through a detour out and back along an
edge. This is the count of lattice animals (Klarner, Canad. J. Math. 19 (1967) 851) used by
the cluster expansion of Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1227–1254,
eq. `perc2`, in the form `N x ^ n` with `x = max 1 (Δ ^ 2)`.

Moved from TNLean, `TNLean/Lattice/ConnectedSetCount.lean` at commit `e113e005`, by way of
`QICLean/ManyBody/Dynamics/GraphGrowth.lean`; the statements involve no sites and now sit in
the namespace `SimpleGraph`.

## Main results

* `SimpleGraph.card_connected_induce_mem_le` — the connected sets of size `n` through a vertex.
* `SimpleGraph.card_connected_induce_mem_le_exp` — the same with the bound `(e Δ) ^ n`, by the
  probability that the set is the open cluster of the vertex in site percolation.
* `SimpleGraph.card_connected_induce_le_exponential` — all connected sets of size `n`.
* `SimpleGraph.connected_induce_insert`, `SimpleGraph.exists_connected_induce_erase` — a connected
  set through a vertex is built, and taken apart, one vertex at a time.
* `SimpleGraph.exists_coloring_list_of_forall_degree_le`,
  `SimpleGraph.colorable_succ_of_forall_degree_le`: greedy colouring of a graph of bounded degree.
-/

@[expose] public section

namespace SimpleGraph

section ComponentDistance

variable {V : Type*} {G : SimpleGraph V}

/-- The graph induced on a connected component has the ambient extended distance. -/
theorem ConnectedComponent.edist_eq (C : G.ConnectedComponent) (u v : C) :
    C.toSimpleGraph.edist u v = G.edist u.val v.val := by
  classical
  apply le_antisymm ?_ (C.toSimpleGraph_hom.edist_le u v)
  rw [edist_eq_sInf (G := G)]
  refine le_sInf ?_
  rintro _ ⟨p, rfl⟩
  have hSupp : ∀ x ∈ p.support, x ∈ C.supp := fun x hx ↦
    (C.mem_supp_iff x).mpr
      ((ConnectedComponent.sound (p.takeUntil x hx).reachable).symm.trans u.property)
  have hlen : (p.induce C.supp hSupp).length = p.length := by
    exact (Walk.length_map (Embedding.induce C.supp).toHom
      (p.induce C.supp hSupp)).symm.trans
        (congrArg (fun w : G.Walk u.val v.val ↦ w.length) (p.map_induce hSupp))
  exact (p.induce C.supp hSupp).edist_le.trans_eq
    (congrArg (fun n : ℕ ↦ (n : ℕ∞)) hlen)

end ComponentDistance

section ConnectedSetCount

open Finset

variable {V : Type*}

/-- Inserting a detour `w → u → w` at a vertex `w` of a closed walk lengthens it by
two and adds exactly the vertex `u` to its vertex set. -/
theorem exists_detour_walk (G : SimpleGraph V) {v w u : V} (p : G.Walk v v)
    (hw : w ∈ p.support) (hwu : G.Adj w u) :
    ∃ q : G.Walk v v, q.length = p.length + 2 ∧
      ∀ x, x ∈ q.support ↔ x ∈ p.support ∨ x = u := by
  classical
  refine ⟨(p.takeUntil w hw).append (.cons hwu (.cons hwu.symm (p.dropUntil w hw))), ?_, ?_⟩
  · have h := congrArg Walk.length (p.take_spec hw)
    rw [Walk.length_append] at h
    simp only [Walk.length_append, Walk.length_cons]
    omega
  · intro x
    conv_rhs => rw [← p.take_spec hw]
    simp only [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
    have := (p.dropUntil w hw).start_mem_support
    grind

/-- A finite vertex set `S` containing `v` that induces a connected subgraph is the
vertex set of a closed walk from `v` of length exactly `2 (|S| - 1)`. -/
theorem exists_closedWalk_support_toFinset_eq [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} {v : V} (hv : v ∈ S) (hS : (G.induce (S : Set V)).Connected) :
    ∃ p : G.Walk v v, p.length = 2 * (#S - 1) ∧ p.support.toFinset = S := by
  suffices h : ∀ k, 1 ≤ k → k ≤ #S → ∃ T ⊆ S, #T = k ∧
      ∃ p : G.Walk v v, p.length = 2 * (k - 1) ∧ p.support.toFinset = T by
    obtain ⟨T, hTS, hT, p, hp, hpT⟩ := h #S (card_pos.2 ⟨v, hv⟩) le_rfl
    exact ⟨p, hp, hpT.trans (eq_of_subset_of_card_le hTS hT.ge)⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => ⟨{v}, by simpa using hv, by simp, .nil, by simp, by simp⟩
  | succ k hk ih =>
    intro hkS
    obtain ⟨T, hTS, hT, p, hp, hpT⟩ := ih (by omega)
    obtain ⟨b, hbS, hbT⟩ : ∃ b ∈ S, b ∉ T := not_subset.1 fun h =>
      by have := card_le_card h; omega
    obtain ⟨W⟩ := hS.preconnected (⟨v, by simpa using hv⟩ : (S : Set V))
      ⟨b, by simp [hbS]⟩
    obtain ⟨d, -, hdT, hdT'⟩ := W.exists_boundary_dart {x | x.val ∈ T}
      (by simp [← hpT]) (by simpa using hbT)
    have hadj : G.Adj d.fst.val d.snd.val := d.adj
    obtain ⟨q, hq, hqsupp⟩ := exists_detour_walk G p (by simpa [← hpT] using hdT) hadj
    refine ⟨insert d.snd.val T, insert_subset (by simp) hTS,
      by rw [card_insert_of_notMem hdT', hT], q, by rw [hq, hp]; omega, ?_⟩
    ext x
    simp [hqsupp, ← hpT, or_comm]

/-- A connected vertex set stays connected when a neighbour of one of its vertices is added. -/
theorem connected_induce_insert (G : SimpleGraph V) {S : Set V} {x b : V}
    (hS : (G.induce S).Connected) (hx : x ∈ S) (h : G.Adj x b) :
    (G.induce (insert b S)).Connected := by
  have h1 := G.induce_union_connected hS.preconnected
    (G.induce_pair_connected_of_adj h).preconnected ⟨x, hx, by simp⟩
  have h2 : insert b S = S ∪ {x, b} := by
    ext y
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨by tauto, by rintro (h | rfl | h) <;> tauto⟩
  rwa [h2]

/-- A connected finite vertex set with at least two vertices contains, for each of its vertices
`v`, a vertex `b ≠ v` whose removal leaves a connected set with a neighbour of `b`. -/
theorem exists_connected_induce_erase [DecidableEq V] (G : SimpleGraph V) {S : Finset V} {v : V}
    (hv : v ∈ S) (hS : (G.induce (S : Set V)).Connected) (h2 : 2 ≤ #S) :
    ∃ b ∈ S, b ≠ v ∧ (G.induce (S.erase b : Set V)).Connected ∧
      ∃ x ∈ S.erase b, G.Adj x b := by
  have hgrow : ∀ T ⊆ S, v ∈ T → #T < #S → ∃ x ∈ T, ∃ b ∈ S, b ∉ T ∧ G.Adj x b := by
    intro T hTS hvT hT
    obtain ⟨b, hbS, hbT⟩ : ∃ b ∈ S, b ∉ T := not_subset.1 fun h ↦
      by have := card_le_card h; omega
    obtain ⟨W⟩ := hS.preconnected (⟨v, by simpa using hv⟩ : (S : Set V)) ⟨b, by simp [hbS]⟩
    obtain ⟨d, -, hdT, hdT'⟩ := W.exists_boundary_dart {x | x.val ∈ T}
      (by simpa using hvT) (by simpa using hbT)
    exact ⟨_, hdT, _, by simp, hdT', d.adj⟩
  have key : ∀ k, 1 ≤ k → k ≤ #S →
      ∃ T ⊆ S, v ∈ T ∧ #T = k ∧ (G.induce (T : Set V)).Connected := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      exact fun _ ↦ ⟨{v}, by simpa using hv, by simp, by simp, by
        rw [coe_singleton]; exact connected_iff_exists_forall_reachable _ |>.mpr
          ⟨⟨v, rfl⟩, fun ⟨w, hw⟩ ↦ by cases Set.mem_singleton_iff.mp hw; exact .refl _⟩⟩
    | succ k hk ih =>
      intro hkS
      obtain ⟨T, hTS, hvT, hT, hc⟩ := ih (by omega)
      obtain ⟨x, hx, b, hbS, hbT, hadj⟩ := hgrow T hTS hvT (by omega)
      refine ⟨insert b T, insert_subset hbS hTS, mem_insert_of_mem hvT,
        by rw [card_insert_of_notMem hbT, hT], ?_⟩
      rw [coe_insert]
      exact G.connected_induce_insert hc hx hadj
  obtain ⟨T, hTS, hvT, hT, hc⟩ := key (#S - 1) (by omega) (by omega)
  obtain ⟨x, hx, b, hbS, hbT, hadj⟩ := hgrow T hTS hvT (by omega)
  have hTb : T = S.erase b := eq_of_subset_of_card_le
    (fun y hy ↦ mem_erase.mpr ⟨fun h ↦ hbT (h ▸ hy), hTS hy⟩) (by rw [card_erase_of_mem hbS]; omega)
  subst hTb
  exact ⟨b, hbS, fun h ↦ hbT (h ▸ hvT), hc, x, hx, hadj⟩

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a graph of maximum degree at most `Δ`, there are at most `Δ ^ L` walks of length
`L` between two given vertices. -/
theorem card_finsetWalkLength_le_pow {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (L : ℕ)
    (u x : V) : #(G.finsetWalkLength L u x) ≤ Δ ^ L := by
  induction L generalizing u with
  | zero =>
    rw [finsetWalkLength]
    split_ifs with h
    · subst h; simp
    · simp
  | succ L ih =>
    rw [finsetWalkLength]
    refine card_biUnion_le.trans ?_
    calc ∑ w : G.neighborSet u, #((G.finsetWalkLength L w x).map _)
        ≤ ∑ _w : G.neighborSet u, Δ ^ L :=
          Finset.sum_le_sum fun w _ => by rw [card_map]; exact ih w
      _ ≤ Δ ^ (L + 1) := by
        rw [sum_const, card_univ, card_neighborSet_eq_degree, smul_eq_mul, pow_succ,
          mul_comm]
        exact Nat.mul_le_mul_left _ (hΔ u)

/-- **Connected sets through a vertex** (Hastings, arXiv:cond-mat/0508554v3, lines
1227–1254, after Klarner 1967). In a finite graph of maximum degree at most `Δ`, at
most `Δ ^ (2 (n - 1))` vertex sets of size `n` that contain `v` induce a connected
subgraph. -/
theorem card_connected_induce_mem_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (v : V) (n : ℕ) :
    #{S : Finset V | v ∈ S ∧ #S = n ∧ (G.induce (S : Set V)).Connected} ≤
      Δ ^ (2 * (n - 1)) := by
  have key : ∀ S ∈ ({S : Finset V | v ∈ S ∧ #S = n ∧ (G.induce (S : Set V)).Connected} :
      Finset (Finset V)), ∃ p : G.Walk v v,
        p.length = 2 * (n - 1) ∧ p.support.toFinset = S := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    obtain ⟨hv, rfl, hc⟩ := hS
    exact exists_closedWalk_support_toFinset_eq G hv hc
  choose! f hf using key
  calc _ ≤ #(G.finsetWalkLength (2 * (n - 1)) v v) := by
        refine card_le_card_of_injOn f (fun S hS => ?_) (fun S hS T hT h => ?_)
        · simpa [mem_finsetWalkLength_iff] using (hf S hS).1
        · rw [← (hf S hS).2, h, (hf T hT).2]
    _ ≤ _ := card_finsetWalkLength_le_pow G hΔ _ v v

/-- **Connected sets of a given size** (Hastings, arXiv:cond-mat/0508554v3, lines
1227–1254, after Klarner 1967). In a graph on `N` vertices of maximum degree at most
`Δ`, at most `N Δ ^ (2 (n - 1))` vertex sets of size `n` induce a connected subgraph. -/
theorem card_connected_induce_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (n : ℕ) :
    #{S : Finset V | #S = n ∧ (G.induce (S : Set V)).Connected} ≤
      Fintype.card V * Δ ^ (2 * (n - 1)) := by
  calc _ ≤ #(univ.biUnion fun v : V =>
        ({S : Finset V | v ∈ S ∧ #S = n ∧ (G.induce (S : Set V)).Connected} :
          Finset (Finset V))) := by
        refine card_le_card fun S hS => ?_
        simp only [mem_filter, mem_univ, true_and] at hS
        obtain ⟨⟨v, hv⟩⟩ := hS.2.nonempty
        simp only [mem_biUnion, mem_univ, mem_filter, true_and]
        exact ⟨v, by simpa using hv, hS.1, hS.2⟩
    _ ≤ ∑ v : V, #({S : Finset V | v ∈ S ∧ #S = n ∧ (G.induce (S : Set V)).Connected} :
          Finset (Finset V)) := card_biUnion_le
    _ ≤ ∑ _v : V, Δ ^ (2 * (n - 1)) := Finset.sum_le_sum fun v _ =>
        card_connected_induce_mem_le G hΔ v n
    _ = _ := by simp

/-- The exponential cluster count used in Hastings, arXiv:cond-mat/0508554v3,
lines 1227–1254. The constant `max 1 (Δ ^ 2)` also covers edgeless graphs,
whose connected singleton sets must still be counted. -/
theorem card_connected_induce_le_exponential {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (n : ℕ) :
    #{S : Finset V | #S = n ∧ (G.induce (S : Set V)).Connected} ≤
      Fintype.card V * (max 1 (Δ ^ 2)) ^ n := by
  refine (card_connected_induce_le G hΔ n).trans (Nat.mul_le_mul_left _ ?_)
  rw [pow_mul]
  exact (pow_le_pow_left (le_max_right 1 (Δ ^ 2)) (n - 1)).trans
    (pow_le_pow_right (le_max_left 1 (Δ ^ 2)) (Nat.sub_le n 1))

/-! ### Counting by site percolation -/

/-- The vertices outside `S` that have a neighbour in `S`. -/
private def outerBoundary (S : Finset V) : Finset V := {u | u ∉ S ∧ ∃ w ∈ S, G.Adj w u}

/-- If two connected sets contain `v`, and an open set `ω` contains the second and avoids the outer
boundary of the first, then the second is part of the first. -/
private theorem subset_of_disjoint_outerBoundary {S T ω : Finset V} {v : V} (hvS : v ∈ S)
    (hvT : v ∈ T) (hT : (G.induce (T : Set V)).Connected) (hTω : T ⊆ ω)
    (hS : Disjoint (outerBoundary G S) ω) : T ⊆ S := by
  intro b hb
  by_contra hbS
  obtain ⟨W⟩ := hT.preconnected (⟨v, by simpa using hvT⟩ : (T : Set V)) ⟨b, by simpa using hb⟩
  obtain ⟨d, -, hdS, hdS'⟩ := W.exists_boundary_dart {x | x.val ∈ S} (by simpa using hvS)
    (by simpa using hbS)
  have hadj : G.Adj d.fst.val d.snd.val := d.adj
  exact Finset.disjoint_left.mp hS (mem_filter.mpr ⟨mem_univ _, hdS', d.fst.val, hdS, hadj⟩)
    (hTω (by simp))

/-- The probability that `S` is open and its outer boundary is closed. -/
private theorem sum_weight_eq (p : ℝ) (S : Finset V) :
    ∑ ω with S ⊆ ω ∧ Disjoint (outerBoundary G S) ω, p ^ #ω * (1 - p) ^ (Fintype.card V - #ω) =
      p ^ #S * (1 - p) ^ #(outerBoundary G S) := by
  set B := outerBoundary G S
  have hSB : Disjoint S B := Finset.disjoint_right.mpr fun u hu ↦ (mem_filter.mp hu).2.1
  have hcard : #S + #B + #(S ∪ B)ᶜ = Fintype.card V := by
    rw [← card_union_of_disjoint hSB, card_add_card_compl]
  calc _ = ∑ η ∈ (S ∪ B)ᶜ.powerset,
        p ^ #S * (1 - p) ^ #B * (p ^ #η * (1 - p) ^ (#(S ∪ B)ᶜ - #η)) := by
        refine Finset.sum_nbij' (fun ω ↦ ω \ S) (fun η ↦ S ∪ η) ?_ ?_ ?_ ?_ ?_
        · intro ω hω
          obtain ⟨-, hSω, hBω⟩ := mem_filter.mp hω
          rw [mem_powerset]
          intro u hu
          rw [mem_sdiff] at hu
          rw [mem_compl, mem_union, not_or]
          exact ⟨hu.2, Finset.disjoint_right.mp hBω hu.1⟩
        · intro η hη
          rw [mem_powerset] at hη
          refine mem_filter.mpr ⟨mem_univ _, subset_union_left, ?_⟩
          refine Finset.disjoint_union_right.mpr ⟨hSB.symm, Finset.disjoint_right.mpr fun u hu ↦ ?_⟩
          exact fun h ↦ mem_compl.mp (hη hu) (mem_union_right _ h)
        · intro ω hω
          exact union_sdiff_of_subset (mem_filter.mp hω).2.1
        · intro η hη
          rw [mem_powerset] at hη
          exact union_sdiff_cancel_left (Finset.disjoint_right.mpr fun u hu h ↦
            mem_compl.mp (hη hu) (mem_union_left _ h))
        · intro ω hω
          obtain ⟨-, hSω, hBω⟩ := mem_filter.mp hω
          have h1 : #(ω \ S) + #S = #ω := card_sdiff_add_card_eq_card hSω
          have h2 : #(ω \ S) ≤ #(S ∪ B)ᶜ := card_le_card fun u hu ↦ by
            rw [mem_sdiff] at hu
            rw [mem_compl, mem_union, not_or]
            exact ⟨hu.2, Finset.disjoint_right.mp hBω hu.1⟩
          rw [show Fintype.card V - #ω = #B + (#(S ∪ B)ᶜ - #(ω \ S)) by omega, ← h1]
          ring
    _ = _ := by
        rw [← mul_sum, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, mul_one]

/-- **The percolation bound.** Open every vertex independently with probability `p`. The events that
the connected set `S` is the open cluster of `v` are disjoint, so their probabilities
`p^{|S|} (1 - p)^{|∂S|}` have sum at most one. -/
private theorem sum_connected_weight_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : V)
    {F : Finset (Finset V)} (hF : ∀ S ∈ F, v ∈ S ∧ (G.induce (S : Set V)).Connected) :
    ∑ S ∈ F, p ^ #S * (1 - p) ^ #(outerBoundary G S) ≤ 1 := by
  have hdisj : (F : Set (Finset V)).PairwiseDisjoint fun S ↦
      ({ω | S ⊆ ω ∧ Disjoint (outerBoundary G S) ω} : Finset (Finset V)) := by
    intro S hS T hT hne
    refine Finset.disjoint_left.mpr fun ω hω hω' ↦ hne ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hω
    obtain ⟨-, h3, h4⟩ := mem_filter.mp hω'
    exact (subset_of_disjoint_outerBoundary G (hF T hT).1 (hF S hS).1 (hF S hS).2 h1 h4).antisymm
      (subset_of_disjoint_outerBoundary G (hF S hS).1 (hF T hT).1 (hF T hT).2 h3 h2)
  calc _ = ∑ ω ∈ F.biUnion fun S ↦
        ({ω | S ⊆ ω ∧ Disjoint (outerBoundary G S) ω} : Finset (Finset V)),
        p ^ #ω * (1 - p) ^ (Fintype.card V - #ω) := by
        rw [sum_biUnion hdisj]
        exact sum_congr rfl fun S _ ↦ (sum_weight_eq G p S).symm
    _ ≤ ∑ ω ∈ (univ : Finset V).powerset, p ^ #ω * (1 - p) ^ (#(univ : Finset V) - #ω) := by
        rw [powerset_univ, card_univ]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ ↦
          mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
    _ = 1 := by rw [sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

/-- A connected set with at least two vertices has at most `(Δ - 1) |S|` outer neighbours, because
each of its vertices has a neighbour in the set. -/
private theorem card_outerBoundary_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) (h2 : 2 ≤ #S) :
    #(outerBoundary G S) ≤ (Δ - 1) * #S := by
  have hsub : outerBoundary G S ⊆ S.biUnion fun w ↦ G.neighborFinset w \ S := by
    intro u hu
    obtain ⟨-, huS, w, hw, hwu⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨w, hw, mem_sdiff.mpr ⟨(G.mem_neighborFinset w u).mpr hwu, huS⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun w hw ↦ ?_
  have : Nontrivial (S : Set V) := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h2
    exact ⟨⟨a, by simpa using ha⟩, ⟨b, by simpa using hb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩
  obtain ⟨u, hu⟩ := hS.preconnected.exists_adj_of_nontrivial ⟨w, by simpa using hw⟩
  have hu' : u.val ∈ G.neighborFinset w ∩ S :=
    mem_inter.mpr ⟨(G.mem_neighborFinset w u.val).mpr hu, by simp⟩
  have h1 := card_pos.mpr ⟨_, hu'⟩
  have h3 := card_sdiff_add_card_inter (G.neighborFinset w) S
  have h4 := hΔ w
  rw [← G.card_neighborFinset_eq_degree] at h4
  omega

/-- **Connected sets through a vertex, linear in the degree** (arXiv:1309.0816, after eq.
`animal_const`, where the bound is quoted for lattices). In a finite graph of maximum degree at most
`Δ`, with `Δ ≥ 1`, at most `(e Δ)^n` vertex sets of size `n` that contain `v` induce a connected
subgraph. -/
theorem card_connected_induce_mem_le_exp {Δ : ℕ} (hΔ0 : 0 < Δ) (hΔ : ∀ v, G.degree v ≤ Δ) (v : V)
    (n : ℕ) :
    (#{S : Finset V | v ∈ S ∧ #S = n ∧ (G.induce (S : Set V)).Connected} : ℝ) ≤
      (Real.exp 1 * Δ) ^ n := by
  set F : Finset (Finset V) := {S | v ∈ S ∧ #S = n ∧ (G.induce (S : Set V)).Connected}
  have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ0
  have he : (1 : ℝ) ≤ Real.exp 1 * Δ :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hΔ1
  have hold : (#F : ℝ) ≤ (Δ : ℝ) ^ (2 * (n - 1)) := by
    exact_mod_cast card_connected_induce_mem_le G hΔ v n
  by_cases hsmall : Δ = 1 ∨ n ≤ 1
  · refine hold.trans (le_trans (le_of_eq ?_) (one_le_pow₀ he))
    rcases hsmall with h | h
    · rw [h, Nat.cast_one, one_pow]
    · rw [Nat.sub_eq_zero_of_le h, mul_zero, pow_zero]
  · obtain ⟨hΔne, hn⟩ := not_or.mp hsmall
    have hΔ2 : 2 ≤ Δ := by omega
    have hΔpos : (0 : ℝ) < Δ := by linarith
    set p : ℝ := (Δ : ℝ)⁻¹ with hp
    have hp0 : 0 < p := inv_pos.mpr hΔpos
    have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ hΔ1
    have hcast : ((Δ - 1 : ℕ) : ℝ) = Δ - 1 := by rw [Nat.cast_sub hΔ0, Nat.cast_one]
    have hΔ1' : (0 : ℝ) < Δ - 1 := by
      have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ2
      linarith
    -- `(1 - 1/Δ)^{Δ - 1} ≥ 1/e`
    have hexp : (Real.exp 1)⁻¹ ≤ (1 - p) ^ (Δ - 1) := by
      have h1 : (1 - p)⁻¹ ≤ Real.exp (1 / (Δ - 1)) := by
        refine le_trans (le_of_eq ?_) (Real.add_one_le_exp (1 / ((Δ : ℝ) - 1)))
        rw [hp]
        field_simp
        ring
      have h1p : 0 < 1 - p := by
        rw [hp, sub_pos]
        exact inv_lt_one_of_one_lt₀ (by linarith)
      have h2 : ((1 - p) ^ (Δ - 1))⁻¹ ≤ Real.exp 1 := by
        rw [← inv_pow]
        refine (pow_le_pow_left₀ (inv_nonneg.mpr h1p.le) h1 _).trans_eq ?_
        rw [← Real.exp_natCast_mul, hcast, mul_one_div_cancel hΔ1'.ne']
      exact inv_le_of_inv_le₀ (pow_pos h1p _) h2
    have hterm : ∀ S ∈ F, ((Real.exp 1 * Δ) ^ n)⁻¹ ≤ p ^ #S * (1 - p) ^ #(outerBoundary G S) := by
      intro S hS
      obtain ⟨-, -, hSn, hSc⟩ := mem_filter.mp hS
      have hb := card_outerBoundary_le G hΔ hSc (by omega)
      calc ((Real.exp 1 * Δ) ^ n)⁻¹ = p ^ n * ((Real.exp 1)⁻¹) ^ n := by
            rw [← inv_pow, mul_inv, mul_pow, mul_comm]
        _ ≤ p ^ n * ((1 - p) ^ (Δ - 1)) ^ n := by gcongr
        _ ≤ p ^ #S * (1 - p) ^ #(outerBoundary G S) := by
            rw [← pow_mul, hSn]
            rw [hSn] at hb
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr hp1)
              (by linarith) hb) (pow_nonneg hp0.le _)
    have hsum := (sum_le_sum hterm).trans (sum_connected_weight_le_one G hp0.le hp1 v
      fun S hS ↦ ⟨(mem_filter.mp hS).2.1, (mem_filter.mp hS).2.2.2⟩)
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)] at hsum
    exact hsum

end ConnectedSetCount

section GreedyColoring

/-!
## Greedy colouring of a graph of bounded degree

A finite graph in which every vertex has at most `d` neighbours has a proper colouring with
`d + 1` colours: colour the vertices one at a time, each with a colour not used by its
neighbours. The frustration-free area-law note colours the overlap graph of the supports this
way, so that one sweep is a product of at most `d + 1` layers of terms with disjoint supports.

### Main statements

* `SimpleGraph.colorable_succ_of_forall_degree_le`.

### References

* Reading note *Entanglement across a cut in two-dimensional frustration-free ground states*,
  November 18, 2026, TNLean `docs/audits/2026-11-18_finite_range_frustration_free_area_law.tex`,
  paragraph "Contraction in one sweep": "Color it in `χ ≤ d + 1` colors".

Moved from TNLean, `TNLean/Algebra/GreedyColoring.lean` at commit `49b78ed821` (Apache-2.0).
-/

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Greedy colouring along a list: some colouring with `d + 1` colours separates every pair of
adjacent vertices of the list. -/
theorem exists_coloring_list_of_forall_degree_le {d : ℕ} (hd : ∀ v, G.degree v ≤ d)
    (l : List V) : ∃ c : V → Fin (d + 1), ∀ u ∈ l, ∀ w ∈ l, G.Adj u w → c u ≠ c w := by
  classical
  induction l with
  | nil => exact ⟨fun _ ↦ 0, by simp⟩
  | cons v l ih =>
    obtain ⟨c, hc⟩ := ih
    have hcard : ((G.neighborFinset v).image c).card < (Finset.univ : Finset (Fin (d + 1))).card :=
      calc ((G.neighborFinset v).image c).card ≤ (G.neighborFinset v).card := Finset.card_image_le
        _ = G.degree v := G.card_neighborFinset_eq_degree v
        _ < d + 1 := Nat.lt_succ_of_le (hd v)
        _ = _ := by simp
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hfree : ∀ w, G.Adj v w → a ≠ c w := fun w hw h ↦
      ha (Finset.mem_image.mpr ⟨w, (G.mem_neighborFinset v w).mpr hw, h.symm⟩)
    refine ⟨Function.update c v a, fun u hu w hw huw ↦ ?_⟩
    by_cases huv : u = v
    · subst huv
      rw [Function.update_self, Function.update_of_ne huw.ne']
      exact hfree w huw
    by_cases hwv : w = v
    · subst hwv
      rw [Function.update_self, Function.update_of_ne huv]
      exact (hfree u huw.symm).symm
    rw [Function.update_of_ne huv, Function.update_of_ne hwv]
    exact hc u ((List.mem_cons.mp hu).resolve_left huv) w
      ((List.mem_cons.mp hw).resolve_left hwv) huw

/-- **Greedy colouring.** A finite graph of maximum degree at most `d` is `d + 1` colourable.
Source: TNLean `docs/audits/2026-11-18_finite_range_frustration_free_area_law.tex`, paragraph
"Contraction in one sweep". -/
theorem colorable_succ_of_forall_degree_le {d : ℕ} (hd : ∀ v, G.degree v ≤ d) :
    G.Colorable (d + 1) := by
  obtain ⟨c, hc⟩ := G.exists_coloring_list_of_forall_degree_le hd Finset.univ.toList
  exact ⟨Coloring.mk c fun {u w} huw ↦ hc u (by simp) w (by simp) huw⟩

end GreedyColoring

end SimpleGraph
