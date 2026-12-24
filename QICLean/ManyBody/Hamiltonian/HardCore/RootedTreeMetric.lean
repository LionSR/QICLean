/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import QICLean.ManyBody.Hamiltonian.HardCore.RootedTreeInteraction
public import QICLean.ManyBody.Dynamics.MetricGraph
public import QICLean.ManyBody.Hamiltonian.GaussianFilter
import QICLean.ManyBody.Hamiltonian.HardCore.RootedTreeAdjoint

/-!
# Graph distance and the radius-one Hastings filter

The metric is the shortest-path distance on the finite rooted tree. At radius one,
a vertex sees itself, its children, and at most one parent. At truncation radius
equal to the interaction range, the retained generator is just the term being
filtered, so the normalized Gaussian filter leaves that term unchanged.

Source: Sections 4 and 6 of `docs/paper-gaps/hastings05_tree_basis_counterexample.tex`.
-/

@[expose] public section

namespace ManyBody.HardCore.RootedTree

variable {b L : ℕ}

/-- The undirected graph obtained from the parent-child edges of the rooted tree. -/
def siteGraph (b L : ℕ) : SimpleGraph (Site b L) :=
  SimpleGraph.fromRel fun v w ↦ ∃ e : Edge b L, parent e = v ∧ child e = w

private theorem parent_ne_child (e : Edge b L) : parent e ≠ child e := by
  intro h
  have hdepth := congrArg (fun v : Site b L ↦ v.1.val) h
  change e.1.val = e.1.val + 1 at hdepth
  omega

/-- Every tree edge joins adjacent vertices. -/
theorem siteGraph_adj_parent_child (e : Edge b L) : (siteGraph b L).Adj (parent e) (child e) :=
  ⟨parent_ne_child e, Or.inl ⟨e, rfl, rfl⟩⟩

private theorem reachable_root_site (v : Site b L) : (siteGraph b L).Reachable root v := by
  have aux : ∀ (n : ℕ) (hn : n < L + 1) (w : Fin n → Fin b),
      (siteGraph b L).Reachable root ⟨⟨n, hn⟩, w⟩ := by
    intro n
    induction n with
    | zero =>
        intro hn w
        have hw : w = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        subst w
        exact SimpleGraph.Reachable.rfl
    | succ n ih =>
        intro hn w
        let e : Edge b L := ⟨⟨n, by omega⟩, w⟩
        exact (ih (by omega) (Fin.init w)).trans (siteGraph_adj_parent_child e).reachable
  exact aux v.1.val v.1.isLt v.2

/-- The graph is connected, including the tree consisting only of the root. -/
theorem siteGraph_connected : (siteGraph b L).Connected :=
  (siteGraph b L).connected_iff_exists_forall_reachable.mpr ⟨root, reachable_root_site⟩

private theorem card_edges_add_one_eq_card_sites :
    Fintype.card (Edge b L) + 1 = Fintype.card (Site b L) := by
  classical
  have h := sum_child_eq_sum_erase_root (fun _ : Site b L ↦ (1 : ℕ))
  have hc : Fintype.card (Edge b L) = (Finset.univ.erase (root : Site b L)).card := by
    simpa using h
  rw [hc, Finset.card_erase_add_one (Finset.mem_univ _)]
  rfl

private def toGraphEdge (e : Edge b L) : (siteGraph b L).edgeSet :=
  ⟨s(parent e, child e), siteGraph_adj_parent_child e⟩

private theorem bijective_toGraphEdge :
    Function.Bijective (toGraphEdge : Edge b L → (siteGraph b L).edgeSet) := by
  constructor
  · intro e f h
    have h' : s(parent e, child e) = s(parent f, child f) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp h' with ⟨_, hc⟩ | ⟨hp, hc⟩
    · exact child_injective hc
    · have hp' := congrArg (fun v : Site b L ↦ v.1.val) hp
      have hc' := congrArg (fun v : Site b L ↦ v.1.val) hc
      change e.1.val = f.1.val + 1 at hp'
      change e.1.val + 1 = f.1.val at hc'
      omega
  · rintro ⟨a, ha⟩
    induction a using Sym2.ind with
    | mk v w =>
        have h : (siteGraph b L).Adj v w := ha
        change v ≠ w ∧ _ at h
        rcases h.2 with ⟨e, hp, hc⟩ | ⟨e, hp, hc⟩
        · exact ⟨e, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨hp, hc⟩))⟩
        · exact ⟨e, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨hp, hc⟩))⟩

/-- The graph is a tree: every edge corresponds to a unique nonroot site. -/
theorem siteGraph_isTree : (siteGraph b L).IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨siteGraph_connected, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective toGraphEdge bijective_toGraphEdge)]
  simpa only [Nat.card_eq_fintype_card] using (card_edges_add_one_eq_card_sites (b := b) (L := L))

/-- The metric given by the length of a shortest walk in the rooted tree graph. -/
@[instance_reducible] noncomputable def graphMetric (b L : ℕ) : MetricSpace (Site b L) where
  dist v w := (siteGraph b L).dist v w
  dist_self v := by simp
  dist_comm v w := by rw [SimpleGraph.dist_comm]
  dist_triangle v w z := by exact_mod_cast (siteGraph_connected v w).dist_triangle_left z
  eq_of_dist_eq_zero h := (siteGraph_connected (b := b) (L := L)).dist_eq_zero_iff.mp
    (by exact_mod_cast h)

noncomputable local instance (b L : ℕ) : MetricSpace (Site b L) := graphMetric b L

/-- The closed radius-one ball contains only the centre and its graph neighbours. -/
theorem mem_metricRangeBall_one_iff {v w : Site b L} :
    w ∈ metricRangeBall 1 v ↔ w = v ∨ (siteGraph b L).Adj v w := by
  rw [mem_metricRangeBall]
  change ((siteGraph b L).dist v w : ℝ) ≤ 1 ↔ _
  rw [← Nat.cast_one, Nat.cast_le]
  constructor
  · intro h
    by_cases hw : w = v
    · exact Or.inl hw
    · exact Or.inr (SimpleGraph.dist_eq_one_iff_adj.mp
        (Nat.le_antisymm h ((siteGraph_connected (b := b) (L := L)).pos_dist_of_ne (Ne.symm hw))))
  · rintro (rfl | h)
    · simp
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]

/-- The spatial support of the interaction is contained in the physical radius-one ball. -/
theorem localSupport_subset_metricRangeBall_one (v : Site b L) :
    localSupport v ⊆ metricRangeBall 1 v := by
  classical
  intro w hw
  change w ∈ insert v ((outgoing v).image child) at hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact mem_metricRangeBall_one_iff.mpr (Or.inl rfl)
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
    exact mem_metricRangeBall_one_iff.mpr
      (Or.inr ((mem_outgoing.mp he) ▸ siteGraph_adj_parent_child e))

private noncomputable def incoming (v : Site b L) : Finset (Edge b L) := by
  classical
  exact Finset.univ.filter fun e ↦ child e = v

private theorem card_incoming_le_one (v : Site b L) : (incoming v).card ≤ 1 := by
  classical
  exact Finset.card_le_one_iff.mpr fun he hf ↦ child_injective
    ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)

/-- A radius-one ball has at most the centre, `b` children, and one parent. -/
theorem card_metricRangeBall_one_le (v : Site b L) : (metricRangeBall 1 v).card ≤ b + 2 := by
  classical
  have hsub : metricRangeBall 1 v ⊆ localSupport v ∪ (incoming v).image parent := by
    intro w hw
    rcases mem_metricRangeBall_one_iff.mp hw with hv | hadj
    · subst w
      exact Finset.mem_union_left _ (self_mem_localSupport v)
    · change v ≠ w ∧ _ at hadj
      rcases hadj.2 with ⟨e, hpe, rfl⟩ | ⟨e, rfl, hce⟩
      · exact Finset.mem_union_left _ (child_mem_localSupport (mem_outgoing.mpr hpe))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce⟩, rfl⟩)
  calc
    _ ≤ (localSupport v ∪ (incoming v).image parent).card := Finset.card_le_card hsub
    _ ≤ (localSupport v).card + ((incoming v).image parent).card := Finset.card_union_le _ _
    _ ≤ (b + 1) + 1 := Nat.add_le_add (card_localSupport_le v)
      (Finset.card_image_le.trans (card_incoming_le_one v))

/-- This is the same interaction, assigned the closed radius-one graph balls as its supports. -/
noncomputable def hastingsMetricInteraction (L : ℕ) :
    Interaction (fun _ : Site 256 L ↦ Fin 2) (metricRangeBall 1) := by
  refine ⟨localTerm, fun v ↦ ?_⟩
  exact supportedOperators_mono (X := fun _ : Site 256 L ↦ Fin 2)
    (localSupport_subset_metricRangeBall_one v) (localTerm_mem_supportedOperators v)

/-- At `ℓ = R = 1` the retained generator is the centre's own term, which its filter fixes. -/
theorem hastings_truncated_filter_eq (q Δ : ℝ) (v : Site 256 L) :
    gaussianFilteredTerm q Δ
        (∑ w ∈ metricRangeBall ((1 : ℝ) - 1) v, (hastingsMetricInteraction L).term w)
        ((hastingsMetricInteraction L).term v) = localTerm v := by
  have hzero : metricRangeBall (0 : ℝ) v = {v} := by
    classical
    ext w
    simp [dist_le_zero, eq_comm]
  rw [sub_self, hzero, Finset.sum_singleton, gaussianFilteredTerm_self]
  rfl

end ManyBody.HardCore.RootedTree
