/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Protocol.Teleportation.BridgedChains

/-!
# Overlapping and crossing long-range gates in constant depth

This file builds constant-depth measurement circuits on `Geometry.ring (3 * M)` for layers of
`QuantumCircuit.DataLongRangeGate`s whose stretches may have arbitrary parity and may arbitrarily
overlap, cross, or nest.

For a layer of gates on pairwise disjoint logical stretches, conjugating the bridged chains of
`QICLean/Circuit/Protocol/Teleportation/BridgedChains.lean` by the depth-`1` swap layer
`bridgeLayer` realises the forward chains in depth at most `4` (`thereUnitary`) and the local gates
together with the backward chains in depth at most `5` (`backUnitary`). The combined circuit
`QuantumCircuit.DataLongRangeGate.disjointRounds` has depth at most `9` and implements
`(gs.map op).prod` on `{v | IsZeroOn (ancillaSites M) v}`, leaving all intermediate data sites
untouched and returning every ancilla site to `|0⟩`.

Because every gate acts strictly on data sites (`3j ∉ ancillaSites M`), sequential disjoint-stretch
layers compose (`QuantumCircuit.DataLongRangeGate.layerRounds`) without disturbing the ancilla
`|0⟩` invariant. Combining this with circular-arc scheduling
(`QuantumCircuit.exists_disjoint_arc_layers` and
`QuantumCircuit.exists_disjoint_arc_layers_of_notMem_zero`), any family of two-site gates on
pairwise disjoint data-site pairs — at arbitrary odd or even separations, with stretches allowed to
wrap, cross, or nest, and every logical site belonging to at most `k` stretches — is implemented in
constant depth at most `18k` (`QuantumCircuit.DataLongRangeGate.exists_overlapping_rounds`), or at
most `9k` when no stretch wraps past `0`
(`QuantumCircuit.DataLongRangeGate.exists_overlapping_rounds_of_notMem_zero`).

## Main definitions

* `QuantumCircuit.DataLongRangeGate.bridgePerm`, `QuantumCircuit.DataLongRangeGate.bridgeLayer` —
  parallel bridge swaps on `Geometry.ring (3 * M)`.
* `QuantumCircuit.DataLongRangeGate.thereLayerOne`,
  `QuantumCircuit.DataLongRangeGate.thereLayerTwoShifted`,
  `QuantumCircuit.DataLongRangeGate.backLayerOneShifted`,
  `QuantumCircuit.DataLongRangeGate.backLayerTwo`, `QuantumCircuit.DataLongRangeGate.localLayer`,
  `QuantumCircuit.DataLongRangeGate.thereUnitary`, `QuantumCircuit.DataLongRangeGate.backUnitary`.
* `QuantumCircuit.DataLongRangeGate.disjointRounds` — depth-at-most-`9` measurement circuit on
  `Geometry.ring (3 * M)` for a layer of gates on pairwise disjoint logical stretches.
* `QuantumCircuit.DataLongRangeGate.layerRounds` — sequential composition of disjoint-stretch
  layers on `Geometry.ring (3 * M)`.

## Main results

* `QuantumCircuit.DataLongRangeGate.depth_disjointRounds_le`,
  `QuantumCircuit.DataLongRangeGate.forall_disjointRounds`,
  `QuantumCircuit.DataLongRangeGate.isImplementationOn_disjointRounds` — constant-depth (`≤ 9`)
  implementation of disjoint logical stretches preserving arbitrary intermediate data states.
* `QuantumCircuit.DataLongRangeGate.depth_layerRounds_le`,
  `QuantumCircuit.DataLongRangeGate.forall_layerRounds`,
  `QuantumCircuit.DataLongRangeGate.isImplementationOn_layerRounds`.
* `QuantumCircuit.DataLongRangeGate.exists_overlapping_rounds_of_notMem_zero`,
  `QuantumCircuit.DataLongRangeGate.exists_overlapping_rounds` — constant-depth (`≤ 9k` / `≤ 18k`)
  implementation of arbitrarily overlapping, crossing, and nested bounded-multiplicity layers.

## References

* arXiv:2307.01696 (Malz, Styliaris, Wei, Cirac), eq. (16) and paragraph "Tree-RG circuit with
  measurements".
-/

open Matrix ManyBody

namespace QuantumCircuit

open Fin.NatCast TeleportHop

namespace DataLongRangeGate

variable {d M : ℕ} [NeZero M]

/-! ### Disjoint-stretch layer on `Geometry.ring (3 * M)` -/

variable {g}

section DisjointLayer

variable {gs : List (DataLongRangeGate d M)}
  (hgs : gs.Pairwise fun g g' ↦ Disjoint g.logicalSpan g'.logicalSpan)

/-- The composite bridge-swap permutation for a list of data long-range gates. -/
def bridgePerm (gs : List (DataLongRangeGate d M)) : Equiv.Perm (Fin (3 * M)) :=
  ((gs.flatMap bridgeCells).map bridgeSwap).prod

include hgs in
theorem pairwise_disjoint_physSpan :
    gs.Pairwise fun g g' ↦ Disjoint g.physSpan g'.physSpan :=
  hgs.imp fun {g g'} h ↦ by
    rw [Finset.disjoint_left] at h ⊢
    intro s hs hs'
    simp only [physSpan, Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
    exact h hs hs'

include hgs in
theorem pairwise_disjoint_bridgeCells_flatMap :
    (gs.flatMap bridgeCells).Pairwise fun c c' ↦
      Disjoint ((Geometry.ring (3 * M)).cell c) ((Geometry.ring (3 * M)).cell c') := by
  rw [List.pairwise_flatMap]
  refine ⟨fun g _ ↦ g.pairwise_disjoint_bridgeCells, ?_⟩
  refine (pairwise_disjoint_physSpan hgs).imp fun {g g'} h c hc c' hc' ↦ ?_
  exact h.mono (g.cell_bridge_subset_physSpan hc) (g'.cell_bridge_subset_physSpan hc')

private theorem bridgePerm_apply_of_pairwise {cs : List (Fin (3 * M))}
    (hcs : cs.Pairwise fun c c' ↦
      Disjoint ((Geometry.ring (3 * M)).cell c) ((Geometry.ring (3 * M)).cell c')) :
    (∀ c ∈ cs, ∀ i ∈ (Geometry.ring (3 * M)).cell c,
      (cs.map bridgeSwap).prod i = bridgeSwap c i) ∧
    (∀ i, (∀ c ∈ cs, i ∉ (Geometry.ring (3 * M)).cell c) →
      (cs.map bridgeSwap).prod i = i) := by
  induction cs with
  | nil => exact ⟨fun _ h ↦ by simp at h, fun _ _ ↦ rfl⟩
  | cons c₀ cs ih =>
    rw [List.pairwise_cons] at hcs
    obtain ⟨ih_in, ih_out⟩ := ih hcs.2
    have hfix : ∀ c ∈ cs, ∀ i ∈ (Geometry.ring (3 * M)).cell c,
        bridgeSwap c₀ i = i := fun c hc i hi ↦ by
      have hnot : i ∉ (Geometry.ring (3 * M)).cell c₀ :=
        Finset.disjoint_right.mp (hcs.1 c hc) hi
      rw [Geometry.ring_cell, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2
    refine ⟨fun c hc i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [ih_out i fun c' hc' ↦ Finset.disjoint_left.mp (hcs.1 c' hc') hi]
      · rw [ih_in c hc i hi]
        have hmem : bridgeSwap c i ∈ (Geometry.ring (3 * M)).cell c := by
          rw [Geometry.ring_cell, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with rfl | rfl
          · exact Or.inr (Equiv.swap_apply_left _ _)
          · exact Or.inl (Equiv.swap_apply_right _ _)
        exact hfix c hc _ hmem
    · rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
        ih_out i fun c hc ↦ hi c (List.mem_cons_of_mem _ hc)]
      have hnot := hi c₀ List.mem_cons_self
      rw [Geometry.ring_cell, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2

include hgs in
theorem bridgePerm_mul_self : bridgePerm gs * bridgePerm gs = 1 := by
  have hcs := pairwise_disjoint_bridgeCells_flatMap hgs
  obtain ⟨hin, hout⟩ := bridgePerm_apply_of_pairwise hcs
  refine Equiv.ext fun i ↦ ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, bridgePerm]
  by_cases hi : ∃ c ∈ gs.flatMap bridgeCells, i ∈ (Geometry.ring (3 * M)).cell c
  · obtain ⟨c, hc, hi⟩ := hi
    have hmem : bridgeSwap c i ∈ (Geometry.ring (3 * M)).cell c := by
      rw [Geometry.ring_cell, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with rfl | rfl
      · exact Or.inr (Equiv.swap_apply_left _ _)
      · exact Or.inl (Equiv.swap_apply_right _ _)
    rw [hin c hc i hi, hin c hc _ hmem]
    simp [bridgeSwap]
  · push Not at hi
    rw [hout i hi, hout i hi]

include hgs in
theorem bridgePerm_inv : (bridgePerm gs)⁻¹ = bridgePerm gs :=
  inv_eq_of_mul_eq_one_right (bridgePerm_mul_self hgs)

include hgs in
theorem bridgePerm_fwdSrc {g : DataLongRangeGate d M} (hg : g ∈ gs) {j : ℕ} (hj : j < g.sep) :
    bridgePerm gs (g.fwdSrc j) = dataSite g.a + ((3 * j : ℕ) : Fin (3 * M)) := by
  have hcs := pairwise_disjoint_bridgeCells_flatMap hgs
  obtain ⟨hin, hout⟩ := bridgePerm_apply_of_pairwise hcs
  rw [bridgePerm]
  rcases j with _ | k
  · rw [fwdSrc_zero, Nat.mul_zero, Nat.cast_zero, add_zero]
    refine hout (dataSite g.a) fun c hc hmem ↦ ?_
    obtain ⟨g', hg', hc'⟩ := List.mem_flatMap.mp hc
    by_cases hgg : g = g'
    · subst hgg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc'
      rw [List.mem_range] at hr
      rw [Geometry.ring_cell, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hlt := g.sep_lt
      rcases hmem with hmem | hmem
      · refine add_natCast_ne (dataSite g.a) (j := 0) (k := 3 * r + 2)
          (by omega) (by omega) (by omega) ?_
        simpa using hmem
      · rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add] at hmem
        refine add_natCast_ne (dataSite g.a) (j := 0) (k := 3 * r + 2 + 1)
          (by omega) (by omega) (by omega) ?_
        simpa using hmem
    · have : Std.Symm fun g₁ g₂ : DataLongRangeGate d M ↦ Disjoint g₁.physSpan g₂.physSpan :=
        ⟨fun _ _ h ↦ h.symm⟩
      have h0 : dataSite g.a ∈ g.physSpan := by
        simpa using g.dataSite_add_mem_physSpan (r := 0) (by omega)
      exact Finset.disjoint_left.mp ((pairwise_disjoint_physSpan hgs).forall hg hg' hgg)
        h0 (g'.cell_bridge_subset_physSpan hc' hmem)
  · have hk : k < g.sep - 1 := by omega
    let c := dataSite g.a + ((3 * k + 2 : ℕ) : Fin (3 * M))
    have hc : c ∈ gs.flatMap bridgeCells :=
      List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩
    have hsrc : g.fwdSrc (k + 1) = c := by
      rw [fwdSrc_succ, fwdDst]
    rw [hsrc, hin c hc c (by rw [Geometry.ring_cell]; simp), bridgeSwap, Equiv.swap_apply_left]
    simp only [c, add_natCast_succ]
    congr 2

include hgs in
theorem bridgePerm_fwdMid {g : DataLongRangeGate d M} (_hg : g ∈ gs) {j : ℕ} (_hj : j < g.sep) :
    bridgePerm gs (g.fwdMid j) = g.fwdMid j := by
  have hcs := pairwise_disjoint_bridgeCells_flatMap hgs
  obtain ⟨_, hout⟩ := bridgePerm_apply_of_pairwise hcs
  rw [bridgePerm]
  refine hout (g.fwdMid j) fun c hc hmem ↦ ?_
  obtain ⟨g', _, hc'⟩ := List.mem_flatMap.mp hc
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc'
  rw [Geometry.ring_cell, Finset.mem_insert, Finset.mem_singleton] at hmem
  have hm : (g.fwdMid j).val % 3 = 1 := by
    rw [fwdMid, val_mod_three_dataSite_add]; omega
  rcases hmem with hmem | hmem
  · have h2 : (dataSite g'.a + ((3 * r + 2 : ℕ) : Fin (3 * M))).val % 3 = 2 := by
      rw [val_mod_three_dataSite_add]; omega
    rw [hmem] at hm; omega
  · have h0 : (dataSite g'.a + ((3 * r + 2 : ℕ) : Fin (3 * M)) + 1).val % 3 = 0 := by
      rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, val_mod_three_dataSite_add]; omega
    rw [hmem] at hm; omega

include hgs in
/-- The depth-at-most-`1` unitary layer of bridge swaps on `Geometry.ring (3 * M)`. -/
noncomputable def bridgeLayer :
    Layer (Geometry.ring (3 * M)) KrausGate (Qudits (Fin (3 * M)) d) (Qudits (Fin (3 * M)) d) :=
  Layer.ofList (gs.flatMap bridgeCells) id (fun c ↦ sitePermOp (α := Fin d) (bridgeSwap c))
    (pairwise_disjoint_bridgeCells_flatMap hgs)
    fun c _ ↦ sitePermOp_bridgeSwap_mem_supportedOperators c

theorem kraus_bridgeLayer (i : (bridgeLayer (d := d) hgs).Index) :
    (bridgeLayer hgs).kraus KrausGate.ev i = sitePermOp (α := Fin d) (bridgePerm gs) := by
  refine (Layer.kraus_ofList _ _ _ _
    (fun c _ ↦ by rw [Geometry.ring_cell]; exact Finset.insert_nonempty _ _) _ i).trans ?_
  rw [show ((gs.flatMap bridgeCells).map fun c ↦ sitePermOp (α := Fin d) (bridgeSwap c)) =
      ((gs.flatMap bridgeCells).map bridgeSwap).map (sitePermOp (α := Fin d)) by
        rw [List.map_map]; rfl,
    list_prod_map_sitePermOp, bridgePerm]

theorem forall_isUnitary_bridgeLayer [NeZero d] :
    (bridgeLayer (d := d) hgs).Forall KrausGate.ev KrausFamily.IsUnitary :=
  Layer.forall_isUnitary_ofList _ _ _ _ _ fun c _ ↦ sitePermOp_mem_unitary (bridgeSwap c)

/-- Pairwise disjointness of `blockOf h.e` across a flatMap of forward or backward chains. -/
private theorem pairwise_blockOf_e_thereAux (g : DataLongRangeGate d M) (m : ℕ) (hm : m ≤ g.sep) :
    (g.thereAux m hm).Pairwise fun h h' ↦ blockOf h.e ≠ blockOf h'.e := by
  induction m with
  | zero => exact List.Pairwise.nil
  | succ m ih =>
    rw [thereAux, List.pairwise_cons]
    refine ⟨fun h' hh' ↦ ?_, ih (by omega)⟩
    obtain ⟨j, hj, rfl⟩ := g.mem_thereAux.mp hh'
    change blockOf (g.fwdMid m) ≠ blockOf (g.fwdMid j)
    rw [fwdMid, fwdMid, blockOf_dataSite_add g.a m 1 (by omega),
      blockOf_dataSite_add g.a j 1 (by omega)]
    exact add_natCast_ne g.a (by have := g.sep_lt; omega) (by have := g.sep_lt; omega) (by omega)

private theorem pairwise_blockOf_e_backAux (g : DataLongRangeGate d M) (m : ℕ) (hm : m ≤ g.sep) :
    (g.backAux m hm).Pairwise fun h h' ↦ blockOf h.e ≠ blockOf h'.e := by
  induction m with
  | zero => exact List.Pairwise.nil
  | succ m ih =>
    rw [backAux, List.pairwise_append]
    refine ⟨ih (by omega), List.pairwise_singleton _ _, fun h' hh' h'' hh'' ↦ ?_⟩
    rw [List.mem_singleton.mp hh'']
    obtain ⟨j, hj, rfl⟩ := g.mem_backAux.mp hh'
    change blockOf (g.fwdMid j) ≠ blockOf (g.fwdMid m)
    rw [fwdMid, fwdMid, blockOf_dataSite_add g.a j 1 (by omega),
      blockOf_dataSite_add g.a m 1 (by omega)]
    exact add_natCast_ne g.a (by have := g.sep_lt; omega) (by have := g.sep_lt; omega) (by omega)

private theorem blockOf_eq_of_mem_ring_cell_mid {g : DataLongRangeGate d M} {j : ℕ}
    {i : Fin (3 * M)} :
    (i ∈ (Geometry.ring (3 * M)).cell (g.fwdMid j) → blockOf i = g.a + (j : Fin M)) ∧
    (i ∈ (Geometry.ring (3 * M)).cell (g.fwdMid j - 1) → blockOf i = g.a + (j : Fin M)) := by
  have hsub : g.fwdMid j - 1 = dataSite g.a + ((3 * j : ℕ) : Fin (3 * M)) := by
    rw [fwdMid, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
  have hadd : g.fwdMid j + 1 = dataSite g.a + ((3 * j + 2 : ℕ) : Fin (3 * M)) := by
    rw [fwdMid, add_natCast_succ]
  constructor
  · intro hi
    rw [Geometry.ring_cell, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact blockOf_dataSite_add g.a j 1 (by omega)
    · rw [hadd]; exact blockOf_dataSite_add g.a j 2 (by omega)
  · intro hi
    rw [Geometry.ring_cell, sub_add_cancel, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [hsub]; simpa using blockOf_dataSite_add g.a j 0 (by omega)
    · exact blockOf_dataSite_add g.a j 1 (by omega)

private theorem pairwise_disjoint_hop_cells
    {f : DataLongRangeGate d M → List (TeleportHop (Geometry.subsets (Fin (3 * M))))}
    (hf_mid : ∀ g, ∀ h ∈ f g, ∃ j < g.sep, h.e = g.fwdMid j)
    (hf_pw : ∀ g, (f g).Pairwise fun h h' ↦ blockOf h.e ≠ blockOf h'.e)
    (hgs : gs.Pairwise fun g g' ↦ Disjoint g.logicalSpan g'.logicalSpan) :
    ((gs.flatMap f).Pairwise fun h h' ↦
      Disjoint ((Geometry.ring (3 * M)).cell h.e) ((Geometry.ring (3 * M)).cell h'.e)) ∧
    ((gs.flatMap f).Pairwise fun h h' ↦
      Disjoint ((Geometry.ring (3 * M)).cell (h.e - 1))
        ((Geometry.ring (3 * M)).cell (h'.e - 1))) := by
  have hcell_block : ∀ g, ∀ h ∈ f g,
      (∀ i ∈ (Geometry.ring (3 * M)).cell h.e, blockOf i = blockOf h.e) ∧
      (∀ i ∈ (Geometry.ring (3 * M)).cell (h.e - 1), blockOf i = blockOf h.e) ∧
      blockOf h.e ∈ g.logicalSpan := by
    intro g h hh
    obtain ⟨j, hj, he⟩ := hf_mid g h hh
    have hbe : blockOf h.e = g.a + (j : Fin M) := by
      rw [he, fwdMid]; exact blockOf_dataSite_add g.a j 1 (by omega)
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · rw [he] at hi; rw [hbe]; exact (blockOf_eq_of_mem_ring_cell_mid (g := g) (j := j)).1 hi
    · rw [he] at hi; rw [hbe]; exact (blockOf_eq_of_mem_ring_cell_mid (g := g) (j := j)).2 hi
    · rw [hbe]; exact mem_ringArc.mpr ⟨j, by omega, rfl⟩
  have hne : (gs.flatMap f).Pairwise fun h h' ↦ blockOf h.e ≠ blockOf h'.e := by
    rw [List.pairwise_flatMap]
    refine ⟨fun g _ ↦ hf_pw g, hgs.imp fun {g g'} hdisj h hh h' hh' heq ↦ ?_⟩
    exact Finset.disjoint_left.mp hdisj (hcell_block g h hh).2.2
      (heq ▸ (hcell_block g' h' hh').2.2)
  have hmem_all : ∀ h ∈ gs.flatMap f,
      (∀ i ∈ (Geometry.ring (3 * M)).cell h.e, blockOf i = blockOf h.e) ∧
      (∀ i ∈ (Geometry.ring (3 * M)).cell (h.e - 1), blockOf i = blockOf h.e) := by
    intro h hh
    obtain ⟨g, _, hhg⟩ := List.mem_flatMap.mp hh
    exact ⟨(hcell_block g h hhg).1, (hcell_block g h hhg).2.1⟩
  refine ⟨hne.imp_of_mem fun {h h'} hh hh' hne' ↦ Finset.disjoint_left.mpr fun i hi hi' ↦ ?_,
    hne.imp_of_mem fun {h h'} hh hh' hne' ↦ Finset.disjoint_left.mpr fun i hi hi' ↦ ?_⟩
  · exact hne' (((hmem_all h hh).1 i hi).symm.trans ((hmem_all h' hh').1 i hi'))
  · exact hne' (((hmem_all h hh).2 i hi).symm.trans ((hmem_all h' hh').2 i hi'))

include hgs in
theorem valid_there_flatMap : Valid (gs.flatMap there) :=
  valid_flatMap (fun g _ ↦ g.valid_there) (fun g _ ↦ g.allSites_there_subset_physSpan)
    (pairwise_disjoint_physSpan hgs)

include hgs in
theorem valid_back_flatMap : Valid (gs.flatMap back) :=
  valid_flatMap (fun g _ ↦ g.valid_back) (fun g _ ↦ g.allSites_back_subset_physSpan)
    (pairwise_disjoint_physSpan hgs)

include hgs in
private theorem pairwise_disjoint_there_cells :
    ((gs.flatMap there).Pairwise fun h h' ↦
      Disjoint ((Geometry.ring (3 * M)).cell h.e) ((Geometry.ring (3 * M)).cell h'.e)) ∧
    ((gs.flatMap there).Pairwise fun h h' ↦
      Disjoint ((Geometry.ring (3 * M)).cell (h.e - 1))
        ((Geometry.ring (3 * M)).cell (h'.e - 1))) :=
  pairwise_disjoint_hop_cells
    (fun g _ hh ↦ let ⟨j, hj, hEq⟩ := g.mem_thereAux.mp hh; ⟨j, hj, hEq ▸ rfl⟩)
    (fun g ↦ pairwise_blockOf_e_thereAux g g.sep le_rfl) hgs

include hgs in
private theorem pairwise_disjoint_back_cells :
    ((gs.flatMap back).Pairwise fun h h' ↦
      Disjoint ((Geometry.ring (3 * M)).cell h.e) ((Geometry.ring (3 * M)).cell h'.e)) ∧
    ((gs.flatMap back).Pairwise fun h h' ↦
      Disjoint ((Geometry.ring (3 * M)).cell (h.e - 1))
        ((Geometry.ring (3 * M)).cell (h'.e - 1))) :=
  pairwise_disjoint_hop_cells
    (fun g _ hh ↦ let ⟨j, hj, hEq⟩ := g.mem_backAux.mp hh; ⟨j, hj, hEq ▸ rfl⟩)
    (fun g ↦ pairwise_blockOf_e_backAux g g.sep le_rfl) hgs

variable [NeZero d]

/-- First layer of the forward bridged chains on `Geometry.ring (3 * M)`. -/
noncomputable def thereLayerOne :
    Layer (Geometry.ring (3 * M)) KrausGate (Qudits (Fin (3 * M)) d) (Qudits (Fin (3 * M)) d) :=
  Layer.ofList (gs.flatMap there) (fun h ↦ h.e) (fun h ↦ h.gate₁ (d := d))
    (pairwise_disjoint_there_cells hgs).1 fun h hh ↦ by
      obtain ⟨g, _, hhg⟩ := List.mem_flatMap.mp hh
      obtain ⟨j, hj, rfl⟩ := g.mem_thereAux.mp hhg
      have hcell : ({g.fwdMid j, g.fwdDst j} : Finset (Fin (3 * M))) =
          (Geometry.ring (3 * M)).cell (g.fwdMid j) := by
        rw [Geometry.ring_cell, fwdMid, fwdDst, add_natCast_succ]
      have hs := (g.fwdHop j hj).gate₁_mem_supportedOperators (d := d)
      simpa [fwdHop, hcell] using hs

/-- Bridge-conjugated second layer of the forward chains on `Geometry.ring (3 * M)`. -/
noncomputable def thereLayerTwoShifted :
    Layer (Geometry.ring (3 * M)) KrausGate (Qudits (Fin (3 * M)) d) (Qudits (Fin (3 * M)) d) :=
  Layer.ofList (gs.flatMap there) (fun h ↦ h.e - 1)
    (fun h ↦ sitePermOp (α := Fin d) (bridgePerm gs) * h.gate₂ (d := d) *
      (sitePermOp (α := Fin d) (bridgePerm gs))ᴴ)
    (pairwise_disjoint_there_cells hgs).2 fun h hh ↦ by
      obtain ⟨g, hg, hhg⟩ := List.mem_flatMap.mp hh
      obtain ⟨j, hj, rfl⟩ := g.mem_thereAux.mp hhg
      have hsupp := sitePermOp_mul_mul_conjTranspose_mem_supportedOperators (α := Fin d)
        (bridgePerm gs) ((g.fwdHop j hj).gate₂_mem_supportedOperators (d := d))
      refine supportedOperators_mono ?_ hsupp
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      have hx' : x = g.fwdSrc j ∨ x = g.fwdMid j := by
        simpa [Geometry.subsets, fwdHop] using hx
      rw [Geometry.ring_cell, sub_add_cancel, Finset.mem_insert, Finset.mem_singleton]
      rcases hx' with rfl | rfl
      · left
        change bridgePerm gs (g.fwdSrc j) = g.fwdMid j - 1
        rw [bridgePerm_fwdSrc hgs hg hj, fwdMid, Nat.cast_add, Nat.cast_one, ← add_assoc,
          add_sub_cancel_right]
      · right
        exact bridgePerm_fwdMid hgs hg hj

/-- Bridge-conjugated first layer of the backward chains on `Geometry.ring (3 * M)`. -/
noncomputable def backLayerOneShifted :
    Layer (Geometry.ring (3 * M)) KrausGate (Qudits (Fin (3 * M)) d) (Qudits (Fin (3 * M)) d) :=
  Layer.ofList (gs.flatMap back) (fun h ↦ h.e - 1)
    (fun h ↦ sitePermOp (α := Fin d) (bridgePerm gs) * h.gate₁ (d := d) *
      (sitePermOp (α := Fin d) (bridgePerm gs))ᴴ)
    (pairwise_disjoint_back_cells hgs).2 fun h hh ↦ by
      obtain ⟨g, hg, hhg⟩ := List.mem_flatMap.mp hh
      obtain ⟨j, hj, rfl⟩ := g.mem_backAux.mp hhg
      have hsupp := sitePermOp_mul_mul_conjTranspose_mem_supportedOperators (α := Fin d)
        (bridgePerm gs) ((g.bwdHop j hj).gate₁_mem_supportedOperators (d := d))
      refine supportedOperators_mono ?_ hsupp
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      have hx' : x = g.fwdMid j ∨ x = g.fwdSrc j := by
        simpa [Geometry.subsets, bwdHop] using hx
      rw [Geometry.ring_cell, sub_add_cancel, Finset.mem_insert, Finset.mem_singleton]
      rcases hx' with rfl | rfl
      · right
        exact bridgePerm_fwdMid hgs hg hj
      · left
        change bridgePerm gs (g.fwdSrc j) = g.fwdMid j - 1
        rw [bridgePerm_fwdSrc hgs hg hj, fwdMid, Nat.cast_add, Nat.cast_one, ← add_assoc,
          add_sub_cancel_right]

/-- Second layer of the backward chains on `Geometry.ring (3 * M)`. -/
noncomputable def backLayerTwo :
    Layer (Geometry.ring (3 * M)) KrausGate (Qudits (Fin (3 * M)) d) (Qudits (Fin (3 * M)) d) :=
  Layer.ofList (gs.flatMap back) (fun h ↦ h.e) (fun h ↦ h.gate₂ (d := d))
    (pairwise_disjoint_back_cells hgs).1 fun h hh ↦ by
      obtain ⟨g, _, hhg⟩ := List.mem_flatMap.mp hh
      obtain ⟨j, hj, rfl⟩ := g.mem_backAux.mp hhg
      have hcell : ({g.fwdDst j, g.fwdMid j} : Finset (Fin (3 * M))) =
          (Geometry.ring (3 * M)).cell (g.fwdMid j) := by
        rw [Geometry.ring_cell, fwdMid, fwdDst, add_natCast_succ, Finset.pair_comm]
      have hs := (g.bwdHop j hj).gate₂_mem_supportedOperators (d := d)
      simpa [bwdHop, hcell] using hs

/-- Local gate layer on the neighbouring pairs `{g.near, dataSite g.far}`. -/
noncomputable def localLayer :
    Layer (Geometry.ring (3 * M)) KrausGate (Qudits (Fin (3 * M)) d) (Qudits (Fin (3 * M)) d) :=
  Layer.ofList gs near localGate
    ((pairwise_disjoint_physSpan hgs).imp fun {g g'} h ↦
      h.mono g.cell_near_subset_physSpan g'.cell_near_subset_physSpan)
    fun g _ ↦ g.localGate_mem_supportedOperators

private theorem forall_isUnitary_thereLayerOne :
    (thereLayerOne (d := d) hgs).Forall KrausGate.ev KrausFamily.IsUnitary :=
  Layer.forall_isUnitary_ofList _ _ _ _ _ fun h _ ↦ h.gate₁_mem_unitaryGroup

private theorem forall_isUnitary_thereLayerTwoShifted :
    (thereLayerTwoShifted (d := d) hgs).Forall KrausGate.ev KrausFamily.IsUnitary :=
  Layer.forall_isUnitary_ofList _ _ _ _ _ fun h _ ↦
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (sitePermOp_mem_unitary _) h.gate₂_mem_unitaryGroup)
      (Unitary.star_mem (sitePermOp_mem_unitary _))

private theorem forall_isUnitary_backLayerOneShifted :
    (backLayerOneShifted (d := d) hgs).Forall KrausGate.ev KrausFamily.IsUnitary :=
  Layer.forall_isUnitary_ofList _ _ _ _ _ fun h _ ↦
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (sitePermOp_mem_unitary _) h.gate₁_mem_unitaryGroup)
      (Unitary.star_mem (sitePermOp_mem_unitary _))

private theorem forall_isUnitary_backLayerTwo :
    (backLayerTwo (d := d) hgs).Forall KrausGate.ev KrausFamily.IsUnitary :=
  Layer.forall_isUnitary_ofList _ _ _ _ _ fun h _ ↦ h.gate₂_mem_unitaryGroup

private theorem forall_isUnitary_localLayer :
    (localLayer (d := d) hgs).Forall KrausGate.ev KrausFamily.IsUnitary :=
  Layer.forall_isUnitary_ofList _ _ _ _ _ fun g _ ↦ g.localGate_mem_unitaryGroup

private noncomputable def layerToUnitary
    (L : Layer (Geometry.ring (3 * M)) KrausGate (Qudits (Fin (3 * M)) d) (Qudits (Fin (3 * M)) d))
    (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) :
    UnitaryCircuit (Geometry.ring (3 * M)) (Qudits (Fin (3 * M)) d) :=
  UnitaryCircuit.ofLayer L hL

/-- Depth-at-most-`4` unitary circuit on `Geometry.ring (3 * M)` implementing the pre-measurement
unitary of the forward bridged chains. -/
noncomputable def thereUnitary :
    UnitaryCircuit (Geometry.ring (3 * M)) (Qudits (Fin (3 * M)) d) :=
  ((layerToUnitary (thereLayerOne hgs) (forall_isUnitary_thereLayerOne hgs)).comp
    (layerToUnitary (bridgeLayer hgs) (forall_isUnitary_bridgeLayer hgs))).comp
    ((layerToUnitary (thereLayerTwoShifted hgs) (forall_isUnitary_thereLayerTwoShifted hgs)).comp
      (layerToUnitary (bridgeLayer hgs) (forall_isUnitary_bridgeLayer hgs)))

/-- Depth-at-most-`5` unitary circuit on `Geometry.ring (3 * M)` implementing the local gates
followed by the pre-measurement unitary of the backward bridged chains. -/
noncomputable def backUnitary :
    UnitaryCircuit (Geometry.ring (3 * M)) (Qudits (Fin (3 * M)) d) :=
  (((layerToUnitary (localLayer hgs) (forall_isUnitary_localLayer hgs)).comp
    (layerToUnitary (bridgeLayer hgs) (forall_isUnitary_bridgeLayer hgs))).comp
    ((layerToUnitary (backLayerOneShifted hgs) (forall_isUnitary_backLayerOneShifted hgs)).comp
      (layerToUnitary (bridgeLayer hgs) (forall_isUnitary_bridgeLayer hgs)))).comp
    (layerToUnitary (backLayerTwo hgs) (forall_isUnitary_backLayerTwo hgs))

theorem depth_thereUnitary_le : (thereUnitary (d := d) hgs).depth ≤ 4 := by
  simp only [thereUnitary, layerToUnitary, UnitaryCircuit.depth_comp, UnitaryCircuit.depth_ofLayer]
  have h1 := Layer.depth_le_one (thereLayerOne (d := d) hgs)
  have h2 := Layer.depth_le_one (bridgeLayer (d := d) hgs)
  have h3 := Layer.depth_le_one (thereLayerTwoShifted (d := d) hgs)
  omega

theorem depth_backUnitary_le : (backUnitary (d := d) hgs).depth ≤ 5 := by
  simp only [backUnitary, layerToUnitary, UnitaryCircuit.depth_comp, UnitaryCircuit.depth_ofLayer]
  have h1 := Layer.depth_le_one (localLayer (d := d) hgs)
  have h2 := Layer.depth_le_one (bridgeLayer (d := d) hgs)
  have h3 := Layer.depth_le_one (backLayerOneShifted (d := d) hgs)
  have h4 := Layer.depth_le_one (backLayerTwo (d := d) hgs)
  omega

omit [NeZero d] in
private theorem op_layerToUnitary_ofList {α : Type} (l : List α)
    (cell : α → (Geometry.ring (3 * M)).Cell)
    (gate : α → Matrix (Config (Qudits (Fin (3 * M)) d)) (Config (Qudits (Fin (3 * M)) d)) ℂ)
    (hpw : l.Pairwise fun x y ↦
      Disjoint ((Geometry.ring (3 * M)).cell (cell x)) ((Geometry.ring (3 * M)).cell (cell y)))
    (hsupp : ∀ x ∈ l, gate x ∈ supportedOperators (Qudits (Fin (3 * M)) d)
      ((Geometry.ring (3 * M)).cell (cell x)))
    (hU : (Layer.ofList l cell gate hpw hsupp).Forall KrausGate.ev KrausFamily.IsUnitary) :
    (layerToUnitary (Layer.ofList l cell gate hpw hsupp) hU).op = (l.map gate).prod := by
  obtain ⟨i⟩ := (Layer.nonempty_unique_index_of_forall_isUnitary hU).map fun u ↦ u.default
  rw [layerToUnitary, UnitaryCircuit.op_ofLayer _ _ i, Layer.kraus_ofList _ _ _ _
    (fun x _ ↦ by rw [Geometry.ring_cell]; exact Finset.insert_nonempty _ _) _ i]

theorem op_thereUnitary :
    (thereUnitary (d := d) hgs).op =
      ((gs.flatMap there).map fun h ↦ h.gate₂ (d := d)).prod *
        ((gs.flatMap there).map fun h ↦ h.gate₁ (d := d)).prod * 1 := by
  set S := sitePermOp (α := Fin d) (bridgePerm gs)
  have hSS : S * S = 1 := by rw [sitePermOp_mul, bridgePerm_mul_self hgs, sitePermOp_one]
  have hSstar : Sᴴ = S := by rw [conjTranspose_sitePermOp, bridgePerm_inv hgs]
  have hB : (layerToUnitary (bridgeLayer (d := d) hgs) (forall_isUnitary_bridgeLayer hgs)).op =
      S := by
    obtain ⟨i⟩ := (Layer.nonempty_unique_index_of_forall_isUnitary
      (forall_isUnitary_bridgeLayer (d := d) hgs)).map fun u ↦ u.default
    rw [layerToUnitary, UnitaryCircuit.op_ofLayer _ _ i, kraus_bridgeLayer]
  have hL1 : (layerToUnitary (thereLayerOne (d := d) hgs)
      (forall_isUnitary_thereLayerOne hgs)).op =
      ((gs.flatMap there).map fun h ↦ h.gate₁ (d := d)).prod :=
    op_layerToUnitary_ofList _ _ _ _ _ (forall_isUnitary_thereLayerOne hgs)
  have hL2 : (layerToUnitary (thereLayerTwoShifted (d := d) hgs)
      (forall_isUnitary_thereLayerTwoShifted hgs)).op =
      S * ((gs.flatMap there).map fun h ↦ h.gate₂ (d := d)).prod * S := by
    refine (op_layerToUnitary_ofList _ _ _ _ _ (forall_isUnitary_thereLayerTwoShifted hgs)).trans ?_
    rw [List.mul_prod_mul_of_mul_eq_one hSS hSS, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun h _ ↦ ?_)
    change S * h.gate₂ (d := d) * Sᴴ = S * h.gate₂ (d := d) * S
    rw [hSstar]
  rw [thereUnitary, UnitaryCircuit.op_comp, UnitaryCircuit.op_comp, UnitaryCircuit.op_comp,
    hB, hL1, hL2, Matrix.mul_one]
  calc S * (S * ((gs.flatMap there).map fun h ↦ h.gate₂ (d := d)).prod * S) *
        (S * ((gs.flatMap there).map fun h ↦ h.gate₁ (d := d)).prod)
      = (S * S) * ((gs.flatMap there).map fun h ↦ h.gate₂ (d := d)).prod * (S * S) *
          ((gs.flatMap there).map fun h ↦ h.gate₁ (d := d)).prod := by
        simp only [Matrix.mul_assoc]
    _ = ((gs.flatMap there).map fun h ↦ h.gate₂ (d := d)).prod *
          ((gs.flatMap there).map fun h ↦ h.gate₁ (d := d)).prod := by
        rw [hSS, Matrix.one_mul, Matrix.mul_one]

theorem op_backUnitary :
    (backUnitary (d := d) hgs).op =
      ((gs.flatMap back).map fun h ↦ h.gate₂ (d := d)).prod *
        ((gs.flatMap back).map fun h ↦ h.gate₁ (d := d)).prod * (gs.map localGate).prod := by
  set S := sitePermOp (α := Fin d) (bridgePerm gs)
  have hSS : S * S = 1 := by rw [sitePermOp_mul, bridgePerm_mul_self hgs, sitePermOp_one]
  have hSstar : Sᴴ = S := by rw [conjTranspose_sitePermOp, bridgePerm_inv hgs]
  have hB : (layerToUnitary (bridgeLayer (d := d) hgs) (forall_isUnitary_bridgeLayer hgs)).op =
      S := by
    obtain ⟨i⟩ := (Layer.nonempty_unique_index_of_forall_isUnitary
      (forall_isUnitary_bridgeLayer (d := d) hgs)).map fun u ↦ u.default
    rw [layerToUnitary, UnitaryCircuit.op_ofLayer _ _ i, kraus_bridgeLayer]
  have hLoc : (layerToUnitary (localLayer (d := d) hgs)
      (forall_isUnitary_localLayer hgs)).op = (gs.map localGate).prod :=
    op_layerToUnitary_ofList _ _ _ _ _ (forall_isUnitary_localLayer hgs)
  have hL1 : (layerToUnitary (backLayerOneShifted (d := d) hgs)
      (forall_isUnitary_backLayerOneShifted hgs)).op =
      S * ((gs.flatMap back).map fun h ↦ h.gate₁ (d := d)).prod * S := by
    refine (op_layerToUnitary_ofList _ _ _ _ _ (forall_isUnitary_backLayerOneShifted hgs)).trans ?_
    rw [List.mul_prod_mul_of_mul_eq_one hSS hSS, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun h _ ↦ ?_)
    change S * h.gate₁ (d := d) * Sᴴ = S * h.gate₁ (d := d) * S
    rw [hSstar]
  have hL2 : (layerToUnitary (backLayerTwo (d := d) hgs)
      (forall_isUnitary_backLayerTwo hgs)).op =
      ((gs.flatMap back).map fun h ↦ h.gate₂ (d := d)).prod :=
    op_layerToUnitary_ofList _ _ _ _ _ (forall_isUnitary_backLayerTwo hgs)
  rw [backUnitary, UnitaryCircuit.op_comp, UnitaryCircuit.op_comp, UnitaryCircuit.op_comp,
    UnitaryCircuit.op_comp, hB, hLoc, hL1, hL2]
  calc ((gs.flatMap back).map fun h ↦ h.gate₂ (d := d)).prod *
        (S * (S * ((gs.flatMap back).map fun h ↦ h.gate₁ (d := d)).prod * S) *
          (S * (gs.map localGate).prod))
      = ((gs.flatMap back).map fun h ↦ h.gate₂ (d := d)).prod *
          ((S * S) * ((gs.flatMap back).map fun h ↦ h.gate₁ (d := d)).prod * (S * S) *
            (gs.map localGate).prod) := by
        simp only [Matrix.mul_assoc]
    _ = ((gs.flatMap back).map fun h ↦ h.gate₂ (d := d)).prod *
          ((gs.flatMap back).map fun h ↦ h.gate₁ (d := d)).prod * (gs.map localGate).prod := by
        rw [hSS, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]

/-- **Bridged teleportation rounds for a layer of disjoint logical stretches.** Total depth is at
most `9` on `Geometry.ring (3 * M)`, preserving arbitrary quantum data on all intermediate data
sites. -/
noncomputable def disjointRounds :
    Circuit (Geometry.ring (3 * M)) KrausGate
      (Qudits (Fin (3 * M)) d) (Qudits (Fin (3 * M)) d) :=
  ((thereUnitary hgs).toCircuit.comp
    (Circuit.measureCorrect (measuredSites (gs.flatMap there))
      fun m i ↦ star (chainFrame (gs.flatMap there)
        (extendOutcome (gs.flatMap there) m) i))).comp
  ((backUnitary hgs).toCircuit.comp
    (Circuit.measureCorrect (measuredSites (gs.flatMap back))
      fun m i ↦ star (chainFrame (gs.flatMap back)
        (extendOutcome (gs.flatMap back) m) i)))

/-- The bridged teleportation rounds for a disjoint-stretch layer have depth at most `9`. -/
theorem depth_disjointRounds_le : (disjointRounds (d := d) hgs).depth ≤ 9 := by
  refine (Circuit.depth_comp _ _).trans ?_
  have h1 : ((thereUnitary (d := d) hgs).toCircuit.comp
      (Circuit.measureCorrect (measuredSites (gs.flatMap there))
        fun m i ↦ star (chainFrame (gs.flatMap there)
          (extendOutcome (gs.flatMap there) m) i))).depth ≤ 4 := by
    refine (Circuit.depth_comp _ _).trans ?_
    rw [Circuit.depth_measureCorrect, add_zero]
    exact depth_thereUnitary_le hgs
  have h2 : ((backUnitary (d := d) hgs).toCircuit.comp
      (Circuit.measureCorrect (measuredSites (gs.flatMap back))
        fun m i ↦ star (chainFrame (gs.flatMap back)
          (extendOutcome (gs.flatMap back) m) i))).depth ≤ 5 := by
    refine (Circuit.depth_comp _ _).trans ?_
    rw [Circuit.depth_measureCorrect, add_zero]
    exact depth_backUnitary_le hgs
  omega

/-- The bridged teleportation rounds form a measurement circuit. -/
theorem forall_disjointRounds :
    (disjointRounds (d := d) hgs).Forall KrausGate.ev KrausFamily.IsUnitaryOrMeasurement :=
  (((thereUnitary hgs).forall_isUnitary.mono fun _ hK ↦ Or.inl hK).comp _
    (Circuit.forall_measureCorrect _ fun _ _ ↦
      Unitary.star_mem (chainFrame_mem_unitaryGroup _ _ _))).comp _
  (((backUnitary hgs).forall_isUnitary.mono fun _ hK ↦ Or.inl hK).comp _
    (Circuit.forall_measureCorrect _ fun _ _ ↦
      Unitary.star_mem (chainFrame_mem_unitaryGroup _ _ _)))

omit [NeZero d] in
include hgs in
private theorem sitePerm_there_eq_symm :
    sitePerm (gs.flatMap there) = (sitePerm (gs.flatMap back)).symm := by
  have hphys := pairwise_disjoint_physSpan hgs
  refine Equiv.ext fun i ↦ ?_
  rw [Equiv.eq_symm_apply]
  by_cases hi : ∃ g ∈ gs, i ∈ g.physSpan
  · obtain ⟨g, hg, hi⟩ := hi
    have hmem : sitePerm g.there i ∈ g.physSpan :=
      Equiv.Perm.apply_mem_of_forall_notMem (S := (g.physSpan : Set (Fin (3 * M))))
        (fun j hj ↦ sitePerm_apply_of_notMem fun hj' ↦ hj (g.allSites_there_subset_physSpan hj')) hi
    rw [sitePerm_flatMap_apply (fun g _ ↦ g.allSites_there_subset_physSpan) hphys hg hi,
      sitePerm_flatMap_apply (fun g _ ↦ g.allSites_back_subset_physSpan) hphys hg hmem,
      g.sitePerm_back_eq_inv]
    simp
  · push Not at hi
    rw [sitePerm_flatMap_apply_of_notMem (fun g _ ↦ g.allSites_there_subset_physSpan) hi,
      sitePerm_flatMap_apply_of_notMem (fun g _ ↦ g.allSites_back_subset_physSpan) hi]

omit [NeZero d] in
include hgs in
private theorem sitePermOp_back_mul_localGates_mul_there :
    sitePermOp (α := Fin d) (sitePerm (gs.flatMap back)) * (gs.map localGate).prod *
      sitePermOp (α := Fin d) (sitePerm (gs.flatMap there)) = (gs.map op).prod := by
  have hphys := pairwise_disjoint_physSpan hgs
  set σ := sitePerm (gs.flatMap back)
  have hPQ : sitePermOp (α := Fin d) σ * sitePermOp σ⁻¹ = 1 := by
    rw [sitePermOp_mul, mul_inv_cancel, sitePermOp_one]
  have hQP : sitePermOp (α := Fin d) σ⁻¹ * sitePermOp σ = 1 := by
    rw [sitePermOp_mul, inv_mul_cancel, sitePermOp_one]
  rw [sitePerm_there_eq_symm hgs, show σ.symm = σ⁻¹ from rfl,
    List.mul_prod_mul_of_mul_eq_one hQP hPQ, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun g hg ↦ ?_)
  rw [Function.comp_apply, localGate, ← conjTranspose_sitePermOp,
    sitePermOp_mul_placeAlong_mul_conjTranspose, op]
  have hback : ∀ {i}, i ∈ g.physSpan → σ i = sitePerm g.back i := fun hi ↦
    sitePerm_flatMap_apply (fun g _ ↦ g.allSites_back_subset_physSpan) hphys hg hi
  have hσ : ∀ t, ((Function.Embedding.embFinTwo g.near_ne_dataSite_far).trans
      (Equiv.toEmbedding σ)) t = Function.Embedding.embFinTwo g.dataSite_a_ne_far t := by
    intro t
    fin_cases t
    · change σ g.near = dataSite g.a
      rw [hback (g.cell_near_subset_physSpan (by rw [Geometry.ring_cell]; simp)),
        g.sitePerm_back_near]
    · change σ (dataSite g.far) = dataSite g.far
      have hfar_mem : dataSite g.far ∈ g.physSpan := by
        rw [far, dataSite_add_natCast]
        exact g.dataSite_add_mem_physSpan le_rfl
      rw [hback hfar_mem, g.sitePerm_back_dataSite_far]
  rw [Function.Embedding.ext hσ]

/-- **Constant-depth implementation of disjoint logical stretches preserving intermediate data.**
On `Geometry.ring (3 * M)`, `disjointRounds` (depth at most `9`) implements `(gs.map op).prod` on
all vectors carrying `|0⟩` at the ancilla sites `ancillaSites M`, with arbitrary quantum states on
all logical data sites. -/
theorem isImplementationOn_disjointRounds :
    (disjointRounds (d := d) hgs).IsImplementationOn KrausGate.ev
      {v | IsZeroOn (ancillaSites M) v} (gs.map op).prod := by
  have hphys := pairwise_disjoint_physSpan hgs
  have h1 := isImplementationOn_comp_measureCorrect_of_op (valid_there_flatMap hgs)
    (thereUnitary (d := d) hgs) (op_thereUnitary hgs)
  have h2 := isImplementationOn_comp_measureCorrect_of_op (valid_back_flatMap hgs)
    (backUnitary (d := d) hgs) (op_backUnitary hgs)
  simp only [Matrix.mul_one] at h1
  have h1' := h1.mono (E' := {v | IsZeroOn (ancillaSites M) v}) fun v hv ↦ by
    change IsZeroOn (pairSites (gs.flatMap there)) (1 *ᵥ v)
    rw [one_mulVec]
    refine hv.mono fun i hi ↦ ?_
    obtain ⟨g, _, hig⟩ := mem_pairSites_flatMap.mp hi
    exact g.pairSites_there_subset_ancillaSites hig
  have hmid : ∀ v ∈ {v : Config (Qudits (Fin (3 * M)) d) → ℂ | IsZeroOn (ancillaSites M) v},
      sitePermOp (sitePerm (gs.flatMap there)) *ᵥ v ∈
        {w | IsZeroOn (pairSites (gs.flatMap back)) ((gs.map localGate).prod *ᵥ w)} := by
    intro v hv
    -- After the forward chains, `pairSites (gs.flatMap back)` carries `|0⟩`.
    have hzero : IsZeroOn (pairSites (gs.flatMap back))
        (sitePermOp (sitePerm (gs.flatMap there)) *ᵥ v) := by
      refine hv.sitePermOp_mulVec_of_mapsTo fun x hx hmem ↦ hx ?_
      obtain ⟨g, hg, hmem_g⟩ := mem_pairSites_flatMap.mp hmem
      have hy_phys : sitePerm (gs.flatMap there) x ∈ g.physSpan :=
        g.allSites_back_subset_physSpan (pairSites_subset_allSites hmem_g)
      have hback_y : sitePerm (gs.flatMap back) (sitePerm (gs.flatMap there) x) = x := by
        rw [sitePerm_there_eq_symm hgs]
        simp
      have hx_eq : x = sitePerm g.back (sitePerm (gs.flatMap there) x) :=
        hback_y.symm.trans (sitePerm_flatMap_apply (fun g _ ↦ g.allSites_back_subset_physSpan)
          hphys hg hy_phys)
      rw [hx_eq]
      exact g.sitePerm_back_mem_ancillaSites_of_mem_pairSites hmem_g
    -- Next show `(gs.map localGate).prod` is supported outside `pairSites (gs.flatMap back)`.
    have : Std.Symm fun g g' : DataLongRangeGate d M ↦ Disjoint g.physSpan g'.physSpan :=
      ⟨fun _ _ h ↦ h.symm⟩
    refine hzero.mulVec_of_mem_supportedOperators disjoint_compl_right
      (list_prod_mem fun A hA ↦ ?_)
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hA
    refine supportedOperators_mono (fun i hi ↦ Finset.mem_compl.mpr fun hi' ↦ ?_)
      g'.localGate_mem_supportedOperators
    obtain ⟨g, hg, hi_g⟩ := mem_pairSites_flatMap.mp hi'
    by_cases hgg : g = g'
    · subst hgg
      exact Finset.disjoint_left.mp g.disjoint_pairSites_back_cell_near hi_g hi
    · exact Finset.disjoint_left.mp (hphys.forall hg hg' hgg)
        (g.allSites_back_subset_physSpan (pairSites_subset_allSites hi_g))
        (g'.cell_near_subset_physSpan hi)
  have hcomp := h1'.comp h2 hmid
  rw [sitePermOp_back_mul_localGates_mul_there hgs] at hcomp
  exact hcomp

end DisjointLayer

/-! ### Sequential layers and arbitrarily overlapping bounded-multiplicity schedules -/

section Overlapping

variable [NeZero d]

/-- Sequential composition of pairwise-disjoint logical-stretch layers on `Geometry.ring (3 * M)`,
executing the tail before the head so that the implemented operator is
`(layers.flatten.map op).prod`. -/
noncomputable def layerRounds :
    (layers : List (List (DataLongRangeGate d M))) →
    (∀ L ∈ layers, L.Pairwise fun g g' ↦ Disjoint g.logicalSpan g'.logicalSpan) →
    Circuit (Geometry.ring (3 * M)) KrausGate
      (Qudits (Fin (3 * M)) d) (Qudits (Fin (3 * M)) d)
  | [], _ => Circuit.done _
  | L :: rest, hl =>
      (layerRounds rest fun L' hL' ↦ hl L' (List.mem_cons_of_mem _ hL')).comp
        (disjointRounds (hl L List.mem_cons_self))

/-- The sequential composition of `m` layers has depth at most `9m`. -/
theorem depth_layerRounds_le (layers : List (List (DataLongRangeGate d M)))
    (hl : ∀ L ∈ layers, L.Pairwise fun g g' ↦ Disjoint g.logicalSpan g'.logicalSpan) :
    (layerRounds (d := d) layers hl).depth ≤ 9 * layers.length := by
  induction layers with
  | nil => exact Nat.zero_le _
  | cons L rest ih =>
    refine (Circuit.depth_comp _ _).trans ?_
    have h1 := ih fun L' hL' ↦ hl L' (List.mem_cons_of_mem _ hL')
    have h2 := depth_disjointRounds_le (d := d) (hl L List.mem_cons_self)
    rw [List.length_cons]
    omega

/-- The sequential composition of layers is a measurement circuit. -/
theorem forall_layerRounds (layers : List (List (DataLongRangeGate d M)))
    (hl : ∀ L ∈ layers, L.Pairwise fun g g' ↦ Disjoint g.logicalSpan g'.logicalSpan) :
    (layerRounds (d := d) layers hl).Forall KrausGate.ev KrausFamily.IsUnitaryOrMeasurement := by
  induction layers with
  | nil => trivial
  | cons L rest ih =>
    exact (ih fun L' hL' ↦ hl L' (List.mem_cons_of_mem _ hL')).comp _ (forall_disjointRounds _)

/-- Because every gate acts only on data sites (`3j ∉ ancillaSites M`), every sequential
composition of disjoint-stretch layers preserves `|0⟩` on all ancilla sites and implements
`(layers.flatten.map op).prod`. -/
theorem isImplementationOn_layerRounds (layers : List (List (DataLongRangeGate d M)))
    (hl : ∀ L ∈ layers, L.Pairwise fun g g' ↦ Disjoint g.logicalSpan g'.logicalSpan) :
    (layerRounds (d := d) layers hl).IsImplementationOn KrausGate.ev
      {v | IsZeroOn (ancillaSites M) v} (layers.flatten.map op).prod := by
  induction layers with
  | nil =>
    simpa [layerRounds] using Circuit.isImplementationOn_done (Γ := Geometry.ring (3 * M))
      (G := KrausGate) (ev := KrausGate.ev) (X := Qudits (Fin (3 * M)) d)
      {v | IsZeroOn (ancillaSites M) v}
  | cons L rest ih =>
    have hrest := ih fun L' hL' ↦ hl L' (List.mem_cons_of_mem _ hL')
    have hL := isImplementationOn_disjointRounds (d := d) (hl L List.mem_cons_self)
    have hpres : ∀ v ∈ {v : Config (Qudits (Fin (3 * M)) d) → ℂ | IsZeroOn (ancillaSites M) v},
        (rest.flatten.map op).prod *ᵥ v ∈ {w | IsZeroOn (ancillaSites M) w} := by
      intro v hv
      refine hv.mulVec_of_mem_supportedOperators disjoint_compl_right
        (list_prod_mem fun A hA ↦ ?_)
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hA
      exact supportedOperators_mono
        (Finset.subset_compl_iff_disjoint_right.mpr g.disjoint_endpoints_ancillaSites)
        g.op_mem_supportedOperators
    have hcomp := hrest.comp hL hpres
    simpa [layerRounds, List.flatten_cons, List.map_append, List.prod_append] using hcomp

omit [NeZero d] in
private theorem pairwise_commute_op {gs : List (DataLongRangeGate d M)}
    (hsupp : gs.Pairwise fun g g' ↦ Disjoint ({g.a, g.far} : Finset (Fin M)) {g'.a, g'.far}) :
    (gs.map op).Pairwise Commute := by
  rw [List.pairwise_map]
  refine hsupp.imp fun {g g'} h ↦
    commute_of_mem_supportedOperators_of_disjoint g.op_mem_supportedOperators
      g'.op_mem_supportedOperators ?_
  rw [Finset.disjoint_left] at h ⊢
  intro i hi hi'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'
  rcases hi with rfl | rfl <;> rcases hi' with hi' | hi'
  · exact h (Finset.mem_insert_self g.a {g.far}) (by rw [dataSite_injective hi']; simp)
  · exact h (Finset.mem_insert_self g.a {g.far}) (by rw [dataSite_injective hi']; simp)
  · exact h (Finset.mem_insert_of_mem (Finset.mem_singleton_self g.far))
      (by rw [dataSite_injective hi']; simp)
  · exact h (Finset.mem_insert_of_mem (Finset.mem_singleton_self g.far))
      (by rw [dataSite_injective hi']; simp)

/-- **Overlapping long-range gates in constant depth (non-wrapping case).** For any list of
two-site gates on pairwise disjoint pairs of data sites whose stretches do not contain `0`, if
every logical site lies in at most `k` stretches, then a measurement circuit on
`Geometry.ring (3 * M)` of depth at most `9k` implements `(gs.map op).prod` on all vectors
carrying `|0⟩` at `ancillaSites M`.

Source: arXiv:2307.01696, paragraph "Tree-RG circuit with measurements". -/
theorem exists_overlapping_rounds_of_notMem_zero {k : ℕ} (gs : List (DataLongRangeGate d M))
    (h0 : ∀ g ∈ gs, (0 : Fin M) ∉ g.logicalSpan)
    (hcov : ∀ i : Fin M, (gs.filter fun g ↦ decide (i ∈ g.logicalSpan)).length ≤ k)
    (hsupp : gs.Pairwise fun g g' ↦ Disjoint ({g.a, g.far} : Finset (Fin M)) {g'.a, g'.far}) :
    ∃ c : Circuit (Geometry.ring (3 * M)) KrausGate
        (Qudits (Fin (3 * M)) d) (Qudits (Fin (3 * M)) d),
      c.Forall KrausGate.ev KrausFamily.IsUnitaryOrMeasurement ∧
      c.depth ≤ 9 * k ∧
      c.IsImplementationOn KrausGate.ev {v | IsZeroOn (ancillaSites M) v} (gs.map op).prod := by
  obtain ⟨layers, hlen, hdisj, hperm⟩ := exists_disjoint_arc_layers_of_notMem_zero
    (fun g : DataLongRangeGate d M ↦ g.a) (fun g ↦ g.sep) gs h0 hcov
  refine ⟨layerRounds layers hdisj, forall_layerRounds layers hdisj,
    (depth_layerRounds_le layers hdisj).trans (Nat.mul_le_mul_left 9 hlen), ?_⟩
  have hprod : (layers.flatten.map op).prod = (gs.map op).prod :=
    ((hperm.symm.map op).prod_eq' (pairwise_commute_op hsupp)).symm
  rw [← hprod]
  exact isImplementationOn_layerRounds layers hdisj

/-- **Overlapping and crossing long-range gates in constant depth.** For any list of two-site gates
on pairwise disjoint pairs of data sites (at arbitrary odd or even separations, with stretches
allowed to wrap, cross, or nest), if every logical site lies in at most `k` stretches, then a
measurement circuit on `Geometry.ring (3 * M)` of depth at most `18k` implements `(gs.map op).prod`
on all vectors carrying `|0⟩` at `ancillaSites M`, without postselection.

Source: arXiv:2307.01696, paragraph "Tree-RG circuit with measurements". -/
theorem exists_overlapping_rounds {k : ℕ} (gs : List (DataLongRangeGate d M))
    (hcov : ∀ i : Fin M, (gs.filter fun g ↦ decide (i ∈ g.logicalSpan)).length ≤ k)
    (hsupp : gs.Pairwise fun g g' ↦ Disjoint ({g.a, g.far} : Finset (Fin M)) {g'.a, g'.far}) :
    ∃ c : Circuit (Geometry.ring (3 * M)) KrausGate
        (Qudits (Fin (3 * M)) d) (Qudits (Fin (3 * M)) d),
      c.Forall KrausGate.ev KrausFamily.IsUnitaryOrMeasurement ∧
      c.depth ≤ 18 * k ∧
      c.IsImplementationOn KrausGate.ev {v | IsZeroOn (ancillaSites M) v} (gs.map op).prod := by
  obtain ⟨layers, hlen, hdisj, hperm⟩ := exists_disjoint_arc_layers
    (fun g : DataLongRangeGate d M ↦ g.a) (fun g ↦ g.sep) gs hcov
  refine ⟨layerRounds layers hdisj, forall_layerRounds layers hdisj,
    (depth_layerRounds_le layers hdisj).trans (by omega), ?_⟩
  have hprod : (layers.flatten.map op).prod = (gs.map op).prod :=
    ((hperm.symm.map op).prod_eq' (pairwise_commute_op hsupp)).symm
  rw [← hprod]
  exact isImplementationOn_layerRounds layers hdisj

end Overlapping

end DataLongRangeGate

end QuantumCircuit
