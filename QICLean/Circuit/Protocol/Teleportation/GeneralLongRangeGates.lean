/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Geometry.RingArcScheduling
public import QICLean.Circuit.Protocol.Teleportation.LongRangeGates

/-!
# Long-range gates at arbitrary separations

This file lifts the odd-separation restriction of
`QICLean/Circuit/Protocol/Teleportation/LongRangeGates.lean`, reusing the ring-arc definitions
from `QICLean/Circuit/Geometry/RingArcScheduling.lean`.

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

## Main definitions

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

@[expose] public section

open Matrix ManyBody

namespace QuantumCircuit

open Fin.NatCast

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

/-- The gate on the ring: `u` at the sites `a` and `a + sep`. -/
noncomputable def op : Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ :=
  placeAlong (Function.Embedding.embFinTwo g.a_ne_far) g.u

theorem op_mem_unitaryGroup : g.op ∈ unitaryGroup (Config (Qudits (Fin N) d)) ℂ :=
  placeAlong_mem_unitaryGroup _ g.u_mem_unitaryGroup

/-- The gate acts on its two sites `a` and `a + sep`. -/
theorem op_mem_supportedOperators :
    g.op ∈ supportedOperators (Qudits (Fin N) d) {g.a, g.far} := by
  rw [← LongRangeGate.map_embFinTwo g.a_ne_far]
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
