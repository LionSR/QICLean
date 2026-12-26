/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Embedding
public import QICLean.Circuit.Protocol.Teleportation.RegisterGates

/-!
# Layers of gates between distant sites in constant depth with measurements

The paragraph "Tree-RG circuit with measurements" of arXiv:2307.01696 observes that the
isometries of eq. (16) "act on a constant number of sites which, although spatially separated,
can be teleported at neighboring registers with a constant overhead", so that "every isometry in
eq. (16) takes constant time using measurement". This file proves this for a whole layer of
two-site gates on pairwise disjoint stretches of the ring.

A *long-range gate* (`QuantumCircuit.LongRangeGate`) is a two-site unitary `u` on the sites `a`
and `a + 2L + 1` of the ring, with `2L + 1 < N`. Every long-range gate is a register gate of
width one (`QuantumCircuit.LongRangeGate.toRegisterGate`), with the same stretch, interior, and
operator (`QuantumCircuit.LongRangeGate.toRegisterGate_op`). For a list of long-range gates
whose stretches `a, a + 1, …, a + 2L + 1` are pairwise disjoint, the width-one register-gate
circuit (`QuantumCircuit.LongRangeGate.rounds`) teleports the content of `a` to `a + 2L`, applies
the two-site unitaries `u` in parallel on the neighbouring pairs `{a + 2L, a + 2L + 1}` in depth
at most `1`, and teleports the content of `a + 2L` back to `a`, giving total depth at most `5`
(`QuantumCircuit.LongRangeGate.depth_rounds_le`). On the vectors with `|0⟩` at the `2L` sites
strictly between `a` and `a + 2L + 1` for every gate, the circuit implements the product of the
gates `u` at the sites `a`, `a + 2L + 1` (`QuantumCircuit.LongRangeGate.isImplementationOn_rounds`).
No outcome is post-selected, and the depth does not depend on the distances `2L + 1` nor on the
number of gates.

The odd-separation and disjoint-stretch restrictions of this core layer are lifted in
`QICLean/Circuit/Protocol/Teleportation/GeneralLongRangeGates.lean` (arbitrary odd or even
separations on `Geometry.ring N` in depth at most `7`, plus sequential composition of
non-interfering layers and circular-arc scheduling) and in
`QICLean/Circuit/Protocol/Teleportation/OverlappingLongRangeGates.lean` (arbitrarily overlapping,
crossing, or nested bounded-multiplicity layers in constant depth with two ancillas per data site;
see `docs/paper-gaps/mswc24_teleportation_scope.tex`).

## Main definitions

* `QuantumCircuit.LongRangeGate`, `QuantumCircuit.LongRangeGate.op`,
  `QuantumCircuit.LongRangeGate.toRegisterGate`.
* `QuantumCircuit.LongRangeGate.rounds` — the measurement circuit applying a layer of long-range
  gates.

## Main results

* `QuantumCircuit.LongRangeGate.toRegisterGate_op`,
  `QuantumCircuit.LongRangeGate.pairwise_disjoint_toRegisterGate` — identification of a long-range
  gate with a register gate of width one.
* `QuantumCircuit.LongRangeGate.depth_rounds_le` — the circuit has depth at most `5`.
* `QuantumCircuit.LongRangeGate.isImplementationOn_rounds`.

The declarations restate `TNLean/Circuit/Teleportation/LongRangeGates.lean` at commit
`414a18fb88` (Apache-2.0). The changes: the gates on the ring are placements along injections
`ManyBody.placeAlong`, in place of TNLean's `embedOp`; the parallel-chain lemmas live in
`QICLean.Circuit.Protocol.Teleportation.Chains`; and the circuit `rounds` is the width-one,
local-depth-one case of `QuantumCircuit.RegisterGate.rounds`, of depth at most `5`.

## References

* arXiv:2307.01696 (Malz, Styliaris, Wei, Cirac), eq. (16) and paragraph "Tree-RG circuit with
  measurements".
-/

@[expose] public section

open Matrix ManyBody

namespace QuantumCircuit

/-! ### Long-range gates -/

variable {d N : ℕ} [NeZero N]

/-- A *long-range gate*: a two-site unitary `u` acting on the sites `a` and `a + 2L + 1` of the
ring, with `2L + 1 < N`.

Source: arXiv:2307.01696, paragraph "Tree-RG circuit with measurements" (isometries acting on
"a constant number of sites which, although spatially separated, can be teleported at
neighboring registers"). -/
structure LongRangeGate (d N : ℕ) [NeZero N] where
  /-- The first site of the gate. -/
  a : Fin N
  /-- The number of hops of the chain from `a` to `a + 2L`. -/
  L : ℕ
  lt : 2 * L + 1 < N
  /-- The two-site unitary, acting on the sites `a` and `a + 2L + 1`. -/
  u : Matrix (Config (Qudits (Fin 2) d)) (Config (Qudits (Fin 2) d)) ℂ
  u_mem_unitaryGroup : u ∈ unitaryGroup (Config (Qudits (Fin 2) d)) ℂ

namespace LongRangeGate

open Fin.NatCast

section

variable (g : LongRangeGate d N)

/-- The far site `a + 2L + 1` of the gate. -/
def far : Fin N := g.a + ((2 * g.L + 1 : ℕ) : Fin N)

/-- The long-range gate viewed as a register gate of width one on `{a}` and `{a + 2L + 1}`. -/
def toRegisterGate : RegisterGate d N 1 :=
  ⟨g.a, g.L, by have := g.lt; omega, g.u⟩

/-- The stretch `a, a + 1, …, a + 2L + 1` of the gate. -/
def span : Finset (Fin N) := g.toRegisterGate.span

/-- The `2L` sites `a + 1, …, a + 2L` strictly between the two sites of the gate. -/
def interior : Finset (Fin N) := g.toRegisterGate.interior

theorem mem_span {i : Fin N} : i ∈ g.span ↔ ∃ j ≤ 2 * g.L + 1, i = g.a + (j : Fin N) := by
  simp only [span, RegisterGate.mem_span, toRegisterGate]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, by omega, h⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, by omega, h⟩⟩

theorem mem_interior {i : Fin N} :
    i ∈ g.interior ↔ ∃ j, 1 ≤ j ∧ j ≤ 2 * g.L ∧ i = g.a + (j : Fin N) := by
  simp only [interior, RegisterGate.interior, RegisterGate.mem_zone, toRegisterGate]
  exact ⟨fun ⟨j, h1, h2, h⟩ ↦ ⟨j, h1, by omega, h⟩, fun ⟨j, h1, h2, h⟩ ↦ ⟨j, h1, by omega, h⟩⟩

theorem a_ne_far : g.a ≠ g.far := by
  intro h
  refine add_natCast_ne g.a (j := 0) (k := 2 * g.L + 1) (by have := g.lt; omega) g.lt
    (by omega) ?_
  rw [Nat.cast_zero, add_zero]
  exact h

omit [NeZero N] in
/-- The image of `Finset.univ` under `Function.Embedding.embFinTwo h` is `{k, k'}`. -/
theorem map_embFinTwo {k k' : Fin N} (h : k ≠ k') :
    Finset.univ.map (Function.Embedding.embFinTwo h) = {k, k'} := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.exists_fin_two,
    Function.Embedding.embFinTwo_apply_zero, Function.Embedding.embFinTwo_apply_one,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The gate on the ring: `u` at the sites `a` and `a + 2L + 1`. -/
noncomputable def op : Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ :=
  placeAlong (Function.Embedding.embFinTwo g.a_ne_far) g.u

/-- Viewing a long-range gate as a register gate of width one preserves its operator on the ring. -/
theorem toRegisterGate_op : g.toRegisterGate.op = g.op := by
  have hsites : g.toRegisterGate.sitesEmb = Function.Embedding.embFinTwo g.a_ne_far := by
    refine Function.Embedding.ext fun t ↦ ?_
    fin_cases t
    · simp [toRegisterGate, RegisterGate.sitesEmb, RegisterGate.sites, RegisterGate.offset,
        Function.Embedding.embFinTwo_apply_zero]
    · simp [toRegisterGate, RegisterGate.sitesEmb, RegisterGate.sites, RegisterGate.offset,
        Function.Embedding.embFinTwo_apply_one, far, add_comm]
  unfold RegisterGate.op op
  rw [hsites]
  rfl

theorem op_mem_unitaryGroup : g.op ∈ unitaryGroup (Config (Qudits (Fin N) d)) ℂ :=
  placeAlong_mem_unitaryGroup _ g.u_mem_unitaryGroup

/-- The gate acts on its two sites `a` and `a + 2L + 1`. -/
theorem op_mem_supportedOperators :
    g.op ∈ supportedOperators (Qudits (Fin N) d) {g.a, g.far} := by
  rw [← map_embFinTwo g.a_ne_far]
  exact placeAlong_mem_supportedOperators _ _

theorem far_mem_span : g.far ∈ g.span :=
  g.mem_span.mpr ⟨2 * g.L + 1, le_rfl, rfl⟩

theorem interior_subset_span : g.interior ⊆ g.span :=
  g.toRegisterGate.zone_subset_span le_rfl

end

/-! ### Layers of long-range gates -/

section Layer

variable {gs : List (LongRangeGate d N)}
  (hgs : gs.Pairwise fun g g' ↦ Disjoint g.span g'.span)

include hgs in
/-- Long-range gates on pairwise disjoint stretches yield register gates of width one on pairwise
disjoint stretches. -/
theorem pairwise_disjoint_toRegisterGate :
    (gs.map toRegisterGate).Pairwise fun g g' ↦ Disjoint g.span g'.span :=
  List.pairwise_map.mpr hgs

private theorem isGateProduct_u (g : LongRangeGate d N) :
    IsGateProduct (Geometry.graph (SimpleGraph.pathGraph (1 + 1))) 1 g.u := by
  refine IsGateProduct.of_mem_supportedOperators
    (b := Geometry.pathCell (n := 1 + 1) (p := (0 : Fin 2)) (p' := (1 : Fin 2)) rfl)
    g.u_mem_unitaryGroup ?_
  rw [Geometry.pathCell_cell, show ({(0 : Fin 2), 1} : Finset (Fin 2)) = Finset.univ by decide,
    supportedOperators_univ]
  trivial

include hgs in
theorem isUnitaryCircuit_localProd :
    IsUnitaryCircuit (Geometry.ring N) 1 (RegisterGate.localProd (gs.map toRegisterGate)) :=
  RegisterGate.isUnitaryCircuit_localProd (pairwise_disjoint_toRegisterGate hgs) fun g hg ↦ by
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hg
    exact isGateProduct_u g

variable [NeZero d]

/-- The measurement circuit applying a layer of long-range gates: the forward teleportation round
moving each `a` to `a + 2L`, the local unitary layer on the neighbouring pairs
`{a + 2L, a + 2L + 1}`, and the backward teleportation round returning each `a + 2L` to `a`.

Source: arXiv:2307.01696, paragraph "Tree-RG circuit with measurements". -/
noncomputable def rounds :
    Circuit (Geometry.ring N) KrausGate (Qudits (Fin N) d) (Qudits (Fin N) d) :=
  RegisterGate.rounds (pairwise_disjoint_toRegisterGate hgs)
    (isUnitaryCircuit_localProd hgs).choose

/-- The circuit has depth at most `5`, whatever the distances and the number of gates. -/
theorem depth_rounds_le : (rounds (d := d) hgs).depth ≤ 5 := by
  unfold rounds
  have h₁ := RegisterGate.depth_rounds_le (pairwise_disjoint_toRegisterGate hgs)
    (isUnitaryCircuit_localProd (d := d) hgs).choose
  have h₂ := (isUnitaryCircuit_localProd (d := d) hgs).choose_spec.1
  omega

/-- The circuit is a measurement circuit. -/
theorem forall_rounds :
    (rounds (d := d) hgs).Forall KrausGate.ev KrausFamily.IsUnitaryOrMeasurement :=
  RegisterGate.forall_rounds (pairwise_disjoint_toRegisterGate hgs)
    (isUnitaryCircuit_localProd hgs).choose

/-- **A layer of long-range gates in constant depth with measurements.** For long-range gates
on pairwise disjoint stretches, the circuit `rounds`, of depth at most `5`, implements the
product of the gates on the vectors with `|0⟩` at the `2L` sites strictly between the two sites
of every gate: whatever the outcomes, every output is a scalar multiple of the product of the
gates `u` at the sites `a`, `a + 2L + 1` applied to the input. No outcome is post-selected.

Source: arXiv:2307.01696, paragraph "Tree-RG circuit with measurements" ("Isometries ... act on
a constant number of sites which, although spatially separated, can be teleported at
neighboring registers with a constant overhead ... Therefore every isometry ... takes constant
time using measurement"). -/
theorem isImplementationOn_rounds :
    (rounds (d := d) hgs).IsImplementationOn KrausGate.ev
      {v | ∀ g ∈ gs, IsZeroOn g.interior v} (gs.map op).prod := by
  have h := RegisterGate.isImplementationOn_rounds (pairwise_disjoint_toRegisterGate hgs)
    (isUnitaryCircuit_localProd (d := d) hgs).choose_spec.2
  have hop : ((gs.map toRegisterGate).map RegisterGate.op).prod = (gs.map op).prod := by
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun g _ ↦ g.toRegisterGate_op)
  rw [hop] at h
  exact h.mono fun v hv g hg ↦ by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact hv g' hg'

end Layer

end LongRangeGate

end QuantumCircuit
