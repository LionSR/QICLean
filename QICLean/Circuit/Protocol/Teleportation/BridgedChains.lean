/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Geometry.Subsets
import QICLean.Circuit.Protocol.Teleportation.GeneralLongRangeGates

/-!
# Bridged skip-data teleportation chains on the ancilla-interleaved ring

This file defines the 3-to-1 physical layout on `Geometry.ring (3 * M)` — logical data site
`j : Fin M` at physical site `3j` (`QuantumCircuit.dataSite`), flanked by two `|0⟩` ancillas
`3j + 1` and `3j + 2` (`QuantumCircuit.ancillaSites`) — together with the single-gate bridged
teleportation chains used in
`QICLean/Circuit/Protocol/Teleportation/OverlappingLongRangeGates.lean`.

A gate (`QuantumCircuit.DataLongRangeGate`) joins any two distinct data sites `dataSite a` and
`dataSite (a + sep)` (`1 ≤ sep < M`, odd or even). Its forward and backward bridged chains
(`QuantumCircuit.DataLongRangeGate.there` and `QuantumCircuit.DataLongRangeGate.back`) are lists of
`QuantumCircuit.TeleportHop` on `Geometry.subsets (Fin (3 * M))` whose Bell-pair sites lie solely
inside `ancillaSites M`, skipping all intermediate data sites `3(a + 1), …, 3(a + sep - 1)`. The
nearest-neighbour bridge cells `bridgeCells` allow these chains to be realised in constant depth on
`Geometry.ring (3 * M)`.

## Main definitions

* `QuantumCircuit.dataSite`, `QuantumCircuit.blockOf`, `QuantumCircuit.ancillaSites` — 3-to-1
  data/ancilla layout on `Fin (3 * M)`.
* `QuantumCircuit.DataLongRangeGate`, `QuantumCircuit.DataLongRangeGate.far`,
  `QuantumCircuit.DataLongRangeGate.logicalSpan`, `QuantumCircuit.DataLongRangeGate.physSpan`,
  `QuantumCircuit.DataLongRangeGate.near`, `QuantumCircuit.DataLongRangeGate.op`,
  `QuantumCircuit.DataLongRangeGate.localGate`.
* `QuantumCircuit.DataLongRangeGate.srcOff`, `QuantumCircuit.DataLongRangeGate.fwdSrc`,
  `QuantumCircuit.DataLongRangeGate.fwdMid`, `QuantumCircuit.DataLongRangeGate.fwdDst`,
  `QuantumCircuit.DataLongRangeGate.fwdHop`, `QuantumCircuit.DataLongRangeGate.bwdHop`,
  `QuantumCircuit.DataLongRangeGate.thereAux`, `QuantumCircuit.DataLongRangeGate.backAux`,
  `QuantumCircuit.DataLongRangeGate.there`, `QuantumCircuit.DataLongRangeGate.back`.
* `QuantumCircuit.DataLongRangeGate.bridgeCells`, `QuantumCircuit.DataLongRangeGate.bridgeSwap`.

## Main results

* `QuantumCircuit.TeleportHop.isImplementationOn_comp_measureCorrect_of_op` — realising a valid
  hop list on any target geometry via a unitary circuit implementing `gate₂ * gate₁ * U`.
* `QuantumCircuit.DataLongRangeGate.pairSites_subset_allSites`,
  `QuantumCircuit.DataLongRangeGate.valid_there`, `QuantumCircuit.DataLongRangeGate.valid_back`,
  `QuantumCircuit.DataLongRangeGate.sitePerm_back_eq_inv`,
  `QuantumCircuit.DataLongRangeGate.sitePerm_there_dataSite_a`,
  `QuantumCircuit.DataLongRangeGate.sitePerm_back_mem_ancillaSites_of_mem_pairSites`.
* `QuantumCircuit.DataLongRangeGate.pairwise_disjoint_bridgeCells` — disjointness of the bridge
  swap cells for a single gate.

## References

* arXiv:2307.01696 (Malz, Styliaris, Wei, Cirac), eq. (16) and paragraph "Tree-RG circuit with
  measurements".
-/

open Matrix ManyBody

namespace QuantumCircuit

open Fin.NatCast TeleportHop

/-! ### Realizing a hop list on another geometry -/

namespace TeleportHop

/-- Any unitary circuit on `Γ'` whose operator factors as `gate₂ * gate₁ * U` for a valid list of
hops `hs` on `Γ`, followed by the measurement and frame correction of `hs`, implements
`sitePermOp (sitePerm hs) * U` on `{v | IsZeroOn (pairSites hs) (U *ᵥ v)}`. -/
theorem isImplementationOn_comp_measureCorrect_of_op
    {S : Type} [Fintype S] [DecidableEq S] {Γ Γ' : Geometry S} {d : ℕ} [NeZero d]
    {hs : List (TeleportHop Γ)} (hv : Valid hs)
    (u : UnitaryCircuit Γ' (Qudits S d))
    {U : Matrix (Config (Qudits S d)) (Config (Qudits S d)) ℂ}
    (hu : u.op = (hs.map fun h ↦ h.gate₂ (d := d)).prod *
      (hs.map fun h ↦ h.gate₁ (d := d)).prod * U) :
    (u.toCircuit.comp (Circuit.measureCorrect (measuredSites hs)
      fun m i ↦ star (chainFrame hs (extendOutcome hs m) i))).IsImplementationOn KrausGate.ev
      {v | IsZeroOn (pairSites hs) (U *ᵥ v)} (sitePermOp (sitePerm hs) * U) := by
  refine Circuit.isImplementationOn_comp_measureCorrect KrausGate.ev
    (fun p ↦ ⟨_, UnitaryCircuit.kraus_eq_smul_op _ p⟩) fun m ↦
      ⟨((d : ℂ) ^ hs.length)⁻¹, fun v hv' ↦ ?_⟩
  set z := extendOutcome hs m
  have hm : m = fun i : {i // i ∈ measuredSites hs} ↦ z i :=
    funext fun i ↦ by simp [z, extendOutcome, i.2]
  have hstar :
      piKronecker (fun i ↦ star (chainFrame hs z i)) * piKronecker (chainFrame hs z) = 1 := by
    rw [piKronecker_mul]
    simp only [Unitary.star_mul_self_of_mem (chainFrame_mem_unitaryGroup hs z _), piKronecker_one]
  have hP : place (measuredSites hs) (single m m (1 : ℂ)) =
      place (measuredSites hs) (single (fun i ↦ z i) (fun i ↦ z i) 1) := by
    rw [← hm]
  rw [hP, hu]
  have hK : piKronecker (fun i ↦ star (chainFrame hs z i)) *
      place (measuredSites hs) (single (fun i ↦ z i) (fun i ↦ z i) 1) *
      ((hs.map fun h ↦ h.gate₂ (d := d)).prod * (hs.map fun h ↦ h.gate₁ (d := d)).prod * U) =
      piKronecker (fun i ↦ star (chainFrame hs z i)) * chainPre hs z * U := by
    simp only [chainPre, Matrix.mul_assoc]
  rw [hK, ← mulVec_mulVec, ← mulVec_mulVec, chainPre_mulVec hv z hv', mulVec_smul,
    mulVec_mulVec, hstar, one_mulVec, mulVec_mulVec]

end TeleportHop

/-! ### Physical layout: one data site and two ancillas per logical site -/

section Layout

variable {M : ℕ} [NeZero M]

/-- The physical site `3j` on the ring of `3M` sites carrying logical site `j : Fin M`. -/
def dataSite (j : Fin M) : Fin (3 * M) :=
  ⟨3 * j.val, by omega⟩

/-- The logical block `⌊i / 3⌋` of a physical site `i : Fin (3 * M)`. -/
def blockOf (i : Fin (3 * M)) : Fin M :=
  ⟨i.val / 3, by omega⟩

/-- The ancilla sites of the ring of `3M` sites: those physical sites with index `≢ 0 (mod 3)`. -/
def ancillaSites (M : ℕ) : Finset (Fin (3 * M)) :=
  Finset.univ.filter fun i ↦ i.val % 3 ≠ 0

omit [NeZero M] in
theorem dataSite_injective : Function.Injective (dataSite (M := M)) := by
  intro j₁ j₂ h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [dataSite] at this
  omega

omit [NeZero M] in
@[simp] theorem blockOf_dataSite (j : Fin M) : blockOf (dataSite j) = j := by
  apply Fin.ext
  simp only [blockOf, dataSite]
  omega

omit [NeZero M] in
theorem dataSite_notMem_ancillaSites (j : Fin M) : dataSite j ∉ ancillaSites M := by
  simp [ancillaSites, dataSite]

theorem val_mod_three_dataSite_add (a : Fin M) (r : ℕ) :
    (dataSite a + (r : Fin (3 * M))).val % 3 = r % 3 := by
  have h3M : 0 < 3 * M := NeZero.pos (3 * M)
  have hdvd : 3 ∣ 3 * M := ⟨M, rfl⟩
  simp only [Fin.val_add, dataSite, Fin.val_natCast]
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mul_mod_right, zero_add,
    Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod]

theorem dataSite_add_natCast (a : Fin M) (k : ℕ) :
    dataSite (a + (k : Fin M)) = dataSite a + ((3 * k : ℕ) : Fin (3 * M)) := by
  apply Fin.ext
  simp only [dataSite, Fin.val_add, Fin.val_natCast]
  rw [Nat.add_mod_mod, ← Nat.mul_mod_mul_left 3 (a.val + k) M, Nat.mul_add, Nat.add_mod_mod]

theorem blockOf_dataSite_add (a : Fin M) (j r : ℕ) (hr : r < 3) :
    blockOf (dataSite a + ((3 * j + r : ℕ) : Fin (3 * M))) = a + (j : Fin M) := by
  apply Fin.ext
  simp only [blockOf, dataSite, Fin.val_add, Fin.val_natCast]
  have hM : 0 < M := NeZero.pos M
  rw [Nat.add_mod_mod]
  have hrewrite : 3 * a.val + (3 * j + r) = 3 * (a.val + j) + r := by omega
  rw [hrewrite, Nat.add_mod_mod]
  set q := (a.val + j) / M
  set m := (a.val + j) % M
  have hdiv : a.val + j = M * q + m := (Nat.div_add_mod (a.val + j) M).symm
  have hm : m < M := Nat.mod_lt _ hM
  have h3 : 3 * (a.val + j) + r = (3 * M) * q + (3 * m + r) := by rw [hdiv]; ring
  rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

end Layout

/-! ### Long-range gates on data sites of the 3-to-1 ancilla-interleaved ring -/

variable {d M : ℕ} [NeZero M]

/-- A long-range two-site unitary acting on logical data sites `dataSite a` and
`dataSite (a + sep)` (`1 ≤ sep < M`, odd or even) of the ring `Geometry.ring (3 * M)`.

Source: arXiv:2307.01696, paragraph "Tree-RG circuit with measurements". -/
structure DataLongRangeGate (d M : ℕ) [NeZero M] where
  /-- The first logical site of the gate. -/
  a : Fin M
  /-- The logical separation between the two sites, `1 ≤ sep < M`. -/
  sep : ℕ
  sep_pos : 1 ≤ sep
  sep_lt : sep < M
  /-- The two-site unitary acting on `dataSite a` and `dataSite (a + sep)`. -/
  u : Matrix (Config (Qudits (Fin 2) d)) (Config (Qudits (Fin 2) d)) ℂ
  u_mem_unitaryGroup : u ∈ unitaryGroup (Config (Qudits (Fin 2) d)) ℂ

namespace DataLongRangeGate

variable (g : DataLongRangeGate d M)

/-- The far logical site `a + sep` of the gate. -/
def far : Fin M := g.a + (g.sep : Fin M)

/-- The logical stretch `a, a + 1, …, a + sep` on `Fin M`. -/
def logicalSpan : Finset (Fin M) := ringArc g.a g.sep

/-- The physical stretch on `Fin (3 * M)`: all three physical sites of every logical block in
`g.logicalSpan`. -/
def physSpan : Finset (Fin (3 * M)) :=
  Finset.univ.filter fun s ↦ blockOf s ∈ g.logicalSpan

/-- The physical site `3a + 3 sep - 1` adjacent to `dataSite g.far` to which `dataSite g.a` is
teleported. -/
def near : Fin (3 * M) :=
  dataSite g.a + ((3 * g.sep - 1 : ℕ) : Fin (3 * M))

theorem a_ne_far : g.a ≠ g.far := by
  intro h
  refine add_natCast_ne g.a (j := 0) (k := g.sep) (by have := g.sep_lt; omega) g.sep_lt
    (by have := g.sep_pos; omega) ?_
  rw [Nat.cast_zero, add_zero]
  exact h

theorem dataSite_a_ne_far : dataSite g.a ≠ dataSite g.far :=
  fun h ↦ g.a_ne_far (dataSite_injective h)

theorem near_add_one : g.near + 1 = dataSite g.far := by
  rw [near, far, dataSite_add_natCast, add_natCast_succ]
  congr 2
  have := g.sep_pos; omega

theorem near_ne_dataSite_far : g.near ≠ dataSite g.far := by
  rw [near, far, dataSite_add_natCast]
  exact add_natCast_ne (dataSite g.a) (by have := g.sep_pos; have := g.sep_lt; omega)
    (by have := g.sep_lt; omega) (by have := g.sep_pos; omega)

omit [NeZero M] in
private theorem map_embFinTwo {N : ℕ} {k k' : Fin N} (h : k ≠ k') :
    Finset.univ.map (Function.Embedding.embFinTwo h) = {k, k'} := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.exists_fin_two,
    Function.Embedding.embFinTwo_apply_zero, Function.Embedding.embFinTwo_apply_one,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The gate placed on the physical data sites `dataSite g.a` and `dataSite g.far`. -/
noncomputable def op :
    Matrix (Config (Qudits (Fin (3 * M)) d)) (Config (Qudits (Fin (3 * M)) d)) ℂ :=
  placeAlong (Function.Embedding.embFinTwo g.dataSite_a_ne_far) g.u

/-- The gate placed on the neighbouring pair `{g.near, dataSite g.far}`. -/
noncomputable def localGate :
    Matrix (Config (Qudits (Fin (3 * M)) d)) (Config (Qudits (Fin (3 * M)) d)) ℂ :=
  placeAlong (Function.Embedding.embFinTwo g.near_ne_dataSite_far) g.u

theorem op_mem_unitaryGroup : g.op ∈ unitaryGroup (Config (Qudits (Fin (3 * M)) d)) ℂ :=
  placeAlong_mem_unitaryGroup _ g.u_mem_unitaryGroup

theorem localGate_mem_unitaryGroup :
    g.localGate ∈ unitaryGroup (Config (Qudits (Fin (3 * M)) d)) ℂ :=
  placeAlong_mem_unitaryGroup _ g.u_mem_unitaryGroup

theorem op_mem_supportedOperators :
    g.op ∈ supportedOperators (Qudits (Fin (3 * M)) d) {dataSite g.a, dataSite g.far} := by
  rw [← map_embFinTwo g.dataSite_a_ne_far]
  exact placeAlong_mem_supportedOperators _ _

theorem localGate_mem_supportedOperators :
    g.localGate ∈
      supportedOperators (Qudits (Fin (3 * M)) d) ((Geometry.ring (3 * M)).cell g.near) := by
  rw [Geometry.ring_cell, g.near_add_one, ← map_embFinTwo g.near_ne_dataSite_far]
  exact placeAlong_mem_supportedOperators _ _

theorem disjoint_endpoints_ancillaSites :
    Disjoint ({dataSite g.a, dataSite g.far} : Finset (Fin (3 * M))) (ancillaSites M) := by
  rw [Finset.disjoint_left]
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact dataSite_notMem_ancillaSites g.a
  · exact dataSite_notMem_ancillaSites g.far

theorem dataSite_add_mem_physSpan {r : ℕ} (hr : r ≤ 3 * g.sep) :
    dataSite g.a + (r : Fin (3 * M)) ∈ g.physSpan := by
  simp only [physSpan, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsplit : r = 3 * (r / 3) + r % 3 := (Nat.div_add_mod r 3).symm
  rw [hsplit, blockOf_dataSite_add g.a (r / 3) (r % 3) (Nat.mod_lt r (by omega))]
  exact mem_ringArc.mpr ⟨r / 3, by omega, rfl⟩

theorem cell_near_subset_physSpan : (Geometry.ring (3 * M)).cell g.near ⊆ g.physSpan := by
  intro i hi
  rw [Geometry.ring_cell, g.near_add_one, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact g.dataSite_add_mem_physSpan (by have := g.sep_pos; omega)
  · rw [far, dataSite_add_natCast]
    exact g.dataSite_add_mem_physSpan le_rfl

/-! ### Bridged skip-data teleportation chains -/

/-- Offset from `dataSite g.a` of the source site of hop `j`: `0` for `j = 0`, and `3j - 1` for
`j ≥ 1`. -/
def srcOff (j : ℕ) : ℕ := if j = 0 then 0 else 3 * j - 1

/-- Source site of forward hop `j`. -/
def fwdSrc (j : ℕ) : Fin (3 * M) := dataSite g.a + (srcOff j : Fin (3 * M))

/-- Middle ancilla site `3a + 3j + 1` of hop `j`. -/
def fwdMid (j : ℕ) : Fin (3 * M) := dataSite g.a + ((3 * j + 1 : ℕ) : Fin (3 * M))

/-- Destination ancilla site `3a + 3j + 2` of hop `j`. -/
def fwdDst (j : ℕ) : Fin (3 * M) := dataSite g.a + ((3 * j + 2 : ℕ) : Fin (3 * M))

theorem srcOff_lt_mid (j : ℕ) : srcOff j < 3 * j + 1 := by
  unfold srcOff; split_ifs <;> omega

theorem fwdSrc_zero : g.fwdSrc 0 = dataSite g.a := by
  simp [fwdSrc, srcOff]

theorem fwdSrc_succ (j : ℕ) : g.fwdSrc (j + 1) = g.fwdDst j := by
  simp only [fwdSrc, fwdDst, srcOff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  congr 2

/-- Forward hop `j` (`j < g.sep`) on `Geometry.subsets (Fin (3 * M))`, skipping the intermediate
data site `3a + 3j` when `j ≥ 1`. -/
def fwdHop (j : ℕ) (hj : j < g.sep) : TeleportHop (Geometry.subsets (Fin (3 * M))) where
  c := g.fwdSrc j
  e := g.fwdMid j
  f := g.fwdDst j
  c_ne_e := add_natCast_ne (dataSite g.a) (by have := srcOff_lt_mid j; have := g.sep_lt; omega)
    (by have := g.sep_lt; omega) (by have := srcOff_lt_mid j; omega)
  c_ne_f := add_natCast_ne (dataSite g.a) (by have := srcOff_lt_mid j; have := g.sep_lt; omega)
    (by have := g.sep_lt; omega) (by have := srcOff_lt_mid j; omega)
  e_ne_f := add_natCast_ne (dataSite g.a) (by have := g.sep_lt; omega)
    (by have := g.sep_lt; omega) (by omega)
  b₁ := {g.fwdMid j, g.fwdDst j}
  b₂ := {g.fwdSrc j, g.fwdMid j}
  cell_b₁ := rfl
  cell_b₂ := rfl

/-- Backward hop `j` (`j < g.sep`) on `Geometry.subsets (Fin (3 * M))`, reversing `fwdHop`. -/
def bwdHop (j : ℕ) (hj : j < g.sep) : TeleportHop (Geometry.subsets (Fin (3 * M))) where
  c := g.fwdDst j
  e := g.fwdMid j
  f := g.fwdSrc j
  c_ne_e := add_natCast_ne (dataSite g.a) (by have := g.sep_lt; omega)
    (by have := g.sep_lt; omega) (by omega)
  c_ne_f := add_natCast_ne (dataSite g.a) (by have := g.sep_lt; omega)
    (by have := srcOff_lt_mid j; have := g.sep_lt; omega) (by have := srcOff_lt_mid j; omega)
  e_ne_f := add_natCast_ne (dataSite g.a) (by have := g.sep_lt; omega)
    (by have := srcOff_lt_mid j; have := g.sep_lt; omega) (by have := srcOff_lt_mid j; omega)
  b₁ := {g.fwdMid j, g.fwdSrc j}
  b₂ := {g.fwdDst j, g.fwdMid j}
  cell_b₁ := rfl
  cell_b₂ := rfl

/-- Prefix of `m` forward hops, most recent first. -/
def thereAux (g : DataLongRangeGate d M) :
    (m : ℕ) → m ≤ g.sep → List (TeleportHop (Geometry.subsets (Fin (3 * M))))
  | 0, _ => []
  | m + 1, hm => g.fwdHop m hm :: thereAux g m (by omega)

/-- Prefix of `m` backward hops, earliest (`m = 0`) leftmost so `bwdHop (m - 1)` acts first. -/
def backAux (g : DataLongRangeGate d M) :
    (m : ℕ) → m ≤ g.sep → List (TeleportHop (Geometry.subsets (Fin (3 * M))))
  | 0, _ => []
  | m + 1, hm => backAux g m (by omega) ++ [g.bwdHop m hm]

/-- Full forward bridged chain from `dataSite g.a` to `g.near`. -/
def there : List (TeleportHop (Geometry.subsets (Fin (3 * M)))) :=
  g.thereAux g.sep le_rfl

/-- Full backward bridged chain from `g.near` to `dataSite g.a`. -/
def back : List (TeleportHop (Geometry.subsets (Fin (3 * M)))) :=
  g.backAux g.sep le_rfl

theorem mem_thereAux {m : ℕ} {hm : m ≤ g.sep}
    {h : TeleportHop (Geometry.subsets (Fin (3 * M)))} :
    h ∈ g.thereAux m hm ↔ ∃ (j : ℕ) (hj : j < m), h = g.fwdHop j (by omega) := by
  induction m with
  | zero => simp [thereAux]
  | succ m ih =>
    simp only [thereAux, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact Or.inr ⟨j, hj, rfl⟩
      · exact Or.inl rfl

theorem mem_backAux {m : ℕ} {hm : m ≤ g.sep}
    {h : TeleportHop (Geometry.subsets (Fin (3 * M)))} :
    h ∈ g.backAux m hm ↔ ∃ (j : ℕ) (hj : j < m), h = g.bwdHop j (by omega) := by
  induction m with
  | zero => simp [backAux]
  | succ m ih =>
    simp only [backAux, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr rfl

theorem allSites_thereAux_subset (m : ℕ) (hm : m ≤ g.sep) :
    allSites (g.thereAux m hm) ⊆
      (Finset.range (3 * m)).image fun r : ℕ ↦ dataSite g.a + (r : Fin (3 * M)) := by
  intro i hi
  obtain ⟨h, hh, his⟩ := mem_allSites.mp hi
  obtain ⟨j, hj, rfl⟩ := g.mem_thereAux.mp hh
  simp only [sites, fwdHop, Finset.mem_insert, Finset.mem_singleton] at his
  rcases his with rfl | rfl | rfl
  · exact Finset.mem_image.mpr ⟨srcOff j, Finset.mem_range.mpr
      (by have := srcOff_lt_mid j; omega), rfl⟩
  · exact Finset.mem_image.mpr ⟨3 * j + 1, Finset.mem_range.mpr (by omega), rfl⟩
  · exact Finset.mem_image.mpr ⟨3 * j + 2, Finset.mem_range.mpr (by omega), rfl⟩

theorem allSites_backAux_subset (m : ℕ) (hm : m ≤ g.sep) :
    allSites (g.backAux m hm) ⊆
      (Finset.range (3 * m)).image fun r : ℕ ↦ dataSite g.a + (r : Fin (3 * M)) := by
  intro i hi
  obtain ⟨h, hh, his⟩ := mem_allSites.mp hi
  obtain ⟨j, hj, rfl⟩ := g.mem_backAux.mp hh
  simp only [sites, bwdHop, Finset.mem_insert, Finset.mem_singleton] at his
  rcases his with rfl | rfl | rfl
  · exact Finset.mem_image.mpr ⟨3 * j + 2, Finset.mem_range.mpr (by omega), rfl⟩
  · exact Finset.mem_image.mpr ⟨3 * j + 1, Finset.mem_range.mpr (by omega), rfl⟩
  · exact Finset.mem_image.mpr ⟨srcOff j, Finset.mem_range.mpr
      (by have := srcOff_lt_mid j; omega), rfl⟩

theorem allSites_there_subset_physSpan : allSites g.there ⊆ g.physSpan := by
  intro i hi
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (g.allSites_thereAux_subset g.sep le_rfl hi)
  exact g.dataSite_add_mem_physSpan (by rw [Finset.mem_range] at hr; omega)

theorem allSites_back_subset_physSpan : allSites g.back ⊆ g.physSpan := by
  intro i hi
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (g.allSites_backAux_subset g.sep le_rfl hi)
  exact g.dataSite_add_mem_physSpan (by rw [Finset.mem_range] at hr; omega)

private theorem exists_mem_of_mem_pairSites {S : Type} [DecidableEq S] {Γ : Geometry S}
    {hs : List (TeleportHop Γ)} {i : S} (hi : i ∈ pairSites hs) :
    ∃ h ∈ hs, i ∈ ({h.e, h.f} : Finset S) := by
  induction hs with
  | nil => simp [pairSites] at hi
  | cons h hs ih =>
    simp only [pairSites, Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact ⟨h, List.mem_cons_self, hi⟩
    · obtain ⟨h', hh', hi'⟩ := ih hi
      exact ⟨h', List.mem_cons_of_mem _ hh', hi'⟩

theorem pairSites_subset_allSites {S : Type} [DecidableEq S] {Γ : Geometry S}
    {hs : List (TeleportHop Γ)} : pairSites hs ⊆ allSites hs := by
  intro i hi
  obtain ⟨h, hh, hi'⟩ := exists_mem_of_mem_pairSites hi
  exact mem_allSites.mpr ⟨h, hh, Finset.mem_insert_of_mem hi'⟩

theorem pairSites_there_subset_ancillaSites : pairSites g.there ⊆ ancillaSites M := by
  intro i hi
  obtain ⟨h, hh, hi⟩ := exists_mem_of_mem_pairSites hi
  obtain ⟨j, hj, rfl⟩ := g.mem_thereAux.mp hh
  simp only [fwdHop, Finset.mem_insert, Finset.mem_singleton] at hi
  simp only [ancillaSites, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hi with rfl | rfl
  · rw [fwdMid, val_mod_three_dataSite_add]; omega
  · rw [fwdDst, val_mod_three_dataSite_add]; omega

theorem valid_thereAux (m : ℕ) (hm : m ≤ g.sep) : Valid (g.thereAux m hm) := by
  induction m with
  | zero => exact valid_nil
  | succ m ih =>
    have hlt := g.sep_lt
    refine ⟨ih (by omega), ?_, ?_, fun h' hh' ↦ ?_⟩
    · intro hmem
      obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp (g.allSites_thereAux_subset m (by omega) hmem)
      rw [Finset.mem_range] at hr
      exact add_natCast_ne (dataSite g.a) (by omega) (by omega) (by omega) heq
    · intro hmem
      obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp (g.allSites_thereAux_subset m (by omega) hmem)
      rw [Finset.mem_range] at hr
      exact add_natCast_ne (dataSite g.a) (by omega) (by omega) (by omega) heq
    · obtain ⟨j, hj, rfl⟩ := g.mem_thereAux.mp hh'
      have hsrc_lt : srcOff j < srcOff m := by
        unfold srcOff; split_ifs <;> omega
      have hmid_lt : 3 * j + 1 < srcOff m := by
        unfold srcOff; split_ifs <;> omega
      refine ⟨?_, ?_⟩
      · exact add_natCast_ne (dataSite g.a) (by have := srcOff_lt_mid m; omega)
          (by have := srcOff_lt_mid j; omega) (by omega)
      · exact add_natCast_ne (dataSite g.a) (by have := srcOff_lt_mid m; omega)
          (by omega) (by omega)

theorem valid_there : Valid g.there := g.valid_thereAux g.sep le_rfl

theorem valid_backAux (m : ℕ) (hm : m ≤ g.sep) : Valid (g.backAux m hm) := by
  induction m with
  | zero => exact valid_nil
  | succ m ih =>
    have hlt := g.sep_lt
    rw [backAux, valid_iff_pairwise, List.pairwise_append]
    refine ⟨valid_iff_pairwise.mp (ih (by omega)), List.pairwise_singleton _ _, ?_⟩
    intro h' hh' h'' hh''
    rw [List.mem_singleton.mp hh'']
    obtain ⟨j, hj, rfl⟩ := g.mem_backAux.mp hh'
    have hj_mid_lt_src : 3 * j + 1 < srcOff m := by unfold srcOff; split_ifs <;> omega
    have hj_src_lt_src : srcOff j < srcOff m := by unfold srcOff; split_ifs <;> omega
    have hsm : srcOff m < 3 * m + 1 := srcOff_lt_mid m
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [sites, bwdHop, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨add_natCast_ne (dataSite g.a) (by omega) (by omega) (by omega),
        add_natCast_ne (dataSite g.a) (by omega) (by omega) (by omega),
        add_natCast_ne (dataSite g.a) (by omega) (by omega) (by omega)⟩
    · simp only [sites, bwdHop, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨add_natCast_ne (dataSite g.a)
          (by have := srcOff_lt_mid j; omega) (by omega) (by omega),
        add_natCast_ne (dataSite g.a)
          (by have := srcOff_lt_mid j; omega) (by omega) (by omega),
        add_natCast_ne (dataSite g.a)
          (by have := srcOff_lt_mid j; omega) (by omega) (by omega)⟩
    · exact add_natCast_ne (dataSite g.a) (by omega) (by omega) (by omega)
    · exact add_natCast_ne (dataSite g.a) (by omega) (by omega) (by omega)

theorem valid_back : Valid g.back := g.valid_backAux g.sep le_rfl

theorem sitePerm_backAux_eq_inv (m : ℕ) (hm : m ≤ g.sep) :
    sitePerm (g.backAux m hm) = (sitePerm (g.thereAux m hm))⁻¹ := by
  induction m with
  | zero => simp [backAux, thereAux, sitePerm]
  | succ m ih =>
    rw [backAux, thereAux, sitePerm_append, sitePerm, sitePerm, sitePerm, mul_one,
      ih (by omega), _root_.mul_inv_rev]
    congr 1
    change Equiv.swap (g.fwdDst m) (g.fwdSrc m) = (Equiv.swap (g.fwdSrc m) (g.fwdDst m))⁻¹
    rw [Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_comm]

theorem sitePerm_back_eq_inv : sitePerm g.back = (sitePerm g.there)⁻¹ :=
  g.sitePerm_backAux_eq_inv g.sep le_rfl

theorem sitePerm_thereAux_dataSite_a {m : ℕ} (hm0 : 1 ≤ m) (hm : m ≤ g.sep) :
    sitePerm (g.thereAux m hm) (dataSite g.a) = g.fwdDst (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [thereAux, sitePerm, Equiv.Perm.mul_apply]
    rcases m with _ | m
    · simp only [thereAux, sitePerm, Equiv.Perm.one_apply, fwdHop, fwdSrc_zero,
        Equiv.swap_apply_left, Nat.add_sub_cancel]
    · rw [ih (by omega) (by omega)]
      have hsrc : (g.fwdHop (m + 1) hm).c = g.fwdDst m := g.fwdSrc_succ m
      rw [Nat.add_sub_cancel, hsrc, Equiv.swap_apply_left]
      rfl

theorem sitePerm_there_dataSite_a : sitePerm g.there (dataSite g.a) = g.near := by
  have h := g.sitePerm_thereAux_dataSite_a g.sep_pos le_rfl
  rw [there, h, fwdDst, near]
  congr 2
  have := g.sep_pos; omega

theorem sitePerm_there_dataSite_far : sitePerm g.there (dataSite g.far) = dataSite g.far := by
  refine sitePerm_apply_of_notMem fun hi ↦ ?_
  obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp (g.allSites_thereAux_subset g.sep le_rfl hi)
  rw [Finset.mem_range] at hr
  rw [far, dataSite_add_natCast] at heq
  exact add_natCast_ne (dataSite g.a) (by have := g.sep_lt; omega) (by have := g.sep_lt; omega)
    (by omega) heq

theorem sitePerm_back_near : sitePerm g.back g.near = dataSite g.a := by
  rw [sitePerm_back_eq_inv, Equiv.Perm.inv_eq_iff_eq]
  exact g.sitePerm_there_dataSite_a.symm

theorem sitePerm_back_dataSite_far : sitePerm g.back (dataSite g.far) = dataSite g.far := by
  rw [sitePerm_back_eq_inv, Equiv.Perm.inv_eq_iff_eq]
  exact g.sitePerm_there_dataSite_far.symm

/-- Every site in `pairSites g.back` is mapped by `(sitePerm g.there)⁻¹` into `ancillaSites M`. -/
theorem sitePerm_back_mem_ancillaSites_of_mem_pairSites {i : Fin (3 * M)}
    (hi : i ∈ pairSites g.back) : sitePerm g.back i ∈ ancillaSites M := by
  obtain ⟨h, hh, hi⟩ := exists_mem_of_mem_pairSites hi
  obtain ⟨j, hj, rfl⟩ := g.mem_backAux.mp hh
  -- Show that `sitePerm (thereAux m)` sends `fwdMid j ↦ fwdMid j` and `fwdDst j ↦ fwdSrc j`.
  have hmid_fix : ∀ (m : ℕ) (hm : m ≤ g.sep), sitePerm (g.thereAux m hm) (g.fwdMid j) =
      g.fwdMid j := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [thereAux, sitePerm, Equiv.Perm.mul_apply, ih (by omega)]
      have hne1 : g.fwdMid j ≠ g.fwdSrc m :=
        add_natCast_ne (dataSite g.a) (by have := g.sep_lt; omega)
          (by have := srcOff_lt_mid m; have := g.sep_lt; omega) (by
            unfold srcOff; split_ifs <;> omega)
      have hne2 : g.fwdMid j ≠ g.fwdDst m :=
        add_natCast_ne (dataSite g.a) (by have := g.sep_lt; omega)
          (by have := g.sep_lt; omega) (by omega)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hdst_map : ∀ (m : ℕ) (hm : m ≤ g.sep), j < m →
      sitePerm (g.thereAux m hm) (g.fwdDst j) = g.fwdSrc j := by
    intro m hm hjm
    induction m with
    | zero => omega
    | succ m ih =>
      rw [thereAux, sitePerm, Equiv.Perm.mul_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hjm | rfl
      · rw [ih (by omega) hjm]
        have hne1 : g.fwdSrc j ≠ g.fwdSrc m :=
          add_natCast_ne (dataSite g.a) (by have := srcOff_lt_mid j; have := g.sep_lt; omega)
            (by have := srcOff_lt_mid m; have := g.sep_lt; omega) (by
              unfold srcOff; split_ifs <;> omega)
        have hne2 : g.fwdSrc j ≠ g.fwdDst m :=
          add_natCast_ne (dataSite g.a) (by have := srcOff_lt_mid j; have := g.sep_lt; omega)
            (by have := g.sep_lt; omega) (by have := srcOff_lt_mid j; omega)
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      · have hfix : sitePerm (g.thereAux j (by omega)) (g.fwdDst j) = g.fwdDst j := by
          refine sitePerm_apply_of_notMem fun hmem' ↦ ?_
          obtain ⟨r, hr, heq⟩ :=
            Finset.mem_image.mp (g.allSites_thereAux_subset j (by omega) hmem')
          rw [Finset.mem_range] at hr
          exact add_natCast_ne (dataSite g.a) (by have := g.sep_lt; omega)
            (by have := g.sep_lt; omega) (by omega) heq
        rw [hfix]
        exact Equiv.swap_apply_right _ _
  simp only [bwdHop, Finset.mem_insert, Finset.mem_singleton] at hi
  rw [sitePerm_back_eq_inv]
  rcases hi with rfl | rfl
  · have hinv : (sitePerm g.there)⁻¹ (g.fwdMid j) = g.fwdMid j :=
      Equiv.Perm.inv_eq_iff_eq.mpr (hmid_fix g.sep le_rfl).symm
    rw [hinv]
    simp only [ancillaSites, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fwdMid, val_mod_three_dataSite_add]; omega
  · have hinv : (sitePerm g.there)⁻¹ (g.fwdSrc j) = g.fwdDst j :=
      Equiv.Perm.inv_eq_iff_eq.mpr (hdst_map g.sep le_rfl hj).symm
    rw [hinv]
    simp only [ancillaSites, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fwdDst, val_mod_three_dataSite_add]; omega

theorem disjoint_pairSites_back_cell_near :
    Disjoint (pairSites g.back) ((Geometry.ring (3 * M)).cell g.near) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨h, hh, hi⟩ := exists_mem_of_mem_pairSites hi
  obtain ⟨j, hj, rfl⟩ := g.mem_backAux.mp hh
  rw [Geometry.ring_cell, g.near_add_one, Finset.mem_insert, Finset.mem_singleton] at hi'
  simp only [bwdHop, Finset.mem_insert, Finset.mem_singleton] at hi
  have hlt := g.sep_lt
  have hpos := g.sep_pos
  rcases hi with rfl | rfl <;> rcases hi' with hi' | hi'
  · exact add_natCast_ne (dataSite g.a) (by omega) (by omega) (by omega) hi'
  · rw [far, dataSite_add_natCast] at hi'
    exact add_natCast_ne (dataSite g.a) (by omega) (by omega) (by omega) hi'
  · exact add_natCast_ne (dataSite g.a) (by have := srcOff_lt_mid j; omega) (by omega)
      (by have := srcOff_lt_mid j; omega) hi'
  · rw [far, dataSite_add_natCast] at hi'
    exact add_natCast_ne (dataSite g.a) (by have := srcOff_lt_mid j; omega) (by omega)
      (by have := srcOff_lt_mid j; omega) hi'

/-! ### Bridge swaps on `Geometry.ring (3 * M)` -/

/-- Left sites `3a + 3k + 2` (`0 ≤ k < sep - 1`) of the bridge cells `{3a + 3k + 2, 3a + 3k + 3}`
used to hop across intermediate data sites. -/
def bridgeCells : List (Fin (3 * M)) :=
  (List.range (g.sep - 1)).map fun k ↦ dataSite g.a + ((3 * k + 2 : ℕ) : Fin (3 * M))

theorem cell_bridge_subset_physSpan {c : Fin (3 * M)} (hc : c ∈ g.bridgeCells) :
    (Geometry.ring (3 * M)).cell c ⊆ g.physSpan := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_range] at hk
  intro i hi
  rw [Geometry.ring_cell, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact g.dataSite_add_mem_physSpan (by omega)
  · rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add]
    exact g.dataSite_add_mem_physSpan (by omega)

theorem pairwise_disjoint_bridgeCells :
    g.bridgeCells.Pairwise fun c c' ↦
      Disjoint ((Geometry.ring (3 * M)).cell c) ((Geometry.ring (3 * M)).cell c') := by
  rw [bridgeCells, List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem fun {k₁ k₂} hk₁ hk₂ hlt ↦ ?_
  rw [List.mem_range] at hk₁ hk₂
  have hM := g.sep_lt
  rw [Geometry.ring_cell, Geometry.ring_cell, Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hi₂
  have hstep (k : ℕ) : dataSite g.a + ((3 * k + 2 : ℕ) : Fin (3 * M)) + 1 =
      dataSite g.a + ((3 * k + 3 : ℕ) : Fin (3 * M)) := by
    rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add]
  rcases hi₁ with rfl | rfl <;> rcases hi₂ with hi₂ | hi₂
  · exact add_natCast_ne (dataSite g.a) (by omega) (by omega) (by omega) hi₂
  · rw [hstep] at hi₂
    exact add_natCast_ne (dataSite g.a) (by omega) (by omega) (by omega) hi₂
  · rw [hstep] at hi₂
    exact add_natCast_ne (dataSite g.a) (by omega) (by omega) (by omega) hi₂
  · rw [hstep, hstep] at hi₂
    exact add_natCast_ne (dataSite g.a) (by omega) (by omega) (by omega) hi₂

/-- The nearest-neighbour transposition `(c, c + 1)` on the ring of `3M` sites. -/
def bridgeSwap (c : Fin (3 * M)) : Equiv.Perm (Fin (3 * M)) :=
  Equiv.swap c (c + 1)

theorem sitePermOp_bridgeSwap_mem_supportedOperators (c : Fin (3 * M)) :
    sitePermOp (α := Fin d) (bridgeSwap c) ∈
      supportedOperators (Qudits (Fin (3 * M)) d) ((Geometry.ring (3 * M)).cell c) :=
  sitePermOp_mem_supportedOperators fun v hv ↦ by
    rw [Geometry.ring_cell, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact Equiv.swap_apply_of_ne_of_ne hv.1 hv.2

end DataLongRangeGate

end QuantumCircuit
