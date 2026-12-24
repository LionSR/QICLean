/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.UnblockPortPerm
public import QICLean.Circuit.Geometry.Ring

/-!
# Block coordinates and physical-port routing schedules

Data and scratch wire slots, `q`-block coordinate maps, and reversible routing schedules on the
physical-port ring `Geometry.portRing (M * q) (2 * q + 1)` with `2 * q + 1` wires per physical
site (port wire `0`, `q` data wires `1 .. q`, and `q` scratch wires `q + 1 .. 2 * q`):

* data and scratch wire indices (`UnblockPort.dataWire`, `UnblockPort.scratchWire`) and on-site
  port-to-slot recoding (`UnblockPort.recodeSigma`, `UnblockPort.slotEmbedding`);
* block coordinates (`UnblockPort.blockSite`, `UnblockPort.leftSite`, `UnblockPort.rightSite`,
  `UnblockPort.anchor`) and ring-disjointness facts;
* bucket-brigade gather/scatter (`UnblockPort.gatherRec`) of depth `q * (q - 1) / 2` and port gate
  count `A.card * (q * (q - 1) / 2)`;
* inter-block boundary transfer (`UnblockPort.boundaryPrefixRec`) of depth `m` (or `0` when the
  edge set is empty) and port gate count `m * C.card`.

Source: Piroli, Styliaris and Cirac, arXiv:2103.13367v3, Supplemental Material, `main.tex`,
lines 287–289 and proof of Proposition 2, p. 8.
-/

@[expose] public section

open Matrix ManyBody

namespace QuantumCircuit

namespace UnblockPort

private theorem sum_range_gather :
    ∀ q : ℕ, ∑ k ∈ Finset.range (q - 1), (q - 1 - k) = q * (q - 1) / 2
  | 0 => rfl
  | 1 => rfl
  | q + 2 => by
    rw [show q + 2 - 1 = q + 1 from rfl, Finset.sum_range_succ']
    have ih := sum_range_gather (q + 1)
    simp only [Nat.add_sub_cancel, Nat.sub_zero] at ih ⊢
    rw [Finset.sum_congr rfl fun x _ ↦ show q + 1 - (x + 1) = q - x by omega, ih]
    have := (Nat.even_mul_pred_self (q + 1)).two_dvd
    have hq : (q + 1) * q / 2 + (q + 1) = ((q + 1) * q + 2 * (q + 1)) / 2 := by omega
    rw [hq, show (q + 1) * q + 2 * (q + 1) = (q + 2) * (q + 1) by ring]

/-! ### Wire slots and disjoint port-swap layers -/

section WireSlots
variable {N q : ℕ}

/-- Data wire `1 + r` inside a site of width `2 * q + 1`. -/
def dataWire (r : Fin q) : Fin (2 * q + 1) := ⟨1 + r.val, by omega⟩

/-- Scratch wire `1 + q + r` inside a site of width `2 * q + 1`. -/
def scratchWire (r : Fin q) : Fin (2 * q + 1) := ⟨1 + q + r.val, by omega⟩

/-- Data wire `1 + r` is never the port wire `0`. -/
theorem dataWire_ne_zero (r : Fin q) : dataWire r ≠ 0 := by
  simp [dataWire, Fin.ext_iff]

/-- Scratch wire `1 + q + r` is never the port wire `0`. -/
theorem scratchWire_ne_zero (r : Fin q) : scratchWire r ≠ 0 := by
  simp [scratchWire, Fin.ext_iff]

/-- Data wires and scratch wires occupy disjoint indices. -/
theorem dataWire_ne_scratchWire (r s : Fin q) : dataWire r ≠ scratchWire s := by
  simp only [ne_eq, dataWire, scratchWire, Fin.ext_iff]; omega

/-- `dataWire` is injective. -/
theorem dataWire_inj {r s : Fin q} : dataWire r = dataWire s ↔ r = s := by
  simp [dataWire, Fin.ext_iff]

/-- `scratchWire` is injective. -/
theorem scratchWire_inj {r s : Fin q} : scratchWire r = scratchWire s ↔ r = s := by
  simp [scratchWire, Fin.ext_iff]

/-- Disjoint ring cells lift to pairwise disjoint adjacent-port cells on the port ring. -/
theorem pairwiseDisjoint_inr {C : Finset (Fin N)}
    (hring : (C : Set (Fin N)).PairwiseDisjoint (Geometry.ring N).cell) :
    Set.PairwiseDisjoint (C.map (inrCell (q := q)) : Set (Geometry.portRing N (2 * q + 1)).Cell)
      (Geometry.portRing N (2 * q + 1)).cell := by
  intro b hb b' hb' hne
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
  obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb')
  have hm {w : Fin N × Fin (2 * q + 1)} {k : Fin N}
      (hw : w ∈ (Geometry.portRing N (2 * q + 1)).cell (inrCell k)) :
      w.1 ∈ (Geometry.ring N).cell k := by
    rcases mem_cell_inrCell.mp hw with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact Finset.disjoint_left.mpr fun w hw hw' ↦
    Finset.disjoint_left.mp (hring hj hj' fun h ↦ hne (h ▸ rfl)) (hm hw) (hm hw')

/-- The exchange of the zeroth wires of `j` and of its successor on the ring, for every `j ∈ C`. -/
def portShiftOf (C : Finset (Fin N)) (w : Fin N × Fin (2 * q + 1)) :
    Fin N × Fin (2 * q + 1) :=
  if w.2 = 0 ∧ w.1 ∈ C then (finRotate N w.1, 0)
  else if w.2 = 0 ∧ (finRotate N).symm w.1 ∈ C then ((finRotate N).symm w.1, 0) else w

theorem portShiftOf_involutive (C : Finset (Fin N)) (hC : ∀ j ∈ C, finRotate N j ∉ C) :
    Function.Involutive (portShiftOf (q := q) C) := by
  rintro ⟨i, u⟩; by_cases hu : u = 0
  · subst hu; by_cases hi : i ∈ C
    · have h1 : portShiftOf (q := q) C (i, 0) = (finRotate N i, 0) := by
        simp [portShiftOf, hi, -finRotate_apply]
      rw [h1, portShiftOf, ite_eq_right fun h ↦ absurd h.2 (hC i hi),
        ite_eq_left ⟨rfl, by rw [Equiv.symm_apply_apply]; exact hi⟩, Equiv.symm_apply_apply]
    · by_cases hi' : (finRotate N).symm i ∈ C
      · have h1 : portShiftOf (q := q) C (i, 0) = ((finRotate N).symm i, 0) := by
          rw [portShiftOf, ite_eq_right fun h ↦ absurd h.2 hi, ite_eq_left ⟨rfl, hi'⟩]
        rw [h1, portShiftOf, ite_eq_left ⟨rfl, hi'⟩, Equiv.apply_symm_apply]
      · have h1 : portShiftOf (q := q) C (i, 0) = (i, 0) := by
          rw [portShiftOf, ite_eq_right fun h ↦ absurd h.2 hi,
            ite_eq_right fun h ↦ absurd h.2 hi']
        rw [h1, h1]
  · simp [portShiftOf, hu]

/-- The permutation of the wires given by `portShiftOf`, for a set `C` without two neighbours. -/
def portPermOf (C : Finset (Fin N)) (hC : ∀ j ∈ C, finRotate N j ∉ C) :
    Equiv.Perm (Fin N × Fin (2 * q + 1)) :=
  (portShiftOf_involutive C hC).toPerm _

private theorem portPermOf_mem_of_mem {C : Finset (Fin N)} (hC : ∀ j ∈ C, finRotate N j ∉ C)
    {j : Fin N} (hj : j ∈ C) : portPermOf (q := q) C hC (j, 0) = (finRotate N j, 0) := by
  change portShiftOf C (j, 0) = _; simp [portShiftOf, hj, -finRotate_apply]

private theorem portPermOf_rot_of_mem {C : Finset (Fin N)} (hC : ∀ j ∈ C, finRotate N j ∉ C)
    {j : Fin N} (hj : j ∈ C) : portPermOf (q := q) C hC (finRotate N j, 0) = (j, 0) := by
  change portShiftOf C (finRotate N j, 0) = _
  rw [portShiftOf, ite_eq_right fun h ↦ absurd h.2 (hC j hj),
    ite_eq_left ⟨rfl, by rw [Equiv.symm_apply_apply]; exact hj⟩, Equiv.symm_apply_apply]

theorem portPermOf_of_ne {C : Finset (Fin N)} (hC : ∀ j ∈ C, finRotate N j ∉ C)
    {w : Fin N × Fin (2 * q + 1)} (hw : w.2 ≠ 0) : portPermOf C hC w = w := by
  change portShiftOf C w = _; simp [portShiftOf, hw]

private theorem portPermOf_mem (C : Finset (Fin N)) (hC : ∀ j ∈ C, finRotate N j ∉ C) :
    ∀ b ∈ C.map (inrCell (q := q)), ∀ v ∈ (Geometry.portRing N (2 * q + 1)).cell b,
      portPermOf C hC v ∈ (Geometry.portRing N (2 * q + 1)).cell b := fun b hb v hv ↦ by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb; rw [mem_cell_inrCell] at hv ⊢
  rcases hv with rfl | rfl
  · exact Or.inr (portPermOf_mem_of_mem hC hj)
  · exact Or.inl (portPermOf_rot_of_mem hC hj)

/-- One layer of swaps on the edges `C` of the ring, which implements `portPermOf C`. -/
def portSwapCirc (d : ℕ) [NeZero d] (C : Finset (Fin N))
    (hring : (C : Set (Fin N)).PairwiseDisjoint (Geometry.ring N).cell)
    (hC : ∀ j ∈ C, finRotate N j ∉ C) :
    PermCirc N q d (if C.Nonempty then 1 else 0) C.card (portPermOf C hC) :=
  PermCirc.ofLayer (Layer.ofCells _ (pairwiseDisjoint_inr hring) fun b ↦
      permGate (portPermOf (q := q) C hC) _ (by exact portPermOf_mem (q := q) C hC b b.property))
    (Layer.forall_ofCells _ (KrausFamily.isUnitary_single (one_mem _)) _ _ _ fun b ↦
      isUnitary_permGate (portPermOf (q := q) C hC) _
        (by exact portPermOf_mem (q := q) C hC b b.property))
    (fun i ↦ kraus_ofCells_permGate _ (pairwiseDisjoint_inr hring) _ (by exact portPermOf_mem C hC)
      (by
        rintro ⟨j, u⟩ hv
        have hm : ∀ k ∈ C, (j, u) ∉ (Geometry.portRing N (2 * q + 1)).cell (inrCell k) :=
          fun k hk h ↦ hv (Finset.mem_biUnion.mpr ⟨inrCell k, Finset.mem_map_of_mem _ hk, h⟩)
        by_cases hu : u = 0
        · subst hu
          have hj : j ∉ C := fun hj ↦ hm j hj (mem_cell_inrCell.mpr (Or.inl rfl))
          have hj' : (finRotate N).symm j ∉ C := fun hj' ↦ hm _ hj'
            (mem_cell_inrCell.mpr (Or.inr (by rw [Equiv.apply_symm_apply])))
          change portShiftOf C (j, 0) = (j, 0)
          rw [portShiftOf, ite_eq_right fun h ↦ absurd h.2 hj,
            ite_eq_right fun h ↦ absurd h.2 hj']
        · exact portPermOf_of_ne hC hu) i)
    (by
      rw [Layer.depth, Finset.filter_true_of_mem fun b hb ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hb; exact Nat.one_pos]
      exact (if_congr Finset.map_nonempty rfl rfl).le)
    (by simp [Layer.gateCount_eq_sum, Layer.ofCells, cost_inrCell])

end WireSlots

/-! ### Block indexing, bucket-brigade gather/scatter, and inter-block transfer -/

section Routing
variable {M q : ℕ}

/-- Physical site `j * q + r` at offset `r` inside block `j`. -/
def blockSite (M q : ℕ) (j : Fin M) (r : Fin q) : Fin (M * q) :=
  ⟨j.val * q + r.val, by nlinarith [j.isLt, r.isLt]⟩

/-- Quotient projection recovers the block index `j` from `blockSite M q j r`. -/
theorem divNat_blockSite (j : Fin M) (r : Fin q) :
    Fin.divNat (blockSite M q j r) = j := Fin.ext <| by
  rw [Fin.coe_divNat]; change (j.val * q + r.val) / q = j.val
  rw [mul_comm j.val q, Nat.mul_add_div (Fin.pos r), Nat.div_eq_of_lt r.isLt, add_zero]

/-- Remainder modulo `q` recovers the intra-block offset `r` from `blockSite M q j r`. -/
theorem mod_blockSite (j : Fin M) (r : Fin q) : (blockSite M q j r).val % q = r.val := by
  change (j.val * q + r.val) % q = r.val
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

/-- Every physical site `s : Fin (M * q)` decomposes as `blockSite M q (Fin.divNat s) (s % q)`. -/
theorem blockSite_divNat_mod (hq : 1 ≤ q) (s : Fin (M * q)) :
    blockSite M q (Fin.divNat s) ⟨s.val % q, Nat.mod_lt _ (by omega)⟩ = s := Fin.ext <| by
  change (s.val / q) * q + s.val % q = s.val; rw [mul_comm, Nat.div_add_mod]

/-- Clamped intra-block offset `min k (q - 1)`, counted from the left (`dir = true`) or from the
right (`dir = false`). -/
def flipFin (q : ℕ) (hq : 1 ≤ q) (dir : Bool) (k : ℕ) : Fin q :=
  if dir then ⟨min k (q - 1), by omega⟩ else ⟨q - 1 - min k (q - 1), by omega⟩

theorem flipFin_inj (hq : 1 ≤ q) (dir : Bool) {k₁ k₂ : ℕ} (h₁ : k₁ < q) (h₂ : k₂ < q) :
    flipFin q hq dir k₁ = flipFin q hq dir k₂ ↔ k₁ = k₂ := by
  cases dir <;> simp only [flipFin, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff] <;> omega

/-- Leftmost physical site (`r = 0`) of block `j`. -/
abbrev leftSite (M q : ℕ) (hq : 1 ≤ q) (j : Fin M) := blockSite M q j ⟨0, by omega⟩

/-- Rightmost physical site (`r = q - 1`) of block `j`. -/
abbrev rightSite (M q : ℕ) (hq : 1 ≤ q) (j : Fin M) := blockSite M q j ⟨q - 1, by omega⟩

/-- Anchor site of block `j`: `rightSite` when `dir j = true`, `leftSite` when `dir j = false`. -/
def anchor (M q : ℕ) (hq : 1 ≤ q) (dir : Fin M → Bool) (j : Fin M) : Fin (M * q) :=
  blockSite M q j (flipFin q hq (dir j) (q - 1))

/-- Explicit branch characterization of `anchor M q hq dir j` in terms of `rightSite` and
`leftSite`. -/
theorem anchor_eq_ite (hq : 1 ≤ q) (dir : Fin M → Bool) (j : Fin M) :
    anchor M q hq dir j = if dir j then rightSite M q hq j else leftSite M q hq j := by
  unfold anchor flipFin; cases dir j <;> simp [rightSite, leftSite]

/-- The anchor site of block `j` lies inside block `j`. -/
theorem divNat_anchor (hq : 1 ≤ q) (dir : Fin M → Bool) (j : Fin M) :
    Fin.divNat (anchor M q hq dir j) = j := divNat_blockSite _ _

/-- Distinct blocks have distinct anchor sites. -/
theorem anchor_injective (hq : 1 ≤ q) (dir : Fin M → Bool) :
    Function.Injective (anchor M q hq dir) := fun _ _ h ↦ by
  simpa [divNat_anchor] using congrArg Fin.divNat h

/-- The `M`-block system `U` parked at the anchor sites `anchor M q hq dir` of `Fin (M * q)`. -/
abbrev Anchored (hq : 1 ≤ q) (dir : Fin M → Bool) (U : Fin M → Type) :=
  blockSystem (anchor M q hq dir) U

/-- Stepping clockwise along the ring from an interior site of block `j` advances the intra-block
offset by one. -/
theorem finRotate_blockSite_of_lt (j : Fin M) {r : ℕ} (hr : r + 1 < q) :
    finRotate (M * q) (blockSite M q j ⟨r, by omega⟩) = blockSite M q j ⟨r + 1, hr⟩ := by
  have hMq : 1 < M * q := by nlinarith [Fin.pos j]
  have : NeZero (M * q) := ⟨by omega⟩; rw [finRotate_apply]; apply Fin.ext
  change (j.val * q + r + 1 % (M * q)) % (M * q) = j.val * q + (r + 1)
  rw [Nat.mod_eq_of_lt hMq, Nat.mod_eq_of_lt (by nlinarith [j.isLt])]; ring

private theorem finRotate_rightSite (hM : 2 ≤ M) (hq : 1 ≤ q) (j : Fin M) :
    finRotate (M * q) (rightSite M q hq j) = leftSite M q hq (finRotate M j) := by
  have : NeZero M := ⟨by omega⟩; have : NeZero (M * q) := ⟨by nlinarith⟩
  rw [finRotate_apply, finRotate_apply]; apply Fin.ext
  change (j.val * q + (q - 1) + 1 % (M * q)) % (M * q) = (j.val + 1 % M) % M * q + 0
  rw [Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by nlinarith only [hM,
    hq] : 1 < M * q), add_zero,
    show j.val * q + (q - 1) + 1 = (j.val + 1) * q by linarith [Nat.sub_add_cancel hq],
    Nat.mul_mod_mul_right]

/-- For `M ≥ 2` and `q ≥ 1`, the physical ring cell rooted at the right endpoint of block `j` is the
inter-block boundary pair `{rightSite M q hq j, leftSite M q hq (finRotate M j)}`. -/
theorem cell_rightSite (hM : 2 ≤ M) (hq : 1 ≤ q) (j : Fin M) :
    (Geometry.ring (M * q)).cell (rightSite M q hq j) =
      {rightSite M q hq j, leftSite M q hq (finRotate M j)} := by
  change ({rightSite M q hq j, finRotate (M * q) (rightSite M q hq j)} : Finset _) = _
  rw [finRotate_rightSite hM hq j]

/-- On a ring of `M ≥ 2` sites, no site equals its clockwise successor `finRotate M j`. -/
theorem ring_finRotate_ne (hM : 2 ≤ M) (j : Fin M) : j ≠ finRotate M j := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
  rw [finRotate_apply]; intro h; simpa using congrArg (· - j) h

/-- In a pairwise disjoint family `C` of ring cells on `M ≥ 2` sites, whenever `j ∈ C` its
clockwise successor `finRotate M j` does not belong to `C`. -/
theorem ring_finRotate_notMem (hM : 2 ≤ M) {C : Finset (Fin M)}
    (hring : (C : Set (Fin M)).PairwiseDisjoint (Geometry.ring M).cell) :
    ∀ j ∈ C, finRotate M j ∉ C := fun j hj hj' ↦
  Finset.disjoint_left.mp (hring hj hj' (ring_finRotate_ne hM j))
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _)

/-- **The parking schedule.** The data of every block is parked at one of its two ends, the right
one where `d j = true`. Let `R U V d d' n Φ` say that the channel `Φ`, from systems `U` to systems
`V` on the blocks, is carried out in depth `n` between data parked by `d` and by `d'`. Suppose that
a layer costs `a` per unit of depth when the data of its gates meet, that is when the left block of
every gate is parked right and the right one left; that parking the data anew costs at most `s`;
and that costs add. Before each nonempty layer the data are parked where its gates need them, so a
circuit of depth `T ≥ 1` costs `a * T + s * (T - 1)`. At depth `0` nothing is moved.

The bounds `𝓑` on the local dimensions are those of the circuit. -/
theorem exists_parking_schedule (hM : 2 ≤ M) (𝓑 : Set ℕ) (a s : ℕ)
    (R : ∀ (U V : Fin M → Type) [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
      [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)], (Fin M → Bool) → (Fin M → Bool) → ℕ →
      (Matrix (Config U) (Config U) ℂ →ₗ[ℂ] Matrix (Config V) (Config V) ℂ) → Prop)
    (hpark : ∀ (U : Fin M → Type) [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)],
      (∀ B ∈ 𝓑, ∀ j, 0 < Nat.card (U j) ∧ Nat.card (U j) ≤ B) → (∀ j, Nonempty (U j)) →
      ∀ d d', R U U d d' (if d = d' then 0 else s) LinearMap.id)
    (hlayer : ∀ (U V : Fin M → Type) [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
      [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)],
      (∀ B ∈ 𝓑, ∀ j, 0 < Nat.card (U j) ∧ Nat.card (U j) ≤ B) →
      (∀ B ∈ 𝓑, ∀ j, 0 < Nat.card (V j) ∧ Nat.card (V j) ≤ B) → (∀ j, Nonempty (U j)) →
      ∀ L : Layer (Geometry.ring M) KrausGate U V, L.Forall KrausGate.ev KrausFamily.IsTP →
      ∀ d, (∀ b ∈ L.cells, d b = true ∧ d (finRotate M b) = false) →
      R U V d d (a * L.depth) ((Circuit.ofLayer L).map KrausGate.ev))
    (hcomp : ∀ (U V W : Fin M → Type) [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
      [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)],
      (∀ B ∈ 𝓑, ∀ j, 0 < Nat.card (V j) ∧ Nat.card (V j) ≤ B) →
      ∀ {d d' d'' m n l Φ Ψ}, R U V d d' m Φ → R V W d' d'' n Ψ → m + n ≤ l →
      R U W d d'' l (Ψ ∘ₗ Φ)) :
    {U V : Fin M → Type} → [∀ j, Fintype (U j)] → [∀ j, DecidableEq (U j)] →
    [∀ j, Nonempty (U j)] → [∀ j, Fintype (V j)] → [∀ j, DecidableEq (V j)] →
    (d₀ : Fin M → Bool) → (c : Circuit (Geometry.ring M) KrausGate U V) →
    c.IsUnbranched → c.Forall KrausGate.ev KrausFamily.IsTP →
    (∀ B ∈ 𝓑, c.IsDimBounded Finset.univ B) →
    ∃ d₁ d₂, (c.depth = 0 → d₁ = d₀) ∧
      R U V d₁ d₂ (a * c.depth + s * (c.depth - 1)) (c.map KrausGate.ev)
  | U, _, i₁, i₂, hne, i₃, i₄, d₀, Circuit.done _, _, _, hdim => by
    obtain rfl : i₁ = i₃ := Subsingleton.elim _ _
    obtain rfl : i₂ = i₄ := Subsingleton.elim _ _
    refine ⟨d₀, d₀, fun _ ↦ rfl, ?_⟩
    have h := hpark U (fun B hB j ↦ hdim B hB j (Finset.mem_univ j)) hne d₀ d₀
    rw [ite_eq_left rfl] at h
    simpa [Circuit.map_done, Circuit.depth] using h
  | U, V, _, _, hne, _, _, d₀, Circuit.step (Y := W) L next, hu, hTP, hdim => by
    obtain ⟨i₀⟩ := L.nonempty_index_of_forall_isTP KrausGate.ev hTP.1
    have := L.nonempty_output_of_forall_isTP KrausGate.ev hTP.1
    have hU : ∀ B ∈ 𝓑, ∀ j, 0 < Nat.card (U j) ∧ Nat.card (U j) ≤ B :=
      fun B hB j ↦ (hdim B hB).1 j (Finset.mem_univ j)
    have hW : ∀ B ∈ 𝓑, ∀ j, 0 < Nat.card (W j) ∧ Nat.card (W j) ≤ B :=
      fun B hB j ↦ ((hdim B hB).2 i₀).input j (Finset.mem_univ j)
    have hdepth : (Circuit.step L next).depth = L.depth + (next i₀).depth := by
      rw [Circuit.depth_step]; simp only [hu.1 _ i₀]; rw [Finset.sup_const ⟨i₀, Finset.mem_univ _⟩]
    rw [hdepth, Circuit.step_eq_ofLayer_comp L hu.1 i₀, Circuit.map_comp]
    rcases L.cells.eq_empty_or_nonempty with h | h
    · obtain ⟨d₁, d₂, h₀, hR⟩ := exists_parking_schedule hM 𝓑 a s R hpark hlayer hcomp d₀
        (next i₀) (hu.2 i₀) (hTP.2 i₀) fun B hB ↦ (hdim B hB).2 i₀
      have hL : L.depth = 0 := by simp [Layer.depth, h]
      rw [hL, Nat.zero_add]
      exact ⟨d₁, d₂, h₀, hcomp _ _ _ hW (hlayer U W hU hW hne L hTP.1 d₁ (by simp [h])) hR
        (by rw [hL]; omega)⟩
    · let dL : Fin M → Bool := fun j ↦ decide (j ∈ L.cells)
      obtain ⟨d₁, d₂, h₀, hR⟩ := exists_parking_schedule hM 𝓑 a s R hpark hlayer hcomp dL
        (next i₀) (hu.2 i₀) (hTP.2 i₀) fun B hB ↦ (hdim B hB).2 i₀
      have hL : L.depth = 1 := by
        obtain ⟨b, hb⟩ := h
        exact ite_eq_left ⟨b, Finset.mem_filter.mpr ⟨hb, Geometry.ring_cost_pos b⟩⟩
      refine ⟨dL, d₂, fun h ↦ by omega, hcomp _ _ _ hW
        (hcomp _ _ _ hW (hlayer U W hU hW hne L hTP.1 dL fun b hb ↦ ⟨decide_eq_true hb,
          decide_eq_false (ring_finRotate_notMem hM L.pairwiseDisjoint b hb)⟩)
          (hpark W hW this dL d₁) le_rfl) hR ?_⟩
      rw [hL, Nat.add_sub_cancel_left, Nat.mul_add]
      rcases Nat.eq_zero_or_pos (next i₀).depth with h | h
      · simp [h, (h₀ h).symm]
      · have : s * (next i₀).depth = s * ((next i₀).depth - 1) + s := by
          rw [← Nat.mul_succ]; congr 1; omega
        split_ifs <;> omega

/-- The edge used in block `j` by the hop number `h` towards the end of the block that `dir j`
selects. -/
def gatherEdge (dir : Fin M → Bool) (h : ℕ) (hh : h + 1 < q) (j : Fin M) :
    Fin (M * q) :=
  blockSite M q j ⟨if dir j then h else q - 2 - h, by split_ifs <;> omega⟩

theorem gatherEdge_inj (dir : Fin M → Bool) {h : ℕ} (hh : h + 1 < q) :
    Function.Injective (gatherEdge dir h hh) := fun _ _ e ↦ by
  simpa [gatherEdge, divNat_blockSite] using congrArg Fin.divNat e

theorem pairwiseDisjoint_gatherEdge (A : Finset (Fin M)) (dir : Fin M → Bool)
    {h : ℕ} (hh : h + 1 < q) :
    ((A.image (gatherEdge dir h hh) : Finset (Fin (M * q))) :
      Set (Fin (M * q))).PairwiseDisjoint (Geometry.ring (M * q)).cell := by
  have hm (j) {v} (hv : v ∈ (Geometry.ring (M * q)).cell (gatherEdge dir h hh j)) :
      Fin.divNat v = j := by
    change v ∈ ({_, _} : Finset _) at hv
    simp only [gatherEdge, finRotate_blockSite_of_lt j (r := if dir j then h else q - 2 - h)
      (by split_ifs <;> omega), Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact divNat_blockSite _ _
  intro _ hc₁ _ hc₂ hne
  obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hc₁
  obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hc₂
  exact Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (by rw [(hm j₁ h₁).symm.trans (hm j₂ h₂)])

theorem gatherEdge_rot_notMem (A : Finset (Fin M)) (dir : Fin M → Bool)
    {h : ℕ} (hh : h + 1 < q) :
    ∀ s ∈ A.image (gatherEdge dir h hh),
      finRotate (M * q) s ∉ A.image (gatherEdge dir h hh) := by
  intro s hs hs'; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp hs'
  simp only [gatherEdge] at hj'
  rw [finRotate_blockSite_of_lt j (r := if dir j then h else q - 2 - h)
    (by split_ifs <;> omega)] at hj'
  have heq : j' = j := by simpa [divNat_blockSite] using congrArg Fin.divNat hj'
  subst heq; have hmod := congrArg (fun u : Fin (M * q) ↦ u.val % q) hj'
  simp only [mod_blockSite] at hmod; split_ifs at hmod <;> omega

theorem portPermOf_gatherEdge_flip (hq : 1 ≤ q) (A : Finset (Fin M)) (dir : Fin M → Bool)
    {h : ℕ} (hh : h + 1 < q) {j : Fin M} (hj : j ∈ A) :
    portPermOf (q := q) (A.image (gatherEdge dir h hh)) (gatherEdge_rot_notMem A dir hh)
      (blockSite M q j (flipFin q hq (dir j) h), 0) =
      (blockSite M q j (flipFin q hq (dir j) (h + 1)), 0) := by
  have hmem := Finset.mem_image_of_mem (gatherEdge dir h hh) hj
  cases hd : dir j
  · have h1 : blockSite M q j (flipFin q hq false (h + 1)) = gatherEdge dir h hh j := by
      simp only [flipFin, gatherEdge, hd, Bool.false_eq_true, ↓reduceIte]
      congr 1; ext; dsimp; omega
    have h2 : blockSite M q j (flipFin q hq false h) =
        finRotate (M * q) (gatherEdge dir h hh j) := by
      simp only [gatherEdge, hd, Bool.false_eq_true, ↓reduceIte]
      rw [finRotate_blockSite_of_lt j (r := q - 2 - h) (by omega)]
      simp only [flipFin, Bool.false_eq_true, ↓reduceIte]; congr 1; ext; dsimp; omega
    rw [h2, portPermOf_rot_of_mem _ hmem, h1]
  · have h1 : blockSite M q j (flipFin q hq true h) = gatherEdge dir h hh j := by
      simp only [flipFin, gatherEdge, hd, ↓reduceIte]; congr 1; ext; dsimp; omega
    have h2 : blockSite M q j (flipFin q hq true (h + 1)) =
        finRotate (M * q) (gatherEdge dir h hh j) := by
      simp only [gatherEdge, hd, ↓reduceIte]
      rw [finRotate_blockSite_of_lt j (r := h) hh]
      simp only [flipFin, ↓reduceIte]; congr 1; ext; dsimp; omega
    rw [h1, portPermOf_mem_of_mem _ hmem, h2]

/-- The circuit of `m` successive hops that moves the zeroth wire from position `k` to position
`k + m` in every block of `A`, with its permutation of the wires. -/
def hopsRec (hq : 1 ≤ q) (d : ℕ) [NeZero d] (A : Finset (Fin M)) (dir : Fin M → Bool) :
    (m k : ℕ) → k + m < q →
      Σ' π : Equiv.Perm (Fin (M * q) × Fin (2 * q + 1)),
        PermCirc (M * q) q d m (A.card * m) π ×'
        ((∀ j ∈ A, π (blockSite M q j (flipFin q hq (dir j) k), 0) =
          (blockSite M q j (flipFin q hq (dir j) (k + m)), 0)) ∧
          ∀ w : Fin (M * q) × Fin (2 * q + 1), w.2 ≠ 0 → π w = w)
  | 0, _, _ => ⟨1, PermCirc.nil _ _ _, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  | m + 1, k, hm =>
    let st := portSwapCirc (q := q) d (A.image (gatherEdge dir k (by omega)))
      (pairwiseDisjoint_gatherEdge A dir (by omega)) (gatherEdge_rot_notMem A dir (by omega))
    let rest := hopsRec hq d A dir m (k + 1) (by omega)
    ⟨rest.1 * portPermOf (q := q) (A.image (gatherEdge dir k (by omega)))
        (gatherEdge_rot_notMem A dir (by omega)),
      (st.comp rest.2.1).weaken (by split_ifs <;> omega)
        (by rw [Finset.card_image_of_injective _ (gatherEdge_inj dir _)]; ring_nf; omega) rfl,
      ⟨fun j hj ↦ by
        rw [Equiv.Perm.mul_apply, portPermOf_gatherEdge_flip hq A dir (by omega) hj,
          rest.2.2.1 j hj]; congr 3; omega,
       fun w hw ↦ by rw [Equiv.Perm.mul_apply, portPermOf_of_ne _ hw, rest.2.2.2 w hw]⟩⟩

/-- The circuit that collects the first `m` data wires of every block of `A` at the anchor of the
block, with its permutation of the wires. -/
def gatherPrefixRec (hq : 1 ≤ q) (d : ℕ) [NeZero d]
    (A : Finset (Fin M)) (dir : Fin M → Bool) :
    (m : ℕ) → m ≤ q - 1 →
      Σ' π : Equiv.Perm (Fin (M * q) × Fin (2 * q + 1)),
        PermCirc (M * q) q d (∑ k ∈ Finset.range m, (q - 1 - k))
          (A.card * ∑ k ∈ Finset.range m, (q - 1 - k)) π ×'
        (∀ (j : Fin M) (r : Fin q), π (blockSite M q j r, dataWire r) =
          if j ∈ A ∧ ∃ k < m, r = flipFin q hq (dir j) k
          then (anchor M q hq dir j, dataWire r) else (blockSite M q j r, dataWire r))
  | 0, _ => ⟨1, PermCirc.nil _ _ _, fun _ _ ↦ by simp⟩
  | m + 1, hm =>
    let prev := gatherPrefixRec hq d A dir m (by omega)
    let σIn (s : Fin (M * q)) : Equiv.Perm (Fin (2 * q + 1)) :=
      if Fin.divNat s ∈ A ∧
          s = blockSite M q (Fin.divNat s) (flipFin q hq (dir (Fin.divNat s)) m)
      then Equiv.swap 0 (dataWire (flipFin q hq (dir (Fin.divNat s)) m)) else Equiv.refl _
    let σOut (s : Fin (M * q)) : Equiv.Perm (Fin (2 * q + 1)) :=
      if Fin.divNat s ∈ A ∧ s = anchor M q hq dir (Fin.divNat s)
      then Equiv.swap 0 (dataWire (flipFin q hq (dir (Fin.divNat s)) m)) else Equiv.refl _
    let hops := hopsRec hq d A dir (q - 1 - m) m (by omega)
    let rndP := sitePermOf σOut * (hops.1 * sitePermOf σIn)
    have hrnd_fix (s : Fin (M * q)) (r : Fin q)
        (hc : Fin.divNat s ∉ A ∨ r ≠ flipFin q hq (dir (Fin.divNat s)) m) :
        rndP (s, dataWire r) = (s, dataWire r) := by
      simp only [rndP, Equiv.Perm.mul_apply]
      have hne (hs : Fin.divNat s ∈ A) :
          Equiv.swap (0 : Fin (2 * q + 1)) (dataWire (flipFin q hq (dir (Fin.divNat s)) m))
            (dataWire r) = dataWire r :=
        Equiv.swap_apply_of_ne_of_ne (dataWire_ne_zero r)
          (mt dataWire_inj.mp (hc.resolve_left (not_not.mpr hs)))
      have h1 : sitePermOf σIn (s, dataWire r) = (s, dataWire r) := by
        change (_, σIn s _) = _; congr 1; dsimp only [σIn]
        split_ifs with h
        · exact hne h.1
        · rfl
      have h3 : sitePermOf σOut (s, dataWire r) = (s, dataWire r) := by
        change (_, σOut s _) = _; congr 1; dsimp only [σOut]
        split_ifs with h
        · exact hne h.1
        · rfl
      rw [h1, hops.2.2.2 _ (dataWire_ne_zero r), h3]
    ⟨rndP * prev.1,
      (prev.2.1.comp (((PermCirc.site d σIn).comp hops.2.1).comp (PermCirc.site d σOut))).weaken
        (by rw [Finset.sum_range_succ]; omega)
        (by rw [Finset.sum_range_succ, Nat.mul_add]; omega) (by simp [rndP, mul_assoc]),
      fun j r ↦ by
        rw [Equiv.Perm.mul_apply, prev.2.2 j r]; by_cases hj : j ∈ A
        · by_cases hlt : ∃ k < m, r = flipFin q hq (dir j) k
          · obtain ⟨k, hkm, rfl⟩ := hlt
            rw [ite_eq_left ⟨hj, k, hkm, rfl⟩, ite_eq_left ⟨hj, k, by omega, rfl⟩]
            exact hrnd_fix _ _ (Or.inr fun h ↦ by
              rw [divNat_anchor] at h
              have := (flipFin_inj hq (dir j) (by omega) (by omega)).mp h; omega)
          · rw [ite_eq_right fun h ↦ hlt h.2]
            by_cases hrm : r = flipFin q hq (dir j) m
            · subst hrm; rw [ite_eq_left ⟨hj, m, Nat.lt_succ_self m, rfl⟩]
              simp only [rndP, Equiv.Perm.mul_apply]
              have h1 : sitePermOf σIn (blockSite M q j (flipFin q hq (dir j) m),
                  dataWire (flipFin q hq (dir j) m)) =
                  (blockSite M q j (flipFin q hq (dir j) m), 0) := by
                change (_, σIn _ _) = _; simp [σIn, divNat_blockSite, hj]
              have h2 : hops.1 (blockSite M q j (flipFin q hq (dir j) m), 0) =
                  (anchor M q hq dir j, 0) :=
                (hops.2.2.1 j hj).trans (by
                  simp only [anchor, show m + (q - 1 - m) = q - 1 by omega])
              rw [h1, h2]; change (_, σOut _ _) = _; simp [σOut, anchor, divNat_blockSite, hj]
            · rw [ite_eq_right fun ⟨_, k, hk, hr⟩ ↦
                (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (fun h ↦ hlt ⟨k, h, hr⟩)
                  (fun h ↦ hrm (h ▸ hr))]
              exact hrnd_fix _ _ (Or.inr (by rwa [divNat_blockSite]))
        · rw [ite_eq_right fun h ↦ hj h.1, ite_eq_right fun h ↦ hj h.1]
          exact hrnd_fix _ _ (Or.inl (by rwa [divNat_blockSite]))⟩

/-- Bucket-brigade gather/scatter permutation circuit pair on the port ring
of depth `q * (q - 1) / 2` and port gate count `A.card * (q * (q - 1) / 2)`. -/
def gatherRec (hq : 1 ≤ q) (d : ℕ) [NeZero d] (A : Finset (Fin M)) (dir : Fin M → Bool) :
    Σ' π : Equiv.Perm (Fin (M * q) × Fin (2 * q + 1)),
      PermCirc (M * q) q d (q * (q - 1) / 2) (A.card * (q * (q - 1) / 2)) π ×'
      (∀ (j : Fin M) (r : Fin q), π (blockSite M q j r, dataWire r) =
        if j ∈ A then (anchor M q hq dir j, dataWire r) else (blockSite M q j r, dataWire r)) :=
  let g := gatherPrefixRec hq d A dir (q - 1) le_rfl
  ⟨g.1, g.2.1.weaken (by exact (sum_range_gather q).le) (by rw [sum_range_gather]) rfl, fun j r ↦ by
    rw [g.2.2 j r]; by_cases hj : j ∈ A
    · rw [ite_eq_left hj]; by_cases hlt : ∃ k < q - 1, r = flipFin q hq (dir j) k
      · rw [ite_eq_left ⟨hj, hlt⟩]
      · rw [ite_eq_right fun h ↦ hlt h.2]
        have hr : r = flipFin q hq (dir j) (q - 1) := by
          cases hd : dir j <;> by_contra hne
          · have : r.val ≠ 0 := fun h0 ↦ hne (by simp [flipFin, Fin.ext_iff, h0])
            exact hlt ⟨q - 1 - r.val, by omega, by
              ext; simp only [flipFin, hd, Bool.false_eq_true, ↓reduceIte]; omega⟩
          · have : r.val ≠ q - 1 := fun h1 ↦ hne (by simp [flipFin, Fin.ext_iff, h1])
            exact hlt ⟨r.val, by omega, by ext; simp only [flipFin, hd, ↓reduceIte]; omega⟩
        rw [hr]; rfl
    · rw [ite_eq_right hj, ite_eq_right fun h ↦ hj h.1]⟩

/-- On-site swap moving port wire `0` at site `s` onto its data slot `dataWire (s % q)`. -/
def recodeSigma (hq : 1 ≤ q) (s : Fin (M * q)) : Equiv.Perm (Fin (2 * q + 1)) :=
  Equiv.swap 0 (dataWire ⟨s.val % q, Nat.mod_lt _ (by omega)⟩)

/-- Applying `sitePermOf (recodeSigma hq)` moves the port wire `(blockSite M q j r, 0)` onto the
corresponding data wire `(blockSite M q j r, dataWire r)`. -/
theorem recodePerm_port (hq : 1 ≤ q) (j : Fin M) (r : Fin q) :
    sitePermOf (recodeSigma hq) (blockSite M q j r, 0) = (blockSite M q j r, dataWire r) := by
  change (_, recodeSigma hq _ 0) = _; simp only [recodeSigma, Equiv.swap_apply_left]
  congr 2; ext; exact mod_blockSite j r

/-- Sitewise embedding placing a physical site's qudit onto wire `dataWire (s % q)`. -/
def slotEmbedding (hq : 1 ≤ q) (d : ℕ) [NeZero d] (s : Fin (M * q)) :
    Fin d ↪ blockSystem Prod.fst (Qudits (Fin (M * q) × Fin (2 * q + 1)) d) s where
  toFun x w := if w.val.2 = dataWire ⟨s.val % q, Nat.mod_lt _ (by omega)⟩ then x else 0
  inj' _ _ h := by
    simpa using congrFun h ⟨(s, dataWire ⟨s.val % q, Nat.mod_lt _ (by omega)⟩), by simp⟩

/-- Pointwise evaluation of `slotEmbedding hq d s x` on a wire `w` at site `s`. -/
theorem slotEmbedding_apply (hq : 1 ≤ q) (d : ℕ) [NeZero d] (s : Fin (M * q)) (x : Fin d)
    (w : {w : Fin (M * q) × Fin (2 * q + 1) // w ∈ blockPreimage Prod.fst {s}}) :
    slotEmbedding hq d s x w =
      if w.val.2 = dataWire ⟨s.val % q, Nat.mod_lt _ (by omega)⟩ then x else 0 := rfl

private theorem pairwiseDisjoint_rightSite (hM : 2 ≤ M) (hq : 1 ≤ q) {C : Finset (Fin M)}
    (hring : (C : Set (Fin M)).PairwiseDisjoint (Geometry.ring M).cell) :
    ((C.image (rightSite M q hq) : Finset (Fin (M * q))) :
      Set (Fin (M * q))).PairwiseDisjoint (Geometry.ring (M * q)).cell := by
  intro _ h₁ _ h₂ hne
  obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp h₂
  have hm (b) {v} (hv : v ∈ (Geometry.ring (M * q)).cell (rightSite M q hq b)) :
      Fin.divNat v ∈ (Geometry.ring M).cell b := by
    rw [cell_rightSite hM hq b, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [divNat_blockSite]
  exact Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    Finset.disjoint_left.mp (hring hb₁ hb₂ fun h ↦ hne (h ▸ rfl)) (hm b₁ hv₁) (hm b₂ hv₂)

private theorem rightSite_rot_notMem (hM : 2 ≤ M) (hq : 1 ≤ q) {C : Finset (Fin M)}
    (hring : (C : Set (Fin M)).PairwiseDisjoint (Geometry.ring M).cell) :
    ∀ s ∈ C.image (rightSite M q hq), finRotate (M * q) s ∉ C.image (rightSite M q hq) := by
  intro s hs hs'; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
  rw [finRotate_rightSite hM hq b] at hs'; obtain ⟨b', hb', hbb'⟩ := Finset.mem_image.mp hs'
  have : b' = finRotate M b := by simpa [divNat_blockSite] using congrArg Fin.divNat hbb'
  exact ring_finRotate_notMem hM hring b hb (this ▸ hb')

private theorem rightSite_inj (hq : 1 ≤ q) : Function.Injective (rightSite M q hq) :=
  fun _ _ h ↦ by simpa [divNat_blockSite] using congrArg Fin.divNat h

/-- Inter-block boundary transfer moving the first `m` data wires from each `rightSite b` (`b ∈ C`)
across the boundary port to the matching scratch wires at `leftSite (b + 1)`. -/
def boundaryPrefixRec (hM : 2 ≤ M) (hq : 1 ≤ q) (d : ℕ) [NeZero d] (C : Finset (Fin M))
    (hring : (C : Set (Fin M)).PairwiseDisjoint (Geometry.ring M).cell) :
    (m : ℕ) → m ≤ q →
      Σ' π : Equiv.Perm (Fin (M * q) × Fin (2 * q + 1)),
        PermCirc (M * q) q d (m * if C.Nonempty then 1 else 0) (m * C.card) π ×'
        (∀ (s : Fin (M * q)) (r : Fin q), π (s, dataWire r) =
          if r.val < m ∧ s ∈ C.image (rightSite M q hq) then
            (leftSite M q hq (finRotate M (Fin.divNat s)), scratchWire r) else (s, dataWire r))
  | 0, _ => ⟨1, (PermCirc.nil _ _ _).weaken (by simp) (by simp) rfl, fun _ _ ↦ by simp⟩
  | m + 1, hm =>
    let r₀ : Fin q := ⟨m, by omega⟩
    let prev := boundaryPrefixRec hM hq d C hring m (by omega)
    let σIn (s : Fin (M * q)) : Equiv.Perm (Fin (2 * q + 1)) :=
      if s ∈ C.image (rightSite M q hq) then Equiv.swap 0 (dataWire r₀) else Equiv.refl _
    let σOut (s : Fin (M * q)) : Equiv.Perm (Fin (2 * q + 1)) :=
      if s ∈ (C.image (finRotate M)).image (leftSite M q hq) then Equiv.swap 0 (scratchWire r₀)
      else Equiv.refl _
    let portS := portSwapCirc (q := q) d (C.image (rightSite M q hq))
      (by exact pairwiseDisjoint_rightSite hM hq hring) (by exact rightSite_rot_notMem hM hq hring)
    let stP := sitePermOf σOut *
      (portPermOf (q := q) (C.image (rightSite M q hq))
          (by exact rightSite_rot_notMem hM hq hring) *
        sitePermOf σIn)
    have hfix (u : Fin (M * q)) (w : Fin (2 * q + 1)) (h0 : w ≠ 0)
        (h1 : u ∈ C.image (rightSite M q hq) → w ≠ dataWire r₀) (h2 : w ≠ scratchWire r₀) :
        stP (u, w) = (u, w) := by
      simp only [stP, Equiv.Perm.mul_apply]
      have ha : sitePermOf σIn (u, w) = (u, w) := by
        change (_, σIn u w) = _; congr 1; dsimp only [σIn]; split_ifs with hc
        · exact Equiv.swap_apply_of_ne_of_ne h0 (h1 hc)
        · rfl
      have hb : sitePermOf σOut (u, w) = (u, w) := by
        change (_, σOut u w) = _; congr 1; dsimp only [σOut]; split_ifs
        · exact Equiv.swap_apply_of_ne_of_ne h0 h2
        · rfl
      rw [ha, portPermOf_of_ne _ h0, hb]
    ⟨stP * prev.1,
      (prev.2.1.comp (((PermCirc.site d σIn).comp portS).comp (PermCirc.site d σOut))).weaken
        (by by_cases hC : C.Nonempty <;> simp [hC])
        (by rw [Finset.card_image_of_injective _ (rightSite_inj hq)]; ring_nf; omega)
        (by simp [stP, mul_assoc]),
      fun s r ↦ by
        rw [Equiv.Perm.mul_apply, prev.2.2 s r]; by_cases hlt : r.val < m
        · have hne : r ≠ r₀ := fun h ↦ by simp only [r₀, Fin.ext_iff] at h; omega
          by_cases hs : s ∈ C.image (rightSite M q hq)
          · rw [ite_eq_left ⟨hlt, hs⟩, ite_eq_left ⟨by omega, hs⟩]
            exact hfix _ _ (scratchWire_ne_zero r) (fun _ ↦ (dataWire_ne_scratchWire r₀ r).symm)
              (mt scratchWire_inj.mp hne)
          · rw [ite_eq_right fun h ↦ hs h.2, ite_eq_right fun h ↦ hs h.2]
            exact hfix _ _ (dataWire_ne_zero r) (fun h ↦ absurd h hs)
              (dataWire_ne_scratchWire r r₀)
        · rw [ite_eq_right fun h ↦ hlt h.1]; by_cases hrm : r = r₀
          · subst hrm; by_cases hs : s ∈ C.image (rightSite M q hq)
            · rw [ite_eq_left ⟨Nat.lt_succ_self m, hs⟩]; simp only [stP, Equiv.Perm.mul_apply]
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
              have h1 : sitePermOf σIn (rightSite M q hq b, dataWire r₀) =
                  (rightSite M q hq b, 0) := by
                change (_, σIn _ _) = _; congr 1; dsimp only [σIn]
                rw [ite_eq_left hs]; exact Equiv.swap_apply_right _ _
              have h2 := portPermOf_mem_of_mem (q := q) (rightSite_rot_notMem hM hq hring) hs
              rw [finRotate_rightSite hM hq b] at h2
              rw [h1, h2, divNat_blockSite]; change (_, σOut _ _) = _; congr 1; dsimp only [σOut]
              rw [ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb))]
              exact Equiv.swap_apply_left _ _
            · rw [ite_eq_right fun h ↦ hs h.2]
              exact hfix _ _ (dataWire_ne_zero r₀) (fun h ↦ absurd h hs)
                (dataWire_ne_scratchWire r₀ r₀)
          · have hgt : ¬r.val < m + 1 := fun h ↦ hrm (Fin.ext (by change r.val = m; omega))
            rw [ite_eq_right fun h ↦ hgt h.1]
            exact hfix _ _ (dataWire_ne_zero r) (fun _ ↦ mt dataWire_inj.mp hrm)
              (dataWire_ne_scratchWire r r₀)⟩

end Routing

end UnblockPort

end QuantumCircuit
