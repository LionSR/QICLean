/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.Dilation
public import QICLean.Circuit.Compile.PermGate
public import QICLean.Circuit.Geometry.Port
public import QICLean.Circuit.Core.Seq

/-!
# Arithmetic bounds and reversible permutation circuits on the physical-port ring

Arithmetic inequalities and reversible permutation-circuit primitives on the physical-port ring
`Geometry.portRing N (2 * q + 1)` with `2 * q + 1` wires per physical site:

* arithmetic inequalities (`mul_pred_lt_sq`, `mul_pred_add_two_mul_eq`,
  `sq_add_self_lt_two_mul_sq`, `unblock_portRing_depth_lt`,
  `UnblockPort.two_mul_half_mul_pred`);
* port-ring cell embeddings (`UnblockPort.inlCell`, `UnblockPort.inrCell`) and sitewise wire
  permutations (`UnblockPort.sitePermOf`);
* reversible unitary permutation-circuit pairs (`UnblockPort.PermCirc`) built from single unitary
  permutation layers (`PermCirc.ofLayer`), identity (`PermCirc.nil`), sequential composition
  (`PermCirc.comp`), and zero-cost on-site permutations (`PermCirc.site`), together with their
  unitary dilation corollaries (`PermCirc.dil_fwd`, `PermCirc.dil_bwd`).

Source: Piroli, Styliaris and Cirac, arXiv:2103.13367v3, Supplemental Material, `main.tex`,
lines 287–289 and proof of Proposition 2, p. 8.
-/

@[expose] public section

open Matrix ManyBody

namespace QuantumCircuit

/-! ### Arithmetic bounds -/

/-- For `q ≥ 1`, `q * (q - 1) < q ^ 2`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem mul_pred_lt_sq {q : ℕ} (hq : 1 ≤ q) : q * (q - 1) < q ^ 2 := by
  zify [hq]; linarith

/-- For `q ≥ 1`, `q * (q - 1) + 2 * q = q ^ 2 + q`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem mul_pred_add_two_mul_eq {q : ℕ} (hq : 1 ≤ q) : q * (q - 1) + 2 * q = q ^ 2 + q := by
  zify [hq]; ring

/-- For `q ≥ 2`, `q ^ 2 + q < 2 * q ^ 2`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem sq_add_self_lt_two_mul_sq {q : ℕ} (hq : 2 ≤ q) : q ^ 2 + q < 2 * q ^ 2 := by
  nlinarith

/-- For `q ≥ 2` and `T ≥ 1`, `max (q * (q - 1)) ((q ^ 2 + q) * T) = (q ^ 2 + q) * T < 2 * q ^ 2 * T`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem unblock_portRing_depth_lt {q T : ℕ} (hq : 2 ≤ q) (hT : 1 ≤ T) :
    max (q * (q - 1)) ((q ^ 2 + q) * T) = (q ^ 2 + q) * T ∧ (q ^ 2 + q) * T < 2 * q ^ 2 * T := by
  have := mul_pred_add_two_mul_eq (by omega : 1 ≤ q)
  exact ⟨max_eq_right ((by omega : q * (q - 1) ≤ q ^ 2 + q).trans (Nat.le_mul_of_pos_right _ hT)),
    Nat.mul_lt_mul_of_pos_right (sq_add_self_lt_two_mul_sq hq) hT⟩

namespace UnblockPort

/-- Twice the half-product `q * (q - 1) / 2` equals `q * (q - 1)` for every natural number `q`. -/
theorem two_mul_half_mul_pred (q : ℕ) : 2 * (q * (q - 1) / 2) = q * (q - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd

/-! ### Port-ring cells and reversible permutation circuits -/

section PortRingCells
variable {N q : ℕ}

/-- Embedding of physical site indices into zero-cost whole-site cells of the port ring. -/
def inlCell : Fin N ↪ (Geometry.portRing N (2 * q + 1)).Cell := ⟨Sum.inl, Sum.inl_injective⟩

/-- Embedding of ring edges into unit-cost adjacent-port cells of the port ring. -/
def inrCell : Fin N ↪ (Geometry.portRing N (2 * q + 1)).Cell := ⟨Sum.inr, Sum.inr_injective⟩

/-- Every whole-site cell `inlCell i` on the port ring has cost `0`. -/
theorem cost_inlCell (i : Fin N) : (Geometry.portRing N (2 * q + 1)).cost (inlCell i) = 0 := rfl

/-- Every adjacent-port cell `inrCell i` on the port ring has cost `1`. -/
theorem cost_inrCell (i : Fin N) : (Geometry.portRing N (2 * q + 1)).cost (inrCell i) = 1 := rfl

/-- A wire `w` lies in the whole-site cell `inlCell i` if and only if its site coordinate is `i`. -/
theorem mem_cell_inlCell {i : Fin N} {w : Fin N × Fin (2 * q + 1)} :
    w ∈ (Geometry.portRing N (2 * q + 1)).cell (inlCell i) ↔ w.1 = i := by
  change w ∈ ({i} ×ˢ Finset.univ : Finset _) ↔ _; rw [Finset.mem_product]; simp

/-- A wire `w` lies in the adjacent-port cell `inrCell j` if and only if it is the port wire
`(j, 0)` or its ring neighbour `(finRotate N j, 0)`. -/
theorem mem_cell_inrCell {j : Fin N} {w : Fin N × Fin (2 * q + 1)} :
    w ∈ (Geometry.portRing N (2 * q + 1)).cell (inrCell j) ↔
      w = (j, 0) ∨ w = (finRotate N j, 0) := by
  change w ∈ ({(j, 0), (finRotate N j, 0)} : Finset _) ↔ _; simp

/-- Any set of whole-site cells `inlCell i` (`i ∈ A`) is pairwise disjoint on the port ring. -/
theorem pairwiseDisjoint_inl (A : Finset (Fin N)) :
    Set.PairwiseDisjoint (A.map (inlCell (q := q)) : Set (Geometry.portRing N (2 * q + 1)).Cell)
      (Geometry.portRing N (2 * q + 1)).cell := by
  intro b hb b' hb' hne
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
  obtain ⟨i', -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb')
  refine Finset.disjoint_left.mpr fun w hw hw' ↦ hne ?_
  rw [mem_cell_inlCell] at hw hw'; rw [← hw, ← hw']

/-- Wire permutation acting independently on each site `i` by `σ i`. -/
def sitePermOf (σ : Fin N → Equiv.Perm (Fin (2 * q + 1))) :
    Equiv.Perm (Fin N × Fin (2 * q + 1)) :=
  Equiv.prodShear (Equiv.refl _) σ

private theorem sitePermOf_mem (σ : Fin N → Equiv.Perm (Fin (2 * q + 1))) :
    ∀ b ∈ (Finset.univ : Finset (Fin N)).map (inlCell (q := q)),
      ∀ v ∈ (Geometry.portRing N (2 * q + 1)).cell b,
        sitePermOf σ v ∈ (Geometry.portRing N (2 * q + 1)).cell b := fun b hb v hv ↦ by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hb; rw [mem_cell_inlCell] at hv ⊢; exact hv

/-- The gate count of a single-layer circuit `Circuit.ofLayer L` equals `L.gateCount`. -/
theorem gateCount_ofLayer {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
    {X Y : S → Type} [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ KrausGate X Y) : (Circuit.ofLayer L).gateCount = L.gateCount :=
  (congrArg (L.gateCount + ·) ((Finset.sup_eq_bot_iff _ _).mpr fun _ _ ↦ rfl)).trans (add_zero _)

/-- Every wire of the `d`-level port-ring qudit system has cardinality in `[1, d]`. -/
theorem card_qudits_port {d : ℕ} [NeZero d] (w : Fin N × Fin (2 * q + 1)) :
    0 < Nat.card (Qudits (Fin N × Fin (2 * q + 1)) d w) ∧
      Nat.card (Qudits (Fin N × Fin (2 * q + 1)) d w) ≤ d := by
  simp only [Qudits, Nat.card_eq_fintype_card, Fintype.card_fin, le_rfl, and_true]
  exact NeZero.pos d

/-- A reversible unitary permutation circuit pair `(fwd, bwd)` on `Geometry.portRing N (2 * q + 1)`
realising conjugation by `sitePermOp π` and `(sitePermOp π)ᴴ` within depth `dep` and port gate
count `gc`. -/
structure PermCirc (N q d dep gc : ℕ) (π : Equiv.Perm (Fin N × Fin (2 * q + 1))) where
  /-- Forward unitary permutation circuit implementing `sitePermOp π`. -/
  fwd : Circuit (Geometry.portRing N (2 * q + 1)) KrausGate
    (Qudits (Fin N × Fin (2 * q + 1)) d) (Qudits (Fin N × Fin (2 * q + 1)) d)
  /-- Inverse unitary permutation circuit implementing `(sitePermOp π)ᴴ`. -/
  bwd : Circuit (Geometry.portRing N (2 * q + 1)) KrausGate
    (Qudits (Fin N × Fin (2 * q + 1)) d) (Qudits (Fin N × Fin (2 * q + 1)) d)
  /-- The forward circuit `fwd` is unbranched. -/
  f_ub : fwd.IsUnbranched
  /-- The inverse circuit `bwd` is unbranched. -/
  b_ub : bwd.IsUnbranched
  /-- Every gate and onsite family of `fwd` is unitary. -/
  f_U : fwd.Forall KrausGate.ev KrausFamily.IsUnitary
  /-- Every gate and onsite family of `bwd` is unitary. -/
  b_U : bwd.Forall KrausGate.ev KrausFamily.IsUnitary
  /-- Every intermediate wire dimension of `fwd` lies in `[1, d]`. -/
  f_dim : fwd.IsDimBounded Finset.univ d
  /-- Every intermediate wire dimension of `bwd` lies in `[1, d]`. -/
  b_dim : bwd.IsDimBounded Finset.univ d
  /-- The depth of `fwd` is at most `dep`. -/
  f_dep : fwd.depth ≤ dep
  /-- The depth of `bwd` is at most `dep`. -/
  b_dep : bwd.depth ≤ dep
  /-- The port gate count of `fwd` is at most `gc`. -/
  f_gc : fwd.gateCount ≤ gc
  /-- The port gate count of `bwd` is at most `gc`. -/
  b_gc : bwd.gateCount ≤ gc
  /-- The channel of `fwd` acts as conjugation by `sitePermOp π`. -/
  f_map : ∀ ρ, fwd.map KrausGate.ev ρ = sitePermOp π * ρ * (sitePermOp π)ᴴ
  /-- The channel of `bwd` acts as conjugation by `(sitePermOp π)ᴴ`. -/
  b_map : ∀ ρ, bwd.map KrausGate.ev ρ = (sitePermOp π)ᴴ * ρ * sitePermOp π

/-- The empty zero-cost identity permutation circuit pair. -/
def PermCirc.nil (N q d : ℕ) [NeZero d] : PermCirc N q d 0 0 1 :=
  ⟨Circuit.done _, Circuit.done _, trivial, trivial, trivial, trivial,
   fun w _ ↦ card_qudits_port w, fun w _ ↦ card_qudits_port w, le_rfl, le_rfl, le_rfl, le_rfl,
   fun ρ ↦ by simp [Circuit.map_done, sitePermOp_one],
   fun ρ ↦ by simp [Circuit.map_done, sitePermOp_one]⟩

/-- The inverse circuit of a `PermCirc` undoes the forward circuit. -/
theorem PermCirc.bwd_fwd {d dep gc : ℕ} {π : Equiv.Perm (Fin N × Fin (2 * q + 1))}
    (s : PermCirc N q d dep gc π)
    (ρ : Matrix (Config (Qudits (Fin N × Fin (2 * q + 1)) d))
      (Config (Qudits (Fin N × Fin (2 * q + 1)) d)) ℂ) :
    s.bwd.map KrausGate.ev (s.fwd.map KrausGate.ev ρ) = ρ := by
  have h := Unitary.star_mul_self_of_mem (sitePermOp_mem_unitary (α := Fin d) π)
  rw [Matrix.star_eq_conjTranspose] at h
  rw [s.b_map, s.f_map, Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one,
    ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- Weakens the depth and gate-count bounds and rewrites the permutation of a `PermCirc`. -/
def PermCirc.weaken {d dep dep' gc gc' : ℕ} {π π' : Equiv.Perm (Fin N × Fin (2 * q + 1))}
    (s : PermCirc N q d dep gc π) (hd : dep ≤ dep') (hg : gc ≤ gc') (hπ : π = π') :
    PermCirc N q d dep' gc' π' :=
  ⟨s.fwd, s.bwd, s.f_ub, s.b_ub, s.f_U, s.b_U, s.f_dim, s.b_dim,
   s.f_dep.trans hd, s.b_dep.trans hd, s.f_gc.trans hg, s.b_gc.trans hg,
   hπ ▸ s.f_map, hπ ▸ s.b_map⟩

/-- Sequential composition of two reversible permutation circuit pairs. -/
def PermCirc.comp {d d₁ g₁ d₂ g₂ : ℕ} {π₁ π₂ : Equiv.Perm (Fin N × Fin (2 * q + 1))}
    (a : PermCirc N q d d₁ g₁ π₁) (b : PermCirc N q d d₂ g₂ π₂) :
    PermCirc N q d (d₁ + d₂) (g₁ + g₂) (π₂ * π₁) :=
  ⟨a.fwd.comp b.fwd, b.bwd.comp a.bwd, a.f_ub.comp b.f_ub, b.b_ub.comp a.b_ub,
   a.f_U.comp _ b.f_U, b.b_U.comp _ a.b_U, a.f_dim.comp b.f_dim, b.b_dim.comp a.b_dim,
   (Circuit.depth_comp _ _).trans (Nat.add_le_add a.f_dep b.f_dep),
   (Circuit.depth_comp _ _).trans (by have := Nat.add_le_add b.b_dep a.b_dep; omega),
   (Circuit.gateCount_comp _ _).trans (Nat.add_le_add a.f_gc b.f_gc),
   (Circuit.gateCount_comp _ _).trans (by have := Nat.add_le_add b.b_gc a.b_gc; omega),
   fun ρ ↦ by
     rw [Circuit.map_comp, LinearMap.comp_apply, a.f_map, b.f_map, ← sitePermOp_mul]
     simp only [conjTranspose_mul, Matrix.mul_assoc],
   fun ρ ↦ by
     rw [Circuit.map_comp, LinearMap.comp_apply, b.b_map, a.b_map, ← sitePermOp_mul]
     simp only [conjTranspose_mul, Matrix.mul_assoc]⟩

/-- Constructs a reversible permutation circuit pair from a single unitary layer `L` whose unique
Kraus operator is `sitePermOp π`, using `L.adjoint` for the inverse direction. -/
def PermCirc.ofLayer {d dep gc : ℕ} [NeZero d] {π : Equiv.Perm (Fin N × Fin (2 * q + 1))}
    (L : Layer (Geometry.portRing N (2 * q + 1)) KrausGate
      (Qudits (Fin N × Fin (2 * q + 1)) d) (Qudits (Fin N × Fin (2 * q + 1)) d))
    (hU : L.Forall KrausGate.ev KrausFamily.IsUnitary)
    (hK : ∀ i, L.kraus KrausGate.ev i = sitePermOp π)
    (hd : L.depth ≤ dep) (hg : L.gateCount ≤ gc) : PermCirc N q d dep gc π :=
  have hUA : L.adjoint.Forall KrausGate.ev KrausFamily.IsUnitary :=
    ⟨fun b ↦ (hU.1 b).adjoint, fun t ↦ (hU.2 t).adjoint⟩
  have hmap {L' : Layer (Geometry.portRing N (2 * q + 1)) KrausGate
      (Qudits (Fin N × Fin (2 * q + 1)) d) (Qudits (Fin N × Fin (2 * q + 1)) d)}
      (hU' : L'.Forall KrausGate.ev KrausFamily.IsUnitary) {U : Matrix _ _ ℂ}
      (hK' : ∀ i, L'.kraus KrausGate.ev i = U) (ρ : Matrix _ _ ℂ) :
      (Circuit.ofLayer L').map KrausGate.ev ρ = U * ρ * Uᴴ := by
    have hCU : (Circuit.ofLayer L').Forall KrausGate.ev KrausFamily.IsUnitary :=
      ⟨hU', fun _ ↦ trivial⟩
    obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev (hCU.mono fun _ h ↦ h.1)
    have : Unique ((Circuit.ofLayer L').krausFamily KrausGate.ev).Index := u
    rw [Circuit.map, KrausFamily.map_apply, Fintype.sum_unique]
    exact congrArg (fun A ↦ A * ρ * Aᴴ) ((Circuit.kraus_ofLayer _ _ _).trans (hK' _))
  ⟨Circuit.ofLayer L, Circuit.ofLayer L.adjoint, Circuit.isUnbranched_ofLayer _,
   Circuit.isUnbranched_ofLayer _, ⟨hU, fun _ ↦ trivial⟩, ⟨hUA, fun _ ↦ trivial⟩,
   Circuit.isDimBounded_ofLayer _ (fun w _ ↦ card_qudits_port w) (fun w _ ↦ card_qudits_port w),
   Circuit.isDimBounded_ofLayer _ (fun w _ ↦ card_qudits_port w) (fun w _ ↦ card_qudits_port w),
   (Circuit.depth_ofLayer _).trans_le hd, (Circuit.depth_ofLayer _).trans_le hd,
   (gateCount_ofLayer _).trans_le hg, (gateCount_ofLayer _).trans_le hg,
   hmap hU hK, fun ρ ↦ by
     rw [hmap hUA (U := (sitePermOp π)ᴴ) fun i ↦ (L.kraus_adjoint i).trans (congrArg _ (hK i)),
       conjTranspose_conjTranspose]⟩

/-- Zero-cost reversible permutation circuit implementing on-site wire permutations `σ`. -/
def PermCirc.site (d : ℕ) [NeZero d] (σ : Fin N → Equiv.Perm (Fin (2 * q + 1))) :
    PermCirc N q d 0 0 (sitePermOf σ) :=
  PermCirc.ofLayer (Layer.ofCells _ (pairwiseDisjoint_inl Finset.univ) fun b ↦
      permGate (sitePermOf σ) _ (by exact sitePermOf_mem σ b b.property))
    (Layer.forall_ofCells _ (KrausFamily.isUnitary_single (one_mem _)) _ _ _ fun b ↦
      isUnitary_permGate (sitePermOf σ) _ (by exact sitePermOf_mem σ b b.property))
    (fun i ↦ kraus_ofCells_permGate _ (pairwiseDisjoint_inl Finset.univ) _
      (by exact sitePermOf_mem σ)
      (fun v hv ↦ (hv (Finset.mem_biUnion.mpr ⟨inlCell v.1,
        Finset.mem_map_of_mem _ (Finset.mem_univ _), mem_cell_inlCell.mpr rfl⟩)).elim) i)
    (by simp [Layer.depth, Layer.ofCells, Finset.filter_map, cost_inlCell])
    (by simp [Layer.gateCount_eq_sum, Layer.ofCells, cost_inlCell])

/-- The forward circuit of a `PermCirc` defines a unitary dilation on the port ring for every
environment wire set `D`, with wire dimension bound `d` and depth at most `dep`. -/
theorem PermCirc.dil_fwd {d dep gc : ℕ} [NeZero d]
    {π : Equiv.Perm (Fin N × Fin (2 * q + 1))} (s : PermCirc N q d dep gc π)
    (D : Finset (Fin N × Fin (2 * q + 1))) :
    IsUnitaryDilation (Geometry.portRing N (2 * q + 1)) D d dep (s.fwd.map KrausGate.ev) :=
  (Circuit.isUnitaryDilation D s.fwd (s.f_U.mono fun _ h ↦ h.isTP) s.f_ub
    (Circuit.isUnitaryOff_of_forall_isUnitary D s.f_U)
    (s.f_dim.mono (Finset.subset_univ _) le_rfl)).mono le_rfl s.f_dep

/-- The inverse circuit of a `PermCirc` defines a unitary dilation on the port ring for every
environment wire set `D`, with wire dimension bound `d` and depth at most `dep`. -/
theorem PermCirc.dil_bwd {d dep gc : ℕ} [NeZero d]
    {π : Equiv.Perm (Fin N × Fin (2 * q + 1))} (s : PermCirc N q d dep gc π)
    (D : Finset (Fin N × Fin (2 * q + 1))) :
    IsUnitaryDilation (Geometry.portRing N (2 * q + 1)) D d dep (s.bwd.map KrausGate.ev) :=
  (Circuit.isUnitaryDilation D s.bwd (s.b_U.mono fun _ h ↦ h.isTP) s.b_ub
    (Circuit.isUnitaryOff_of_forall_isUnitary D s.b_U)
    (s.b_dim.mono (Finset.subset_univ _) le_rfl)).mono le_rfl s.b_dep

end PortRingCells

end UnblockPort

end QuantumCircuit
