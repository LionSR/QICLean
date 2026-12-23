/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.Seq
public import QICLean.ManyBody.Sites.Product.ProductFamily
public import QICLean.ManyBody.Sites.RegionUnion

/-!
# Layers of gates on several cells

A layer of gates on a finite set of pairwise disjoint cells, with the identity elsewhere, is the
parallel application of the gates. Its Kraus operator at an index is the product, in the order
of any enumeration of the cells, of the placements of the matrices of the gates at that index,
and its map is the composite, in the same order, of the maps of the placed gates. The gates need
not be unitary: when they are trace-preserving the layer is trace-preserving
(`Layer.forall_ofCells` with `Layer.isTP_krausFamily`), hence a quantum channel. The layer of
one gate, `Layer.single`, is the case of one cell.

The product is formed along a list of cells, not over the cells as a finite set, because the
placed matrices need not commute in general and the statement must fix their order; the block
factorization of `Layer.kraus_eq_submatrix` splits a layer into two factors, which does not give
a product of one placement per cell.

## Main definitions

* `QuantumCircuit.Layer.ofCells` — gates on disjoint cells, the identity elsewhere.
* `QuantumCircuit.Layer.placeFamily` — the placement of a Kraus family on a region.
* `QuantumCircuit.Layer.onsiteOp` — the onsite operators of a layer at an index.
* `QuantumCircuit.Layer.ofOnsite` — a layer with no cells.
* `QuantumCircuit.Layer.measure`, `QuantumCircuit.Layer.measure.outcome` — the measurement of a
  region, and the outcome of a branch.

## Main results

* `QuantumCircuit.Layer.kraus_ofCells` — the Kraus operators, as products of placements.
* `QuantumCircuit.Layer.kraus_eq_prod_place_mul_piKronecker` — the Kraus operator of any layer as a
  product of placed gates times a product operator.
* `QuantumCircuit.Layer.map_ofCells` — the map, as a composite of the maps of placed gates.
* `QuantumCircuit.Layer.kraus_ofOnsite`, `QuantumCircuit.Layer.depth_ofOnsite` — the Kraus
  operators of an onsite layer, and its depth `0`.
* `QuantumCircuit.Layer.map_krausFamily_ofOnsite` — the map of an onsite layer is the map of the
  product of its onsite families.
* `QuantumCircuit.Layer.kraus_measure` — the Kraus operator of an outcome of a measurement is the
  placed projection onto it.
* `QuantumCircuit.Layer.forall_ofCells`, `QuantumCircuit.Layer.nonempty_index_ofCells`.
* `QuantumCircuit.Layer.single_eq_ofCells` and its cases `QuantumCircuit.Layer.forall_single`,
  `QuantumCircuit.Layer.nonempty_index_single`, `QuantumCircuit.Layer.gateCount_single`,
  `QuantumCircuit.Layer.depth_single`.
-/

@[expose] public section

open Matrix ManyBody Function
open scoped Kronecker

namespace QuantumCircuit

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
  {G : Finset S → (S → Type) → (S → Type) → Type 1} [GateFamily G] {X : S → Type}

namespace Layer

section Definition

variable [∀ s, DecidableEq (X s)]

/-- The gates `g b` on the pairwise disjoint cells `b ∈ cells`, with the identity elsewhere. -/
def ofCells (cells : Finset Γ.Cell) (h : (cells : Set Γ.Cell).PairwiseDisjoint Γ.cell)
    (g : (b : cells) → G (Γ.cell b) X X) : Layer Γ G X X where
  cells := cells
  pairwiseDisjoint := h
  gate := g
  onsite _ := KrausFamily.single 1

omit [Fintype S] [GateFamily G] in
/-- A layer of one gate is the layer of gates on one cell. -/
theorem single_eq_ofCells (b : Γ.Cell) (g : G (Γ.cell b) X X) :
    single b g = ofCells {b} (by simp) fun c ↦ (Finset.mem_singleton.mp c.property).symm ▸ g :=
  rfl

omit [Fintype S] in
/-- A layer of gates with outcomes has a Kraus index. -/
theorem nonempty_index_ofCells (cells : Finset Γ.Cell)
    (h : (cells : Set Γ.Cell).PairwiseDisjoint Γ.cell) (g : (b : cells) → G (Γ.cell b) X X)
    (hg : ∀ b, Nonempty (GateFamily.Outcome (g b))) : Nonempty (ofCells cells h g).Index :=
  ⟨(fun b ↦ Classical.choice (hg b), fun _ ↦ ())⟩

omit [Fintype S] in
/-- A layer of gates satisfying `P`, with the identity elsewhere, satisfies `P` locally when the
identity does. -/
theorem forall_ofCells [∀ s, Fintype (X s)] (ev : Interpretation G)
    {P : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
      KrausFamily α β → Prop}
    (hone : ∀ {α : Type} [Fintype α] [DecidableEq α], P (KrausFamily.single (1 : Matrix α α ℂ)))
    (cells : Finset Γ.Cell) (h : (cells : Set Γ.Cell).PairwiseDisjoint Γ.cell)
    (g : (b : cells) → G (Γ.cell b) X X)
    (hg : ∀ b : cells, P (⟨GateFamily.Outcome (g b), ev (g b)⟩ :
      KrausFamily (RegionConfig X (Γ.cell b)) (RegionConfig X (Γ.cell b)))) :
    (ofCells cells h g).Forall ev P :=
  ⟨hg, fun _ ↦ hone⟩

omit [Fintype S] in
/-- A layer of one gate with an outcome has a Kraus index. -/
theorem nonempty_index_single (b : Γ.Cell) (g : G (Γ.cell b) X X)
    [hg : Nonempty (GateFamily.Outcome g)] : Nonempty (single b g).Index := by
  rw [single_eq_ofCells]
  refine nonempty_index_ofCells _ _ _ fun c ↦ ?_
  obtain ⟨c, hc⟩ := c
  obtain rfl := Finset.mem_singleton.mp hc
  exact hg

omit [Fintype S] in
/-- A layer of one gate satisfying `P` satisfies `P` locally when the identity does. -/
theorem forall_single [∀ s, Fintype (X s)] (ev : Interpretation G)
    {P : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
      KrausFamily α β → Prop}
    (hone : ∀ {α : Type} [Fintype α] [DecidableEq α], P (KrausFamily.single (1 : Matrix α α ℂ)))
    (b : Γ.Cell) (g : G (Γ.cell b) X X)
    (hg : P (⟨GateFamily.Outcome g, ev g⟩ :
      KrausFamily (RegionConfig X (Γ.cell b)) (RegionConfig X (Γ.cell b)))) :
    (single b g).Forall ev P := by
  rw [single_eq_ofCells]
  refine forall_ofCells ev hone _ _ _ fun c ↦ ?_
  obtain ⟨c, hc⟩ := c
  obtain rfl := Finset.mem_singleton.mp hc
  exact hg

omit [Fintype S] [GateFamily G] in
/-- A layer of one gate has the weight of its gate. -/
theorem cellCost_single (w : ∀ ⦃X Y : S → Type⦄ (b : Γ.Cell), G (Γ.cell b) X Y → ℕ)
    (b : Γ.Cell) (g : G (Γ.cell b) X X) : (single b g).cellCost w = w b g := by
  let : Unique (single b g).cells :=
    ⟨⟨⟨b, Finset.mem_singleton_self b⟩⟩, fun c ↦ Subtype.ext (Finset.mem_singleton.mp c.property)⟩
  rw [cellCost, Fintype.sum_unique]
  rfl

omit [Fintype S] [GateFamily G] in
/-- A layer of one gate has the gate count of its cell. -/
theorem gateCount_single (b : Γ.Cell) (g : G (Γ.cell b) X X) :
    (single b g).gateCount = Γ.cost b :=
  cellCost_single _ b g

omit [Fintype S] [GateFamily G] in
/-- A layer of one gate on a cell of positive cost has depth `1`. -/
theorem depth_single (b : Γ.Cell) (g : G (Γ.cell b) X X) (hb : 0 < Γ.cost b) :
    (single b g).depth = 1 := by
  simp [depth, single, Finset.filter_singleton, hb]

end Definition

/-- The layer with no cells and the onsite family `o s` at every site. The local bases may
change, as in a measurement or a preparation. -/
def ofOnsite {X Y : S → Type} (o : (s : S) → KrausFamily (X s) (Y s)) : Layer Γ G X Y where
  cells := ∅
  pairwiseDisjoint := by simp
  gate b := absurd b.property (Finset.notMem_empty _)
  onsite s := o s.val

omit [Fintype S] [GateFamily G] in
/-- An onsite layer has depth `0`. -/
theorem depth_ofOnsite {X Y : S → Type} (o : (s : S) → KrausFamily (X s) (Y s)) :
    (ofOnsite (Γ := Γ) (G := G) o).depth = 0 := by
  simp [depth, ofOnsite]

/-- The Kraus operators of an onsite layer are the products of one operator per site. -/
theorem kraus_ofOnsite {X Y : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] (ev : Interpretation G)
    (o : (s : S) → KrausFamily (X s) (Y s)) (i : (ofOnsite (Γ := Γ) (G := G) o).Index) :
    (ofOnsite (Γ := Γ) (G := G) o).kraus ev i =
      piKronecker fun s ↦ (o s).op (i.2 ⟨s, by simp [ofOnsite]⟩) := by
  ext y x
  rw [kraus, Fintype.prod_eq_one _ fun b ↦ absurd b.property (Finset.notMem_empty _),
    one_mul, piKronecker]
  exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun s ↦ by simp [ofOnsite]) _ _
    fun _ ↦ rfl

/-- The map of an onsite layer is the map of the product `⊗_s o s` of its onsite families. -/
theorem map_krausFamily_ofOnsite {X Y : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] (ev : Interpretation G)
    (o : (s : S) → KrausFamily (X s) (Y s)) :
    ((ofOnsite (Γ := Γ) (G := G) o).krausFamily ev).map = (prodFamily o).map := by
  refine LinearMap.ext fun ρ ↦ ?_
  rw [KrausFamily.map_apply, KrausFamily.map_apply]
  let e : (ofOnsite (Γ := Γ) (G := G) o).Index ≃ (prodFamily o).Index :=
    { toFun := fun i s ↦ i.2 ⟨s, by simp [ofOnsite]⟩
      invFun := fun j ↦ (fun b ↦ absurd b.property (Finset.notMem_empty _), fun s ↦ j s.val)
      left_inv := fun i ↦ Prod.ext (funext fun b ↦ absurd b.property (Finset.notMem_empty _)) rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.sum_equiv e _ _ fun i ↦ by
    change (ofOnsite (Γ := Γ) (G := G) o).kraus ev i * ρ *
      ((ofOnsite (Γ := Γ) (G := G) o).kraus ev i)ᴴ = _
    rw [kraus_ofOnsite]
    rfl

section Measure

variable [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- The measurement of the region `D` in the computational basis: the onsite layer with the
measurement of the basis at the sites of `D` and the identity elsewhere. -/
def measure (D : Finset S) : Layer Γ G X X :=
  ofOnsite fun s ↦ if s ∈ D then KrausFamily.measure (X s) else KrausFamily.single 1

/-- The outcome of a branch of the measurement of `D`: a configuration of `D`. -/
def measure.outcome {D : Finset S} (i : (measure (Γ := Γ) (G := G) (X := X) D).Index) :
    RegionConfig X D :=
  fun v ↦ cast (congrArg KrausFamily.Index (by simp [v.property] :
    (if v.val ∈ D then KrausFamily.measure (X v) else KrausFamily.single 1) =
      KrausFamily.measure (X v)))
    (i.2 ⟨v.val, by simp [measure, ofOnsite]⟩)

omit [∀ s, Fintype (X s)] in
private theorem op_eq_of_eq_measure {α : Type} [Fintype α] [DecidableEq α]
    {K : KrausFamily α α} (h : K = KrausFamily.measure α) (j : K.Index) :
    K.op j = Matrix.single (cast (congrArg KrausFamily.Index h) j : α)
      (cast (congrArg KrausFamily.Index h) j : α) 1 := by
  subst h
  rfl

private theorem op_eq_of_eq_single {α : Type} [DecidableEq α] {K : KrausFamily α α}
    (h : K = KrausFamily.single 1) (j : K.Index) : K.op j = 1 := by
  subst h
  rfl

/-- The Kraus operator of the outcome `x` of the measurement of `D` is the projection onto `x`,
placed on `D`. -/
theorem kraus_measure (ev : Interpretation G) (D : Finset S)
    (i : (measure (Γ := Γ) (G := G) (X := X) D).Index) :
    (measure (Γ := Γ) (G := G) (X := X) D).kraus ev i =
      place D (Matrix.single (measure.outcome i) (measure.outcome i) 1) := by
  refine (kraus_ofOnsite ev _ i).trans ?_
  ext y x
  rw [piKronecker_apply, place_apply, Matrix.single_apply]
  have hD : ∀ s (hs : s ∈ D), ((if s ∈ D then KrausFamily.measure (X s) else
      KrausFamily.single 1).op (i.2 ⟨s, by simp [measure, ofOnsite]⟩)) (y s) (x s) =
      if measure.outcome i ⟨s, hs⟩ = y s ∧ measure.outcome i ⟨s, hs⟩ = x s then 1 else 0 :=
    fun s hs ↦ (congrFun (congrFun (op_eq_of_eq_measure (by simp [hs]) _) (y s)) (x s)).trans
      (by rw [Matrix.single_apply]; rfl)
  have hN : ∀ s (hs : s ∉ D), ((if s ∈ D then KrausFamily.measure (X s) else
      KrausFamily.single 1).op (i.2 ⟨s, by simp [measure, ofOnsite]⟩)) (y s) (x s) =
      if y s = x s then 1 else 0 :=
    fun s hs ↦ (congrFun (congrFun (op_eq_of_eq_single (by simp [hs]) _) (y s)) (x s)).trans
      (Matrix.one_apply ..)
  by_cases h : (∀ v ∉ D, y v = x v) ∧
      measure.outcome i = (fun v : {v // v ∈ D} ↦ y v) ∧
        measure.outcome i = fun v : {v // v ∈ D} ↦ x v
  · rw [ite_eq_left h.1, ite_eq_left h.2]
    refine Fintype.prod_eq_one _ fun s ↦ ?_
    by_cases hs : s ∈ D
    · exact (hD s hs).trans (ite_eq_left ⟨congrFun h.2.1 ⟨s, hs⟩, congrFun h.2.2 ⟨s, hs⟩⟩)
    · exact (hN s hs).trans (ite_eq_left (h.1 s hs))
  · rw [show (if ∀ v ∉ D, y v = x v then (if measure.outcome i = (fun v : {v // v ∈ D} ↦ y v) ∧
        measure.outcome i = (fun v : {v // v ∈ D} ↦ x v) then (1 : ℂ) else 0) else 0) = 0 by
      split_ifs with h1 h2 <;> first | rfl | exact absurd ⟨h1, h2⟩ h]
    by_cases h1 : ∀ v ∉ D, y v = x v
    · have h2 : ¬(measure.outcome i = (fun v : {v // v ∈ D} ↦ y v) ∧
        measure.outcome i = fun v : {v // v ∈ D} ↦ x v) :=
        fun h2 ↦ h ⟨h1, h2⟩
      obtain ⟨v, hv⟩ : ∃ v : {v // v ∈ D},
          ¬(measure.outcome i v = y v ∧ measure.outcome i v = x v) := by
        by_contra hc
        push Not at hc
        exact h2 ⟨funext fun v ↦ (hc v).1, funext fun v ↦ (hc v).2⟩
      exact Finset.prod_eq_zero (Finset.mem_univ v.val)
        ((hD v.val v.property).trans (ite_eq_right hv))
    · push Not at h1
      obtain ⟨v, hv, hne⟩ := h1
      exact Finset.prod_eq_zero (Finset.mem_univ v) ((hN v hv).trans (ite_eq_right hne))

end Measure

section Product

variable [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] {ι : Type} (r : ι → Finset S)

/-- The union of the regions `r c` of a list. -/
private def unionOf (l : List ι) : Finset S :=
  l.foldr (fun c U ↦ r c ∪ U) ∅

omit [Fintype S] in
private theorem mem_unionOf {l : List ι} {v : S} : v ∈ unionOf r l ↔ ∃ c ∈ l, v ∈ r c := by
  induction l with
  | nil => simp [unionOf]
  | cons c l ih =>
    change v ∈ r c ∪ unionOf r l ↔ _
    simp [ih]

omit [Fintype S] in
private theorem disjoint_unionOf {c : ι} {l : List ι} (hl : (c :: l).Pairwise (Disjoint on r)) :
    Disjoint (r c) (unionOf r l) := by
  refine Finset.disjoint_left.mpr fun v hv hv' ↦ ?_
  obtain ⟨c', hc', hv'⟩ := (mem_unionOf r).mp hv'
  exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hl).1 c' hc') hv hv'

/-- The product of matrices on pairwise disjoint regions, as a matrix on their union. -/
private noncomputable def prodOn
    (V : (c : ι) → Matrix (RegionConfig X (r c)) (RegionConfig X (r c)) ℂ) :
    (l : List ι) → l.Pairwise (Disjoint on r) →
      Matrix (RegionConfig X (unionOf r l)) (RegionConfig X (unionOf r l)) ℂ
  | [], _ => 1
  | c :: l, hl => reindex (regionUnionEquiv (disjoint_unionOf r hl)).symm
      (regionUnionEquiv (disjoint_unionOf r hl)).symm (V c ⊗ₖ prodOn V l hl.of_cons)

private theorem prod_place_eq_place_prodOn
    (V : (c : ι) → Matrix (RegionConfig X (r c)) (RegionConfig X (r c)) ℂ) :
    (l : List ι) → (hl : l.Pairwise (Disjoint on r)) →
      (l.map fun c ↦ place (r c) (V c)).prod = place (unionOf r l) (prodOn r V l hl)
  | [], _ => by
    rw [List.map_nil, List.prod_nil]
    exact (place_one (X := X) (D := ∅)).symm
  | c :: l, hl => by
    rw [List.map_cons, List.prod_cons, prod_place_eq_place_prodOn V l hl.of_cons]
    exact (place_union_kronecker (disjoint_unionOf r hl) _ _).symm

omit [Fintype S] [∀ s, Fintype (X s)] in
private theorem prodOn_apply
    (V : (c : ι) → Matrix (RegionConfig X (r c)) (RegionConfig X (r c)) ℂ)
    (y x : Config X) : (l : List ι) → (hl : l.Pairwise (Disjoint on r)) →
      prodOn r V l hl (fun v ↦ y v) (fun v ↦ x v) =
        (l.map fun c ↦ V c (fun v ↦ y v) (fun v ↦ x v)).prod
  | [], _ => by
    simp only [prodOn, Matrix.one_apply, List.map_nil, List.prod_nil, ite_eq_left_iff, zero_ne_one,
      imp_false, not_not]
    exact funext fun v ↦ absurd v.property (Finset.notMem_empty _)
  | c :: l, hl => by
    change (V c ⊗ₖ prodOn r V l hl.of_cons)
      (regionUnionEquiv (disjoint_unionOf r hl) fun v ↦ y v)
      (regionUnionEquiv (disjoint_unionOf r hl) fun v ↦ x v) = _
    rw [kroneckerMap_apply, List.map_cons, List.prod_cons]
    exact congrArg _ (prodOn_apply V y x l hl.of_cons)

/-- The composite of the maps of Kraus families along a list is the map of the family of
products of their operators, indexed by a choice of an index at every position. -/
private theorem prod_map_apply {α : Type} [Fintype α] [DecidableEq α]
    (F : ι → KrausFamily α α) : (l : List ι) → ∀ ρ, (l.map fun c ↦ (F c).map).prod ρ =
      ∑ f : (k : Fin l.length) → (F (l.get k)).Index,
        (List.ofFn fun k ↦ (F (l.get k)).op (f k)).prod * ρ *
          ((List.ofFn fun k ↦ (F (l.get k)).op (f k)).prod)ᴴ
  | [], ρ => by simp
  | c :: l, ρ => by
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, prod_map_apply F l,
      KrausFamily.map_apply]
    refine Eq.trans ?_ ((Fin.consEquiv fun k : Fin (l.length + 1) ↦
      (F ((c :: l).get k)).Index).sum_comp _)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [List.ofFn_succ, List.prod_cons, Fin.consEquiv_apply, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl

end Product

variable [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- The Kraus operator of a layer of gates on disjoint cells at the index `i` is the product of
the placements of the matrices of the gates at `i`, in the order of any enumeration `l` of the
cells. -/
theorem kraus_ofCells (ev : Interpretation G) (cells : Finset Γ.Cell)
    (h : (cells : Set Γ.Cell).PairwiseDisjoint Γ.cell) (g : (b : cells) → G (Γ.cell b) X X)
    (l : List cells) (hl : l.Nodup) (hall : ∀ c, c ∈ l) (i : (ofCells cells h g).Index) :
    (ofCells cells h g).kraus ev i =
      (l.map fun c : cells ↦ place (Γ.cell c) (ev (g c) (i.1 c))).prod := by
  have hpw : l.Pairwise (Disjoint on fun c : cells ↦ Γ.cell c) :=
    hl.pairwise_of_forall_ne fun a _ b _ hab ↦ h a.property b.property fun e ↦ hab (Subtype.ext e)
  have hmem : ∀ v, v ∈ unionOf (fun c : cells ↦ Γ.cell c) l ↔ v ∈ cells.biUnion Γ.cell :=
    fun v ↦ by
      rw [mem_unionOf, Finset.mem_biUnion]
      exact ⟨fun ⟨c, _, hv⟩ ↦ ⟨c, c.property, hv⟩, fun ⟨b, hb, hv⟩ ↦ ⟨⟨b, hb⟩, hall _, hv⟩⟩
  rw [prod_place_eq_place_prodOn (fun c : cells ↦ Γ.cell c) _ l hpw]
  ext y x
  rw [place_apply, prodOn_apply _ _ y x l hpw, ← List.prod_toFinset _ hl,
    Finset.eq_univ_of_forall fun c ↦ List.mem_toFinset.mpr (hall c)]
  change (∏ b : cells, ev (g b) (i.1 b) (fun v ↦ y v) (fun v ↦ x v)) *
    ∏ s : {s // s ∉ cells.biUnion Γ.cell},
      (KrausFamily.single (1 : Matrix (X s) (X s) ℂ)).op (i.2 s) (y s) (x s) = _
  have hfree : ∏ s : {s // s ∉ cells.biUnion Γ.cell},
      (KrausFamily.single (1 : Matrix (X s) (X s) ℂ)).op (i.2 s) (y s) (x s) =
        if ∀ v ∉ unionOf (fun c : cells ↦ Γ.cell c) l, y v = x v then 1 else 0 := by
    change ∏ s : {s // s ∉ cells.biUnion Γ.cell}, (1 : Matrix (X s) (X s) ℂ) (y s) (x s) = _
    simp only [Matrix.one_apply]
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies, Subtype.forall, hmem]
  rw [hfree, mul_ite, mul_one, mul_zero]

omit [Fintype S] [∀ s, Fintype (X s)] in
/-- The onsite operators of a layer at the Kraus index `i`: the operator of the onsite family at
every site met by no cell, and the identity at the sites of the cells. -/
def onsiteOp (L : Layer Γ G X X) (i : L.Index) (s : S) : Matrix (X s) (X s) ℂ :=
  if h : s ∉ L.cells.biUnion Γ.cell then (L.onsite ⟨s, h⟩).op (i.2 ⟨s, h⟩) else 1

/-- **The Kraus operator of a layer.** At the index `i`, it is the product of the placements of
the matrices of the gates at `i`, in the order of any enumeration `l` of the cells, times the
product of the onsite operators at `i`. -/
theorem kraus_eq_prod_place_mul_piKronecker (ev : Interpretation G) (L : Layer Γ G X X)
    (l : List L.cells) (hl : l.Nodup) (hall : ∀ c, c ∈ l) (i : L.Index) :
    L.kraus ev i =
      (l.map fun c : L.cells ↦ ManyBody.place (Γ.cell c) (ev (L.gate c) (i.1 c))).prod *
        piKronecker (L.onsiteOp i) := by
  rw [← kraus_ofCells ev L.cells L.pairwiseDisjoint L.gate l hl hall (i.1, fun _ ↦ ())]
  set D := L.cells.biUnion Γ.cell
  ext y x
  rw [Matrix.mul_apply]
  let z : Config X := fun s ↦ if s ∈ D then x s else y s
  have hcell (b : L.cells) :
      (fun v : {v // v ∈ Γ.cell b} ↦ z v) = fun v : {v // v ∈ Γ.cell b} ↦ x v :=
    funext fun v ↦ show (if (v : S) ∈ D then x v else y v) = x v from
      ite_eq_left (show (v : S) ∈ D from Finset.mem_biUnion.mpr ⟨b, b.property, v.property⟩)
  have hfree (s : S) (hs : s ∉ D) : z s = y s := ite_eq_right hs
  have hD (s : S) (hs : ¬s ∉ D) : z s = x s := ite_eq_left (not_not.mp hs)
  have hu (s : S) (hs : ¬s ∉ D) : L.onsiteOp i s = 1 := dite_eq_right hs
  have hK (w : Config X) : (ofCells L.cells L.pairwiseDisjoint L.gate).kraus ev (i.1, fun _ ↦ ())
      y w = (∏ b : L.cells, ev (L.gate b) (i.1 b) (fun v ↦ y v) (fun v ↦ w v)) *
        ∏ s : L.Free, (1 : Matrix (X s) (X s) ℂ) (y s) (w s) :=
    rfl
  rw [Finset.sum_eq_single z]
  · rw [hK, piKronecker_apply, kraus_apply, ← Fintype.prod_subtype_mul_prod_subtype (· ∉ D)]
    simp only [hcell]
    rw [Fintype.prod_eq_one (fun s : {s // ¬s ∉ D} ↦ L.onsiteOp i s (z s) (x s))
      fun s ↦ by rw [hu s s.property, hD s s.property, one_apply_eq],
      Fintype.prod_eq_one (fun s : L.Free ↦ (1 : Matrix (X s) (X s) ℂ) (y s) (z s))
        fun s ↦ by rw [hfree s s.property, one_apply_eq], mul_one, mul_one]
    refine congrArg _ (Fintype.prod_congr _ _ fun s ↦ ?_)
    rw [onsiteOp, dite_eq_left s.property, hfree s s.property]
  · intro w _ hw
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hw
    by_cases hsD : s ∉ D
    · rw [hK]
      refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (Finset.prod_eq_zero
        (Finset.mem_univ (⟨s, hsD⟩ : L.Free)) ?_)) _
      exact one_apply_ne fun h : y s = w s ↦ hs (h.symm.trans (hfree s hsD).symm)
    · rw [piKronecker_apply, Finset.prod_eq_zero (Finset.mem_univ s)
        (by rw [hu s hsD]; exact one_apply_ne fun h ↦ hs (h.trans (hD s hsD).symm)), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ z) h

omit [Fintype S] in
theorem onsiteOp_mem_unitaryGroup {L : Layer Γ KrausGate X X}
    (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) (i : L.Index) (s : S) :
    L.onsiteOp i s ∈ unitaryGroup (X s) ℂ := by
  by_cases h : s ∉ L.cells.biUnion Γ.cell
  · rw [onsiteOp, dite_eq_left h, mem_unitaryGroup_iff', star_eq_conjTranspose]
    exact ((hL.2 ⟨s, h⟩).2 _).1
  · rw [onsiteOp, dite_eq_right h]
    exact one_mem _

/-- The Kraus family `K ↦ K ⊗ 1` of a Kraus family on a region. -/
noncomputable def placeFamily (D : Finset S)
    (K : KrausFamily (RegionConfig X D) (RegionConfig X D)) : KrausFamily (Config X) (Config X) :=
  ⟨K.Index, fun i ↦ place D (K.op i)⟩

/-- The map of a layer of gates on disjoint cells is the composite of the maps of the placed
gates, in the order of any enumeration `l` of the cells. The gates need not have one matrix, so
the layer may be a quantum channel that is not unitary. -/
theorem map_ofCells (ev : Interpretation G) (cells : Finset Γ.Cell)
    (h : (cells : Set Γ.Cell).PairwiseDisjoint Γ.cell) (g : (b : cells) → G (Γ.cell b) X X)
    (l : List cells) (hl : l.Nodup) (hall : ∀ c, c ∈ l) :
    ((ofCells cells h g).krausFamily ev).map =
      (l.map fun c : cells ↦ (placeFamily (Γ.cell c)
        ⟨GateFamily.Outcome (g c), ev (g c)⟩).map).prod := by
  refine LinearMap.ext fun ρ ↦ ?_
  rw [prod_map_apply, KrausFamily.map_apply]
  let e : ((k : Fin l.length) → GateFamily.Outcome (g (l.get k))) ≃ (ofCells cells h g).Index :=
    (Equiv.piCongrLeft (fun c ↦ GateFamily.Outcome (g c))
      (hl.getEquivOfForallMemList l hall)).trans
      (Equiv.prodUnique _ ((s : (ofCells cells h g).Free) → Unit)).symm
  refine (Fintype.sum_equiv e _ _ fun f ↦ ?_).symm
  have hK : (ofCells cells h g).kraus ev (e f) =
      (List.ofFn fun k ↦ place (Γ.cell (l.get k)) (ev (g (l.get k)) (f k))).prod := by
    rw [kraus_ofCells ev cells h g l hl hall, ← List.ofFn_getElem_eq_map]
    congr 1
    refine List.ofFn_inj.mpr (funext fun k ↦ ?_)
    change place _ (ev _ (Equiv.piCongrLeft (fun c ↦ GateFamily.Outcome (g c))
      (hl.getEquivOfForallMemList l hall) f (hl.getEquivOfForallMemList l hall k))) = _
    exact congrArg (fun o ↦ place (Γ.cell (l.get k)) (ev (g (l.get k)) o))
      (Equiv.piCongrLeft_apply_apply (fun c ↦ GateFamily.Outcome (g c))
        (hl.getEquivOfForallMemList l hall) f k)
  change _ = (ofCells cells h g).kraus ev (e f) * ρ * ((ofCells cells h g).kraus ev (e f))ᴴ
  rw [hK]
  rfl

end Layer

namespace Circuit

variable {X Y : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Y s)]
  [∀ s, DecidableEq (Y s)]

/-- The circuit of an onsite layer of single operators `V s` is the conjugation by their product
`⊗ₛ V s`. -/
theorem map_ofLayer_ofOnsite_single (ev : Interpretation G) (V : ∀ s, Matrix (Y s) (X s) ℂ)
    (ρ : Matrix (Config X) (Config X) ℂ) :
    (ofLayer (Layer.ofOnsite (Γ := Γ) (G := G) fun s ↦ KrausFamily.single (V s))).map ev ρ =
      piKronecker V * ρ * (piKronecker V)ᴴ := by
  set L : Layer Γ G X Y := Layer.ofOnsite fun s ↦ KrausFamily.single (V s)
  have : Subsingleton L.Index := ⟨fun i j ↦ Prod.ext
    (funext fun b : L.cells ↦ absurd b.property (Finset.notMem_empty _))
    (funext fun _ ↦ Subsingleton.elim (α := Unit) _ _)⟩
  let i₀ : L.Index := (fun b ↦ absurd b.property (Finset.notMem_empty _), fun _ ↦ ())
  rw [ofLayer, map_step, Fintype.sum_subsingleton _ i₀, map_done, LinearMap.id_apply,
    Layer.kraus_ofOnsite]
  rfl

/-- The channel of a single-cell layer equals the channel of the placed gate family. -/
theorem map_ofLayer_single {W : S → Type} [∀ s, Fintype (W s)] [∀ s, DecidableEq (W s)]
    (c₀ : Γ.Cell) (K : KrausGate (Γ.cell c₀) W W) :
    (ofLayer (Layer.single c₀ K)).map KrausGate.ev =
      (Layer.placeFamily (Γ.cell c₀) K).map := LinearMap.ext fun ρ ↦ by
  rw [map_ofLayer, KrausFamily.map_apply, KrausFamily.map_apply]
  refine Fintype.sum_equiv (⟨fun i ↦ i.1 ⟨c₀, Finset.mem_singleton_self _⟩,
    fun k ↦ (fun ⟨_, h⟩ ↦ cast (by cases Finset.mem_singleton.mp h; rfl) k, fun _ ↦ ()),
    fun _ ↦ Prod.ext (funext fun ⟨_, h⟩ ↦ by cases Finset.mem_singleton.mp h; rfl) rfl,
    fun _ ↦ rfl⟩ : (Layer.single c₀ K).Index ≃ K.Index) _ _ fun i ↦
    congrArg (fun M ↦ M * ρ * Mᴴ) (Layer.kraus_single KrausGate.ev c₀ K i)

end Circuit

end QuantumCircuit
