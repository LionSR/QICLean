/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerEntropy.WeylAverage
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# The stabilizer entropy gap of the gauge-invariant subspace

A lattice gauge theory with a finite gauge group `G` on a finite graph has the basis states `|g⟩`,
where `g` assigns a group element to every edge. Gauge transformations act by `(h · g)_e = h_{src
e} g_e h_{tgt e}⁻¹`, and the gauge-invariant subspace is spanned by the normalized indicator
vectors of the orbits. The stabilizer entropy gap compares the mean linear stabilizer entropy of
its unit vectors with that of the unit vectors of `ℂ^D`, `D` the number of orbits, with the Weyl
operators of an abelian group of order `D`.

arXiv:2601.15842 shows that the gap is zero for discrete abelian gauge groups and expects a
difference for nonabelian ones. Two precise statements are proved here. For every finite gauge
group, the gauge-invariant subspace is a stabilizer code for some labelling if and only if the
group is commutative or the graph is a tree. For groups of odd order the same condition
characterizes gap zero, and otherwise the gap is positive. For even order a noncommutative group
can have a negative gap, see `QICLean.Representation.StabilizerEntropy.ExtraspecialGap`. The Weyl
operators are those of an arbitrary finite abelian group; the source uses prime dimensions and
tensor products of them.

## Main results

* `StabilizerEntropy.GaugeGraph.exists_isStabilizerCode_iff`: the characterization of stabilizer
  codes, for every finite gauge group.
* `StabilizerEntropy.GaugeGraph.stabilizerEntropyGap_nonneg`: for odd order the gap is
  nonnegative.
* `StabilizerEntropy.GaugeGraph.stabilizerEntropyGap_pos`: for odd order the gap is positive if
  `G` is not commutative and the graph stays connected after the removal of some edge, for every
  labelling of the basis by a finite abelian group.
* `StabilizerEntropy.GaugeGraph.exists_stabilizerEntropyGap_eq_zero_iff`: for odd order, on a
  connected graph, the gap is zero for some labelling if and only if `G` is commutative or the
  graph is a tree.

The step from the orbits to codes: the diagonal of the projection onto a stabilizer code is
constant on its support, so all orbits have the same size. The trivial configuration is fixed by
all constant gauge transformations, and a configuration with one noncentral element on an edge of
a cycle by fewer.

## References

* arXiv:2601.15842, *Magic of discrete lattice gauge theories*, for the gap and the expectation.
* arXiv:2512.23013, *Stabilizer entropy of subspaces*, for the mean stabilizer entropy of a
  subspace.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators ComplexOrder

namespace StabilizerEntropy

/-! ### Subspaces spanned by the normalized indicator vectors of a partition -/

section Partition

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [Fintype Ω] [DecidableEq Ω]

/-- The number of labels in a block of the partition of `X` given by `π`. -/
def blockCard (π : X → Ω) (w : Ω) : ℕ := (Finset.univ.filter fun x ↦ π x = w).card

/-- The isometry whose columns are the normalized indicator vectors of the blocks of a partition. -/
noncomputable def blockIsometry (π : X → Ω) : Matrix X Ω ℂ :=
  Matrix.of fun x w ↦ if π x = w then ((√(blockCard π w) : ℝ) : ℂ)⁻¹ else 0

omit [DecidableEq X] [Fintype Ω] in
theorem blockCard_pos (π : X → Ω) (x : X) : 0 < blockCard π (π x) :=
  Finset.card_pos.mpr ⟨x, by simp⟩

omit [DecidableEq X] [Fintype Ω] in
private theorem inv_sqrt_mul (π : X → Ω) (w : Ω) :
    ((√(blockCard π w) : ℝ) : ℂ)⁻¹ * ((√(blockCard π w) : ℝ) : ℂ)⁻¹ = (blockCard π w : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

omit [DecidableEq X] [Fintype Ω] in
theorem blockIsometry_conjTranspose_mul_self {π : X → Ω} (hπ : Function.Surjective π) :
    (blockIsometry π)ᴴ * blockIsometry π = 1 := by
  ext v w
  simp only [Matrix.mul_apply, conjTranspose_apply, blockIsometry, of_apply, apply_ite star,
    star_zero, Complex.star_def, map_inv₀, Complex.conj_ofReal, mul_ite, ite_mul, zero_mul,
    mul_zero, Matrix.one_apply]
  by_cases h : v = w
  · subst h
    obtain ⟨x, rfl⟩ := hπ v
    have h0 : (blockCard π (π x) : ℂ) ≠ 0 := by exact_mod_cast (blockCard_pos π x).ne'
    have h1 : ∀ y, (if π y = π x then if π y = π x then
        ((√(blockCard π (π x)) : ℝ) : ℂ)⁻¹ * ((√(blockCard π (π x)) : ℝ) : ℂ)⁻¹ else 0 else 0) =
        if π y = π x then (blockCard π (π x) : ℂ)⁻¹ else 0 := by
      intro y
      split_ifs <;> simp [inv_sqrt_mul]
    simp only [h1, ite_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ h0
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h2.symm.trans h1) h
    · rfl
    · rfl

omit [DecidableEq X] in
theorem blockIsometry_mul_conjTranspose (π : X → Ω) (x y : X) :
    (blockIsometry π * (blockIsometry π)ᴴ) x y =
      if π x = π y then (blockCard π (π x) : ℂ)⁻¹ else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, blockIsometry, of_apply, apply_ite star,
    star_zero, Complex.star_def, map_inv₀, Complex.conj_ofReal, mul_ite, ite_mul, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, inv_sqrt_mul]
  by_cases h : π x = π y
  · simp [h]
  · simp [h]

/-- If the blocks are the cosets of a subgroup, then the projection onto the span of their indicator
vectors is the average of the shifts by the subgroup. -/
theorem blockIsometry_mul_conjTranspose_of_coset [AddCommGroup X] {π : X → Ω} (S : AddSubgroup X)
    [Fintype S] (hS : ∀ x y, π x = π y ↔ x - y ∈ S) :
    blockIsometry π * (blockIsometry π)ᴴ =
      (Fintype.card S : ℂ)⁻¹ • ∑ s : S, weyl ((s : X), 0) := by
  classical
  have hcard (x : X) : blockCard π (π x) = Fintype.card S := by
    rw [blockCard, Fintype.card_subtype (fun y : X ↦ y ∈ S)]
    refine Finset.card_bij (fun y _ ↦ y - x) (fun y hy ↦ ?_) (fun y _ z _ h ↦ sub_left_injective h)
      fun s hs ↦ ⟨s + x, ?_, add_sub_cancel_right s x⟩
    · simpa [← hS] using hy
    · simpa [hS] using hs
  ext x y
  rw [blockIsometry_mul_conjTranspose, hcard, Matrix.smul_apply, Matrix.sum_apply]
  simp only [weyl, of_apply, AddChar.zero_apply, smul_eq_mul]
  by_cases h : x - y ∈ S
  · rw [ite_eq_left ((hS x y).mpr h), Finset.sum_eq_single ⟨x - y, h⟩]
    · simp
    · intro s _ hs
      rw [ite_eq_right_iff]
      intro h1
      exact absurd (Subtype.ext (eq_sub_of_add_eq' h1.symm)) hs
    · simp
  · rw [ite_eq_right (mt (hS x y).mp h), Finset.sum_eq_zero, mul_zero]
    intro s _
    rw [ite_eq_right_iff]
    intro h1
    exact absurd (by rw [h1]; simp) h

/-- The mean stabilizer purity of the span of the blocks of a partition attains the bound when the
blocks are the cosets of a subgroup. -/
theorem meanStabilizerPurity_blockIsometry_of_coset [AddCommGroup X] (hX : Odd (Fintype.card X))
    {π : X → Ω} (hπ : Function.Surjective π) (S : AddSubgroup X)
    (hS : ∀ x y, π x = π y ↔ x - y ∈ S) (a : Ω) :
    meanStabilizerPurity (blockIsometry π) a = 3 / (Fintype.card Ω + 2) := by
  classical
  exact meanStabilizerPurity_eq_of_shift_average hX (blockIsometry_conjTranspose_mul_self hπ) a S
    (blockIsometry_mul_conjTranspose_of_coset S hS)

/-- If the span of the blocks of a partition is a stabilizer code, then all blocks have the same
cardinality. -/
theorem blockCard_eq_of_isStabilizerCode [AddCommGroup X] {π : X → Ω} (hπ : Function.Surjective π)
    (h : IsStabilizerCode (blockIsometry π)) (x y : X) :
    blockCard π (π x) = blockCard π (π y) := by
  have hd (z : X) : (blockIsometry π * (blockIsometry π)ᴴ) z z = (blockCard π (π z) : ℂ)⁻¹ := by
    rw [blockIsometry_mul_conjTranspose, ite_eq_left rfl]
  have h0 (z : X) : (blockCard π (π z) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (blockCard_pos π z).ne')
  have h1 := h.diag_eq (blockIsometry_conjTranspose_mul_self hπ)
    (x := x) (y := y) (by rw [hd]; exact h0 x) (by rw [hd]; exact h0 y)
  rw [hd, hd] at h1
  exact_mod_cast inv_injective h1

/-- If the span of the blocks of a partition attains the bound, then all blocks have the same
cardinality. -/
theorem blockCard_eq_of_meanStabilizerPurity_eq [AddCommGroup X] (hX : Odd (Fintype.card X))
    {π : X → Ω} (hπ : Function.Surjective π) (a : Ω)
    (h : meanStabilizerPurity (blockIsometry π) a = 3 / (Fintype.card Ω + 2)) (x y : X) :
    blockCard π (π x) = blockCard π (π y) :=
  blockCard_eq_of_isStabilizerCode hπ (fun p ↦ norm_trace_eq_zero_or_of_meanStabilizerPurity_eq hX
    (blockIsometry_conjTranspose_mul_self hπ) a h p) x y

end Partition

/-! ### Gauge transformations on a graph -/

/-- A finite directed multigraph, given by the source and the target of every edge. -/
structure GaugeGraph (V E : Type*) where
  /-- The source of an edge. -/
  src : E → V
  /-- The target of an edge. -/
  tgt : E → V

namespace GaugeGraph

variable {V E : Type*} (Γ : GaugeGraph V E)

/-- The configurations of group elements on the edges. -/
def Config (_ : GaugeGraph V E) (G : Type*) : Type _ := E → G

/-- Gauge transformations: `(h · g)_e = h_{src e} g_e h_{tgt e}⁻¹`. -/
instance (G : Type*) [Group G] : MulAction (V → G) (Γ.Config G) where
  smul h g := fun e ↦ h (Γ.src e) * g e * (h (Γ.tgt e))⁻¹
  one_smul g := by
    funext e
    change (1 : V → G) (Γ.src e) * g e * ((1 : V → G) (Γ.tgt e))⁻¹ = g e
    simp
  mul_smul h k g := by
    funext e
    change (h * k) (Γ.src e) * g e * ((h * k) (Γ.tgt e))⁻¹ =
      h (Γ.src e) * (k (Γ.src e) * g e * (k (Γ.tgt e))⁻¹) * (h (Γ.tgt e))⁻¹
    simp [mul_assoc]

theorem smul_apply {G : Type*} [Group G] (h : V → G) (g : Γ.Config G) (e : E) :
    (h • g) e = h (Γ.src e) * g e * (h (Γ.tgt e))⁻¹ := rfl

/-- Two vertices are joined by a path of edges in `F`. -/
def Joined (F : Set E) : V → V → Prop :=
  Relation.EqvGen fun v w ↦ ∃ e ∈ F, Γ.src e = v ∧ Γ.tgt e = w

/-- The edges in `F` connect all vertices. -/
def ConnectedOn (F : Set E) : Prop := ∀ v w, Γ.Joined F v w

/-- The graph is a tree: it is connected, and removing any edge disconnects it. -/
def IsTree : Prop := Γ.ConnectedOn Set.univ ∧ ∀ e, ¬Γ.ConnectedOn {e}ᶜ

/-- A gauge transformation that fixes the configuration on the edges of `F`, where the configuration
is trivial, is constant along paths in `F`. -/
theorem eq_of_joined {G : Type*} [Group G] {F : Set E} {h : V → G}
    (hF : ∀ e ∈ F, h (Γ.src e) = h (Γ.tgt e)) {v w : V} (hvw : Γ.Joined F v w) : h v = h w := by
  induction hvw with
  | rel v w hvw =>
    obtain ⟨e, he, rfl, rfl⟩ := hvw
    exact hF e he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- On a tree every configuration is a gauge transform of the trivial one. -/
theorem IsTree.exists_smul_eq {Γ : GaugeGraph V E} [Finite E] (hΓ : Γ.IsTree) {G : Type*} [Group G]
    (g : Γ.Config G) : ∃ h : V → G, ∀ e, (h • g) e = 1 := by
  classical
  have := Fintype.ofFinite E
  have key (F : Finset E) : ∃ h : V → G, ∀ e ∈ F, (h • g) e = 1 := by
    induction F using Finset.induction with
    | empty => exact ⟨1, by simp⟩
    | insert e F heF ih =>
      obtain ⟨h, hh⟩ := ih
      -- the vertices joined to the target of `e` without using `e`
      let C : Set V := {v | Γ.Joined {e}ᶜ (Γ.tgt e) v}
      have hsrc : Γ.src e ∉ C := by
        intro hs
        refine hΓ.2 e fun v w ↦ ?_
        refine Relation.EqvGen.rec (fun v w h' ↦ ?_) (fun v ↦ .refl v) (fun _ _ _ h' ↦ .symm _ _ h')
          (fun _ _ _ _ _ h₁ h₂ ↦ .trans _ _ _ h₁ h₂) (hΓ.1 v w)
        obtain ⟨f, -, rfl, rfl⟩ := h'
        by_cases hf : f = e
        · subst hf
          exact .symm _ _ hs
        · exact .rel _ _ ⟨f, hf, rfl, rfl⟩
      let k : V → G := fun v ↦ if v ∈ C then (h • g) e else 1
      refine ⟨k * h, fun f hf ↦ ?_⟩
      rw [mul_smul, smul_apply]
      by_cases hfe : f = e
      · subst hfe
        have h1 : Γ.tgt f ∈ C := .refl _
        simp only [k, ite_eq_right hsrc, ite_eq_left h1, one_mul, mul_inv_cancel]
      · rw [hh f ((Finset.mem_insert.mp hf).resolve_left hfe), mul_one]
        have h1 : Γ.src f ∈ C ↔ Γ.tgt f ∈ C := by
          have h2 : Γ.Joined {e}ᶜ (Γ.src f) (Γ.tgt f) := .rel _ _ ⟨f, hfe, rfl, rfl⟩
          exact ⟨fun h' ↦ .trans _ _ _ h' h2, fun h' ↦ .trans _ _ _ h' (.symm _ _ h2)⟩
        simp only [k, h1, mul_inv_cancel]
  obtain ⟨h, hh⟩ := key Finset.univ
  exact ⟨h, fun e ↦ hh e (Finset.mem_univ e)⟩

/-- On a graph with an edge that can be removed without disconnecting it, a noncommutative group has
two configurations with orbits of different size. -/
theorem exists_card_stabilizer_ne [Finite V] {G : Type*} [Group G] [Finite G] {e₀ : E}
    (he : Γ.ConnectedOn {e₀}ᶜ) {x y : G} (hxy : x * y ≠ y * x) :
    ∃ g k : Γ.Config G, Nat.card (MulAction.stabilizer (V → G) g) ≠
      Nat.card (MulAction.stabilizer (V → G) k) := by
  classical
  let g : Γ.Config G := fun _ ↦ 1
  let k : Γ.Config G := fun e ↦ if e = e₀ then x else 1
  refine ⟨g, k, fun hcard ↦ hxy ?_⟩
  have hle : (MulAction.stabilizer (V → G) k : Set (V → G)) ⊆ MulAction.stabilizer (V → G) g := by
    intro h hh
    have hh' : h • k = k := hh
    have hconst (v w : V) : h v = h w := by
      refine Γ.eq_of_joined (fun e (hee : e ≠ e₀) ↦ ?_) (he v w)
      have h1 := congrFun hh' e
      rw [smul_apply] at h1
      simp only [k, ite_eq_right hee, mul_one] at h1
      exact mul_inv_eq_one.mp h1
    change h • g = g
    funext e
    rw [smul_apply, hconst (Γ.src e) (Γ.tgt e)]
    simp [g]
  have heq : (MulAction.stabilizer (V → G) k : Set (V → G)) = MulAction.stabilizer (V → G) g :=
    Set.eq_of_subset_of_ncard_le hle (by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact hcard.le) (Set.toFinite _)
  have hy : (fun _ : V ↦ y) ∈ (MulAction.stabilizer (V → G) k : Set (V → G)) := by
    rw [heq]
    change (fun _ : V ↦ y) • g = g
    funext e
    rw [smul_apply]
    simp [g]
  have hy' : (fun _ : V ↦ y) • k = k := hy
  have h2 := congrFun hy' e₀
  rw [smul_apply] at h2
  simp only [k, ite_true] at h2
  exact (mul_inv_eq_iff_eq_mul.mp h2).symm

end GaugeGraph

/-! ### The gap of the gauge-invariant subspace -/

/-- The stabilizer entropy gap of the range of an isometry `V` with respect to a second system of
Weyl operators, those of the group `B`, on the subspace itself: the mean linear stabilizer entropy
in the large space minus the mean linear stabilizer entropy in `ℂ^B`. -/
noncomputable def stabilizerEntropyGap {X Ω : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [Fintype Ω] [DecidableEq Ω] (V : Matrix X Ω ℂ) (a : Ω) (B : Type*) [AddCommGroup B] [Fintype B]
    [DecidableEq B] : ℝ :=
  (1 - meanStabilizerPurity V a) - (1 - meanStabilizerPurity (1 : Matrix B B ℂ) 0)

/-- The mean stabilizer purity of the full space `ℂ^B`, for a group of odd order. -/
theorem meanStabilizerPurity_one (B : Type*) [AddCommGroup B] [Fintype B] [DecidableEq B]
    (hB : Odd (Fintype.card B)) :
    meanStabilizerPurity (1 : Matrix B B ℂ) 0 = 3 / (Fintype.card B + 2) := by
  refine meanStabilizerPurity_eq_of_shift_average hB (by simp) 0 ⊥ ?_
  ext x y
  rw [Matrix.smul_apply, Matrix.sum_apply, Fintype.sum_eq_single 0 fun s hs ↦
    absurd (Subsingleton.elim s 0) hs]
  simp [weyl, Matrix.one_apply]

theorem stabilizerEntropyGap_eq {X Ω : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [Fintype Ω] [DecidableEq Ω] (V : Matrix X Ω ℂ) (a : Ω) (B : Type*) [AddCommGroup B] [Fintype B]
    [DecidableEq B] (hB : Odd (Fintype.card B)) (hc : Fintype.card B = Fintype.card Ω) :
    stabilizerEntropyGap V a B = 3 / (Fintype.card Ω + 2) - meanStabilizerPurity V a := by
  rw [stabilizerEntropyGap, meanStabilizerPurity_one B hB, hc]
  ring

namespace GaugeGraph

variable {V E G X : Type*} (Γ : GaugeGraph V E) [Group G]

/-- The orbits of the gauge transformations. -/
abbrev OrbitSpace (G : Type*) [Group G] : Type _ :=
  MulAction.orbitRel.Quotient (V → G) (Γ.Config G)

/-- The orbit of the configuration with a given label. -/
def orbitOf (φ : Γ.Config G ≃ X) (x : X) : Γ.OrbitSpace G := Quotient.mk _ (φ.symm x)

theorem orbitOf_surjective (φ : Γ.Config G ≃ X) : Function.Surjective (Γ.orbitOf φ) := fun w ↦ by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep w
  exact ⟨φ g, by simp [orbitOf]⟩

theorem orbitOf_eq_iff (φ : Γ.Config G ≃ X) (x y : X) :
    Γ.orbitOf φ x = Γ.orbitOf φ y ↔ ∃ h : V → G, h • φ.symm y = φ.symm x := by
  rw [orbitOf, orbitOf, Quotient.eq]
  exact MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff

variable [Finite V] [Finite E] [Fintype G] [Fintype X] [DecidableEq X]
  [Fintype (Γ.OrbitSpace G)] [DecidableEq (Γ.OrbitSpace G)]

/-- The isometry onto the gauge-invariant subspace, for a labelling `φ` of the configurations by the
basis `X`. Its columns are the normalized indicator vectors of the orbits. -/
noncomputable def gaugeIsometry (φ : Γ.Config G ≃ X) : Matrix X (Γ.OrbitSpace G) ℂ :=
  blockIsometry (Γ.orbitOf φ)

omit [Finite V] [Finite E] [Fintype G] [DecidableEq X] in
/-- The range of `gaugeIsometry` consists of the vectors that are invariant under all gauge
transformations. -/
theorem gaugeIsometry_mul_conjTranspose_mulVec_eq_iff (φ : Γ.Config G ≃ X) (ψ : X → ℂ) :
    (Γ.gaugeIsometry φ * (Γ.gaugeIsometry φ)ᴴ) *ᵥ ψ = ψ ↔
      ∀ (h : V → G) (g : Γ.Config G), ψ (φ (h • g)) = ψ (φ g) := by
  have hv (x : X) : ((Γ.gaugeIsometry φ * (Γ.gaugeIsometry φ)ᴴ) *ᵥ ψ) x =
      (blockCard (Γ.orbitOf φ) (Γ.orbitOf φ x) : ℂ)⁻¹ *
        ∑ y ∈ Finset.univ.filter (fun y ↦ Γ.orbitOf φ y = Γ.orbitOf φ x), ψ y := by
    simp only [mulVec, dotProduct, gaugeIsometry, blockIsometry_mul_conjTranspose, ite_mul,
      zero_mul, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mul_ite, mul_zero]
    exact ite_congr (propext eq_comm) (fun _ ↦ rfl) fun _ ↦ rfl
  constructor
  · intro h k g
    have h1 : Γ.orbitOf φ (φ (k • g)) = Γ.orbitOf φ (φ g) :=
      (Γ.orbitOf_eq_iff φ _ _).mpr ⟨k, by simp⟩
    rw [← congrFun h (φ (k • g)), ← congrFun h (φ g), hv, hv, h1]
  · intro h
    funext x
    have h0 : (blockCard (Γ.orbitOf φ) (Γ.orbitOf φ x) : ℂ) ≠ 0 := by
      exact_mod_cast (blockCard_pos (Γ.orbitOf φ) x).ne'
    rw [hv, Finset.sum_congr rfl (g := fun _ ↦ ψ x), Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc]
    · exact (congrArg (· * ψ x) (inv_mul_cancel₀ h0)).trans (one_mul _)
    · intro y hy
      obtain ⟨k, hk⟩ := (Γ.orbitOf_eq_iff φ _ _).mp (Finset.mem_filter.mp hy).2
      have h1 := h k (φ.symm x)
      rwa [hk, φ.apply_symm_apply, φ.apply_symm_apply] at h1

omit [Finite V] [Finite E] [Fintype G] [DecidableEq X] [Fintype (Γ.OrbitSpace G)] in
theorem blockCard_orbitOf (φ : Γ.Config G ≃ X) (x : X) :
    blockCard (Γ.orbitOf φ) (Γ.orbitOf φ x) = Nat.card (MulAction.orbit (V → G) (φ.symm x)) := by
  rw [blockCard, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (φ.symm.subtypeEquiv fun y ↦ ?_)
  rw [Γ.orbitOf_eq_iff]
  exact MulAction.mem_orbit_iff.symm

omit [Finite V] [Finite E] [Fintype G] [DecidableEq X] [Fintype (Γ.OrbitSpace G)] in
theorem blockCard_mul_card_stabilizer (φ : Γ.Config G ≃ X) (x : X) :
    blockCard (Γ.orbitOf φ) (Γ.orbitOf φ x) *
      Nat.card (MulAction.stabilizer (V → G) (φ.symm x)) = Nat.card (V → G) := by
  rw [blockCard_orbitOf]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (V → G) (φ.symm x)) ▸
    (Nat.card_prod _ _).symm

omit [Finite E] [DecidableEq X] [DecidableEq (Γ.OrbitSpace G)] in
/-- For a group of odd order the number of orbits is odd. -/
theorem odd_card_orbitSpace (hG : Odd (Fintype.card G)) (φ : Γ.Config G ≃ X)
    (hX : Odd (Fintype.card X)) : Odd (Fintype.card (Γ.OrbitSpace G)) := by
  classical
  have := Fintype.ofFinite V
  have hodd (w : Γ.OrbitSpace G) : Odd (blockCard (Γ.orbitOf φ) w) := by
    obtain ⟨x, rfl⟩ := Γ.orbitOf_surjective φ w
    have h1 := Γ.blockCard_mul_card_stabilizer φ x
    have h2 : Odd (Nat.card (V → G)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun]
      exact hG.pow
    rw [← h1] at h2
    exact (Nat.odd_mul.mp h2).1
  have hsum : Fintype.card X = ∑ w, blockCard (Γ.orbitOf φ) w :=
    Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_univ (Γ.orbitOf φ x)
  rw [hsum, Finset.odd_sum_iff_odd_card_odd] at hX
  rwa [Finset.filter_true_of_mem fun w _ ↦ hodd w] at hX

variable [AddCommGroup X] (B : Type*) [AddCommGroup B] [Fintype B] [DecidableEq B]

omit [Finite V] [DecidableEq X] [Fintype (Γ.OrbitSpace G)] [DecidableEq (Γ.OrbitSpace G)]
  [AddCommGroup X] [Group G] in
/-- For a group of odd order the number of configurations is odd. -/
theorem odd_card_labels (hG : Odd (Fintype.card G)) (φ : Γ.Config G ≃ X) :
    Odd (Fintype.card X) := by
  classical
  have := Fintype.ofFinite E
  rw [← Fintype.card_congr (show (E → G) ≃ X from φ), Fintype.card_fun]
  exact hG.pow

/-- The gap as the difference from the bound of `meanStabilizerPurity_le`. -/
theorem gap_gaugeIsometry_eq (hG : Odd (Fintype.card G)) (φ : Γ.Config G ≃ X)
    (hB : Fintype.card B = Fintype.card (Γ.OrbitSpace G)) (a : Γ.OrbitSpace G) :
    stabilizerEntropyGap (Γ.gaugeIsometry φ) a B =
      3 / (Fintype.card (Γ.OrbitSpace G) + 2) - meanStabilizerPurity (Γ.gaugeIsometry φ) a :=
  stabilizerEntropyGap_eq _ a B
    (hB ▸ Γ.odd_card_orbitSpace hG φ (Γ.odd_card_labels hG φ)) hB

/-- **The gap is nonnegative** for a gauge group of odd order, for every labelling of the
configurations by a finite abelian group. -/
theorem stabilizerEntropyGap_nonneg (hG : Odd (Fintype.card G)) (φ : Γ.Config G ≃ X)
    (hB : Fintype.card B = Fintype.card (Γ.OrbitSpace G)) (a : Γ.OrbitSpace G) :
    0 ≤ stabilizerEntropyGap (Γ.gaugeIsometry φ) a B := by
  rw [Γ.gap_gaugeIsometry_eq B hG φ hB, sub_nonneg]
  exact meanStabilizerPurity_le (Γ.odd_card_labels hG φ)
    (blockIsometry_conjTranspose_mul_self (Γ.orbitOf_surjective φ)) a

omit [Finite E] [Fintype G] in
/-- **A noncommutative gauge theory is never a stabilizer code** on a graph with an edge that can be
removed without disconnecting it, for every finite gauge group and every labelling of the
configurations by a finite abelian group. -/
theorem not_isStabilizerCode_gaugeIsometry [Finite G] (φ : Γ.Config G ≃ X) {e₀ : E}
    (he : Γ.ConnectedOn {e₀}ᶜ) {x y : G} (hxy : x * y ≠ y * x) :
    ¬IsStabilizerCode (Γ.gaugeIsometry φ) := by
  intro h
  obtain ⟨g, k, hgk⟩ := Γ.exists_card_stabilizer_ne he hxy
  refine hgk ?_
  have h1 := blockCard_eq_of_isStabilizerCode (Γ.orbitOf_surjective φ) h (φ g) (φ k)
  have h2 := Γ.blockCard_mul_card_stabilizer φ (φ g)
  have h3 := Γ.blockCard_mul_card_stabilizer φ (φ k)
  rw [φ.symm_apply_apply] at h2 h3
  rw [← h3, h1] at h2
  exact Nat.eq_of_mul_eq_mul_left (blockCard_pos (Γ.orbitOf φ) (φ k)) h2

/-- **A noncommutative gauge group has a positive gap** on every graph with an edge that can be
removed without disconnecting it, for every labelling of the configurations by a finite abelian
group. -/
theorem stabilizerEntropyGap_pos (hG : Odd (Fintype.card G)) (φ : Γ.Config G ≃ X)
    (hB : Fintype.card B = Fintype.card (Γ.OrbitSpace G)) (a : Γ.OrbitSpace G) {e₀ : E}
    (he : Γ.ConnectedOn {e₀}ᶜ) {x y : G} (hxy : x * y ≠ y * x) :
    0 < stabilizerEntropyGap (Γ.gaugeIsometry φ) a B := by
  refine (Γ.stabilizerEntropyGap_nonneg B hG φ hB a).lt_of_ne fun h ↦ ?_
  rw [Γ.gap_gaugeIsometry_eq B hG φ hB, eq_comm, sub_eq_zero] at h
  exact Γ.not_isStabilizerCode_gaugeIsometry φ he hxy fun p ↦
    norm_trace_eq_zero_or_of_meanStabilizerPurity_eq (Γ.odd_card_labels hG φ)
      (blockIsometry_conjTranspose_mul_self (Γ.orbitOf_surjective φ)) a h.symm p

omit [Finite V] [Fintype G] [Fintype (Γ.OrbitSpace G)] [DecidableEq (Γ.OrbitSpace G)]
  [AddCommGroup X] [Fintype X] [DecidableEq X] in
/-- On a tree there is only one orbit. -/
theorem IsTree.orbitOf_eq {Γ : GaugeGraph V E} (hΓ : Γ.IsTree) (φ : Γ.Config G ≃ X) (x y : X) :
    Γ.orbitOf φ x = Γ.orbitOf φ y := by
  obtain ⟨h, hh⟩ := hΓ.exists_smul_eq (φ.symm x)
  obtain ⟨k, hk⟩ := hΓ.exists_smul_eq (φ.symm y)
  refine (Γ.orbitOf_eq_iff φ x y).mpr ⟨h⁻¹ * k, ?_⟩
  rw [mul_smul, inv_smul_eq_iff]
  funext e
  rw [hh, hk]

/-- **On a tree the gap vanishes** for every gauge group of odd order and every labelling. -/
theorem IsTree.stabilizerEntropyGap_eq_zero {Γ : GaugeGraph V E} [Fintype (Γ.OrbitSpace G)]
    [DecidableEq (Γ.OrbitSpace G)] (hΓ : Γ.IsTree) (hG : Odd (Fintype.card G))
    (φ : Γ.Config G ≃ X) (hB : Fintype.card B = Fintype.card (Γ.OrbitSpace G))
    (a : Γ.OrbitSpace G) : stabilizerEntropyGap (Γ.gaugeIsometry φ) a B = 0 := by
  rw [Γ.gap_gaugeIsometry_eq B hG φ hB, sub_eq_zero, eq_comm]
  refine meanStabilizerPurity_blockIsometry_of_coset (Γ.odd_card_labels hG φ)
    (Γ.orbitOf_surjective φ) ⊤ (fun x y ↦ ⟨fun _ ↦ AddSubgroup.mem_top _,
      fun _ ↦ hΓ.orbitOf_eq φ x y⟩) a

end GaugeGraph

/-- The labelling of the configurations over a commutative group `G` by the group `E → G`. -/
def GaugeGraph.commLabelling {V E G : Type*} (Γ : GaugeGraph V E) :
    Γ.Config G ≃ (E → Additive G) :=
  Equiv.piCongrRight fun _ ↦ Additive.ofMul

/-- For a commutative gauge group the orbits are the cosets of a subgroup. -/
theorem GaugeGraph.exists_orbitOf_eq_iff_of_comm {V E G : Type*} (Γ : GaugeGraph V E)
    [CommGroup G] : ∃ S : AddSubgroup (E → Additive G), ∀ x y,
      Γ.orbitOf Γ.commLabelling x = Γ.orbitOf Γ.commLabelling y ↔ x - y ∈ S := by
  -- the subgroup of the gradients of functions on the vertices
  let δ : (V → Additive G) →+ (E → Additive G) :=
    { toFun := fun h e ↦ h (Γ.src e) - h (Γ.tgt e)
      map_zero' := by funext e; simp
      map_add' := fun h k ↦ by funext e; simp only [Pi.add_apply]; abel }
  refine ⟨δ.range, fun x y ↦ ?_⟩
  rw [Γ.orbitOf_eq_iff, AddMonoidHom.mem_range]
  refine exists_congr fun h ↦ ?_
  have key (e : E) : h (Γ.src e) * Additive.toMul (y e) * (h (Γ.tgt e))⁻¹ = Additive.toMul (x e) ↔
      h (Γ.src e) / h (Γ.tgt e) = Additive.toMul (x e) / Additive.toMul (y e) := by
    rw [eq_div_iff_mul_eq', div_eq_mul_inv, mul_right_comm]
  exact ⟨fun h1 ↦ funext fun e ↦ (key e).mp (congrFun h1 e),
    fun h1 ↦ funext fun e ↦ (key e).mpr (congrFun h1 e)⟩

/-- **A commutative gauge group has gap zero**, with the configurations labelled by the group
`E → G` itself. -/
theorem GaugeGraph.stabilizerEntropyGap_eq_zero_of_comm {V E G : Type*} (Γ : GaugeGraph V E)
    [CommGroup G] [Finite V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
    [Fintype (Γ.OrbitSpace G)] [DecidableEq (Γ.OrbitSpace G)] (B : Type*) [AddCommGroup B]
    [Fintype B] [DecidableEq B] (hG : Odd (Fintype.card G))
    (hB : Fintype.card B = Fintype.card (Γ.OrbitSpace G)) (a : Γ.OrbitSpace G) :
    stabilizerEntropyGap (X := E → Additive G) (Γ.gaugeIsometry Γ.commLabelling) a B = 0 := by
  obtain ⟨S, hS⟩ := Γ.exists_orbitOf_eq_iff_of_comm (G := G)
  rw [Γ.gap_gaugeIsometry_eq B hG Γ.commLabelling hB, sub_eq_zero, eq_comm]
  exact meanStabilizerPurity_blockIsometry_of_coset (Γ.odd_card_labels hG Γ.commLabelling)
    (Γ.orbitOf_surjective Γ.commLabelling) S hS a

/-- **The gauge-invariant subspace is a stabilizer code exactly for commutative groups and for
trees.** This holds for every finite gauge group `G` and every finite connected graph `Γ`: for some
labelling of the configurations by a finite abelian group the gauge-invariant subspace is a
stabilizer code if and only if `G` is commutative or `Γ` is a tree. -/
theorem GaugeGraph.exists_isStabilizerCode_iff {V E G : Type} (Γ : GaugeGraph V E)
    [Group G] [Finite V] [Finite E] [Finite G] [Fintype (Γ.OrbitSpace G)]
    [DecidableEq (Γ.OrbitSpace G)] (hΓ : Γ.ConnectedOn Set.univ) :
    (∃ (X : Type) (_ : AddCommGroup X) (_ : Fintype X) (_ : DecidableEq X) (φ : Γ.Config G ≃ X),
      IsStabilizerCode (Γ.gaugeIsometry φ)) ↔ (∀ x y : G, x * y = y * x) ∨ Γ.IsTree := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite G
  constructor
  · rintro ⟨X, _, _, _, φ, h⟩
    by_contra! hcon
    obtain ⟨⟨x, y, hxy⟩, hT⟩ := hcon
    obtain ⟨e₀, he⟩ : ∃ e₀, Γ.ConnectedOn {e₀}ᶜ := by
      by_contra! hne
      exact hT ⟨hΓ, hne⟩
    exact Γ.not_isStabilizerCode_gaugeIsometry φ he hxy h
  · rintro (hcomm | hT)
    · let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
      obtain ⟨S, hS⟩ := Γ.exists_orbitOf_eq_iff_of_comm (G := G)
      exact ⟨E → Additive G, inferInstance, inferInstance, inferInstance, Γ.commLabelling,
        isStabilizerCode_of_shift_average (blockIsometry_conjTranspose_mul_self
          (Γ.orbitOf_surjective _)) S (blockIsometry_mul_conjTranspose_of_coset S hS)⟩
    · have : NeZero (Fintype.card (E → G)) := ⟨Fintype.card_ne_zero⟩
      let φ : Γ.Config G ≃ ZMod (Fintype.card (E → G)) :=
        Fintype.equivOfCardEq (α := E → G) (by rw [ZMod.card])
      exact ⟨ZMod (Fintype.card (E → G)), inferInstance, inferInstance, inferInstance, φ,
        isStabilizerCode_of_shift_average (blockIsometry_conjTranspose_mul_self
          (Γ.orbitOf_surjective _)) ⊤ (blockIsometry_mul_conjTranspose_of_coset ⊤ fun x y ↦
            ⟨fun _ ↦ AddSubgroup.mem_top _, fun _ ↦ hT.orbitOf_eq φ x y⟩)⟩

/-- **The gauge-invariant subspace has gap zero exactly for commutative groups and for trees.** Let
`G` be a group of odd order and `Γ` a connected finite graph. For some labelling of the
configurations `E → G` by a finite abelian group the stabilizer entropy gap of the gauge-invariant
subspace vanishes if and only if `G` is commutative or `Γ` is a tree. Otherwise the gap is positive
for every labelling (`GaugeGraph.stabilizerEntropyGap_pos`). -/
theorem GaugeGraph.exists_stabilizerEntropyGap_eq_zero_iff {V E G : Type} (Γ : GaugeGraph V E)
    [Group G] [Finite V] [Finite E] [Fintype G] [Fintype (Γ.OrbitSpace G)]
    [DecidableEq (Γ.OrbitSpace G)] (hΓ : Γ.ConnectedOn Set.univ) (hG : Odd (Fintype.card G))
    (B : Type*) [AddCommGroup B] [Fintype B] [DecidableEq B]
    (hB : Fintype.card B = Fintype.card (Γ.OrbitSpace G)) (a : Γ.OrbitSpace G) :
    (∃ (X : Type) (_ : AddCommGroup X) (_ : Fintype X) (_ : DecidableEq X) (φ : Γ.Config G ≃ X),
      stabilizerEntropyGap (Γ.gaugeIsometry φ) a B = 0) ↔
      (∀ x y : G, x * y = y * x) ∨ Γ.IsTree := by
  classical
  have := Fintype.ofFinite E
  constructor
  · rintro ⟨X, _, _, _, φ, h⟩
    by_contra! hcon
    obtain ⟨⟨x, y, hxy⟩, hT⟩ := hcon
    obtain ⟨e₀, he⟩ : ∃ e₀, Γ.ConnectedOn {e₀}ᶜ := by
      by_contra! hne
      exact hT ⟨hΓ, hne⟩
    exact (Γ.stabilizerEntropyGap_pos B hG φ hB a he hxy).ne' h
  · rintro (hcomm | hT)
    · let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
      exact ⟨E → Additive G, inferInstance, inferInstance, inferInstance, _,
        Γ.stabilizerEntropyGap_eq_zero_of_comm B hG hB a⟩
    · have : NeZero (Fintype.card (E → G)) := ⟨Fintype.card_ne_zero⟩
      let φ : Γ.Config G ≃ ZMod (Fintype.card (E → G)) :=
        Fintype.equivOfCardEq (α := E → G) (by rw [ZMod.card])
      exact ⟨ZMod (Fintype.card (E → G)), inferInstance, inferInstance, inferInstance, φ,
        hT.stabilizerEntropyGap_eq_zero B hG φ hB a⟩

end StabilizerEntropy
