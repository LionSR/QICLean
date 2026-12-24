/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.QCccAdaptiveNormalForm
public import QICLean.Circuit.Core.Qudit
import QICLean.Algebra.Unitary.MatrixGramUnitary
import QICLean.Channel.Dilation.Stinespring

/-!
# Local Bell teleportation and site-concentrated wire encodings on `portRing`

Provides the local dilation, `B`-dimensional Bell-teleportation, and whole-site wire-encoding
primitives used by `QICLean.Circuit.Compile.QCccAdaptiveCompilation`:

1. **Fixed-ancilla Stinespring unitaries:** `exists_square_stinespring` for square instruments
   `Fin B → Fin B` and `exists_leaf_stinespring` for rectangular leaf channels `Fin B → α`.
2. **`B`-dimensional Bell teleportation:** Bell-state preparation `bellPrep B`, Bell-basis
   measurement `bellMeas B`, Pauli frame unitaries `bellFrame B a b`, and the exact contraction
   identity `bell_teleport_entry`.
3. **Whole-site layers and site-concentrated wire systems (`siteWire`, `wholeSiteLayer`):**
   depth-`0` unitary dilations encoding and decoding between `Qudits (Fin N × Fin W) d` (along
   any sitewise wire code `a`) and `siteWire W w₂ X` (`exists_siteWire_to_qudits`,
   `exists_qudits_to_siteWire`).

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text ("Quantum circuits and LOCC",
  "State transformations with QC and LOCC") and Supplement, Proposition 2, p. 8.
-/

@[expose] public section

open Matrix ManyBody Complex
open scoped BigOperators Kronecker

namespace QuantumCircuit

/-! ### Fixed-ancilla Stinespring unitaries and `B`-dimensional Bell teleportation -/

section LocalBellTeleportation

/-- Fixed-ancilla square Stinespring unitary extending a TP instrument `M : Fin R → M_B(ℂ)`. -/
theorem exists_square_stinespring {B R : ℕ} [NeZero B] (hR : 0 < R)
    (M : Fin R → Matrix (Fin B) (Fin B) ℂ) (hM : ∑ r, (M r)ᴴ * M r = 1) :
    ∃ V ∈ unitaryGroup (Fin B × Fin R) ℂ,
      ∀ y x r, V (y, r) (x, ⟨0, hR⟩) = M r y x := by
  let r₀ : Fin R := ⟨0, hR⟩
  let W : Matrix (Fin B × Fin R) (Fin B) ℂ := stinespringV M
  let J : Matrix (Fin B × Fin R) (Fin B) ℂ := basisInclusion (Function.Embedding.sectL (Fin B) r₀)
  have hWJ : Wᴴ * W = Jᴴ * J := by
    rw [basisInclusion_isIsometry, stinespringV_conjTranspose_mul, hM]
  obtain ⟨V, hV⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq W J hWJ
  refine ⟨V.val, V.property, fun y x r ↦ ?_⟩
  have := congrFun (congrFun hV (y, r)) x
  simpa only [W, J, mul_basisInclusion_apply, Function.Embedding.sectL_apply,
    stinespringV_apply] using this.symm

/-- Fixed-ancilla rectangular Stinespring unitary for leaf onsite channels `Fin B → α`. -/
theorem exists_leaf_stinespring {B R : ℕ} [NeZero B] (hR : 0 < R)
    {α : Type} [Fintype α] [DecidableEq α] (a₀ : α)
    (K : Fin R → Matrix α (Fin B) ℂ) (hK : ∑ r, (K r)ᴴ * K r = 1) :
    ∃ U ∈ unitaryGroup (α × (Fin B × Fin R)) ℂ,
      ∀ a b r x, U (a, (b, r)) (a₀, (x, ⟨0, hR⟩)) = if b = 0 then K r a x else 0 := by
  let r₀ : Fin R := ⟨0, hR⟩
  let W : Matrix (α × (Fin B × Fin R)) (Fin B) ℂ := fun p x ↦ if p.2.1 = 0 then K p.2.2 p.1 x else 0
  let ι : Fin B ↪ α × (Fin B × Fin R) :=
    ⟨fun x ↦ (a₀, (x, r₀)), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1⟩
  let J : Matrix (α × (Fin B × Fin R)) (Fin B) ℂ := basisInclusion ι
  have hWJ : Wᴴ * W = Jᴴ * J := by
    rw [basisInclusion_isIsometry, ← hK]
    ext x x'
    rw [Matrix.mul_apply, Matrix.sum_apply]
    simp only [conjTranspose_apply, Matrix.mul_apply, W]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    calc ∑ a : α, ∑ b : Fin B, ∑ r : Fin R,
          star (if b = 0 then K r a x else 0) * (if b = 0 then K r a x' else 0)
        = ∑ a : α, ∑ r : Fin R, star (K r a x) * K r a x' := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single (0 : Fin B)]
          · simp
          · intro b _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ r : Fin R, ∑ a : α, star (K r a x) * K r a x' := Finset.sum_comm
  obtain ⟨U, hU⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq W J hWJ
  refine ⟨U.val, U.property, fun a b r x ↦ ?_⟩
  have h1 := congrFun (congrFun hU (a, (b, r))) x
  rw [mul_basisInclusion_apply] at h1
  exact h1.symm

/-- The controlled addition `(a, b) ↦ (a, b + a)` modulo `B`. -/
def caddEquiv (B : ℕ) [NeZero B] : Fin B × Fin B ≃ Fin B × Fin B where
  toFun p := (p.1, p.2 + p.1)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- The permutation matrix of the controlled addition modulo `B`. -/
def caddMatrix (B : ℕ) [NeZero B] : Matrix (Fin B × Fin B) (Fin B × Fin B) ℂ :=
  basisInclusion (caddEquiv B).toEmbedding

private theorem caddMatrix_mem_unitaryGroup (B : ℕ) [NeZero B] :
    caddMatrix B ∈ unitaryGroup (Fin B × Fin B) ℂ := by
  rw [mem_unitaryGroup_iff']
  exact basisInclusion_isIsometry (caddEquiv B).toEmbedding

/-- `B`-dimensional Bell-state preparation unitary mapping `|0, 0⟩ ↦ B^{-1/2} ∑_k |k, k⟩`. -/
noncomputable def bellPrep (B : ℕ) [NeZero B] : Matrix (Fin B × Fin B) (Fin B × Fin B) ℂ :=
  caddMatrix B * (Qudit.fourier B ⊗ₖ (1 : Matrix (Fin B) (Fin B) ℂ))

theorem bellPrep_mem_unitaryGroup (B : ℕ) [NeZero B] :
    bellPrep B ∈ unitaryGroup (Fin B × Fin B) ℂ :=
  Submonoid.mul_mem _ (caddMatrix_mem_unitaryGroup B)
    (kronecker_mem_unitary (Qudit.fourier_mem_unitaryGroup B) (one_mem _))

theorem bellPrep_apply_zero (B : ℕ) [NeZero B] (j k : Fin B) :
    bellPrep B (j, k) (0, 0) = if j = k then invSqrt B else 0 := by
  simp only [bellPrep, caddMatrix, Matrix.mul_apply, Fintype.sum_prod_type, basisInclusion,
    submatrix_apply, id_eq, Equiv.coe_toEmbedding, caddEquiv, Equiv.coe_fn_mk, Matrix.one_apply,
    kroneckerMap_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single (0 : Fin B)]
    · simp [Qudit.fourier_apply, eq_comm]
    · intro v _ hv; simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; refine Finset.sum_eq_zero fun v _ ↦ ?_
    simp [Prod.mk.injEq, hu.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `B`-dimensional Bell-basis measurement unitary `(bellPrep B)ᴴ`. -/
noncomputable def bellMeas (B : ℕ) [NeZero B] : Matrix (Fin B × Fin B) (Fin B × Fin B) ℂ :=
  (bellPrep B)ᴴ

theorem bellMeas_mem_unitaryGroup (B : ℕ) [NeZero B] :
    bellMeas B ∈ unitaryGroup (Fin B × Fin B) ℂ := by
  rw [bellMeas, ← star_eq_conjTranspose]
  exact Unitary.star_mem (bellPrep_mem_unitaryGroup B)

/-- Pauli frame unitary `P_{a,b}` on `Fin B` produced by Bell-basis outcome `(a, b)`. -/
noncomputable def bellFrame (B : ℕ) [NeZero B] (a b : Fin B) : Matrix (Fin B) (Fin B) ℂ :=
  fun k' x ↦ if k' = b + x then
    star (exp (2 * Real.pi * I * ((x : ℕ) * (a : ℕ) : ℂ) / B)) else 0

theorem bellFrame_mem_unitaryGroup (B : ℕ) [NeZero B] (a b : Fin B) :
    bellFrame B a b ∈ unitaryGroup (Fin B) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, bellFrame, Matrix.one_apply]
  rw [Finset.sum_eq_single (b + x)]
  · by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj]
      rw [← Complex.exp_add, show _ + _ = (0 : ℂ) by
        simp [map_div₀, Complex.conj_ofReal, map_ofNat]; ring, Complex.exp_zero]
    · have hne : b + x ≠ b + y := fun h ↦ hxy (add_left_cancel h)
      simp [hne, hxy]
  · intro k' _ hk'; simp [hk']
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem bellMeas_apply (B : ℕ) [NeZero B] (a b x k : Fin B) :
    bellMeas B (a, b) (x, k) =
      if k = b + x then invSqrt B * star (exp (2 * Real.pi * I * ((x : ℕ) * (a : ℕ) : ℂ) / B))
      else 0 := by
  rw [bellMeas, conjTranspose_apply, bellPrep, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single b]
    · simp only [caddMatrix, basisInclusion, submatrix_apply, id_eq, Equiv.coe_toEmbedding,
        caddEquiv, Equiv.coe_fn_mk, Matrix.one_apply, kroneckerMap_apply, Prod.mk.injEq, true_and,
        ↓reduceIte, mul_one]
      by_cases hk : k = b + x
      · simp only [hk, ↓reduceIte, one_mul, Qudit.fourier_apply, star_mul']
        rw [show star (invSqrt B) = invSqrt B by simp [invSqrt]]
      · simp [hk]
    · intro v _ hv; simp [kroneckerMap_apply, hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; refine Finset.sum_eq_zero fun v _ ↦ ?_
    simp [caddMatrix, basisInclusion, caddEquiv, Matrix.one_apply, Prod.mk.injEq, hu.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact `B`-dimensional Bell-teleportation contraction.** -/
theorem bell_teleport_entry (B : ℕ) [NeZero B] (a b k' x : Fin B) :
    bellMeas B (a, b) (x, k') * invSqrt B = (B : ℂ)⁻¹ * bellFrame B a b k' x := by
  rw [bellMeas_apply, bellFrame]
  have hsq : invSqrt B * invSqrt B = (B : ℂ)⁻¹ := by
    rw [invSqrt, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg B),
      Complex.ofReal_natCast]
  by_cases hk : k' = b + x
  · simp only [hk, ↓reduceIte]; rw [mul_right_comm, hsq]
  · simp [hk]

end LocalBellTeleportation

/-! ### Whole-site layers and site-concentrated wire systems on `portRing` -/

section SiteWire

variable {N W : ℕ}

/-- Wire system storing `X i` on wire `(i, w₂)` and `PUnit` on every other wire of site `i`. -/
def siteWire (W : ℕ) (w₂ : Fin W) (X : Fin N → Type) (p : Fin N × Fin W) : Type :=
  if p.2 = w₂ then X p.1 else PUnit

instance instFintypeSiteWire (w₂ : Fin W) (X : Fin N → Type) [∀ i, Fintype (X i)]
    (p : Fin N × Fin W) : Fintype (siteWire W w₂ X p) := by
  unfold siteWire; split_ifs <;> infer_instance

instance instDecidableEqSiteWire (w₂ : Fin W) (X : Fin N → Type) [∀ i, DecidableEq (X i)]
    (p : Fin N × Fin W) : DecidableEq (siteWire W w₂ X p) := by
  unfold siteWire; split_ifs <;> infer_instance

/-- Canonical configuration equivalence between `siteWire W w₂ X` and `X`. -/
def siteWireConfigEquiv (W : ℕ) (w₂ : Fin W) (X : Fin N → Type) :
    Config (siteWire W w₂ X) ≃ Config X where
  toFun f i := cast (by unfold siteWire; simp only [↓reduceIte]) (f (i, w₂))
  invFun g p :=
    if h : p.2 = w₂ then cast (by unfold siteWire; simp only [h, ↓reduceIte]) (g p.1)
    else cast (by unfold siteWire; simp only [h, ↓reduceIte]) PUnit.unit
  left_inv f := funext fun p ↦ by
    by_cases h : p.2 = w₂
    · rcases p with ⟨i, w⟩; dsimp only at h; subst h
      simp only [↓reduceDIte]; exact cast_cast _ _ _
    · simp only [h, ↓reduceDIte]
      have : Subsingleton (siteWire W w₂ X p) := by
        unfold siteWire; simp only [h, ↓reduceIte]; exact instSubsingletonPUnit
      exact Subsingleton.elim _ _
  right_inv g := funext fun i ↦ by simp only [↓reduceDIte]; exact cast_cast _ _ _

theorem card_siteWire_ne {w₂ : Fin W} (X : Fin N → Type)
    {p : Fin N × Fin W} (hp : p.2 ≠ w₂) : Nat.card (siteWire W w₂ X p) = 1 := by
  have : Subsingleton (siteWire W w₂ X p) := by
    unfold siteWire; simp only [hp, ↓reduceIte]; exact instSubsingletonPUnit
  have : Nonempty (siteWire W w₂ X p) := by
    unfold siteWire; simp only [hp, ↓reduceIte]; exact ⟨PUnit.unit⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

variable [NeZero W]

/-- The embedding of the sites of the ring among the cells of the ring with ports. -/
def inlCellEmb (N W : ℕ) [NeZero W] : Fin N ↪ (Geometry.portRing N W).Cell :=
  ⟨Sum.inl, Sum.inl_injective⟩

private def siteWireCellEquiv (w₂ : Fin W) (X : Fin N → Type) (i : Fin N) :
    RegionConfig (siteWire W w₂ X) ((Geometry.portRing N W).cell (Sum.inl i)) ≃ X i where
  toFun f := cast (by unfold siteWire; simp only [↓reduceIte])
    (f ⟨(i, w₂), Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, Finset.mem_univ _⟩⟩)
  invFun x p :=
    if h : p.val.2 = w₂ then
      cast (by
        have hi : p.val.1 = i := Finset.mem_singleton.mp (Finset.mem_product.mp p.property).1
        unfold siteWire; simp only [h, ↓reduceIte, hi]) x
    else cast (by unfold siteWire; simp only [h, ↓reduceIte]) PUnit.unit
  left_inv f := funext fun ⟨⟨j, w⟩, hp⟩ ↦ by
    have hj : j = i := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
    subst hj
    by_cases h : w = w₂
    · subst h; simp only [↓reduceDIte]; exact cast_cast _ _ _
    · simp only [h, ↓reduceDIte]
      have : Subsingleton (siteWire W w₂ X (j, w)) := by
        unfold siteWire; simp only [h, ↓reduceIte]; exact instSubsingletonPUnit
      exact Subsingleton.elim _ _
  right_inv x := by simp only [↓reduceDIte]; exact cast_cast _ _ _

private def siteCellBlockEquiv (Xw : Fin N × Fin W → Type) (i : Fin N) :
    RegionConfig Xw ((Geometry.portRing N W).cell (Sum.inl i)) ≃ blockSystem Prod.fst Xw i where
  toFun f p := f ⟨p.val, Finset.mem_product.mpr ⟨by simpa [blockPreimage] using p.property,
    Finset.mem_univ _⟩⟩
  invFun f p := f ⟨p.val, by
    simpa [blockPreimage] using Finset.mem_singleton.mp (Finset.mem_product.mp p.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pairwiseDisjoint_inlCells (N W : ℕ) [NeZero W] :
    Set.PairwiseDisjoint
      ((Finset.univ.map (inlCellEmb N W) : Finset (Geometry.portRing N W).Cell) :
        Set (Geometry.portRing N W).Cell)
      (Geometry.portRing N W).cell := by
  intro b hb b' hb' hne
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hb hb'
  obtain ⟨i, rfl⟩ := hb; obtain ⟨i', rfl⟩ := hb'
  refine Finset.disjoint_left.mpr fun p hp hp' ↦ hne ?_
  have hi : p.1 = i := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
  have hi' : p.1 = i' := Finset.mem_singleton.mp (Finset.mem_product.mp hp').1
  rw [← hi, ← hi']

theorem mem_biUnion_inlCells (p : Fin N × Fin W) :
    p ∈ (Finset.univ.map (inlCellEmb N W) : Finset (Geometry.portRing N W).Cell).biUnion
      (Geometry.portRing N W).cell :=
  Finset.mem_biUnion.mpr ⟨inlCellEmb N W p.1, Finset.mem_map.mpr ⟨p.1, Finset.mem_univ _, rfl⟩,
    Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩⟩

theorem inr_notMem_inlCells (j : Fin N) :
    (Sum.inr j : (Geometry.portRing N W).Cell) ∉ Finset.univ.map (inlCellEmb N W) := by
  intro h; obtain ⟨i, -, hi⟩ := Finset.mem_map.mp h
  change Sum.inl i = Sum.inr j at hi; cases hi

/-- Whole-site layer on `Geometry.portRing N W` placing a Kraus family `K i` on each site cell
`Sum.inl i` (depth `0`, no free wires). -/
def wholeSiteLayer {Xw Zw : Fin N × Fin W → Type}
    (K : ∀ i : Fin N, KrausFamily
      (RegionConfig Xw ((Geometry.portRing N W).cell (Sum.inl i)))
      (RegionConfig Zw ((Geometry.portRing N W).cell (Sum.inl i)))) :
    Layer (Geometry.portRing N W) KrausGate Xw Zw where
  cells := Finset.univ.map (inlCellEmb N W)
  pairwiseDisjoint := pairwiseDisjoint_inlCells N W
  gate b := match hb : b.val with
    | Sum.inl i => K i
    | Sum.inr j => absurd (hb ▸ b.property) (inr_notMem_inlCells j)
  onsite s := absurd (mem_biUnion_inlCells s.val) s.property

theorem depth_wholeSiteLayer {Xw Zw : Fin N × Fin W → Type}
    (K : ∀ i : Fin N, KrausFamily
      (RegionConfig Xw ((Geometry.portRing N W).cell (Sum.inl i)))
      (RegionConfig Zw ((Geometry.portRing N W).cell (Sum.inl i)))) :
    (wholeSiteLayer K).depth = 0 := by
  rw [Layer.depth, Finset.filter_false_of_mem]
  · rfl
  · intro b hb; obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hb; exact lt_irrefl 0

private theorem wholeSiteLayer_isUnitaryDilation {d : ℕ}
    {Xw Zw : Fin N × Fin W → Type} [∀ p, Fintype (Xw p)] [∀ p, DecidableEq (Xw p)]
    [∀ p, Fintype (Zw p)] [∀ p, DecidableEq (Zw p)] [∀ p, Nonempty (Xw p)]
    (D : Finset (Fin N × Fin W)) (hD : ∀ i, ∃ w, (i, w) ∈ D)
    (hXw : ∀ p ∉ D, 0 < Nat.card (Xw p) ∧ Nat.card (Xw p) ≤ d)
    (hZw : ∀ p ∉ D, 0 < Nat.card (Zw p) ∧ Nat.card (Zw p) ≤ d)
    (K : ∀ i : Fin N, KrausFamily
      (RegionConfig Xw ((Geometry.portRing N W).cell (Sum.inl i)))
      (RegionConfig Zw ((Geometry.portRing N W).cell (Sum.inl i))))
    (hK : ∀ i, (K i).IsTP) :
    IsUnitaryDilation (Geometry.portRing N W) D d 0
      ((Circuit.ofLayer (wholeSiteLayer K)).map KrausGate.ev) := by
  have hTP : (wholeSiteLayer K).Forall KrausGate.ev KrausFamily.IsTP := by
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun s ↦ absurd (mem_biUnion_inlCells s.val) s.property⟩
    rcases b with i | j
    · exact hK i
    · exact absurd hb (inr_notMem_inlCells j)
  have hOff : (wholeSiteLayer K).IsUnitaryOff D := by
    refine ⟨fun b _ hdis ↦ ?_, fun s _ ↦ absurd (mem_biUnion_inlCells s.val) s.property⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp b.property
    obtain ⟨w, hw⟩ := hD i
    have hmem : (i, w) ∈ (Geometry.portRing N W).cell b.val := by
      rw [← hi]; exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, Finset.mem_univ w⟩
    exact (Finset.disjoint_left.mp hdis hmem hw).elim
  have hDim : (Circuit.ofLayer (wholeSiteLayer K)).IsDimBounded Dᶜ d :=
    Circuit.isDimBounded_ofLayer _ (fun p hp ↦ hXw p (Finset.mem_compl.mp hp))
      fun p hp ↦ hZw p (Finset.mem_compl.mp hp)
  exact (Layer.isUnitaryDilation (wholeSiteLayer K) D hTP hOff hDim).mono le_rfl
    (depth_wholeSiteLayer K).le

private def wholeSiteCellsEquiv (N W : ℕ) [NeZero W]
    {Xw Zw : Fin N × Fin W → Type}
    (K : ∀ i : Fin N, KrausFamily
      (RegionConfig Xw ((Geometry.portRing N W).cell (Sum.inl i)))
      (RegionConfig Zw ((Geometry.portRing N W).cell (Sum.inl i)))) :
    Fin N ≃ (wholeSiteLayer K).cells where
  toFun i := ⟨Sum.inl i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  invFun b := match hb : b.val with
    | Sum.inl i => i
    | Sum.inr j => absurd (hb ▸ b.property) (inr_notMem_inlCells j)
  left_inv _ := rfl
  right_inv := fun ⟨b, hb⟩ ↦ by
    rcases b with i | j
    · rfl
    · exact absurd hb (inr_notMem_inlCells j)

private def wholeSiteLayerIndexEquiv {Xw Zw : Fin N × Fin W → Type}
    (K : ∀ i : Fin N, KrausFamily
      (RegionConfig Xw ((Geometry.portRing N W).cell (Sum.inl i)))
      (RegionConfig Zw ((Geometry.portRing N W).cell (Sum.inl i)))) :
    (wholeSiteLayer K).Index ≃ ∀ i : Fin N, (K i).Index where
  toFun idx i := idx.1 (wholeSiteCellsEquiv N W K i)
  invFun f :=
    (fun ⟨b, hb⟩ ↦ match hb' : b with
      | Sum.inl i => f i
      | Sum.inr j => absurd (hb' ▸ hb) (inr_notMem_inlCells (W := W) j),
     fun s ↦ absurd (mem_biUnion_inlCells s.val) s.property)
  left_inv idx := Prod.ext (funext fun ⟨b, hb⟩ ↦ by
    rcases b with i | j
    · rfl
    · exact absurd hb (inr_notMem_inlCells j))
    (funext fun s ↦ absurd (mem_biUnion_inlCells s.val) s.property)
  right_inv _ := rfl

private theorem wholeSiteLayer_kraus_eq {Xw Zw : Fin N × Fin W → Type}
    [∀ p, Fintype (Xw p)] [∀ p, DecidableEq (Xw p)] [∀ p, Fintype (Zw p)]
    [∀ p, DecidableEq (Zw p)]
    (K : ∀ i : Fin N, KrausFamily
      (RegionConfig Xw ((Geometry.portRing N W).cell (Sum.inl i)))
      (RegionConfig Zw ((Geometry.portRing N W).cell (Sum.inl i))))
    (idx : (wholeSiteLayer K).Index) :
    (wholeSiteLayer K).kraus KrausGate.ev idx =
      Matrix.of fun y x ↦ ∏ i : Fin N, (K i).op (wholeSiteLayerIndexEquiv K idx i)
        (fun v ↦ y v) (fun v ↦ x v) := by
  have hfree : IsEmpty (wholeSiteLayer K).Free :=
    ⟨fun s ↦ absurd (mem_biUnion_inlCells s.val) s.property⟩
  ext y x
  rw [Layer.kraus_apply, Finset.prod_eq_one (fun s _ ↦ hfree.elim s), mul_one, Matrix.of_apply]
  exact (Fintype.prod_equiv (wholeSiteCellsEquiv N W K) _ _ fun _ ↦ rfl).symm

theorem wholeSiteLayer_map_single_apply {Xw Zw : Fin N × Fin W → Type}
    [∀ p, Fintype (Xw p)] [∀ p, DecidableEq (Xw p)] [∀ p, Fintype (Zw p)]
    [∀ p, DecidableEq (Zw p)]
    (U : ∀ i : Fin N, Matrix
      (RegionConfig Zw ((Geometry.portRing N W).cell (Sum.inl i)))
      (RegionConfig Xw ((Geometry.portRing N W).cell (Sum.inl i))) ℂ)
    (ρ : Matrix (Config Xw) (Config Xw) ℂ) :
    let M : Matrix (Config Zw) (Config Xw) ℂ :=
      Matrix.of fun y x ↦ ∏ i : Fin N, U i (fun v ↦ y v) (fun v ↦ x v)
    (Circuit.ofLayer (wholeSiteLayer fun i ↦ KrausFamily.single (U i))).map KrausGate.ev ρ =
      M * ρ * Mᴴ := by
  intro M
  let K := fun i ↦ KrausFamily.single (U i)
  have : ∀ i, Subsingleton (K i).Index := fun _ ↦ inferInstanceAs (Subsingleton Unit)
  have hsub : Subsingleton (wholeSiteLayer K).Index :=
    (wholeSiteLayerIndexEquiv K).subsingleton
  let p0 : (wholeSiteLayer K).Index := (wholeSiteLayerIndexEquiv K).symm fun _ ↦ ()
  rw [Circuit.map_ofLayer, KrausFamily.map_apply]
  change ∑ idx : (wholeSiteLayer K).Index, (wholeSiteLayer K).kraus KrausGate.ev idx * ρ *
      ((wholeSiteLayer K).kraus KrausGate.ev idx)ᴴ = _
  rw [Fintype.sum_subsingleton _ p0, wholeSiteLayer_kraus_eq]
  rfl

private theorem siteWireCellEquiv_config_symm (w₂ : Fin W) (X : Fin N → Type) (x : Config X)
    (i : Fin N) :
    siteWireCellEquiv w₂ X i (fun v ↦ (siteWireConfigEquiv W w₂ X).symm x v.val) = x i := by
  dsimp only [siteWireCellEquiv, siteWireConfigEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  simp only [↓reduceDIte]; exact cast_cast _ _ _

/-- Depth-`0` unitary dilation encoding `siteWire W w₂ X` into `Qudits (Fin N × Fin W) d` along
any sitewise wire code `a`. -/
theorem exists_siteWire_to_qudits {d : ℕ} [NeZero d] {w₂ : Fin W} (hw₂ : w₂ ≠ 0)
    {X : Fin N → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    (a : ∀ i, X i ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (hD : ∀ i, ∃ w, (i, w) ∈ nonPortWires N W) :
    ∃ Φ_enc, IsUnitaryDilation (Geometry.portRing N W) (nonPortWires N W) d 0 Φ_enc ∧
      Φ_enc ∘ₗ (reindexAlgEquiv ℂ ℂ (siteWireConfigEquiv W w₂ X).symm).toLinearMap =
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) a).map KrausGate.ev := by
  let emb : ∀ i, RegionConfig (siteWire W w₂ X) ((Geometry.portRing N W).cell (Sum.inl i)) ↪
      RegionConfig (Qudits (Fin N × Fin W) d) ((Geometry.portRing N W).cell (Sum.inl i)) :=
    fun i ↦ ((siteWireCellEquiv w₂ X i).toEmbedding.trans (a i)).trans
      (siteCellBlockEquiv (Qudits (Fin N × Fin W) d) i).symm.toEmbedding
  have : ∀ p : Fin N × Fin W, Nonempty (siteWire W w₂ X p) := fun p ↦ by
    unfold siteWire; split_ifs <;> infer_instance
  refine ⟨(Circuit.ofLayer (wholeSiteLayer fun i ↦ KrausFamily.embed (emb i))).map KrausGate.ev,
    wholeSiteLayer_isUnitaryDilation (nonPortWires N W) hD
      (fun p hp ↦ by
        have hp0 : p.2 = 0 := by simpa [nonPortWires] using hp
        rw [card_siteWire_ne X (hp0 ▸ hw₂.symm)]
        exact ⟨Nat.one_pos, Nat.succ_le_of_lt (NeZero.pos d)⟩)
      (fun p _ ↦ ⟨by simpa [Qudits] using NeZero.pos d, by simp [Qudits]⟩)
      _ fun _ ↦ KrausFamily.isTP_embed _,
    LinearMap.ext fun ρ ↦ ?_⟩
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  dsimp only [KrausFamily.embed]
  rw [wholeSiteLayer_map_single_apply, reindexAlgEquiv_eq_basisInclusion_mul,
    reindexAlgEquiv_eq_basisInclusion_mul, map_encodeCircuit]
  let M : Matrix (Config (Qudits (Fin N × Fin W) d)) (Config (siteWire W w₂ X)) ℂ :=
    Matrix.of fun y x ↦ ∏ i : Fin N, basisInclusion (emb i) (fun v ↦ y v) (fun v ↦ x v)
  have hbi : M * basisInclusion (siteWireConfigEquiv W w₂ X).symm.toEmbedding =
      basisInclusion ((Function.Embedding.piCongrRight a).trans
        (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding) := by
    ext y x
    rw [mul_basisInclusion_apply]
    simp only [M, Matrix.of_apply, basisInclusion, submatrix_apply, id_eq, Matrix.one_apply,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    change (∏ i : Fin N, if (fun v ↦ y v.val) =
        emb i (fun v ↦ (siteWireConfigEquiv W w₂ X).symm x v.val) then (1 : ℂ) else 0) =
      if y = blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d) (fun i ↦ a i (x i))
      then 1 else 0
    have hiff : (∀ i : Fin N, (fun v : (Geometry.portRing N W).cell (Sum.inl i) ↦ y v.val) =
          emb i (fun v ↦ (siteWireConfigEquiv W w₂ X).symm x v.val)) ↔
        y = blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d) (fun i ↦ a i (x i)) := by
      have hemb : ∀ i (v : (Geometry.portRing N W).cell (Sum.inl i)),
          emb i (fun u ↦ (siteWireConfigEquiv W w₂ X).symm x u.val) v =
            blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d) (fun j ↦ a j (x j)) v.val := by
        intro i ⟨⟨j, w⟩, hp⟩
        have hj : j = i := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
        subst hj
        simp only [emb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          siteWireCellEquiv_config_symm, blockConfigEquiv_apply]; rfl
      constructor
      · intro h; funext ⟨i, w⟩
        have hi := congrFun (h i) ⟨(i, w), Finset.mem_product.mpr
          ⟨Finset.mem_singleton_self i, Finset.mem_univ w⟩⟩
        rw [hemb] at hi; exact hi
      · intro h i; subst h; funext v; exact (hemb i v).symm
    by_cases hy : y = blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d) (fun i ↦ a i (x i))
    · rw [ite_eq_left hy]; exact Finset.prod_eq_one fun i _ ↦ ite_eq_left (hiff.mpr hy i)
    · rw [ite_eq_right hy]
      have hne' : ∃ i, (fun v : (Geometry.portRing N W).cell (Sum.inl i) ↦ y v.val) ≠
          emb i (fun v ↦ (siteWireConfigEquiv W w₂ X).symm x v.val) := by
        by_contra hall; push Not at hall; exact hy (hiff.mp hall)
      obtain ⟨i, hi⟩ := hne'
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  calc M * (basisInclusion (siteWireConfigEquiv W w₂ X).symm.toEmbedding * ρ *
          (basisInclusion (siteWireConfigEquiv W w₂ X).symm.toEmbedding)ᴴ) * Mᴴ
      = (M * basisInclusion (siteWireConfigEquiv W w₂ X).symm.toEmbedding) * ρ *
          (M * basisInclusion (siteWireConfigEquiv W w₂ X).symm.toEmbedding)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hbi, ← basisInclusion_mul_basisInclusion]; simp only [conjTranspose_mul,
        Matrix.mul_assoc]

/-- Depth-`0` unitary dilation decoding `Qudits (Fin N × Fin W) d` back to `siteWire W w₂ X` as a
left inverse to any sitewise wire code `a`. -/
theorem exists_qudits_to_siteWire {d : ℕ} [NeZero d] {w₂ : Fin W} (hw₂ : w₂ ≠ 0)
    {X : Fin N → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    (a : ∀ i, X i ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (hD : ∀ i, ∃ w, (i, w) ∈ nonPortWires N W) :
    ∃ Φ_dec, IsUnitaryDilation (Geometry.portRing N W) (nonPortWires N W) d 0 Φ_dec ∧
      Φ_dec ∘ₗ (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) a).map KrausGate.ev =
        (reindexAlgEquiv ℂ ℂ (siteWireConfigEquiv W w₂ X).symm).toLinearMap := by
  let emb : ∀ i, RegionConfig (siteWire W w₂ X) ((Geometry.portRing N W).cell (Sum.inl i)) ↪
      RegionConfig (Qudits (Fin N × Fin W) d) ((Geometry.portRing N W).cell (Sum.inl i)) :=
    fun i ↦ ((siteWireCellEquiv w₂ X i).toEmbedding.trans (a i)).trans
      (siteCellBlockEquiv (Qudits (Fin N × Fin W) d) i).symm.toEmbedding
  let K : ∀ i, KrausFamily
      (RegionConfig (Qudits (Fin N × Fin W) d) ((Geometry.portRing N W).cell (Sum.inl i)))
      (RegionConfig (siteWire W w₂ X) ((Geometry.portRing N W).cell (Sum.inl i))) :=
    fun i ↦ decFamily (emb i) ((siteWireCellEquiv w₂ X i).symm (Classical.arbitrary _))
  refine ⟨(Circuit.ofLayer (wholeSiteLayer K)).map KrausGate.ev,
    wholeSiteLayer_isUnitaryDilation (nonPortWires N W) hD
      (fun p _ ↦ ⟨by simpa [Qudits] using NeZero.pos d, by simp [Qudits]⟩)
      (fun p hp ↦ by
        have hp0 : p.2 = 0 := by simpa [nonPortWires] using hp
        rw [card_siteWire_ne X (hp0 ▸ hw₂.symm)]
        exact ⟨Nat.one_pos, Nat.succ_le_of_lt (NeZero.pos d)⟩) K
      fun _ ↦ decFamily_isTP _ _,
    LinearMap.ext fun ρ ↦ ?_⟩
  let J := basisInclusion ((Function.Embedding.piCongrRight a).trans
    (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding)
  have hJ : (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)))
      ((encodeCircuit (Geometry.ring N) a).map KrausGate.ev ρ) = J * ρ * Jᴴ := by
    rw [map_encodeCircuit, reindexAlgEquiv_eq_basisInclusion_mul]
    have hmul : basisInclusion (blockConfigEquiv Prod.fst
        (Qudits (Fin N × Fin W) d)).toEmbedding *
        basisInclusion (Function.Embedding.piCongrRight a) = J :=
      basisInclusion_mul_basisInclusion _ _
    calc _ = (basisInclusion (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding *
              basisInclusion (Function.Embedding.piCongrRight a)) * ρ *
            (basisInclusion (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding *
              basisInclusion (Function.Embedding.piCongrRight a))ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = J * ρ * Jᴴ := by rw [hmul]
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  rw [hJ, Circuit.map_ofLayer, KrausFamily.map_apply]
  let Mf (f : ∀ i : Fin N, Option (RegionConfig (Qudits (Fin N × Fin W) d)
      ((Geometry.portRing N W).cell (Sum.inl i)))) :
      Matrix (Config (siteWire W w₂ X)) (Config (Qudits (Fin N × Fin W) d)) ℂ :=
    Matrix.of fun y x ↦ ∏ i : Fin N, (K i).op (f i) (fun v ↦ y v) (fun v ↦ x v)
  have hsum : ∑ idx : (wholeSiteLayer K).Index,
        (wholeSiteLayer K).kraus KrausGate.ev idx * (J * ρ * Jᴴ) *
          ((wholeSiteLayer K).kraus KrausGate.ev idx)ᴴ =
      ∑ f : ∀ i : Fin N, Option (RegionConfig (Qudits (Fin N × Fin W) d)
          ((Geometry.portRing N W).cell (Sum.inl i))), (Mf f * J) * ρ * (Mf f * J)ᴴ :=
    Fintype.sum_equiv (wholeSiteLayerIndexEquiv K) _ _ fun idx ↦ by
      rw [wholeSiteLayer_kraus_eq]
      change Mf _ * (J * ρ * Jᴴ) * (Mf _)ᴴ = _
      simp only [conjTranspose_mul, Matrix.mul_assoc]
  change ∑ idx : (wholeSiteLayer K).Index,
      (wholeSiteLayer K).kraus KrausGate.ev idx * (J * ρ * Jᴴ) *
        ((wholeSiteLayer K).kraus KrausGate.ev idx)ᴴ = _
  rw [hsum, Finset.sum_eq_single (fun _ : Fin N ↦ none)]
  · have hnone : Mf (fun _ ↦ none) * J =
        basisInclusion (siteWireConfigEquiv W w₂ X).symm.toEmbedding := by
      ext y x
      rw [mul_basisInclusion_apply]
      simp only [Mf, Matrix.of_apply, K, decFamily, decOp, conjTranspose_apply, basisInclusion,
        submatrix_apply, id_eq, Matrix.one_apply, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding]
      change (∏ i : Fin N, star (if (fun v : (Geometry.portRing N W).cell (Sum.inl i) ↦
          blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d) (fun j ↦ a j (x j)) v.val) =
          emb i (fun v ↦ y v.val) then (1 : ℂ) else 0)) =
        if y = (siteWireConfigEquiv W w₂ X).symm x then 1 else 0
      have hiff : (∀ i : Fin N, emb i (fun v ↦ y v.val) =
            fun v : (Geometry.portRing N W).cell (Sum.inl i) ↦
              blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d) (fun j ↦ a j (x j)) v.val) ↔
          y = (siteWireConfigEquiv W w₂ X).symm x := by
        constructor
        · intro h; funext ⟨i, w⟩
          by_cases hw : w = w₂
          · subst w
            have hi := congrFun (h i)
            have hinj : siteWireCellEquiv w₂ X i (fun v ↦ y v.val) = x i :=
              (a i).injective (by
                funext ⟨⟨k, u⟩, hp⟩
                have hk : k = i := by simpa [blockPreimage] using hp
                subst hk
                have := hi ⟨(k, u), Finset.mem_product.mpr ⟨Finset.mem_singleton_self k,
                  Finset.mem_univ u⟩⟩
                rw [blockConfigEquiv_apply] at this
                exact this)
            dsimp only [siteWireCellEquiv, Equiv.coe_fn_mk] at hinj
            dsimp only [siteWireConfigEquiv, Equiv.coe_fn_symm_mk]
            simp only [↓reduceDIte]
            rw [← hinj, cast_cast, cast_eq]
          · have : Subsingleton (siteWire W w₂ X (i, w)) := by
              unfold siteWire; simp only [hw, ↓reduceIte]
              exact instSubsingletonPUnit
            exact Subsingleton.elim _ _
        · intro h i; subst h; funext ⟨⟨j, w⟩, hp⟩
          have hj : j = i := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
          subst hj
          simp only [emb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
            siteWireCellEquiv_config_symm, blockConfigEquiv_apply]; rfl
      by_cases hy : y = (siteWireConfigEquiv W w₂ X).symm x
      · rw [ite_eq_left hy]
        exact Finset.prod_eq_one fun i _ ↦ by rw [ite_eq_left (hiff.mpr hy i).symm, star_one]
      · rw [ite_eq_right hy]
        have hne' : ∃ i, emb i (fun v ↦ y v.val) ≠
            fun v : (Geometry.portRing N W).cell (Sum.inl i) ↦
              blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d) (fun j ↦ a j (x j)) v.val := by
          by_contra hall; push Not at hall; exact hy (hiff.mp hall)
        obtain ⟨i, hi⟩ := hne'
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi.symm, star_zero])
    rw [hnone, reindexAlgEquiv_eq_basisInclusion_mul]
  · intro f _ hf
    have hex : ∃ i b, f i = some b := by
      by_contra h; push Not at h
      exact hf (funext fun i ↦ Option.eq_none_iff_forall_ne_some.mpr fun b hb ↦ h i b hb)
    obtain ⟨i₀, b₀, hi₀⟩ := hex
    have hzero : Mf f * J = 0 := by
      ext y x; rw [mul_basisInclusion_apply, Matrix.zero_apply]
      dsimp only [Mf, Matrix.of_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hi₀]; dsimp only [K, decFamily, decOp]
      by_cases hr : b₀ ∈ Set.range (emb i₀)
      · rw [ite_eq_left hr]; rfl
      · rw [ite_eq_right hr]
        have hmem : (fun v : (Geometry.portRing N W).cell (Sum.inl i₀) ↦
            blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d) (fun j ↦ a j (x j)) v.val) ∈
            Set.range (emb i₀) :=
          ⟨(siteWireCellEquiv w₂ X i₀).symm (x i₀), by
            funext ⟨⟨j, w⟩, hp⟩
            have hj : j = i₀ := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
            subst hj
            simp only [emb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
              Equiv.apply_symm_apply, blockConfigEquiv_apply]; rfl⟩
        have hne : b₀ ≠ fun v : (Geometry.portRing N W).cell (Sum.inl i₀) ↦
            blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d) (fun j ↦ a j (x j)) v.val :=
          fun h ↦ hr (h ▸ hmem)
        simp only [Matrix.single_apply]
        exact ite_eq_right fun h ↦ hne h.2
    rw [hzero, Matrix.zero_mul, Matrix.zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end SiteWire

end QuantumCircuit
