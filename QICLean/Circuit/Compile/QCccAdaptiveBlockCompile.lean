/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.QCccAdaptiveBlockMatrix

/-!
# Depth-zero block compilation of uniform normal-form control on `portRing`

Compiles any `IsUniformNormalControl` tree on `Geometry.ring N` (with uniform local dimension `B`
and site measurement order `order₀`) into a single depth-`0` `IsQCccBlock` on
`Geometry.portRing N (2 * m + 1)` with environments on `nonPortWires N (2 * m + 1)`.

The input logical system lives on non-port wire `w₂ = 2`. At depth `0`, a single whole-site unitary
layer swaps each measured site's state onto wire `w₁ = 1` and prepares a `B`-dimensional Bell pair
across `(i, w₁)` and `(i, w₂)`. Sequential site LOCC along `order₀.map (·, w₁)` then measures only
wire `w₁` (after applying the adaptive Stinespring and Bell-basis unitaries) and applies the inverse
Pauli teleportation frame on `(i, w₂)`, followed by leaf Stinespring unitaries on `(i, w₂)`.

After identifying the wires of a site with its two active ones, the states and the wire operators
of the protocol are products over the sites. The effect of one measurement is therefore computed at
the measured site alone, where it is teleportation through the Bell pair, and the leaf unitaries
and the trace over the environment are computed site by site as well.

## Main results

* `QuantumCircuit.IsUniformNormalControl.exists_portRing_isQCccBlock_zero`

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text ("State transformations with QC and
  LOCC") and Supplement, Proposition 2, p. 8.
-/

@[expose] public section

open Matrix ManyBody Complex
open scoped BigOperators Kronecker

namespace QuantumCircuit
section BlockCompile

/-- Preparation after wire reindexing is the sandwich by the composed basis embedding. -/
theorem map_block_preparation {N W B : ℕ} [NeZero W] (w₂ : Fin W)
    {E : Fin N × Fin W → Type} [∀ p, Fintype (E p)] [∀ p, DecidableEq (E p)]
    (e₀ : Config E) (ρ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ) :
    let e := siteWireConfigEquiv W w₂ (Qudits (Fin N) B)
    let embPrep := e.symm.toEmbedding.trans (Function.Embedding.piCongrRight fun p ↦
      Function.Embedding.sectL (siteWire W w₂ (Qudits (Fin N) B) p) (e₀ p))
    (prepareCircuit (Geometry.portRing N W) e₀).map KrausGate.ev
      ((reindexAlgEquiv ℂ ℂ e.symm) ρ) =
      basisInclusion embPrep * ρ * (basisInclusion embPrep)ᴴ := by
  intro e embPrep
  rw [reindexAlgEquiv_eq_basisInclusion_mul, prepareCircuit]
  change (encodeCircuit (Geometry.portRing N W)
    (fun p ↦ Function.Embedding.sectL (siteWire W w₂ (Qudits (Fin N) B) p) (e₀ p))).map
      KrausGate.ev _ = _
  rw [map_encodeCircuit]
  have hb : basisInclusion (Function.Embedding.piCongrRight
      fun p ↦ Function.Embedding.sectL (siteWire W w₂ (Qudits (Fin N) B) p) (e₀ p)) *
      basisInclusion e.symm.toEmbedding =
      basisInclusion embPrep := basisInclusion_mul_basisInclusion _ _
  calc
    _ = (basisInclusion (Function.Embedding.piCongrRight
            fun p ↦ Function.Embedding.sectL (siteWire W w₂ (Qudits (Fin N) B) p) (e₀ p)) *
          basisInclusion e.symm.toEmbedding) * ρ *
        (basisInclusion (Function.Embedding.piCongrRight
            fun p ↦ Function.Embedding.sectL (siteWire W w₂ (Qudits (Fin N) B) p) (e₀ p)) *
          basisInclusion e.symm.toEmbedding)ᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hb]

/-- Equivalence collapsing a whole-site cell `{i} × Fin W` onto two distinct wires `w₁ ≠ w₂`
when all other wires carry subsingleton (nonempty) spaces. -/
def twoWireSiteEquiv {N W : ℕ} [NeZero W] {w₁ w₂ : Fin W} (hw₁₂ : w₁ ≠ w₂)
    {T : Fin N × Fin W → Type} {A B : Type} (i : Fin N)
    (e1 : T (i, w₁) ≃ A) (e2 : T (i, w₂) ≃ B)
    (hsub : ∀ w, w ≠ w₁ → w ≠ w₂ → Unique (T (i, w))) :
    RegionConfig T ((Geometry.portRing N W).cell (Sum.inl i)) ≃ A × B where
  toFun f :=
    (e1 (f ⟨(i, w₁), Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, Finset.mem_univ _⟩⟩),
     e2 (f ⟨(i, w₂), Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, Finset.mem_univ _⟩⟩))
  invFun p := fun ⟨⟨j, w⟩, hp⟩ ↦
    have hj : j = i := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
    if h1 : w = w₁ then cast (by subst hj h1; rfl) (e1.symm p.1)
    else if h2 : w = w₂ then cast (by subst hj h2; rfl) (e2.symm p.2)
    else cast (by subst hj; rfl) (hsub w h1 h2).default
  left_inv f := funext fun ⟨⟨j, w⟩, hp⟩ ↦ by
    have hj : j = i := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
    subst hj
    by_cases h1 : w = w₁
    · subst h1; simp only [↓reduceDIte, Equiv.symm_apply_apply]; exact cast_eq _ _
    · by_cases h2 : w = w₂
      · subst h2; simp only [h1, ↓reduceDIte, Equiv.symm_apply_apply]; exact cast_eq _ _
      · simp only [h1, h2, ↓reduceDIte]
        have := hsub w h1 h2; exact Subsingleton.elim _ _
  right_inv := fun ⟨a, b⟩ ↦ Prod.ext
    (by simp [cast_eq]) (by simp [hw₁₂.symm, cast_eq])

/-- Equivalence reading a configuration of all wires as one pair per site, when every wire other
than `w₁` and `w₂` carries a one-dimensional space. -/
private noncomputable def twoWireConfigEquiv {N W : ℕ} {w₁ w₂ : Fin W} (hw₁₂ : w₁ ≠ w₂)
    {T : Fin N × Fin W → Type} {A C : Fin N → Type}
    (e1 : ∀ i, T (i, w₁) ≃ A i) (e2 : ∀ i, T (i, w₂) ≃ C i)
    (hsub : ∀ i w, w ≠ w₁ → w ≠ w₂ → Unique (T (i, w))) :
    Config T ≃ Config fun i ↦ A i × C i where
  toFun f i := (e1 i (f (i, w₁)), e2 i (f (i, w₂)))
  invFun g := fun ⟨i, w⟩ ↦
    if h1 : w = w₁ then cast (by rw [h1]) ((e1 i).symm (g i).1)
    else if h2 : w = w₂ then cast (by rw [h2]) ((e2 i).symm (g i).2)
    else (hsub i w h1 h2).default
  left_inv f := funext fun ⟨i, w⟩ ↦ by
    by_cases h1 : w = w₁
    · subst h1; simp
    · by_cases h2 : w = w₂
      · subst h2; simp [h1]
      · have := hsub i w h1 h2; exact Subsingleton.elim _ _
  right_inv g := funext fun i ↦ Prod.ext (by simp) (by simp [hw₁₂.symm])

/-- Wire operators that are trivial off `w₁` and `w₂` form a product over the sites. -/
private theorem piKronecker_eq_submatrix_twoWire {N W : ℕ} {w₁ w₂ : Fin W} (hw₁₂ : w₁ ≠ w₂)
    {T : Fin N × Fin W → Type} [∀ p, DecidableEq (T p)] {A C : Fin N → Type}
    (e1 : ∀ i, T (i, w₁) ≃ A i) (e2 : ∀ i, T (i, w₂) ≃ C i)
    (hsub : ∀ i w, w ≠ w₁ → w ≠ w₂ → Unique (T (i, w)))
    (V : ∀ p, Matrix (T p) (T p) ℂ) (hV : ∀ i w, w ≠ w₁ → w ≠ w₂ → V (i, w) = 1) :
    piKronecker V = (piKronecker fun i ↦ (V (i, w₁)).submatrix (e1 i).symm (e1 i).symm ⊗ₖ
      (V (i, w₂)).submatrix (e2 i).symm (e2 i).symm).submatrix
        (twoWireConfigEquiv hw₁₂ e1 e2 hsub) (twoWireConfigEquiv hw₁₂ e1 e2 hsub) := by
  ext q q'
  rw [submatrix_apply, piKronecker_apply, piKronecker_apply, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₁),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hw₁₂.symm, Finset.mem_univ w₂⟩),
    Finset.prod_eq_one fun w hw ↦ ?_]
  · simp [twoWireConfigEquiv]
  · obtain ⟨h2, hw⟩ := Finset.mem_erase.mp hw
    have := hsub i w (Finset.mem_erase.mp hw).1 h2
    rw [hV i w (Finset.mem_erase.mp hw).1 h2, Subsingleton.elim (q (i, w)) (q' (i, w)),
      Matrix.one_apply_eq]

private theorem idle_teleportation_entry (a b c d e f : Prop)
    [Decidable a] [Decidable b] [Decidable c] [Decidable d] [Decidable e] [Decidable f] :
    (if (a ∧ b) ∧ d then (1 : ℂ) else 0) * (if c ∧ e ∧ f then 1 else 0) =
      if (a ∧ b ∧ c) ∧ d ∧ e ∧ f then 1 else 0 := by
  split_ifs <;> simp only [mul_one, mul_zero] <;> tauto

section OutputEnvironment

variable {N W B : ℕ} [NeZero W] [NeZero B]
variable {Z : Fin N → Type} [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
variable {R_m R_l : Fin N → ℕ} {w₁ w₂ : Fin W}
variable (hw₁₂ : w₁ ≠ w₂)

private def blockOutputAncilla (B : ℕ) (R_m R_l : Fin N → ℕ) (w₁ w₂ : Fin W)
    (p : Fin N × Fin W) : Type :=
  if p.2 = w₁ then Fin B × Fin B × Fin (R_m p.1)
  else if p.2 = w₂ then Fin B × Fin (R_l p.1) else PUnit

private instance instFintypeBlockOutputAncilla (p : Fin N × Fin W) :
    Fintype (blockOutputAncilla B R_m R_l w₁ w₂ p) := by
  unfold blockOutputAncilla; split_ifs <;> infer_instance

private instance instDecidableEqBlockOutputAncilla (p : Fin N × Fin W) :
    DecidableEq (blockOutputAncilla B R_m R_l w₁ w₂ p) := by
  unfold blockOutputAncilla; split_ifs <;> infer_instance

local notation "Zw" => siteWire W w₂ Z
local notation "F" => blockOutputAncilla B R_m R_l w₁ w₂

private def blockOutputWire1Equiv (i : Fin N) :
    Zw (i, w₁) × F (i, w₁) ≃ Fin B × Fin B × Fin (R_m i) :=
  { toFun := fun q ↦ cast (by dsimp only [blockOutputAncilla]; simp only [↓reduceIte]) q.2
    invFun := fun y ↦ (cast (by unfold siteWire; simp only [hw₁₂, ↓reduceIte]) PUnit.unit,
      cast (by dsimp only [blockOutputAncilla]; simp only [↓reduceIte]) y)
    left_inv := fun ⟨q1, q2⟩ ↦ Prod.ext
      (have : Subsingleton (Zw (i, w₁)) := by
        unfold siteWire; rw [ite_eq_right hw₁₂]; infer_instance
      Subsingleton.elim _ _) (by simp [cast_cast])
    right_inv := fun _ ↦ by simp [cast_cast] }

private def blockOutputWire2Equiv (i : Fin N) :
    Zw (i, w₂) × F (i, w₂) ≃ Z i × (Fin B × Fin (R_l i)) :=
  Equiv.prodCongr
    (Equiv.cast (by unfold siteWire; simp only [↓reduceIte]))
    (Equiv.cast (by dsimp only [blockOutputAncilla]; simp only [hw₁₂.symm, ↓reduceIte]))

@[instance_reducible]
private def uniqueBlockOutputWire (i : Fin N) (w : Fin W) (h1 : w ≠ w₁) (h2 : w ≠ w₂) :
    Unique (F (i, w)) where
  default := cast (by dsimp only [blockOutputAncilla]; rw [ite_eq_right h1, ite_eq_right h2])
    PUnit.unit
  uniq _ := by
    have : Subsingleton (F (i, w)) := by
      dsimp only [blockOutputAncilla]; rw [ite_eq_right h1, ite_eq_right h2]
      exact instSubsingletonPUnit
    exact Subsingleton.elim _ _

@[instance_reducible]
private def uniqueBlockWire (i : Fin N) (w : Fin W) (h1 : w ≠ w₁) (h2 : w ≠ w₂) :
    Unique (Zw (i, w) × F (i, w)) where
  default := (cast (by unfold siteWire; rw [ite_eq_right h2]) PUnit.unit,
    (uniqueBlockOutputWire i w h1 h2).default)
  uniq _ := by
    have : Subsingleton (Zw (i, w)) := by
      unfold siteWire; rw [ite_eq_right h2]; exact instSubsingletonPUnit
    have := uniqueBlockOutputWire (B := B) (R_m := R_m) (R_l := R_l) i w h1 h2
    exact Subsingleton.elim _ _

variable (z₀ : ∀ i, Z i) (r_m0 : ∀ i, Fin (R_m i)) (r_l0 : ∀ i, Fin (R_l i))

private noncomputable def blockTeleportationEntry
    (S : Finset (Fin N)) (v : ∀ i, Fin B × Fin B × Fin (R_m i)) (i : Fin N)
    (q1 : Fin B × Fin B × Fin (R_m i)) (q2 : Z i × (Fin B × Fin (R_l i))) (xi : Fin B) : ℂ :=
  if i ∈ S then
    if q1.1 = xi ∧ q1.2.1 = q2.2.1 ∧ q1.2.2 = r_m0 i ∧ q2.1 = z₀ i ∧ q2.2.2 = r_l0 i
    then invSqrt B else 0
  else
    if q1 = v i ∧ q2.2.1 = xi ∧ q2.1 = z₀ i ∧ q2.2.2 = r_l0 i then 1 else 0

local notation "eZW1" => blockOutputWire1Equiv (B := B) (R_m := R_m) (R_l := R_l) (Z := Z) hw₁₂
local notation "eZW2" => blockOutputWire2Equiv (B := B) (R_m := R_m) (R_l := R_l) (Z := Z) hw₁₂
local notation "teleEntry" => blockTeleportationEntry z₀ r_m0 r_l0

private noncomputable def blockTeleportationMatrix
    (S : Finset (Fin N)) (v : ∀ i, Fin B × Fin B × Fin (R_m i)) :
    Matrix (Config fun p ↦ Zw p × F p) (Config (Qudits (Fin N) B)) ℂ :=
  Matrix.of fun q x ↦ ∏ i : Fin N, teleEntry S v i (eZW1 i (q (i, w₁))) (eZW2 i (q (i, w₂))) (x i)

local notation "J_tele" => blockTeleportationMatrix hw₁₂ z₀ r_m0 r_l0

local notation "eBlock" => twoWireConfigEquiv hw₁₂
  (blockOutputWire1Equiv (B := B) (R_m := R_m) (R_l := R_l) (Z := Z) hw₁₂)
  (blockOutputWire2Equiv (B := B) (R_m := R_m) (R_l := R_l) (Z := Z) hw₁₂) uniqueBlockWire

/-- The factor of the teleportation matrix at one site. -/
private noncomputable def blockSiteState (S : Finset (Fin N))
    (v : ∀ i, Fin B × Fin B × Fin (R_m i)) (i : Fin N) :
    Matrix ((Fin B × Fin B × Fin (R_m i)) × (Z i × (Fin B × Fin (R_l i)))) (Fin B) ℂ :=
  Matrix.of fun q x ↦ teleEntry S v i q.1 q.2 x

local notation "siteState" => blockSiteState z₀ r_m0 r_l0

omit [NeZero W] [NeZero B] in
/-- The teleportation matrix is a product over the sites, so wire operators act on it site by
site. -/
private theorem piKronecker_mul_blockTeleportationMatrix
    (V : ∀ p, Matrix (Zw p × F p) (Zw p × F p) ℂ)
    (hV : ∀ i w, w ≠ w₁ → w ≠ w₂ → V (i, w) = 1)
    (S : Finset (Fin N)) (v : ∀ i, Fin B × Fin B × Fin (R_m i)) :
    piKronecker V * J_tele S v =
      (piKronecker fun i ↦ ((V (i, w₁)).submatrix (eZW1 i).symm (eZW1 i).symm ⊗ₖ
        (V (i, w₂)).submatrix (eZW2 i).symm (eZW2 i).symm) * siteState S v i).submatrix
          eBlock id := by
  have hJ : J_tele S v = (piKronecker (siteState S v)).submatrix eBlock id := rfl
  rw [piKronecker_eq_submatrix_twoWire hw₁₂ eZW1 eZW2 uniqueBlockWire V hV, hJ,
    submatrix_mul_equiv, piKronecker_mul]

omit [NeZero W] [NeZero B] [∀ i, Fintype (Z i)] in
private theorem blockTeleportationMatrix_mul_piKronecker (K : Fin N → Matrix (Fin B) (Fin B) ℂ)
    (S : Finset (Fin N)) (v : ∀ i, Fin B × Fin B × Fin (R_m i)) :
    J_tele S v * piKronecker K =
      (piKronecker fun i ↦ siteState S v i * K i).submatrix eBlock id := by
  rw [← piKronecker_mul]; rfl

/-- The leaf operators, dilated on the teleported wire: the dilation leaves the outcome `r` of the
leaf in the environment, and tracing it out sums over `r`. -/
private theorem exists_leaf_block (hRl : ∀ i, 0 < R_l i)
    (o : ∀ i, Fin (R_l i) → Matrix (Z i) (Fin B) ℂ)
    (ho : ∀ i, ∑ r, (o i r)ᴴ * o i r = 1) :
    let r_l0 : ∀ i, Fin (R_l i) := fun i ↦ ⟨0, hRl i⟩
    ∃ c : Circuit (Geometry.portRing N W) KrausGate (fun p ↦ Zw p × F p) (fun p ↦ Zw p × F p),
      IsSequentialSiteLOCC (Geometry.portRing N W) [] c ∧
      ∀ (v : ∀ i, Fin B × Fin B × Fin (R_m i))
        (ρ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ),
        (traceCircuit (Geometry.portRing N W) Zw F).map KrausGate.ev
          (c.map KrausGate.ev (blockTeleportationMatrix hw₁₂ z₀ r_m0 r_l0 ∅ v * ρ *
            (blockTeleportationMatrix hw₁₂ z₀ r_m0 r_l0 ∅ v)ᴴ)) =
        (reindexAlgEquiv ℂ ℂ (siteWireConfigEquiv W w₂ Z).symm)
          (((Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
            fun i ↦ ⟨Fin (R_l i), o i⟩)).map KrausGate.ev) ρ) := by
  intro r_l0
  choose U_leaf hU_leaf hU_leaf_apply using fun i ↦
    exists_leaf_stinespring (hRl i) (z₀ i) (o i) (ho i)
  let V_leaf : ∀ p, Matrix (Zw p × F p) (Zw p × F p) ℂ := fun ⟨i, w⟩ ↦
    if h2 : w = w₂ then
      (U_leaf i).submatrix ((Equiv.cast (by subst h2; rfl)).trans (eZW2 i))
        ((Equiv.cast (by subst h2; rfl)).trans (eZW2 i))
    else 1
  have hV_leaf : ∀ p, V_leaf p ∈ unitaryGroup (Zw p × F p) ℂ := fun ⟨i, w⟩ ↦ by
    dsimp only [V_leaf]; split_ifs
    · exact submatrix_equiv_mem_unitary.mpr (hU_leaf i)
    · exact one_mem _
  refine ⟨Circuit.ofLayer (onsiteUnitaryLayer (Geometry.portRing N W) V_leaf),
    .nil V_leaf hV_leaf, fun v ρ ↦ ?_⟩
  let VJ : Matrix (Config fun i ↦ (Fin B × Fin B × Fin (R_m i)) × (Z i × (Fin B × Fin (R_l i))))
      (Config (Qudits (Fin N) B)) ℂ := piKronecker fun i ↦ Matrix.of fun q x ↦
    if q.1 = v i ∧ q.2.2.1 = 0 then o i q.2.2.2 q.2.1 x else 0
  have hVJ : piKronecker V_leaf * blockTeleportationMatrix hw₁₂ z₀ r_m0 r_l0 ∅ v =
      VJ.submatrix eBlock id := by
    rw [piKronecker_mul_blockTeleportationMatrix _ _ _ _ _ fun i w _ h2 ↦ by simp [V_leaf, h2]]
    refine congrArg (fun M ↦ (piKronecker M).submatrix _ _) (funext fun i ↦ ?_)
    ext ⟨q₁, q₂⟩ x
    rw [Matrix.mul_apply, Finset.sum_eq_single (v i, (z₀ i, (x, r_l0 i)))]
    · by_cases h1 : q₁ = v i <;>
        simp [V_leaf, hw₁₂, blockSiteState, blockTeleportationEntry, hU_leaf_apply, r_l0, h1]
    · rintro ⟨p₁, z, b, r⟩ - hne
      have : ¬ (p₁ = v i ∧ b = x ∧ z = z₀ i ∧ r = r_l0 i) := by
        rintro ⟨rfl, rfl, rfl, rfl⟩; exact hne rfl
      simp [blockSiteState, blockTeleportationEntry, this]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [onsiteUnitaryLayer, Circuit.map_ofLayer_ofOnsite_single,
    show ∀ J : Matrix (Config fun p ↦ Zw p × F p) (Config (Qudits (Fin N) B)) ℂ,
      piKronecker V_leaf * (J * ρ * Jᴴ) * (piKronecker V_leaf)ᴴ =
        (piKronecker V_leaf * J) * ρ * (piKronecker V_leaf * J)ᴴ from fun J ↦ by
      simp only [conjTranspose_mul, Matrix.mul_assoc], hVJ]
  ext z z'
  rw [map_traceCircuit_apply, coe_reindexAlgEquiv, reindex_apply, submatrix_apply,
    Equiv.symm_symm, Circuit.map_ofLayer, KrausFamily.map_apply, Matrix.sum_apply]
  let eR : (∀ i : Fin N, Fin (R_l i)) ≃
      (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
        fun s ↦ (⟨Fin (R_l s), o s⟩ : KrausFamily (Fin B) (Z s))).Index :=
    { toFun := fun r ↦ (fun b ↦ absurd b.property (Finset.notMem_empty _), fun s ↦ r s.val)
      invFun := fun idx i ↦ idx.2 ⟨i, by simp [Layer.ofOnsite]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun idx ↦ Prod.ext (funext fun b ↦ absurd b.property (Finset.notMem_empty _))
        (funext fun ⟨i, _⟩ ↦ rfl) }
  let eF : Config F ≃ Config fun i ↦ (Fin B × Fin B × Fin (R_m i)) × (Fin B × Fin (R_l i)) :=
    twoWireConfigEquiv hw₁₂
      (fun i ↦ Equiv.cast (by dsimp only [blockOutputAncilla]; simp only [↓reduceIte]))
      (fun i ↦ Equiv.cast (by dsimp only [blockOutputAncilla]; simp only [hw₁₂.symm, ↓reduceIte]))
      uniqueBlockOutputWire
  let K (r : ∀ i, Fin (R_l i)) : Matrix (Config Z) (Config (Qudits (Fin N) B)) ℂ :=
    piKronecker fun i ↦ o i (r i)
  have hentry (g : Config fun i ↦ (Fin B × Fin B × Fin (R_m i)) × (Fin B × Fin (R_l i)))
      (y : Config Zw) (x : Config (Qudits (Fin N) B)) :
      VJ.submatrix eBlock id (fun p ↦ (y p, eF.symm g p)) x =
        ∏ i, if (g i).1 = v i ∧ (g i).2.1 = 0 then
          o i (g i).2.2 (siteWireConfigEquiv W w₂ Z y i) (x i) else 0 := by
    have hg (i : Fin N) : eBlock (fun p ↦ (y p, eF.symm g p)) i =
        ((g i).1, (siteWireConfigEquiv W w₂ Z y i, (g i).2)) := by
      conv_rhs => rw [← eF.apply_symm_apply g]
      rfl
    simp only [submatrix_apply, VJ, piKronecker_apply, hg, Matrix.of_apply, id_eq]
  rw [← eF.symm.sum_comp]
  refine (Fintype.sum_of_injective (fun (r : ∀ i, Fin (R_l i)) i ↦ (v i, ((0 : Fin B), r i)))
    (fun r r' h ↦ funext fun i ↦ (Prod.mk.inj (Prod.mk.inj (congrFun h i)).2).2)
    (fun r ↦ (K r * ρ * (K r)ᴴ) (siteWireConfigEquiv W w₂ Z z) (siteWireConfigEquiv W w₂ Z z'))
    _ (fun g hg ↦ ?_) fun r ↦ ?_).symm.trans (Fintype.sum_equiv eR _ _ fun r ↦ ?_)
  · obtain ⟨i, hi⟩ : ∃ i, ¬ ((g i).1 = v i ∧ (g i).2.1 = 0) := by
      by_contra h
      push Not at h
      exact hg ⟨fun i ↦ (g i).2.2, funext fun i ↦ Prod.ext (h i).1.symm
        (Prod.ext (h i).2.symm rfl)⟩
    have hz (y : Config Zw) (x : Config (Qudits (Fin N) B)) :
        VJ.submatrix eBlock id (fun p ↦ (y p, eF.symm g p)) x = 0 :=
      (hentry g y x).trans (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi))
    simp only [Matrix.mul_apply, hz, zero_mul, Finset.sum_const_zero]
  · simp only [Matrix.mul_apply, conjTranspose_apply, hentry, and_self, ↓reduceIte, K,
      piKronecker_apply]
  · simp only [Layer.krausFamily, Layer.kraus_ofOnsite]
    rfl

private def blockFrameEquiv (s₀ : Fin N) :
    Z s₀ × (Fin B × Fin (R_l s₀)) ≃ Fin B × (Z s₀ × Fin (R_l s₀)) :=
  { toFun := fun p ↦ (p.2.1, (p.1, p.2.2)), invFun := fun q ↦ (q.2.1, (q.1, q.2.2))
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private def blockMeasureWire (s₀ : Fin N)
    (W_M_core : Matrix (Fin B × Fin B × Fin (R_m s₀)) (Fin B × Fin B × Fin (R_m s₀)) ℂ) :
    ∀ p, Matrix (Zw p × F p) (Zw p × F p) ℂ := fun p ↦
  if hp : p = (s₀, w₁) then
    W_M_core.submatrix ((Equiv.cast (by subst hp; rfl)).trans (eZW1 s₀))
      ((Equiv.cast (by subst hp; rfl)).trans (eZW1 s₀))
  else 1

private noncomputable def blockFrameWire (s₀ : Fin N) (a b : Fin B) :
    ∀ p, Matrix (Zw p × F p) (Zw p × F p) ℂ := fun p ↦
  if hp : p = (s₀, w₂) then
    ((bellFrame B a b)ᴴ ⊗ₖ (1 : Matrix (Z s₀ × Fin (R_l s₀)) _ ℂ)).submatrix
      (((Equiv.cast (by subst hp; rfl)).trans (eZW2 s₀)).trans (blockFrameEquiv s₀))
      (((Equiv.cast (by subst hp; rfl)).trans (eZW2 s₀)).trans (blockFrameEquiv s₀))
  else 1


/-- **Teleportation at the measured site.** The Bell outcome `(a, b)` and the environment outcome
`r` on the first wire apply `M r` to the state on the second wire, up to the Pauli frame, which is
undone, and the amplitude `B⁻¹`. -/
private theorem blockTeleportationStep_site
    (s₀ : Fin N) (rest : List (Fin N)) (hs₀ : s₀ ∉ rest)
    (v : ∀ i, Fin B × Fin B × Fin (R_m i)) (a b : Fin B) (r : Fin (R_m s₀))
    (M : Fin (R_m s₀) → Matrix (Fin B) (Fin B) ℂ)
    (W_M_core : Matrix (Fin B × Fin B × Fin (R_m s₀)) (Fin B × Fin B × Fin (R_m s₀)) ℂ)
    (hW_M_apply : ∀ x k, W_M_core (a, b, r) (x, k, r_m0 s₀) =
      ∑ y : Fin B, bellMeas B (a, b) (y, k) * M r y x) :
    ((Matrix.single (a, b, r) (a, b, r) (1 : ℂ) * W_M_core) ⊗ₖ
        (((bellFrame B a b)ᴴ ⊗ₖ (1 : Matrix (Z s₀ × Fin (R_l s₀)) _ ℂ)).submatrix
          (blockFrameEquiv s₀) (blockFrameEquiv s₀))) *
        siteState (s₀ :: rest).toFinset v s₀ =
      (B : ℂ)⁻¹ • (siteState rest.toFinset (Function.update v s₀ (a, b, r)) s₀ * M r) := by
  have hs₀_in : s₀ ∈ (s₀ :: rest).toFinset := by simp
  have hs₀_out : s₀ ∉ rest.toFinset := by simpa using hs₀
  have hframe : (bellFrame B a b)ᴴ * bellFrame B a b = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp (bellFrame_mem_unitaryGroup B a b)
  ext ⟨q₁, z, c, l⟩ x
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective (fun k : Fin B ↦ ((x, k, r_m0 s₀), (z₀ s₀, (k, r_l0 s₀))))
    (fun k k' h ↦ (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).1)
    (fun k ↦ if q₁ = (a, b, r) ∧ z = z₀ s₀ ∧ l = r_l0 s₀ then
      W_M_core (a, b, r) (x, k, r_m0 s₀) * (bellFrame B a b)ᴴ c k * invSqrt B else 0) _
    (fun q hq ↦ ?_) fun k ↦ ?_).symm.trans ?_
  · obtain ⟨⟨x', k, r'⟩, z', k', l'⟩ := q
    have : ¬ (x' = x ∧ k = k' ∧ r' = r_m0 s₀ ∧ z' = z₀ s₀ ∧ l' = r_l0 s₀) := by
      rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; exact hq ⟨k, rfl⟩
    simp [blockSiteState, blockTeleportationEntry, this]
  · by_cases h1 : q₁ = (a, b, r)
    · by_cases h2 : z = z₀ s₀ <;> by_cases h3 : l = r_l0 s₀ <;>
        simp [blockSiteState, blockTeleportationEntry, blockFrameEquiv, h1, h2, h3]
    · simp [h1]
  · by_cases h : q₁ = (a, b, r) ∧ z = z₀ s₀ ∧ l = r_l0 s₀
    · obtain ⟨rfl, rfl, rfl⟩ := h
      calc _ = ∑ k : Fin B, ∑ y : Fin B, (bellFrame B a b)ᴴ c k *
              (bellMeas B (a, b) (y, k) * invSqrt B) * M r y x := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [ite_eq_left ⟨rfl, rfl, rfl⟩, hW_M_apply, Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ = (B : ℂ)⁻¹ * ∑ y : Fin B, ((bellFrame B a b)ᴴ * bellFrame B a b) c y * M r y x := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp_rw [bell_teleport_entry]
            rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = _ := by
            simp [hframe, blockSiteState, blockTeleportationEntry, hs₀_out, Matrix.one_apply]
    · have h' (x₀ : Fin B) : ¬ (q₁ = (a, b, r) ∧ c = x₀ ∧ z = z₀ s₀ ∧ l = r_l0 s₀) :=
        fun h' ↦ h ⟨h'.1, h'.2.2⟩
      simp [blockSiteState, blockTeleportationEntry, hs₀_out, h, h']

omit [NeZero W] in
/-- Measuring the first wire of `s₀` and undoing the frame acts on the teleportation matrix by
`M` at `s₀`: at the other sites nothing happens. -/
private theorem blockTeleportationStep
    (s₀ : Fin N) (rest : List (Fin N)) (hs₀ : s₀ ∉ rest)
    (v : ∀ i, Fin B × Fin B × Fin (R_m i))
    (M : Fin (R_m s₀) → Matrix (Fin B) (Fin B) ℂ)
    (W_M_core : Matrix (Fin B × Fin B × Fin (R_m s₀)) (Fin B × Fin B × Fin (R_m s₀)) ℂ)
    (hW_M_apply : ∀ a b r x k, W_M_core (a, b, r) (x, k, r_m0 s₀) =
      ∑ y : Fin B, bellMeas B (a, b) (y, k) * M r y x)
    (y : Fin B × Fin B × Fin (R_m s₀)) :
    piKronecker (blockFrameWire hw₁₂ s₀ y.1 y.2.1) *
      placeSingleSite (s₀, w₁)
        (Matrix.single ((eZW1 s₀).symm y) ((eZW1 s₀).symm y) (1 : ℂ)) *
      piKronecker (blockMeasureWire hw₁₂ s₀ W_M_core) * J_tele (s₀ :: rest).toFinset v =
    (B : ℂ)⁻¹ • (J_tele rest.toFinset (Function.update v s₀ y) *
      placeSingleSite s₀ (M y.2.2)) := by
  obtain ⟨a, b, r⟩ := y
  have hne (i : Fin N) : (i, w₂) ≠ (s₀, w₁) := fun h ↦ hw₁₂ (Prod.mk.inj h).2.symm
  have hne' (i : Fin N) : (i, w₁) ≠ (s₀, w₂) := fun h ↦ hw₁₂ (Prod.mk.inj h).2
  rw [placeSingleSite, placeSingleSite, piKronecker_mul, piKronecker_mul,
    piKronecker_mul_blockTeleportationMatrix _ _ _ _ _ fun i w h1 h2 ↦ by
      have h1' : (i, w) ≠ (s₀, w₁) := fun h ↦ h1 (Prod.mk.inj h).2
      have h2' : (i, w) ≠ (s₀, w₂) := fun h ↦ h2 (Prod.mk.inj h).2
      simp [blockFrameWire, blockMeasureWire, h1', h2'],
    blockTeleportationMatrix_mul_piKronecker]
  ext q x
  rw [Matrix.smul_apply, submatrix_apply, submatrix_apply, piKronecker_apply, piKronecker_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀), smul_eq_mul, ← mul_assoc]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun i hi ↦ ?_)
  · have h1 : (blockFrameWire hw₁₂ s₀ a b (s₀, w₁) *
        Matrix.single ((eZW1 s₀).symm (a, b, r)) ((eZW1 s₀).symm (a, b, r)) (1 : ℂ) *
        blockMeasureWire hw₁₂ s₀ W_M_core (s₀, w₁)).submatrix (eZW1 s₀).symm (eZW1 s₀).symm =
        Matrix.single (a, b, r) (a, b, r) (1 : ℂ) * W_M_core := by
      rw [show blockFrameWire hw₁₂ s₀ a b (s₀, w₁) = 1 from dite_eq_right (hne' s₀),
        Matrix.one_mul, ← submatrix_mul_equiv _ _ _ (eZW1 s₀).symm]
      congr 1
      · ext; simp [Matrix.single_apply]
      · ext; simp [blockMeasureWire]
    have h2 : (blockFrameWire hw₁₂ s₀ a b (s₀, w₂) * (1 : Matrix (Zw (s₀, w₂) × F (s₀, w₂)) _ ℂ) *
        blockMeasureWire hw₁₂ s₀ W_M_core (s₀, w₂)).submatrix (eZW2 s₀).symm (eZW2 s₀).symm =
        ((bellFrame B a b)ᴴ ⊗ₖ (1 : Matrix (Z s₀ × Fin (R_l s₀)) _ ℂ)).submatrix
          (blockFrameEquiv s₀) (blockFrameEquiv s₀) := by
      rw [show blockMeasureWire hw₁₂ s₀ W_M_core (s₀, w₂) = 1 from dite_eq_right (hne s₀)]
      ext; simp [blockFrameWire]
    simp only [↓reduceDIte, dite_eq_right (hne s₀), h1, h2]
    exact congrFun (congrFun (blockTeleportationStep_site z₀ r_m0 r_l0 s₀ rest hs₀ v a b r M
      W_M_core (hW_M_apply a b r)) _) _
  · have hi := (Finset.mem_erase.mp hi).1
    have h1 : (i, w₁) ≠ (s₀, w₁) := fun h ↦ hi (Prod.mk.inj h).1
    have h2 : (i, w₂) ≠ (s₀, w₂) := fun h ↦ hi (Prod.mk.inj h).1
    simp [blockFrameWire, blockMeasureWire, blockSiteState, blockTeleportationEntry, h1, h2, hne,
      hne', hi]

private theorem exists_sequential_teleportation_block
    (hRm : ∀ i, 0 < R_m i) (hRl : ∀ i, 0 < R_l i) :
    let r_m0 : ∀ i, Fin (R_m i) := fun i ↦ ⟨0, hRm i⟩
    let r_l0 : ∀ i, Fin (R_l i) := fun i ↦ ⟨0, hRl i⟩
    let J := blockTeleportationMatrix (B := B) hw₁₂ z₀ r_m0 r_l0
    ∀ (order : List (Fin N))
      (Ψ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
        Matrix (Config Z) (Config Z) ℂ),
      IsUniformNormalControl N B Z R_m R_l order Ψ →
      ∃ c : Circuit (Geometry.portRing N W) KrausGate (fun p ↦ Zw p × F p) (fun p ↦ Zw p × F p),
        IsSequentialSiteLOCC (Geometry.portRing N W) (order.map fun i ↦ (i, w₁)) c ∧
        ∀ (v : ∀ i, Fin B × Fin B × Fin (R_m i))
          (ρ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ),
          (traceCircuit (Geometry.portRing N W) Zw F).map KrausGate.ev
            (c.map KrausGate.ev (J order.toFinset v * ρ * (J order.toFinset v)ᴴ)) =
          (reindexAlgEquiv ℂ ℂ (siteWireConfigEquiv W w₂ Z).symm) (Ψ ρ) := by
  intro r_m0 r_l0 J order Ψ hΨ
  induction hΨ with
  | nil o ho => exact exists_leaf_block hw₁₂ z₀ r_m0 hRl o ho
  | cons s₀ rest hs₀ hrest M hM Ψ _ ih =>
    choose c_r hc_r hmap_r using ih
    obtain ⟨V_M, hV_M, hV_M_apply⟩ := exists_square_stinespring (hRm s₀) M hM
    let e13 : Fin B × Fin B × Fin (R_m s₀) ≃ (Fin B × Fin (R_m s₀)) × Fin B :=
      { toFun := fun p ↦ ((p.1, p.2.2), p.2.1), invFun := fun q ↦ (q.1.1, q.2, q.1.2)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let e12 : Fin B × Fin B × Fin (R_m s₀) ≃ (Fin B × Fin B) × Fin (R_m s₀) :=
      (Equiv.prodAssoc (Fin B) (Fin B) (Fin (R_m s₀))).symm
    let W_M_core : Matrix (Fin B × Fin B × Fin (R_m s₀)) (Fin B × Fin B × Fin (R_m s₀)) ℂ :=
      (bellMeas B ⊗ₖ (1 : Matrix (Fin (R_m s₀)) (Fin (R_m s₀)) ℂ)).submatrix e12 e12 *
        (V_M ⊗ₖ (1 : Matrix (Fin B) (Fin B) ℂ)).submatrix e13 e13
    have hW_M_core : W_M_core ∈ unitaryGroup (Fin B × Fin B × Fin (R_m s₀)) ℂ :=
      Submonoid.mul_mem _
        (submatrix_equiv_mem_unitary.mpr
          (kronecker_mem_unitary (bellMeas_mem_unitaryGroup B) (one_mem _)))
        (submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary hV_M (one_mem _)))
    have hW_M_apply : ∀ a b r x k, W_M_core (a, b, r) (x, k, r_m0 s₀) =
        ∑ y : Fin B, bellMeas B (a, b) (y, k) * M r y x := fun a b r x k ↦ by
      simp only [W_M_core, Matrix.mul_apply, Fintype.sum_prod_type, submatrix_apply, e12, e13,
        Equiv.prodAssoc_symm_apply, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single r]
        · simp [hV_M_apply y x r, r_m0]
        · intro r' _ hr'; simp [hr'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k' _ hk'; refine Finset.sum_eq_zero fun r' _ ↦ by simp [hk']
      · intro h; exact absurd (Finset.mem_univ _) h
    let V_step := blockMeasureWire hw₁₂ s₀ W_M_core (Z := Z) (R_l := R_l)
    have hV_step : ∀ p, V_step p ∈ unitaryGroup (Zw p × F p) ℂ := fun p ↦ by
      dsimp only [V_step, blockMeasureWire]; split_ifs
      · exact submatrix_equiv_mem_unitary.mpr hW_M_core
      · exact one_mem _
    let frameW := blockFrameWire hw₁₂ s₀ (B := B) (Z := Z) (R_m := R_m) (R_l := R_l)
    have hframeW (a b : Fin B) : ∀ p, frameW a b p ∈ unitaryGroup (Zw p × F p) ℂ := fun p ↦ by
      dsimp only [frameW, blockFrameWire]; split_ifs
      · have hbf : (bellFrame B a b)ᴴ ∈ unitaryGroup (Fin B) ℂ := by
          rw [← star_eq_conjTranspose]; exact Unitary.star_mem (bellFrame_mem_unitaryGroup B a b)
        exact submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary hbf (one_mem _))
      · exact one_mem _
    choose c_branch hc_branch hmap_branch using fun (a b : Fin B) (r : Fin (R_m s₀)) ↦
      (hc_r r).prependOnsiteUnitary (frameW a b) (hframeW a b)
    let eMeas := singleSiteMeasureLayerIndexEquiv (Γ := Geometry.portRing N W)
      (Y := fun p ↦ Zw p × F p) (s₀, w₁)
    let next : (singleSiteMeasureLayer (Y := fun p ↦ Zw p × F p) (Geometry.portRing N W)
        (s₀, w₁)).Index → Circuit (Geometry.portRing N W) KrausGate
        (fun p ↦ Zw p × F p) (fun p ↦ Zw p × F p) :=
      fun idx ↦ let y := eZW1 s₀ (eMeas idx); c_branch y.1 y.2.1 y.2.2
    refine ⟨Circuit.step (onsiteUnitaryLayer (Geometry.portRing N W) V_step)
        (fun _ ↦ Circuit.step (singleSiteMeasureLayer (Y := fun p ↦ Zw p × F p)
          (Geometry.portRing N W) (s₀, w₁)) next),
      .cons (s₀, w₁) (rest.map fun i ↦ (i, w₁)) (by simp [hs₀])
        (hrest.map fun _ _ h ↦ (Prod.mk.inj h).1) V_step hV_step next
        (fun idx ↦ hc_branch _ _ _), fun v ρ ↦ ?_⟩
    have hkey := blockTeleportationStep hw₁₂ z₀ r_m0 r_l0 s₀ rest hs₀ v M W_M_core hW_M_apply
    rw [map_step_const]
    simp only [LinearMap.comp_apply, Circuit.map_step, onsiteUnitaryLayer,
      Circuit.map_ofLayer_ofOnsite_single, map_sum, LinearMap.sum_apply, singleKrausMap_apply]
    rw [Fintype.sum_equiv (eMeas.trans (eZW1 s₀)) _
      (fun y : Fin B × Fin B × Fin (R_m s₀) ↦
        ((B : ℂ)⁻¹ * star (B : ℂ)⁻¹) •
          (reindexAlgEquiv ℂ ℂ (siteWireConfigEquiv W w₂ Z).symm)
            (Ψ y.2.2 (placeSingleSite s₀ (M y.2.2) * ρ * (placeSingleSite s₀ (M y.2.2))ᴴ)))
      (fun idx ↦ by
        dsimp only [next, Equiv.trans_apply]
        set y := eZW1 s₀ (eMeas idx)
        have hbranch := LinearMap.congr_fun (hmap_branch y.1 y.2.1 y.2.2)
          ((singleSiteMeasureLayer (Y := fun p ↦ Zw p × F p) (Geometry.portRing N W)
            (s₀, w₁)).kraus KrausGate.ev idx *
            (piKronecker V_step * (J (s₀ :: rest).toFinset v * ρ *
              (J (s₀ :: rest).toFinset v)ᴴ) * (piKronecker V_step)ᴴ) *
            ((singleSiteMeasureLayer (Y := fun p ↦ Zw p × F p) (Geometry.portRing N W)
              (s₀, w₁)).kraus KrausGate.ev idx)ᴴ)
        simp only [LinearMap.comp_apply, onsiteUnitaryLayer,
          Circuit.map_ofLayer_ofOnsite_single] at hbranch
        rw [hbranch, singleSiteMeasureLayer_kraus,
          show eMeas idx = (eZW1 s₀).symm y from ((eZW1 s₀).symm_apply_apply _).symm]
        have hsand : piKronecker (frameW y.1 y.2.1) *
              (placeSingleSite (s₀, w₁)
                (Matrix.single ((eZW1 s₀).symm y) ((eZW1 s₀).symm y) (1 : ℂ)) *
                (piKronecker V_step * (J (s₀ :: rest).toFinset v * ρ *
                  (J (s₀ :: rest).toFinset v)ᴴ) * (piKronecker V_step)ᴴ) *
                (placeSingleSite (s₀, w₁)
                  (Matrix.single ((eZW1 s₀).symm y) ((eZW1 s₀).symm y) (1 : ℂ)))ᴴ) *
              (piKronecker (frameW y.1 y.2.1))ᴴ =
            ((B : ℂ)⁻¹ * star (B : ℂ)⁻¹) •
              (J rest.toFinset (Function.update v s₀ y) *
                (placeSingleSite s₀ (M y.2.2) * ρ * (placeSingleSite s₀ (M y.2.2))ᴴ) *
                (J rest.toFinset (Function.update v s₀ y))ᴴ) := by
          have hK := hkey y
          calc
            _ = (piKronecker (frameW y.1 y.2.1) *
                  placeSingleSite (s₀, w₁)
                    (Matrix.single ((eZW1 s₀).symm y) ((eZW1 s₀).symm y) (1 : ℂ)) *
                  piKronecker V_step * J (s₀ :: rest).toFinset v) * ρ *
                (piKronecker (frameW y.1 y.2.1) *
                  placeSingleSite (s₀, w₁)
                    (Matrix.single ((eZW1 s₀).symm y) ((eZW1 s₀).symm y) (1 : ℂ)) *
                  piKronecker V_step * J (s₀ :: rest).toFinset v)ᴴ := by
              simp only [conjTranspose_mul, Matrix.mul_assoc]
            _ = _ := by
              rw [hK, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
                smul_smul, mul_comm]
              simp only [conjTranspose_mul, Matrix.mul_assoc]
              rfl
        rw [hsand, map_smul, map_smul, hmap_r y.2.2])]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul, smul_smul]
    have hBne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
    have hcoef : (B : ℂ) * (B : ℂ) * ((B : ℂ)⁻¹ * star (B : ℂ)⁻¹) = 1 := by
      rw [star_inv₀, show star (B : ℂ) = (B : ℂ) from Complex.conj_natCast B]
      field_simp [hBne]
    rw [hcoef, one_smul]

end OutputEnvironment

/-- **Single-block compilation of uniform normal-form control (depth `0`) via within-site
Stinespring dilation and `B`-dimensional Bell teleportation.** Every `IsUniformNormalControl` tree
compiles into one depth-`0` `IsQCccBlock` on `Geometry.portRing N (2 * m + 1)` between `siteWire`
systems concentrated on wire `w₂ = 2`, using only non-port ancillas.

Source: arXiv:2103.13367, main text ("State transformations with QC and LOCC"). -/
theorem IsUniformNormalControl.exists_portRing_isQCccBlock_zero
    {N m d B : ℕ} [NeZero d] [NeZero B] (hm : 1 ≤ m)
    {Z : Fin N → Type} [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] [∀ s, Nonempty (Z s)]
    {R_m R_l : Fin N → ℕ} (hRm : ∀ s, 0 < R_m s) (hRl : ∀ s, 0 < R_l s)
    {order₀ : List (Fin N)}
    {Φ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
      Matrix (Config Z) (Config Z) ℂ}
    (h : IsUniformNormalControl N B Z R_m R_l order₀ Φ) :
    let W := 2 * m + 1
    let w₂ : Fin W := ⟨2, by omega⟩
    ∃ Φw : Matrix (Config (siteWire W w₂ (Qudits (Fin N) B)))
        (Config (siteWire W w₂ (Qudits (Fin N) B))) ℂ →ₗ[ℂ]
        Matrix (Config (siteWire W w₂ Z)) (Config (siteWire W w₂ Z)) ℂ,
      IsQCccBlock (Geometry.portRing N W) (nonPortWires N W) d 0 Φw ∧
      Φw ∘ₗ (reindexAlgEquiv ℂ ℂ (siteWireConfigEquiv W w₂ (Qudits (Fin N) B)).symm).toLinearMap =
        (reindexAlgEquiv ℂ ℂ (siteWireConfigEquiv W w₂ Z).symm).toLinearMap ∘ₗ Φ := by
  intro W w₂
  let w₁ : Fin W := ⟨1, by omega⟩
  have hw₁₂ : w₁ ≠ w₂ := by simp [w₁, w₂, Fin.ext_iff]
  have hw₁0 : w₁ ≠ 0 := by simp [w₁, Fin.ext_iff]
  have hw₂0 : w₂ ≠ 0 := by simp [w₂, Fin.ext_iff]
  let Xw := siteWire W w₂ (Qudits (Fin N) B); let Zw := siteWire W w₂ Z
  let E : Fin N × Fin W → Type := fun p ↦
    if p.2 = w₁ then Fin B × Fin B × Fin (R_m p.1)
    else if p.2 = w₂ then Z p.1 × Fin (R_l p.1) else PUnit
  let F := blockOutputAncilla B R_m R_l w₁ w₂
  let instFE : ∀ p, Fintype (E p) := fun p ↦ by dsimp only [E]; split_ifs <;> infer_instance
  let instDE : ∀ p, DecidableEq (E p) := fun p ↦ by dsimp only [E]; split_ifs <;> infer_instance
  let instFF : ∀ p, Fintype (F p) := instFintypeBlockOutputAncilla
  let instDF : ∀ p, DecidableEq (F p) := instDecidableEqBlockOutputAncilla
  let z₀ : ∀ i, Z i := fun i ↦ Classical.arbitrary (Z i)
  let r_m0 : ∀ i, Fin (R_m i) := fun i ↦ ⟨0, hRm i⟩
  let r_l0 : ∀ i, Fin (R_l i) := fun i ↦ ⟨0, hRl i⟩
  let v₀ : ∀ i, Fin B × Fin B × Fin (R_m i) := fun i ↦ (0, 0, r_m0 i)
  let e₀ : ∀ p, E p := fun p ↦
    if h1 : p.2 = w₁ then cast (by dsimp only [E]; rw [ite_eq_left h1]) (v₀ p.1)
    else if h2 : p.2 = w₂ then
      cast (by dsimp only [E]; rw [ite_eq_right h1, ite_eq_left h2]) (z₀ p.1, r_l0 p.1)
    else cast (by dsimp only [E]; rw [ite_eq_right h1, ite_eq_right h2]) PUnit.unit
  let eZW1 := blockOutputWire1Equiv (Z := Z) (B := B) (R_m := R_m) (R_l := R_l) hw₁₂
  let eZW2 := blockOutputWire2Equiv (Z := Z) (B := B) (R_m := R_m) (R_l := R_l) hw₁₂
  let eXE1 : ∀ i, Xw (i, w₁) × E (i, w₁) ≃ Fin B × Fin B × Fin (R_m i) := fun i ↦
    { toFun := fun q ↦ cast (by dsimp only [E]; simp only [↓reduceIte]) q.2
      invFun := fun y ↦ (cast (by unfold Xw siteWire; simp only [hw₁₂, ↓reduceIte]) PUnit.unit,
        cast (by dsimp only [E]; simp only [↓reduceIte]) y)
      left_inv := fun ⟨q1, q2⟩ ↦ Prod.ext
        (have : Subsingleton (Xw (i, w₁)) := by
          unfold Xw siteWire; rw [ite_eq_right hw₁₂]; infer_instance
        Subsingleton.elim _ _) (by simp [cast_cast])
      right_inv := fun _ ↦ by simp [cast_cast] }
  let eXE2 : ∀ i, Xw (i, w₂) × E (i, w₂) ≃ Fin B × (Z i × Fin (R_l i)) := fun i ↦
    Equiv.prodCongr
      (Equiv.cast (by unfold Xw siteWire; simp only [↓reduceIte]))
      (Equiv.cast (by dsimp only [E]; simp only [hw₁₂.symm, ↓reduceIte]))
  let eSiteIn (i : Fin N) :=
    twoWireSiteEquiv (T := fun p ↦ Xw p × E p) hw₁₂ i (eXE1 i) (eXE2 i) fun w h1 h2 ↦
      { default := (cast (by unfold Xw siteWire; rw [ite_eq_right h2]) PUnit.unit,
          cast (by dsimp only [E]; rw [ite_eq_right h1, ite_eq_right h2]) PUnit.unit)
        uniq := fun _ ↦ Prod.ext
          (have : Subsingleton (Xw (i, w)) := by
            unfold Xw siteWire; rw [ite_eq_right h2]; exact instSubsingletonPUnit
          Subsingleton.elim _ _)
          (have : Subsingleton (E (i, w)) := by
            dsimp only [E]; rw [ite_eq_right h1, ite_eq_right h2]
            exact instSubsingletonPUnit
          Subsingleton.elim _ _) }
  let eSiteOut (i : Fin N) :=
    twoWireSiteEquiv (T := fun p ↦ Zw p × F p) hw₁₂ i (eZW1 i) (eZW2 i) (uniqueBlockWire i)
  let J_tele := blockTeleportationMatrix (B := B) hw₁₂ z₀ r_m0 r_l0
  let eCoreIn (i : Fin N) : (Fin B × Fin B × Fin (R_m i)) × (Fin B × (Z i × Fin (R_l i))) ≃
      ((Fin B × Fin B) × Fin B) × (Fin (R_m i) × (Z i × Fin (R_l i))) :=
    { toFun := fun p ↦ (((p.1.1, p.1.2.1), p.2.1), (p.1.2.2, p.2.2))
      invFun := fun q ↦ ((q.1.1.1, q.1.1.2, q.2.1), (q.1.2, q.2.2))
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eCoreOut (i : Fin N) : (Fin B × Fin B × Fin (R_m i)) × (Z i × (Fin B × Fin (R_l i))) ≃
      ((Fin B × Fin B) × Fin B) × (Fin (R_m i) × (Z i × Fin (R_l i))) :=
    { toFun := fun p ↦ (((p.1.1, p.1.2.1), p.2.2.1), (p.1.2.2, (p.2.1, p.2.2.2)))
      invFun := fun q ↦ ((q.1.1.1, q.1.1.2, q.2.1), (q.2.2.1, (q.1.2, q.2.2.2)))
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let U_site : ∀ i, Matrix
      (RegionConfig (fun p ↦ Zw p × F p) ((Geometry.portRing N W).cell (Sum.inl i)))
      (RegionConfig (fun p ↦ Xw p × E p) ((Geometry.portRing N W).cell (Sum.inl i))) ℂ := fun i ↦
    ((if i ∈ order₀.toFinset then swapBell B else 1) ⊗ₖ
        (1 : Matrix (Fin (R_m i) × (Z i × Fin (R_l i))) _ ℂ)).submatrix
      ((eSiteOut i).trans (eCoreOut i)) ((eSiteIn i).trans (eCoreIn i))
  let u := Circuit.ofLayer (wholeSiteLayer fun i ↦ KrausFamily.single (U_site i))
  have hu_unitary : u.Forall KrausGate.ev KrausFamily.IsUnitary := by
    refine ⟨⟨fun ⟨b, hb⟩ ↦ ?_, fun s ↦ absurd (mem_biUnion_inlCells s.val) s.property⟩,
      fun _ ↦ trivial⟩
    rcases b with i | j
    · have hcore : ((if i ∈ order₀.toFinset then swapBell B else 1) ⊗ₖ
          (1 : Matrix (Fin (R_m i) × (Z i × Fin (R_l i))) _ ℂ)) ∈ unitaryGroup _ ℂ := by
        refine kronecker_mem_unitary ?_ (one_mem _)
        split_ifs; exacts [swapBell_mem_unitaryGroup B, one_mem _]
      let eo := (eSiteOut i).trans (eCoreOut i); let ei := (eSiteIn i).trans (eCoreIn i)
      exact ⟨⟨inferInstanceAs (Unique Unit)⟩, fun _ ↦
        ⟨by dsimp only [Layer.gateFamily, wholeSiteLayer, KrausGate.ev, KrausFamily.single, U_site]
            rw [conjTranspose_submatrix, submatrix_mul_equiv (e₂ := eo), ← star_eq_conjTranspose,
              mem_unitaryGroup_iff'.mp hcore, submatrix_one_equiv],
         by dsimp only [Layer.gateFamily, wholeSiteLayer, KrausGate.ev, KrausFamily.single, U_site]
            rw [conjTranspose_submatrix, submatrix_mul_equiv (e₂ := ei), ← star_eq_conjTranspose,
              mem_unitaryGroup_iff.mp hcore, submatrix_one_equiv]⟩⟩
    · exfalso; obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hb; cases hk
  have hprep_eq : ∀ ρ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ,
      u.map KrausGate.ev ((prepareCircuit (Geometry.portRing N W) e₀).map KrausGate.ev
        ((reindexAlgEquiv ℂ ℂ (siteWireConfigEquiv W w₂ (Qudits (Fin N) B)).symm) ρ)) =
      J_tele order₀.toFinset v₀ * ρ * (J_tele order₀.toFinset v₀)ᴴ := by
    intro ρ
    let Umat : Matrix (Config fun p ↦ Zw p × F p) (Config fun p ↦ Xw p × E p) ℂ :=
      Matrix.of fun y x ↦ ∏ i : Fin N, U_site i (fun v ↦ y v) (fun v ↦ x v)
    let embPrep := (siteWireConfigEquiv W w₂ (Qudits (Fin N) B)).symm.toEmbedding.trans
      (Function.Embedding.piCongrRight fun p ↦ Function.Embedding.sectL (Xw p) (e₀ p))
    rw [wholeSiteLayer_map_single_apply, map_block_preparation]
    have hmul : Umat * basisInclusion embPrep = J_tele order₀.toFinset v₀ := by
      ext q x
      rw [mul_basisInclusion_apply]
      dsimp only [Umat, J_tele, blockTeleportationMatrix, Matrix.of_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [U_site, submatrix_apply, Equiv.trans_apply, kroneckerMap_apply, Matrix.one_apply,
        eCoreOut, eCoreIn, eSiteOut, eSiteIn, twoWireSiteEquiv, Equiv.coe_fn_mk,
        blockTeleportationEntry]
      have hxe1 : eXE1 i ((siteWireConfigEquiv W w₂ (Qudits (Fin N) B)).symm x (i, w₁),
          e₀ (i, w₁)) = v₀ i := by simp [eXE1, e₀, cast_cast]
      have hxe2 : eXE2 i ((siteWireConfigEquiv W w₂ (Qudits (Fin N) B)).symm x (i, w₂),
          e₀ (i, w₂)) = (x i, (z₀ i, r_l0 i)) := Prod.ext
        (by simp [eXE2, siteWireConfigEquiv, cast_cast])
        (by simp [eXE2, e₀, hw₁₂.symm, cast_cast])
      have hemb1 : embPrep x (i, w₁) =
          ((siteWireConfigEquiv W w₂ (Qudits (Fin N) B)).symm x (i, w₁), e₀ (i, w₁)) := rfl
      have hemb2 : embPrep x (i, w₂) =
          ((siteWireConfigEquiv W w₂ (Qudits (Fin N) B)).symm x (i, w₂), e₀ (i, w₂)) := rfl
      rw [hemb1, hemb2, hxe1, hxe2]
      by_cases hi : i ∈ order₀.toFinset
      · rw [ite_eq_left hi, ite_eq_left hi]
        rw [swapBell_apply_zero]
        by_cases h1 : (eZW1 i (q (i, w₁))).1 = x i <;>
          by_cases h2 : (eZW1 i (q (i, w₁))).2.1 = (eZW2 i (q (i, w₂))).2.1 <;>
          by_cases h3 : (eZW1 i (q (i, w₁))).2.2 = r_m0 i <;>
          by_cases h4 : (eZW2 i (q (i, w₂))).1 = z₀ i <;>
          by_cases h5 : (eZW2 i (q (i, w₂))).2.2 = r_l0 i <;>
          dsimp only [eZW1, eZW2] at h1 h2 h3 h4 h5 ⊢ <;>
          simp [h1, h2, h3, h4, h5, v₀]
      · rw [ite_eq_right hi, ite_eq_right hi]
        simp only [Matrix.one_apply, Prod.ext_iff, v₀, eZW1, eZW2]
        exact idle_teleportation_entry _ _ _ _ _ _
    calc
      Umat * (basisInclusion embPrep * ρ * (basisInclusion embPrep)ᴴ) * Umatᴴ
        = (Umat * basisInclusion embPrep) * ρ * (Umat * basisInclusion embPrep)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hmul]
  obtain ⟨c, hc_locc, hc_map⟩ :=
    exists_sequential_teleportation_block hw₁₂ z₀ hRm hRl order₀ Φ h
  refine ⟨(Circuit.ofLayer (qcccTraceLayer (Geometry.portRing N W) Zw F)).map KrausGate.ev ∘ₗ
      c.map KrausGate.ev ∘ₗ u.map KrausGate.ev ∘ₗ
      (Circuit.ofLayer (qcccPrepareLayer (Geometry.portRing N W) e₀)).map KrausGate.ev,
    ⟨E, F, instFE, instDE, instFF, instDF, e₀, u, order₀.map (·, w₁), c,
      fun p hp ↦ by
        have hp0 : p.2 = 0 := by simpa [nonPortWires] using hp
        dsimp only [E, F, blockOutputAncilla]
        rw [ite_eq_right (hp0 ▸ hw₁0.symm), ite_eq_right (hp0 ▸ hw₂0.symm),
          ite_eq_right (hp0 ▸ hw₁0.symm), ite_eq_right (hp0 ▸ hw₂0.symm)]
        exact ⟨instSubsingletonPUnit, instSubsingletonPUnit⟩,
      Circuit.isDimBounded_ofLayer _
        (fun p hp ↦ by
          have hp0 : p.2 = 0 := by simpa [nonPortWires] using Finset.mem_compl.mp hp
          rw [Nat.card_prod, card_siteWire_ne _ (hp0 ▸ hw₂0.symm)]
          have hE1 : Nat.card (E p) = 1 := by
            dsimp only [E]; rw [ite_eq_right (hp0 ▸ hw₁0.symm), ite_eq_right (hp0 ▸ hw₂0.symm)]
            exact Nat.card_unique
          rw [hE1, mul_one]; exact ⟨Nat.one_pos, Nat.succ_le_of_lt (NeZero.pos d)⟩)
        (fun p hp ↦ by
          have hp0 : p.2 = 0 := by simpa [nonPortWires] using Finset.mem_compl.mp hp
          rw [Nat.card_prod, card_siteWire_ne _ (hp0 ▸ hw₂0.symm)]
          have hF1 : Nat.card (F p) = 1 := by
            dsimp only [F, blockOutputAncilla]
            rw [ite_eq_right (hp0 ▸ hw₁0.symm), ite_eq_right (hp0 ▸ hw₂0.symm)]
            exact Nat.card_unique
          rw [hF1, mul_one]; exact ⟨Nat.one_pos, Nat.succ_le_of_lt (NeZero.pos d)⟩),
      hu_unitary, Circuit.isUnbranched_ofLayer _,
      (Circuit.depth_ofLayer _).trans_le (depth_wholeSiteLayer _).le,
      hc_locc.nodup, hc_locc, rfl⟩,
    LinearMap.ext fun ρ ↦ ?_⟩
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  rw [show Circuit.ofLayer (qcccPrepareLayer (Geometry.portRing N W) e₀) =
        prepareCircuit (Geometry.portRing N W) e₀ from rfl,
    show Circuit.ofLayer (qcccTraceLayer (Geometry.portRing N W) Zw F) =
        traceCircuit (Geometry.portRing N W) Zw F from rfl,
    hprep_eq ρ, hc_map v₀ ρ]

end BlockCompile

end QuantumCircuit
