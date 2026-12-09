/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Compile.QCccAdaptiveTeleport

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

## Main results

* `QuantumCircuit.IsUniformNormalControl.exists_portRing_isQCccBlock_zero`

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text ("State transformations with QC and
  LOCC") and Supplement, Proposition 2, p. 8.
-/

open Matrix ManyBody Complex
open scoped BigOperators Kronecker

namespace QuantumCircuit
section BlockCompile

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

/-- Three-qudit unitary swapping the third register into the first and preparing a `B`-dimensional
maximally entangled pair on the second and third registers. -/
noncomputable def swapBell (B : ℕ) [NeZero B] :
    Matrix ((Fin B × Fin B) × Fin B) ((Fin B × Fin B) × Fin B) ℂ :=
  ((1 : Matrix (Fin B) (Fin B) ℂ) ⊗ₖ bellPrep B).submatrix
    (Equiv.prodAssoc (Fin B) (Fin B) (Fin B)) (Equiv.prodAssoc (Fin B) (Fin B) (Fin B)) *
    basisInclusion (Equiv.toEmbedding
      { toFun := fun p : (Fin B × Fin B) × Fin B ↦ ((p.2, p.1.2), p.1.1)
        invFun := fun p ↦ ((p.2, p.1.2), p.1.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })

/-- `swapBell B` is unitary. -/
theorem swapBell_mem_unitaryGroup (B : ℕ) [NeZero B] :
    swapBell B ∈ unitaryGroup ((Fin B × Fin B) × Fin B) ℂ :=
  Submonoid.mul_mem _
    (submatrix_equiv_mem_unitary.mpr
      (kronecker_mem_unitary (one_mem _) (bellPrep_mem_unitaryGroup B)))
    (mem_unitaryGroup_iff'.mpr (by rw [star_eq_conjTranspose]; exact basisInclusion_isIsometry _))

/-! ### Auxiliary data for the depth-zero compilation -/

/-- Output ancilla wire system: `Fin B × Fin B × Fin (R_m i)` on wire `w₁`, `Fin B × Fin (R_l i)`
on wire `w₂`, and `PUnit` on every other wire of site `i`. -/
private def ancOut {N W : ℕ} (B : ℕ) (R_m R_l : Fin N → ℕ) (w₁ w₂ : Fin W)
    (p : Fin N × Fin W) : Type :=
  if p.2 = w₁ then Fin B × Fin B × Fin (R_m p.1)
  else if p.2 = w₂ then Fin B × Fin (R_l p.1) else PUnit

private instance instFintypeAncOut {N W : ℕ} (B : ℕ) (R_m R_l : Fin N → ℕ) (w₁ w₂ : Fin W)
    (p : Fin N × Fin W) : Fintype (ancOut B R_m R_l w₁ w₂ p) := by
  unfold ancOut; split_ifs <;> infer_instance

private instance instDecidableEqAncOut {N W : ℕ} (B : ℕ) (R_m R_l : Fin N → ℕ) (w₁ w₂ : Fin W)
    (p : Fin N × Fin W) : DecidableEq (ancOut B R_m R_l w₁ w₂ p) := by
  unfold ancOut; split_ifs <;> infer_instance

/-- Coordinates of the output system on wire `w₁` of site `i`. -/
private def zwEquiv₁ {N W : ℕ} (B : ℕ) (Z : Fin N → Type) (R_m R_l : Fin N → ℕ) {w₁ w₂ : Fin W}
    (hw₁₂ : w₁ ≠ w₂) (i : Fin N) :
    siteWire W w₂ Z (i, w₁) × ancOut B R_m R_l w₁ w₂ (i, w₁) ≃ Fin B × Fin B × Fin (R_m i) :=
  { toFun := fun q ↦ cast (by dsimp only [ancOut]; simp only [↓reduceIte]) q.2
    invFun := fun y ↦ (cast (by unfold siteWire; simp only [hw₁₂, ↓reduceIte]) PUnit.unit,
      cast (by dsimp only [ancOut]; simp only [↓reduceIte]) y)
    left_inv := fun ⟨q1, q2⟩ ↦ Prod.ext
      (have : Subsingleton (siteWire W w₂ Z (i, w₁)) := by
        unfold siteWire; rw [ite_eq_right hw₁₂]; infer_instance
      Subsingleton.elim _ _) (by simp [cast_cast])
    right_inv := fun _ ↦ by simp [cast_cast] }

/-- Coordinates of the output system on wire `w₂` of site `i`. -/
private def zwEquiv₂ {N W : ℕ} (B : ℕ) (Z : Fin N → Type) (R_m R_l : Fin N → ℕ) {w₁ w₂ : Fin W}
    (hw₁₂ : w₁ ≠ w₂) (i : Fin N) :
    siteWire W w₂ Z (i, w₂) × ancOut B R_m R_l w₁ w₂ (i, w₂) ≃ Z i × (Fin B × Fin (R_l i)) :=
  Equiv.prodCongr
    (Equiv.cast (by unfold siteWire; simp only [↓reduceIte]))
    (Equiv.cast (by dsimp only [ancOut]; simp only [hw₁₂.symm, ↓reduceIte]))

/-- The point `0 : Fin (R i)` for a family of positive ranks `R`. -/
private def finZero {N : ℕ} {R : Fin N → ℕ} (hR : ∀ s, 0 < R s) (i : Fin N) : Fin (R i) :=
  ⟨0, hR i⟩

/-- A chosen point of each `Z i`. -/
private noncomputable def zPoint {N : ℕ} (Z : Fin N → Type) [∀ s, Nonempty (Z s)] (i : Fin N) :
    Z i :=
  Classical.arbitrary (Z i)

/-- Site-`i` factor of the teleportation isometry: Bell teleportation on the sites of `S`, and
the fixed state `v i` on the other sites. -/
private noncomputable def teleEntryAux {N : ℕ} (B : ℕ) (Z : Fin N → Type)
    [∀ s, DecidableEq (Z s)] [∀ s, Nonempty (Z s)] {R_m R_l : Fin N → ℕ}
    (hRm : ∀ s, 0 < R_m s) (hRl : ∀ s, 0 < R_l s) (S : Finset (Fin N))
    (v : ∀ i, Fin B × Fin B × Fin (R_m i)) (i : Fin N)
    (q1 : Fin B × Fin B × Fin (R_m i)) (q2 : Z i × (Fin B × Fin (R_l i))) (xi : Fin B) : ℂ :=
  if i ∈ S then
    if q1.1 = xi ∧ q1.2.1 = q2.2.1 ∧ q1.2.2 = finZero hRm i ∧ q2.1 = zPoint Z i ∧
      q2.2.2 = finZero hRl i
    then invSqrt B else 0
  else
    if q1 = v i ∧ q2.2.1 = xi ∧ q2.1 = zPoint Z i ∧ q2.2.2 = finZero hRl i then 1 else 0

/-- Teleportation isometry from the logical system into the output wire system. -/
private noncomputable def teleMatrix {N W : ℕ} (B : ℕ) (Z : Fin N → Type)
    [∀ s, DecidableEq (Z s)] [∀ s, Nonempty (Z s)] {R_m R_l : Fin N → ℕ}
    (hRm : ∀ s, 0 < R_m s) (hRl : ∀ s, 0 < R_l s) {w₁ w₂ : Fin W} (hw₁₂ : w₁ ≠ w₂)
    (S : Finset (Fin N)) (v : ∀ i, Fin B × Fin B × Fin (R_m i)) :
    Matrix (Config fun p ↦ siteWire W w₂ Z p × ancOut B R_m R_l w₁ w₂ p)
      (Config (Qudits (Fin N) B)) ℂ :=
  Matrix.of fun q x ↦ ∏ i : Fin N, teleEntryAux B Z hRm hRl S v i
    (zwEquiv₁ B Z R_m R_l hw₁₂ i (q (i, w₁))) (zwEquiv₂ B Z R_m R_l hw₁₂ i (q (i, w₂))) (x i)

/-- Stinespring-and-Bell-measurement unitary `Wc` on `(s₀, w₁)`, identity elsewhere. -/
private def stepUnitary {N W : ℕ} (B : ℕ) (Z : Fin N → Type) [∀ s, DecidableEq (Z s)]
    (R_m R_l : Fin N → ℕ) {w₁ w₂ : Fin W} (hw₁₂ : w₁ ≠ w₂) (s₀ : Fin N)
    (Wc : Matrix (Fin B × Fin B × Fin (R_m s₀)) (Fin B × Fin B × Fin (R_m s₀)) ℂ)
    (p : Fin N × Fin W) :
    Matrix (siteWire W w₂ Z p × ancOut B R_m R_l w₁ w₂ p)
      (siteWire W w₂ Z p × ancOut B R_m R_l w₁ w₂ p) ℂ :=
  if hp : p = (s₀, w₁) then
    Wc.submatrix ((Equiv.cast (by subst hp; rfl)).trans (zwEquiv₁ B Z R_m R_l hw₁₂ s₀))
      ((Equiv.cast (by subst hp; rfl)).trans (zwEquiv₁ B Z R_m R_l hw₁₂ s₀))
  else 1

/-- Reordering of the wire-`w₂` coordinates putting the teleported qudit first. -/
private def frameSwap {N : ℕ} (B : ℕ) (Z : Fin N → Type) (R_l : Fin N → ℕ) (s₀ : Fin N) :
    Z s₀ × (Fin B × Fin (R_l s₀)) ≃ Fin B × (Z s₀ × Fin (R_l s₀)) :=
  { toFun := fun p ↦ (p.2.1, (p.1, p.2.2)), invFun := fun q ↦ (q.2.1, (q.1, q.2.2))
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Inverse Pauli teleportation frame for outcome `(a, b)` on `(s₀, w₂)`, identity elsewhere. -/
private noncomputable def frameUnitary {N W : ℕ} (B : ℕ) [NeZero B] (Z : Fin N → Type)
    [∀ s, DecidableEq (Z s)] (R_m R_l : Fin N → ℕ) {w₁ w₂ : Fin W} (hw₁₂ : w₁ ≠ w₂)
    (s₀ : Fin N) (a b : Fin B) (p : Fin N × Fin W) :
    Matrix (siteWire W w₂ Z p × ancOut B R_m R_l w₁ w₂ p)
      (siteWire W w₂ Z p × ancOut B R_m R_l w₁ w₂ p) ℂ :=
  if hp : p = (s₀, w₂) then
    ((bellFrame B a b)ᴴ ⊗ₖ (1 : Matrix (Z s₀ × Fin (R_l s₀)) _ ℂ)).submatrix
      (((Equiv.cast (by subst hp; rfl)).trans (zwEquiv₂ B Z R_m R_l hw₁₂ s₀)).trans
        (frameSwap B Z R_l s₀))
      (((Equiv.cast (by subst hp; rfl)).trans (zwEquiv₂ B Z R_m R_l hw₁₂ s₀)).trans
        (frameSwap B Z R_l s₀))
  else 1

/- Local abbreviations, resolved at the use site against the names `B`, `Z`, `R_m`, `R_l`, `hRm`,
`hRl`, `w₁`, `w₂`, `hw₁₂`, `s₀` and `W_M_core` of the surrounding declaration. -/
set_option hygiene false in
local notation "Zw" => siteWire W w₂ Z
set_option hygiene false in
local notation "F" => ancOut B R_m R_l w₁ w₂
set_option hygiene false in
local notation "eZW1" => zwEquiv₁ B Z R_m R_l hw₁₂
set_option hygiene false in
local notation "eZW2" => zwEquiv₂ B Z R_m R_l hw₁₂
set_option hygiene false in
local notation "z₀" => zPoint Z
set_option hygiene false in
local notation "r_m0" => finZero hRm
set_option hygiene false in
local notation "r_l0" => finZero hRl
set_option hygiene false in
local notation "teleEntry" => teleEntryAux B Z hRm hRl
set_option hygiene false in
local notation "J_tele" => teleMatrix B Z hRm hRl hw₁₂
set_option hygiene false in
local notation "V_step" => stepUnitary B Z R_m R_l hw₁₂ s₀ W_M_core
set_option hygiene false in
local notation "frameW" => frameUnitary B Z R_m R_l hw₁₂ s₀

section PortRingAux

variable {N W : ℕ} [NeZero W] {B : ℕ} [NeZero B] {Z : Fin N → Type} [∀ s, Fintype (Z s)]
  [∀ s, DecidableEq (Z s)] [∀ s, Nonempty (Z s)] {R_m R_l : Fin N → ℕ}
  (hRm : ∀ s, 0 < R_m s) (hRl : ∀ s, 0 < R_l s) {w₁ w₂ : Fin W} (hw₁₂ : w₁ ≠ w₂)

/-- Some sequential site-LOCC circuit along `order` on wire `w₁`, after the teleportation
isometry `J_tele order.toFinset v` and a final trace, implements `Ψ` for every `v`. -/
private def TeleRealizes (order : List (Fin N))
    (Ψ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
      Matrix (Config Z) (Config Z) ℂ) : Prop :=
  ∃ c : Circuit (Geometry.portRing N W) KrausGate (fun p ↦ Zw p × F p) (fun p ↦ Zw p × F p),
    IsSequentialSiteLOCC (Geometry.portRing N W) (order.map fun i ↦ (i, w₁)) c ∧
    ∀ (v : ∀ i, Fin B × Fin B × Fin (R_m i))
      (ρ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ),
      (traceCircuit (Geometry.portRing N W) Zw F).map KrausGate.ev
        (c.map KrausGate.ev (J_tele order.toFinset v * ρ * (J_tele order.toFinset v)ᴴ)) =
      (reindexAlgEquiv ℂ ℂ (siteWireConfigEquiv W w₂ Z).symm) (Ψ ρ)

/-- Leaf case: the onsite leaf Stinespring unitaries on wire `w₂` realize an onsite leaf. -/
private theorem teleRealizes_nil (o : ∀ s, Fin (R_l s) → Matrix (Z s) (Fin B) ℂ)
    (ho : ∀ s, ∑ r, (o s r)ᴴ * o s r = 1) :
    TeleRealizes hRm hRl hw₁₂ []
      ((Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
        fun s ↦ ⟨Fin (R_l s), o s⟩)).map KrausGate.ev) := by
  unfold TeleRealizes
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
  simp only [List.toFinset_nil]
  rw [onsiteUnitaryLayer, Circuit.map_ofLayer_ofOnsite_single]
  let VJ : Matrix (Config fun p ↦ Zw p × F p) (Config (Qudits (Fin N) B)) ℂ :=
    Matrix.of fun q x ↦ ∏ i : Fin N,
      if eZW1 i (q (i, w₁)) = v i ∧ (eZW2 i (q (i, w₂))).2.1 = 0 then
        o i (eZW2 i (q (i, w₂))).2.2 (eZW2 i (q (i, w₂))).1 (x i) else 0
  have hVJ : piKronecker V_leaf * J_tele ∅ v = VJ := by
    ext q x; rw [Matrix.mul_apply]; dsimp only [VJ, Matrix.of_apply]
    let q0 : Config fun p ↦ Zw p × F p := fun ⟨i, w⟩ ↦
      if h1 : w = w₁ then cast (by subst h1; rfl) ((eZW1 i).symm (v i))
      else if h2 : w = w₂ then cast (by subst h2; rfl) ((eZW2 i).symm (z₀ i, (x i, r_l0 i)))
      else q (i, w)
    rw [Finset.sum_eq_single q0]
    · rw [piKronecker_apply]
      have hJ0 : J_tele ∅ v q0 x = 1 := by
        dsimp only [teleMatrix, Matrix.of_apply]
        exact Finset.prod_eq_one fun i _ ↦ by
          simp [teleEntryAux, q0, hw₁₂.symm, cast_eq]
      rw [hJ0, mul_one, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₁),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hw₁₂.symm, Finset.mem_univ w₂⟩)]
      have hrest : ∏ w ∈ (Finset.univ.erase w₁).erase w₂,
          V_leaf (i, w) (q (i, w)) (q0 (i, w)) = 1 := Finset.prod_eq_one fun w hw ↦ by
        have hne2 := (Finset.mem_erase.mp hw).1
        have hne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        simp [V_leaf, q0, hne1, hne2]
      rw [hrest, mul_one]
      have hw1_val : V_leaf (i, w₁) (q (i, w₁)) (q0 (i, w₁)) =
          if eZW1 i (q (i, w₁)) = v i then 1 else 0 := by
        simp only [V_leaf, hw₁₂, ↓reduceDIte, Matrix.one_apply, q0, cast_eq]
        exact if_congr ⟨fun h ↦ by rw [h, Equiv.apply_symm_apply],
          fun h ↦ (eZW1 i).injective (by rw [h, Equiv.apply_symm_apply])⟩ rfl rfl
      have hw2_val : V_leaf (i, w₂) (q (i, w₂)) (q0 (i, w₂)) =
          if (eZW2 i (q (i, w₂))).2.1 = 0 then
            o i (eZW2 i (q (i, w₂))).2.2 (eZW2 i (q (i, w₂))).1 (x i) else 0 := by
        simp only [V_leaf, ↓reduceDIte, submatrix_apply, Equiv.trans_apply, Equiv.cast_refl,
          Equiv.refl_apply, q0, hw₁₂.symm, cast_eq, Equiv.apply_symm_apply]
        exact hU_leaf_apply i _ _ _ _
      rw [hw1_val, hw2_val]
      by_cases h1 : eZW1 i (q (i, w₁)) = v i <;>
        by_cases h2 : (eZW2 i (q (i, w₂))).2.1 = 0 <;> simp [h1, h2]
    · intro q' _ hq'
      by_cases hJ : J_tele ∅ v q' x = 0
      · rw [hJ, mul_zero]
      · exfalso; apply hq'; funext ⟨i, w⟩
        have hsite : ∀ i, teleEntry ∅ v i (eZW1 i (q' (i, w₁))) (eZW2 i (q' (i, w₂))) (x i) ≠
            0 := fun i hi ↦ hJ (Finset.prod_eq_zero (Finset.mem_univ i) hi)
        by_cases h1 : w = w₁
        · subst w
          have hq1 : eZW1 i (q' (i, w₁)) = v i := by
            have := hsite i; simp only [teleEntryAux, Finset.notMem_empty, ↓reduceIte] at this
            split_ifs at this with h; exacts [h.1, (this rfl).elim]
          exact (eZW1 i).injective (by simp [q0, hq1, cast_eq])
        · by_cases h2 : w = w₂
          · subst w
            have hq2 : eZW2 i (q' (i, w₂)) = (z₀ i, (x i, r_l0 i)) := by
              have := hsite i; simp only [teleEntryAux, Finset.notMem_empty, ↓reduceIte] at this
              split_ifs at this with h
              · exact Prod.ext h.2.2.1 (Prod.ext h.2.1 h.2.2.2)
              · exact (this rfl).elim
            exact (eZW2 i).injective (by simp [q0, h1, hq2, cast_eq])
          · have : Subsingleton (Zw (i, w)) := by
              unfold siteWire; rw [ite_eq_right h2]
              exact inferInstanceAs (Subsingleton PUnit)
            have : Subsingleton (F (i, w)) := by
              dsimp only [ancOut]; rw [ite_eq_right h1, ite_eq_right h2]
              exact inferInstanceAs (Subsingleton PUnit)
            exact Subsingleton.elim _ _
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [show piKronecker V_leaf * (J_tele ∅ v * ρ * (J_tele ∅ v)ᴴ) * (piKronecker V_leaf)ᴴ =
        (piKronecker V_leaf * J_tele ∅ v) * ρ * (piKronecker V_leaf * J_tele ∅ v)ᴴ by
      simp only [conjTranspose_mul, Matrix.mul_assoc], hVJ]
  ext z z'
  rw [map_traceCircuit_apply, coe_reindexAlgEquiv, reindex_apply, submatrix_apply,
    Equiv.symm_symm, Circuit.map_ofLayer, KrausFamily.map_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, Layer.krausFamily,
    Layer.kraus_ofOnsite, piKronecker_apply, VJ, Matrix.of_apply]
  let eR : (∀ i : Fin N, Fin (R_l i)) ≃
      (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
        fun s ↦ (⟨Fin (R_l s), o s⟩ : KrausFamily (Fin B) (Z s))).Index :=
    { toFun := fun r ↦ (fun b ↦ absurd b.property (Finset.notMem_empty _), fun s ↦ r s.val)
      invFun := fun idx i ↦ idx.2 ⟨i, by simp [Layer.ofOnsite]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun idx ↦ Prod.ext (funext fun b ↦ absurd b.property (Finset.notMem_empty _))
        (funext fun ⟨i, _⟩ ↦ rfl) }
  refine Eq.trans ?_ (Fintype.sum_equiv eR (fun r ↦ ∑ x', (∑ x,
      (∏ i, o i (r i) (siteWireConfigEquiv W w₂ Z z i) (x i)) * ρ x x') *
      star (∏ i, o i (r i) (siteWireConfigEquiv W w₂ Z z' i) (x' i))) _ (fun _ ↦ rfl))
  let embedFFun (r : ∀ i : Fin N, Fin (R_l i)) (p : Fin N × Fin W) : F p :=
    if h1 : p.2 = w₁ then cast (by dsimp only [ancOut]; simp only [h1, ↓reduceIte]) (v p.1)
    else if h2 : p.2 = w₂ then
      cast (by dsimp only [ancOut]; rw [ite_eq_right h1, ite_eq_left h2]) ((0 : Fin B), r p.1)
    else cast (by dsimp only [ancOut]; rw [ite_eq_right h1, ite_eq_right h2]) PUnit.unit
  have hembedF1 : ∀ r i, embedFFun r (i, w₁) =
      cast (by dsimp only [ancOut]; simp only [↓reduceIte]) (v i) := fun r i ↦ by
    dsimp only [embedFFun]; simp only [↓reduceDIte]
  have hembedF2 : ∀ r i, embedFFun r (i, w₂) =
      cast (by dsimp only [ancOut]; rw [ite_eq_right hw₁₂.symm, ite_eq_left rfl])
        ((0 : Fin B), r i) := fun r i ↦ by
    dsimp only [embedFFun]; rw [dite_eq_right hw₁₂.symm, dite_eq_left rfl]
  let embedF : (∀ i : Fin N, Fin (R_l i)) ↪ Config F :=
    ⟨embedFFun, fun r r' h ↦ funext fun i ↦ by
      have hi := congrFun h (i, w₂); rw [hembedF2, hembedF2] at hi
      have hFeq : F (i, w₂) = (Fin B × Fin (R_l i)) := by
        dsimp only [ancOut]; rw [ite_eq_right hw₁₂.symm, ite_eq_left rfl]
      have hi' := congrArg (cast hFeq) hi
      simp only [cast_cast, cast_eq] at hi'
      exact (Prod.mk.inj hi').2⟩
  have hembedF_eq : ∀ r p, embedF r p = embedFFun r p := fun _ _ ↦ rfl
  rw [← Finset.sum_subset (s₁ := Finset.univ.map embedF) (Finset.subset_univ _)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    have hside : ∀ (w : Config Zw) (u : Config (Qudits (Fin N) B)),
        (∏ i : Fin N, if eZW1 i (w (i, w₁), embedF r (i, w₁)) = v i ∧
            (eZW2 i (w (i, w₂), embedF r (i, w₂))).2.1 = 0
          then o i (eZW2 i (w (i, w₂), embedF r (i, w₂))).2.2
            (eZW2 i (w (i, w₂), embedF r (i, w₂))).1 (u i) else 0) =
        ∏ i : Fin N, o i (r i) (siteWireConfigEquiv W w₂ Z w i) (u i) := fun w u ↦
      Finset.prod_congr rfl fun i _ ↦ by
        have h1 : eZW1 i (w (i, w₁), embedF r (i, w₁)) = v i := by
          rw [hembedF_eq]; simp [zwEquiv₁, hembedF1, cast_cast]
        have h2 : eZW2 i (w (i, w₂), embedF r (i, w₂)) =
            (siteWireConfigEquiv W w₂ Z w i, ((0 : Fin B), r i)) := Prod.ext
          (by simp [zwEquiv₂, siteWireConfigEquiv])
          (by rw [hembedF_eq]; simp [zwEquiv₂, hembedF2, cast_cast])
        simp [h1, h2]
    congr 1
    · exact Finset.sum_congr rfl fun x _ ↦ by rw [hside z x]
    · rw [hside z' x']
  · intro f _ hf
    refine Finset.sum_eq_zero fun x' _ ↦ ?_
    have hbad : ∃ i, ¬ (eZW1 i (z (i, w₁), f (i, w₁)) = v i ∧
        (eZW2 i (z (i, w₂), f (i, w₂))).2.1 = 0) := by
      by_contra hall; push Not at hall; apply hf
      refine Finset.mem_map.mpr ⟨fun i ↦ (eZW2 i (z (i, w₂), f (i, w₂))).2.2,
        Finset.mem_univ _, funext fun ⟨i, w⟩ ↦ ?_⟩
      rw [hembedF_eq]
      by_cases h1 : w = w₁
      · subst w; dsimp only [embedFFun]; simp only [↓reduceDIte]; have := (hall i).1
        simp only [zwEquiv₁, Equiv.coe_fn_mk] at this
        simp only [← this, cast_cast, cast_eq]
      · by_cases h2 : w = w₂
        · subst w; dsimp only [embedFFun]; rw [dite_eq_right h1, dite_eq_left rfl]
          have := (hall i).2
          have hpair : ((0 : Fin B), (eZW2 i (z (i, w₂), f (i, w₂))).2.2) =
              (eZW2 i (z (i, w₂), f (i, w₂))).2 := Prod.ext this.symm rfl
          rw [hpair]; simp [zwEquiv₂, cast_cast]
        · have : Subsingleton (F (i, w)) := by
            dsimp only [ancOut]; rw [ite_eq_right h1, ite_eq_right h2]
            exact inferInstanceAs (Subsingleton PUnit)
          exact Subsingleton.elim _ _
    obtain ⟨i₀, hi₀⟩ := hbad
    rw [Finset.sum_eq_zero fun x _ ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀), zero_mul], zero_mul]

omit [NeZero W] [NeZero B] [∀ s, Fintype (Z s)] in
/-- Entries of `J_tele S v * placeSingleSite s₀ A`, split at site `s₀`. -/
private theorem teleMatrix_mul_placeSingleSite_apply (S : Finset (Fin N))
    (v : ∀ i, Fin B × Fin B × Fin (R_m i)) (s₀ : Fin N) (A : Matrix (Fin B) (Fin B) ℂ)
    (q : Config fun p ↦ Zw p × F p) (x : Config (Qudits (Fin N) B)) :
    (J_tele S v * placeSingleSite (X := Qudits (Fin N) B) s₀ A) q x =
      (∏ i ∈ Finset.univ.erase s₀,
        teleEntry S v i (eZW1 i (q (i, w₁))) (eZW2 i (q (i, w₂))) (x i)) *
      (∑ x0 : Fin B,
        teleEntry S v s₀ (eZW1 s₀ (q (s₀, w₁))) (eZW2 s₀ (q (s₀, w₂))) x0 * A x0 (x s₀)) := by
  rw [Matrix.mul_apply, Fintype.sum_equiv (Equiv.piSplitAt s₀ (Qudits (Fin N) B)) _
    (fun pair ↦ J_tele S v q
        ((Equiv.piSplitAt s₀ (Qudits (Fin N) B)).symm pair) *
      placeSingleSite (X := Qudits (Fin N) B) s₀ A
        ((Equiv.piSplitAt s₀ (Qudits (Fin N) B)).symm pair) x)
    (fun j ↦ by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single (fun i : {j // j ≠ s₀} ↦ x i.val)]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x0 _ ↦ ?_
    have hupd : (Equiv.piSplitAt s₀ (Qudits (Fin N) B)).symm
        (x0, fun i : {j // j ≠ s₀} ↦ x i.val) = Function.update x s₀ x0 := by
      funext i; by_cases hi : i = s₀ <;> simp [hi]
    rw [hupd, placeSingleSite, piKronecker_apply,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀),
      Finset.prod_eq_one fun i hi ↦ by
        have hne := (Finset.mem_erase.mp hi).1
        rw [dite_eq_right hne, Function.update_of_ne hne, one_apply_eq],
      mul_one]
    dsimp only [teleMatrix, Matrix.of_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀)]
    simp only [↓reduceDIte, Function.update_self]
    have hprod : ∏ i ∈ Finset.univ.erase s₀,
        teleEntry S v i
          (eZW1 i (q (i, w₁))) (eZW2 i (q (i, w₂))) (Function.update x s₀ x0 i) =
      ∏ i ∈ Finset.univ.erase s₀,
        teleEntry S v i
          (eZW1 i (q (i, w₁))) (eZW2 i (q (i, w₂))) (x i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hprod]; ring
  · intro xrest _ hne; refine Finset.sum_eq_zero fun x0 _ ↦ ?_
    have hex : ∃ i : Fin N, i ≠ s₀ ∧
        (Equiv.piSplitAt s₀ (Qudits (Fin N) B)).symm (x0, xrest) i ≠ x i := by
      by_contra hall; push Not at hall; apply hne; funext ⟨i, hi⟩
      simpa [hi] using hall i hi
    obtain ⟨i, hi, hix⟩ := hex
    rw [placeSingleSite, piKronecker_apply,
      Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [dite_eq_right hi, one_apply_ne hix]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [NeZero W] in
/-- Entries of the sandwiched teleportation isometry after the step and frame unitaries. -/
private theorem sum_piKronecker_mul_teleMatrix (s₀ : Fin N) (rest : List (Fin N))
    (v : ∀ i, Fin B × Fin B × Fin (R_m i)) (a b : Fin B) (r : Fin (R_m s₀))
    (W_M_core : Matrix (Fin B × Fin B × Fin (R_m s₀)) (Fin B × Fin B × Fin (R_m s₀)) ℂ)
    (q : Config fun p ↦ Zw p × F p) (x : Config (Qudits (Fin N) B)) :
      ∑ q',
          piKronecker (fun p ↦ frameW a b p *
            (if hp : p = (s₀, w₁) then
              hp ▸ Matrix.single ((eZW1 s₀).symm (a, b, r)) ((eZW1 s₀).symm (a, b, r)) (1 : ℂ)
            else 1) * V_step p) q q' * J_tele (s₀ :: rest).toFinset v q' x =
          (∏ i ∈ Finset.univ.erase s₀,
            teleEntry rest.toFinset (Function.update v s₀ (a, b, r)) i
              (eZW1 i (q (i, w₁))) (eZW2 i (q (i, w₂))) (x i)) *
          ∑ q1 : Fin B × Fin B × Fin (R_m s₀), ∑ q2 : Z s₀ × (Fin B × Fin (R_l s₀)),
            (if eZW1 s₀ (q (s₀, w₁)) = (a, b, r) then W_M_core (a, b, r) q1 else 0) *
            (if (eZW2 s₀ (q (s₀, w₂))).1 = q2.1 ∧ (eZW2 s₀ (q (s₀, w₂))).2.2 = q2.2.2 then
              (bellFrame B a b)ᴴ (eZW2 s₀ (q (s₀, w₂))).2.1 q2.2.1 else 0) *
            teleEntry (s₀ :: rest).toFinset v s₀ q1 q2 (x s₀) := by
  let upd (q1 : Fin B × Fin B × Fin (R_m s₀)) (q2 : Z s₀ × (Fin B × Fin (R_l s₀))) :
      Config fun p ↦ Zw p × F p :=
    Function.update (Function.update q (s₀, w₁) ((eZW1 s₀).symm q1)) (s₀, w₂)
      ((eZW2 s₀).symm q2)
  have hne_pair : (s₀, w₁) ≠ (s₀, w₂) := fun h ↦ hw₁₂ (Prod.mk.inj h).2
  let embQ : (Fin B × Fin B × Fin (R_m s₀)) × (Z s₀ × (Fin B × Fin (R_l s₀))) ↪
      Config fun p ↦ Zw p × F p :=
    ⟨fun pair ↦ upd pair.1 pair.2, fun p₁ p₂ h ↦ Prod.ext
      ((eZW1 s₀).symm.injective (by
        have := congrFun h (s₀, w₁); simpa [upd, hne_pair] using this))
      ((eZW2 s₀).symm.injective (by
        have := congrFun h (s₀, w₂); simpa [upd] using this))⟩
  have hembQ : ∀ q1 q2, embQ (q1, q2) = upd q1 q2 := fun _ _ ↦ rfl
  rw [← Finset.sum_subset (s₁ := Finset.univ.map embQ) (Finset.subset_univ _)]
  · rw [Finset.sum_map, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q1 _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    rw [hembQ]
    rw [piKronecker_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (s₀, w₁)),
      ← Finset.mul_prod_erase _ _
        (Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ (s₀, w₂)⟩)]
    have hother_pk : ∏ p ∈ (Finset.univ.erase (s₀, w₁)).erase (s₀, w₂),
        (frameW a b p * (if hp : p = (s₀, w₁) then
          hp ▸ Matrix.single ((eZW1 s₀).symm (a, b, r)) ((eZW1 s₀).symm (a, b, r)) (1 : ℂ)
        else 1) * V_step p) (q p) (upd q1 q2 p) = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        have hp2 := (Finset.mem_erase.mp hp).1
        have hp1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        simp [frameUnitary, stepUnitary, upd, hp1, hp2]
    rw [hother_pk, mul_one]
    have hp1_val : (frameW a b (s₀, w₁) *
          Matrix.single ((eZW1 s₀).symm (a, b, r)) ((eZW1 s₀).symm (a, b, r)) (1 : ℂ) *
          V_step (s₀, w₁)) (q (s₀, w₁)) (upd q1 q2 (s₀, w₁)) =
        if eZW1 s₀ (q (s₀, w₁)) = (a, b, r) then W_M_core (a, b, r) q1 else 0 := by
      rw [show frameW a b (s₀, w₁) = 1 by simp [frameUnitary, hne_pair], Matrix.one_mul,
        Matrix.mul_apply, Finset.sum_eq_single ((eZW1 s₀).symm (a, b, r))]
      · simp only [Matrix.single_apply, and_true, stepUnitary, ↓reduceDIte, submatrix_apply,
          Equiv.trans_apply, Equiv.cast_refl, Equiv.refl_apply, upd]
        rw [Function.update_of_ne hne_pair, Function.update_self, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        by_cases hq1 : (eZW1 s₀).symm (a, b, r) = q (s₀, w₁)
        · rw [ite_eq_left hq1, ite_eq_left (by rw [← hq1, Equiv.apply_symm_apply]), one_mul]
        · rw [ite_eq_right hq1, ite_eq_right (fun h ↦ hq1 ((eZW1 s₀).injective
            (by rw [h, Equiv.apply_symm_apply]))), zero_mul]
      · intro z _ hz; simp [hz.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hp2_val : (frameW a b (s₀, w₂) *
          (if hp : (s₀, w₂) = (s₀, w₁) then
            hp ▸ Matrix.single ((eZW1 s₀).symm (a, b, r)) ((eZW1 s₀).symm (a, b, r)) (1 : ℂ)
          else 1) * V_step (s₀, w₂)) (q (s₀, w₂)) (upd q1 q2 (s₀, w₂)) =
        if (eZW2 s₀ (q (s₀, w₂))).1 = q2.1 ∧ (eZW2 s₀ (q (s₀, w₂))).2.2 = q2.2.2 then
          (bellFrame B a b)ᴴ (eZW2 s₀ (q (s₀, w₂))).2.1 q2.2.1 else 0 := by
      rw [dite_eq_right hne_pair.symm,
        show V_step (s₀, w₂) = 1 by simp [stepUnitary, hne_pair.symm], Matrix.mul_one,
        Matrix.mul_one]
      simp only [frameUnitary, ↓reduceDIte, submatrix_apply, Equiv.trans_apply, Equiv.cast_refl,
        Equiv.refl_apply, frameSwap, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply,
        Prod.mk.injEq, upd, Function.update_self, Equiv.apply_symm_apply]
      by_cases h1 : (eZW2 s₀ (q (s₀, w₂))).1 = q2.1 ∧
          (eZW2 s₀ (q (s₀, w₂))).2.2 = q2.2.2 <;> simp [h1]
    simp only [↓reduceDIte] at hp1_val ⊢
    rw [hp1_val, hp2_val]; dsimp only [teleMatrix, Matrix.of_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀)]
    have hupd_s₀ : teleEntry (s₀ :: rest).toFinset v s₀
        (eZW1 s₀ (upd q1 q2 (s₀, w₁))) (eZW2 s₀ (upd q1 q2 (s₀, w₂))) (x s₀) =
        teleEntry (s₀ :: rest).toFinset v s₀ q1 q2 (x s₀) := by simp [upd, hne_pair]
    have hupd_rest : ∏ i ∈ Finset.univ.erase s₀,
        teleEntry (s₀ :: rest).toFinset v i
          (eZW1 i (upd q1 q2 (i, w₁))) (eZW2 i (upd q1 q2 (i, w₂))) (x i) =
        ∏ i ∈ Finset.univ.erase s₀,
          teleEntry rest.toFinset (Function.update v s₀ (a, b, r)) i
            (eZW1 i (q (i, w₁))) (eZW2 i (q (i, w₂))) (x i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hne := (Finset.mem_erase.mp hi).1
        have hp1 : (i, w₁) ≠ (s₀, w₁) := fun h ↦ hne (Prod.mk.inj h).1
        have hp2 : (i, w₁) ≠ (s₀, w₂) := fun h ↦ hne (Prod.mk.inj h).1
        have hp3 : (i, w₂) ≠ (s₀, w₁) := fun h ↦ hne (Prod.mk.inj h).1
        have hp4 : (i, w₂) ≠ (s₀, w₂) := fun h ↦ hne (Prod.mk.inj h).1
        simp [teleEntryAux, upd, hp1, hp2, hp3, hp4, hne]
    rw [hupd_s₀, hupd_rest]; ring
  · intro q' _ hq'
    have hex : ∃ p, p ≠ (s₀, w₁) ∧ p ≠ (s₀, w₂) ∧ q p ≠ q' p := by
      by_contra hall; push Not at hall; apply hq'
      refine Finset.mem_map.mpr ⟨(eZW1 s₀ (q' (s₀, w₁)), eZW2 s₀ (q' (s₀, w₂))),
        Finset.mem_univ _, funext fun p ↦ ?_⟩
      rw [hembQ]
      by_cases h2 : p = (s₀, w₂)
      · subst h2; simp [upd]
      · by_cases h1 : p = (s₀, w₁)
        · subst h1; simp [upd, hne_pair]
        · simp [upd, h1, h2, hall p h1 h2]
    obtain ⟨p, hp1, hp2, hpq⟩ := hex
    rw [piKronecker_apply, Finset.prod_eq_zero (Finset.mem_univ p), zero_mul]
    simp [frameUnitary, stepUnitary, hp1, hp2, hpq]

/-- Site-`s₀` teleportation identity behind one measurement step. -/
private theorem sum_teleEntry_step (s₀ : Fin N) (rest : List (Fin N)) (hs₀ : s₀ ∉ rest)
    (v : ∀ i, Fin B × Fin B × Fin (R_m i)) (a b : Fin B) (r : Fin (R_m s₀))
    (M : Fin (R_m s₀) → Matrix (Fin B) (Fin B) ℂ)
    (W_M_core : Matrix (Fin B × Fin B × Fin (R_m s₀)) (Fin B × Fin B × Fin (R_m s₀)) ℂ)
    (hW_M_apply : ∀ a b r x k, W_M_core (a, b, r) (x, k, r_m0 s₀) =
      ∑ y : Fin B, bellMeas B (a, b) (y, k) * M r y x)
    (y1 : Fin B × Fin B × Fin (R_m s₀)) (y2 : Z s₀ × (Fin B × Fin (R_l s₀))) (xs : Fin B) :
    ∑ q1, ∑ q2, (if y1 = (a, b, r) then W_M_core (a, b, r) q1 else 0) *
        (if y2.1 = q2.1 ∧ y2.2.2 = q2.2.2 then (bellFrame B a b)ᴴ y2.2.1 q2.2.1 else 0) *
        teleEntry (s₀ :: rest).toFinset v s₀ q1 q2 xs =
      (B : ℂ)⁻¹ * ∑ x0, teleEntry rest.toFinset (Function.update v s₀ (a, b, r)) s₀ y1 y2 x0 *
        M r x0 xs := by
  have hs₀_in : s₀ ∈ (s₀ :: rest).toFinset := by simp
  have hs₀_out : s₀ ∉ rest.toFinset := by simpa using hs₀
  by_cases hq1 : y1 = (a, b, r)
  · by_cases hq2 : y2.1 = z₀ s₀ ∧ y2.2.2 = r_l0 s₀
    · simp only [hq1, ↓reduceIte, teleEntryAux, hs₀_in, hs₀_out, Function.update_self,
        hq2.1, hq2.2, true_and, and_true]
      rw [Finset.sum_eq_single y2.2.1 (fun x0 _ hx0 ↦ by
        simp [Ne.symm hx0]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, one_mul]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single xs]
      · rw [Fintype.sum_prod_type]
        simp only [true_and]
        calc
          ∑ k : Fin B, ∑ rm : Fin (R_m s₀), ∑ q2 : Z s₀ × (Fin B × Fin (R_l s₀)),
              W_M_core (a, b, r) (xs, k, rm) *
              (if z₀ s₀ = q2.1 ∧ r_l0 s₀ = q2.2.2 then
                (bellFrame B a b)ᴴ y2.2.1 q2.2.1 else 0) *
              (if k = q2.2.1 ∧ rm = r_m0 s₀ ∧ q2.1 = z₀ s₀ ∧ q2.2.2 = r_l0 s₀ then
                invSqrt B else 0)
            = ∑ k : Fin B, W_M_core (a, b, r) (xs, k, r_m0 s₀) *
                (bellFrame B a b)ᴴ y2.2.1 k * invSqrt B := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_eq_single (r_m0 s₀) (fun rm _ hrm ↦
                Finset.sum_eq_zero fun _ _ ↦ by simp [hrm])
                (fun h ↦ absurd (Finset.mem_univ _) h)]
              rw [Finset.sum_eq_single (z₀ s₀, (k, r_l0 s₀))]
              · simp
              · rintro ⟨z', k', rl'⟩ _ hne
                have hne' : ¬ (k = k' ∧ True ∧ z' = z₀ s₀ ∧ rl' = r_l0 s₀) :=
                  fun ⟨h1, _, h2, h3⟩ ↦ hne (Prod.ext h2 (Prod.ext h1.symm h3))
                simp only [hne', ↓reduceIte, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = ∑ k : Fin B, ∑ y : Fin B,
                (bellFrame B a b)ᴴ y2.2.1 k *
                (bellMeas B (a, b) (y, k) * invSqrt B) * M r y xs := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hW_M_apply, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ ↦ by ring
          _ = (B : ℂ)⁻¹ * ∑ y : Fin B,
                ((bellFrame B a b)ᴴ * bellFrame B a b)
                  y2.2.1 y * M r y xs := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              simp_rw [bell_teleport_entry]
              rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (B : ℂ)⁻¹ * M r y2.2.1 xs := by
              rw [show (bellFrame B a b)ᴴ * bellFrame B a b = 1 by
                rw [← star_eq_conjTranspose]
                exact mem_unitaryGroup_iff'.mp (bellFrame_mem_unitaryGroup B a b)]
              simp [Matrix.one_apply]
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hL0 : ∀ q1 q2, (if y2.1 = q2.1 ∧
            y2.2.2 = q2.2.2 then
            (bellFrame B a b)ᴴ y2.2.1 q2.2.1 else 0) *
          teleEntry (s₀ :: rest).toFinset v s₀ q1 q2 xs = 0 := fun q1 q2 ↦ by
        dsimp only [teleEntryAux]; rw [ite_eq_left hs₀_in]
        by_cases h1 : y2.1 = q2.1 ∧ y2.2.2 = q2.2.2
        · have hbad : ¬ (q1.1 = xs ∧ q1.2.1 = q2.2.1 ∧ q1.2.2 = r_m0 s₀ ∧
              q2.1 = z₀ s₀ ∧ q2.2.2 = r_l0 s₀) := fun h ↦
            hq2 ⟨h1.1.trans h.2.2.2.1, h1.2.trans h.2.2.2.2⟩
          simp only [hbad, ↓reduceIte, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      rw [Finset.sum_eq_zero fun q1 _ ↦ Finset.sum_eq_zero fun q2 _ ↦ by
        rw [mul_assoc, hL0, mul_zero]]
      rw [Finset.sum_eq_zero fun x0 _ ↦ by
        dsimp only [teleEntryAux]; rw [ite_eq_right hs₀_out,
          ite_eq_right fun h ↦ hq2 ⟨h.2.2.1, h.2.2.2⟩, zero_mul], mul_zero]
  · simp [hq1, teleEntryAux, hs₀_out]

/-- Measurement step: a Stinespring unitary, a Bell measurement on wire `w₁` and the inverse
Pauli frame on wire `w₂` realize one internal branching node. -/
private theorem teleRealizes_cons (s₀ : Fin N) (rest : List (Fin N)) (hs₀ : s₀ ∉ rest)
    (hrest : rest.Nodup) (M : Fin (R_m s₀) → Matrix (Fin B) (Fin B) ℂ)
    (hM : ∑ r, (M r)ᴴ * M r = 1)
    (Ψ : Fin (R_m s₀) →
      Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
        Matrix (Config Z) (Config Z) ℂ)
    (ih : ∀ r, TeleRealizes hRm hRl hw₁₂ rest (Ψ r)) :
    TeleRealizes hRm hRl hw₁₂ (s₀ :: rest)
      (∑ r, Ψ r ∘ₗ singleKrausMap (placeSingleSite s₀ (M r))) := by
  unfold TeleRealizes at ih ⊢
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
      · simp [hV_M_apply y x r, finZero]
      · intro r' _ hr'; simp [hr'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'; refine Finset.sum_eq_zero fun r' _ ↦ by simp [hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hV_step : ∀ p, V_step p ∈ unitaryGroup (Zw p × F p) ℂ := fun p ↦ by
    dsimp only [stepUnitary]; split_ifs
    · exact submatrix_equiv_mem_unitary.mpr hW_M_core
    · exact one_mem _
  have hframeW (a b : Fin B) : ∀ p, frameW a b p ∈ unitaryGroup (Zw p × F p) ℂ := fun p ↦ by
    dsimp only [frameUnitary]; split_ifs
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
  have hkey : ∀ (y : Fin B × Fin B × Fin (R_m s₀)),
      piKronecker (frameW y.1 y.2.1) *
        placeSingleSite (s₀, w₁)
          (Matrix.single ((eZW1 s₀).symm y) ((eZW1 s₀).symm y) (1 : ℂ)) *
        piKronecker V_step * J_tele (s₀ :: rest).toFinset v =
      (B : ℂ)⁻¹ • (J_tele rest.toFinset (Function.update v s₀ y) *
        placeSingleSite s₀ (M y.2.2)) := fun ⟨a, b, r⟩ ↦ by
    ext q x; rw [Matrix.smul_apply, smul_eq_mul]
    have hcomp : piKronecker (frameW a b) *
          placeSingleSite (s₀, w₁)
            (Matrix.single ((eZW1 s₀).symm (a, b, r)) ((eZW1 s₀).symm (a, b, r)) (1 : ℂ)) *
          piKronecker V_step =
        piKronecker fun p ↦ frameW a b p *
          (if hp : p = (s₀, w₁) then
            hp ▸ Matrix.single ((eZW1 s₀).symm (a, b, r)) ((eZW1 s₀).symm (a, b, r)) (1 : ℂ)
          else 1) * V_step p := by
      rw [placeSingleSite, piKronecker_mul, piKronecker_mul]
    rw [hcomp, Matrix.mul_apply, teleMatrix_mul_placeSingleSite_apply,
      sum_piKronecker_mul_teleMatrix hRm hRl hw₁₂ s₀ rest v a b r W_M_core q x, ← mul_assoc,
      mul_comm (B : ℂ)⁻¹, mul_assoc]
    congr 1
    exact sum_teleEntry_step hRm hRl s₀ rest hs₀ v a b r M W_M_core hW_M_apply _ _ _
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
          (piKronecker V_step * (J_tele (s₀ :: rest).toFinset v * ρ *
            (J_tele (s₀ :: rest).toFinset v)ᴴ) * (piKronecker V_step)ᴴ) *
          ((singleSiteMeasureLayer (Y := fun p ↦ Zw p × F p) (Geometry.portRing N W)
            (s₀, w₁)).kraus KrausGate.ev idx)ᴴ)
      simp only [LinearMap.comp_apply, onsiteUnitaryLayer,
        Circuit.map_ofLayer_ofOnsite_single] at hbranch
      rw [hbranch, singleSiteMeasureLayer_kraus,
        show eMeas idx = (eZW1 s₀).symm y from ((eZW1 s₀).symm_apply_apply _).symm]
      have hsand : piKronecker (frameW y.1 y.2.1) *
            (placeSingleSite (s₀, w₁)
              (Matrix.single ((eZW1 s₀).symm y) ((eZW1 s₀).symm y) (1 : ℂ)) *
              (piKronecker V_step * (J_tele (s₀ :: rest).toFinset v * ρ *
                (J_tele (s₀ :: rest).toFinset v)ᴴ) * (piKronecker V_step)ᴴ) *
              (placeSingleSite (s₀, w₁)
                (Matrix.single ((eZW1 s₀).symm y) ((eZW1 s₀).symm y) (1 : ℂ)))ᴴ) *
            (piKronecker (frameW y.1 y.2.1))ᴴ =
          ((B : ℂ)⁻¹ * star (B : ℂ)⁻¹) •
            (J_tele rest.toFinset (Function.update v s₀ y) *
              (placeSingleSite s₀ (M y.2.2) * ρ * (placeSingleSite s₀ (M y.2.2))ᴴ) *
              (J_tele rest.toFinset (Function.update v s₀ y))ᴴ) := by
        have hK := hkey y
        calc
          _ = (piKronecker (frameW y.1 y.2.1) *
                placeSingleSite (s₀, w₁)
                  (Matrix.single ((eZW1 s₀).symm y) ((eZW1 s₀).symm y) (1 : ℂ)) *
                piKronecker V_step * J_tele (s₀ :: rest).toFinset v) * ρ *
              (piKronecker (frameW y.1 y.2.1) *
                placeSingleSite (s₀, w₁)
                  (Matrix.single ((eZW1 s₀).symm y) ((eZW1 s₀).symm y) (1 : ℂ)) *
                piKronecker V_step * J_tele (s₀ :: rest).toFinset v)ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = _ := by
            rw [hK, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
              smul_smul, mul_comm]
            simp only [conjTranspose_mul, Matrix.mul_assoc]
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

/-- Every uniform normal-form control tree is realized after the teleportation isometry. -/
private theorem teleRealizes_of_isUniformNormalControl {order : List (Fin N)}
    {Ψ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
      Matrix (Config Z) (Config Z) ℂ}
    (h : IsUniformNormalControl N B Z R_m R_l order Ψ) : TeleRealizes hRm hRl hw₁₂ order Ψ := by
  induction h with
  | nil o ho => exact teleRealizes_nil hRm hRl hw₁₂ o ho
  | cons s₀ rest hs₀ hrest M hM Ψ _ ih =>
    exact teleRealizes_cons hRm hRl hw₁₂ s₀ rest hs₀ hrest M hM Ψ ih

end PortRingAux

/-- Entry of the whole-site unitary of the depth-zero layer against the prepared input. -/
private theorem ite_swapBell_mul_ite_apply {B : ℕ} [NeZero B] {Y : Type} [DecidableEq Y]
    {Rm Rl : ℕ} (P : Prop) [Decidable P] (a : Fin B × Fin B × Fin Rm) (b : Y × (Fin B × Fin Rl))
    (xi : Fin B) (z : Y) (rm : Fin Rm) (rl : Fin Rl) :
    (if P then swapBell B else 1) ((a.1, a.2.1), b.2.1) ((0, 0), xi) *
        (if (a.2.2, (b.1, b.2.2)) = (rm, (z, rl)) then 1 else 0) =
      if P then
        (if a.1 = xi ∧ a.2.1 = b.2.1 ∧ a.2.2 = rm ∧ b.1 = z ∧ b.2.2 = rl then invSqrt B else 0)
      else (if a = (0, 0, rm) ∧ b.2.1 = xi ∧ b.1 = z ∧ b.2.2 = rl then 1 else 0) := by
  by_cases hi : P
  · rw [ite_eq_left hi, ite_eq_left hi]
    have hsb : swapBell B ((a.1, a.2.1), b.2.1) ((0, 0), xi) =
        if a.1 = xi ∧ a.2.1 = b.2.1 then invSqrt B else 0 := by
      unfold swapBell; rw [mul_basisInclusion_apply]
      simp only [submatrix_apply, Equiv.prodAssoc_apply, kroneckerMap_apply, Matrix.one_apply,
        bellPrep_apply_zero, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
      by_cases h1 : a.1 = xi <;> by_cases h2 : a.2.1 = b.2.1 <;> simp [h1, h2]
    rw [hsb]
    by_cases h1 : a.1 = xi <;> by_cases h2 : a.2.1 = b.2.1 <;> by_cases h3 : a.2.2 = rm <;>
      by_cases h4 : b.1 = z <;> by_cases h5 : b.2.2 = rl <;> simp [h1, h2, h3, h4, h5]
  · rw [ite_eq_right hi, ite_eq_right hi]
    by_cases h1 : a = (0, 0, rm)
    · by_cases h2 : b.2.1 = xi <;> by_cases h3 : b.1 = z <;> by_cases h4 : b.2.2 = rl <;>
        simp [h1, h2, h3, h4, Matrix.one_apply]
    · have hne : ¬ (((a.1, a.2.1), b.2.1) = ((0, 0), xi) ∧
          (a.2.2, (b.1, b.2.2)) = (rm, (z, rl))) := fun ⟨ha, hb⟩ ↦
        h1 (Prod.ext (Prod.mk.inj (Prod.mk.inj ha).1).1
          (Prod.ext (Prod.mk.inj (Prod.mk.inj ha).1).2 (Prod.mk.inj hb).1))
      rw [ite_eq_right (not_and_of_not_left _ h1)]
      by_cases ha : ((a.1, a.2.1), b.2.1) = ((0, 0), xi)
      · have hb : (a.2.2, (b.1, b.2.2)) ≠ (rm, (z, rl)) := fun hb ↦ hne ⟨ha, hb⟩
        simp [ha, hb, Matrix.one_apply]
      · simp [ha]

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
  let Xw := siteWire W w₂ (Qudits (Fin N) B)
  let E : Fin N × Fin W → Type := fun p ↦
    if p.2 = w₁ then Fin B × Fin B × Fin (R_m p.1)
    else if p.2 = w₂ then Z p.1 × Fin (R_l p.1) else PUnit
  let instFE : ∀ p, Fintype (E p) := fun p ↦ by dsimp only [E]; split_ifs <;> infer_instance
  let instDE : ∀ p, DecidableEq (E p) := fun p ↦ by dsimp only [E]; split_ifs <;> infer_instance
  let v₀ : ∀ i, Fin B × Fin B × Fin (R_m i) := fun i ↦ (0, 0, r_m0 i)
  let e₀ : ∀ p, E p := fun p ↦
    if h1 : p.2 = w₁ then cast (by dsimp only [E]; rw [ite_eq_left h1]) (v₀ p.1)
    else if h2 : p.2 = w₂ then
      cast (by dsimp only [E]; rw [ite_eq_right h1, ite_eq_left h2]) (z₀ p.1, r_l0 p.1)
    else cast (by dsimp only [E]; rw [ite_eq_right h1, ite_eq_right h2]) PUnit.unit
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
            unfold Xw siteWire; rw [ite_eq_right h2]; exact inferInstanceAs (Subsingleton PUnit)
          Subsingleton.elim _ _)
          (have : Subsingleton (E (i, w)) := by
            dsimp only [E]; rw [ite_eq_right h1, ite_eq_right h2]
            exact inferInstanceAs (Subsingleton PUnit)
          Subsingleton.elim _ _) }
  let eSiteOut (i : Fin N) :=
    twoWireSiteEquiv (T := fun p ↦ Zw p × F p) hw₁₂ i (eZW1 i) (eZW2 i) fun w h1 h2 ↦
      { default := (cast (by unfold siteWire; rw [ite_eq_right h2]) PUnit.unit,
          cast (by dsimp only [ancOut]; rw [ite_eq_right h1, ite_eq_right h2]) PUnit.unit)
        uniq := fun _ ↦ Prod.ext
          (have : Subsingleton (Zw (i, w)) := by
            unfold siteWire; rw [ite_eq_right h2]; exact inferInstanceAs (Subsingleton PUnit)
          Subsingleton.elim _ _)
          (have : Subsingleton (F (i, w)) := by
            dsimp only [ancOut]; rw [ite_eq_right h1, ite_eq_right h2]
            exact inferInstanceAs (Subsingleton PUnit)
          Subsingleton.elim _ _) }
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
  let u : Circuit (Geometry.portRing N W) KrausGate (fun p ↦ Xw p × E p) (fun p ↦ Zw p × F p) :=
    Circuit.ofLayer (wholeSiteLayer fun i ↦ KrausFamily.single (U_site i))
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
    have hpe : (prepareCircuit (Geometry.portRing N W) e₀).map KrausGate.ev
          ((reindexAlgEquiv ℂ ℂ (siteWireConfigEquiv W w₂ (Qudits (Fin N) B)).symm) ρ) =
        basisInclusion embPrep * ρ * (basisInclusion embPrep)ᴴ := by
      rw [reindexAlgEquiv_eq_basisInclusion_mul, prepareCircuit]
      change (encodeCircuit (Geometry.portRing N W)
        fun p ↦ Function.Embedding.sectL (Xw p) (e₀ p)).map KrausGate.ev _ = _
      rw [map_encodeCircuit]
      have hb : basisInclusion (Function.Embedding.piCongrRight
          fun p ↦ Function.Embedding.sectL (Xw p) (e₀ p)) *
          basisInclusion (siteWireConfigEquiv W w₂ (Qudits (Fin N) B)).symm.toEmbedding =
          basisInclusion embPrep := basisInclusion_mul_basisInclusion _ _
      calc
        _ = (basisInclusion (Function.Embedding.piCongrRight
                fun p ↦ Function.Embedding.sectL (Xw p) (e₀ p)) *
              basisInclusion (siteWireConfigEquiv W w₂ (Qudits (Fin N) B)).symm.toEmbedding) * ρ *
            (basisInclusion (Function.Embedding.piCongrRight
                fun p ↦ Function.Embedding.sectL (Xw p) (e₀ p)) *
              basisInclusion (siteWireConfigEquiv W w₂ (Qudits (Fin N) B)).symm.toEmbedding)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hb]
    rw [wholeSiteLayer_map_single_apply, hpe]
    have hmul : Umat * basisInclusion embPrep = J_tele order₀.toFinset v₀ := by
      ext q x; rw [mul_basisInclusion_apply]; dsimp only [Umat, teleMatrix, Matrix.of_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [U_site, submatrix_apply, Equiv.trans_apply, kroneckerMap_apply, Matrix.one_apply,
        eCoreOut, eCoreIn, eSiteOut, eSiteIn, twoWireSiteEquiv, Equiv.coe_fn_mk, teleEntryAux]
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
      exact ite_swapBell_mul_ite_apply _ _ _ _ _ _ _
    calc
      Umat * (basisInclusion embPrep * ρ * (basisInclusion embPrep)ᴴ) * Umatᴴ
        = (Umat * basisInclusion embPrep) * ρ * (Umat * basisInclusion embPrep)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hmul]
  obtain ⟨c, hc_locc, hc_map⟩ := teleRealizes_of_isUniformNormalControl hRm hRl hw₁₂ h
  refine ⟨(Circuit.ofLayer (qcccTraceLayer (Geometry.portRing N W) Zw F)).map KrausGate.ev ∘ₗ
      c.map KrausGate.ev ∘ₗ u.map KrausGate.ev ∘ₗ
      (Circuit.ofLayer (qcccPrepareLayer (Geometry.portRing N W) e₀)).map KrausGate.ev,
    ⟨E, F, instFE, instDE, fun _ ↦ inferInstance, fun _ ↦ inferInstance, e₀, u,
      order₀.map (·, w₁), c,
      fun p hp ↦ by
        have hp0 : p.2 = 0 := by simpa [nonPortWires] using hp
        dsimp only [E, ancOut]
        rw [ite_eq_right (hp0 ▸ hw₁0.symm), ite_eq_right (hp0 ▸ hw₂0.symm),
          ite_eq_right (hp0 ▸ hw₁0.symm), ite_eq_right (hp0 ▸ hw₂0.symm)]
        exact ⟨inferInstanceAs (Subsingleton PUnit), inferInstanceAs (Subsingleton PUnit)⟩,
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
            dsimp only [ancOut]; rw [ite_eq_right (hp0 ▸ hw₁0.symm), ite_eq_right (hp0 ▸ hw₂0.symm)]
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
