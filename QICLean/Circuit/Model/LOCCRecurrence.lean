/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
public import QICLean.Channel.Entanglement.TwoQubitDistillability
public import QICLean.Circuit.Model.BipartiteCircuit

/-!
# Constructive finite-round bipartite LOCC recurrence purification

This module builds the trace-preserving finite-round bipartite LOCC circuits on
`Circuit (Geometry.sites Bool) KrausGate` implementing the four purification stages from
finite-copy `N`-distillability (Bennett et al. 1996; Deutsch et al. 1996;
Dür–Cirac–Lewenstein–Bruß 2000; Lewenstein–Bruß–Cirac–Kraus–Kuś–Samsonowicz–Sanpera–Tarrach 2000;
Piroli–Styliaris–Cirac 2021):

1. local filter completion via `Matrix.PosSemidef.sqrt`,
2. the 12-element finite isotropic twirl as a 2-round adaptive LOCC circuit,
3. the bilateral even/odd parity measurement and one-step isotropic recurrence, and
4. binary-tree recurrence purification on `2 ^ n` filtered copies.

## Main results

* `QuantumCircuit.exists_finiteRoundLOCC_isotropicTwirl12` — 2-round adaptive TP bipartite circuit
  realizing the normalized 12-element finite isotropic twirl.
* `QuantumCircuit.exists_finiteRoundLOCC_recurrenceStep` — TP finite-round bipartite circuit
  whose postselected success branch realizes one two-qubit isotropic recurrence step.
* `QuantumCircuit.exists_finiteRoundLOCC_isotropic_gt_of_isNDistillable` — every `N`-distillable
  density matrix admits a trace-preserving finite-round bipartite LOCC circuit whose postselected
  success branch yields a positive multiple of an isotropic two-qubit state of fidelity above any
  prescribed threshold below `1`.
-/

@[expose] public section

open Filter Matrix ManyBody QuantumInfo Topology
open scoped BigOperators ComplexOrder MatrixOrder Kronecker NNReal ENNReal

namespace QuantumCircuit

/-! ## Section 1: Internal postselected-circuit scaffolding -/

section InternalRecurrence

/-- Internal proof scaffolding pairing a locally trace-preserving bipartite circuit with a
decidable success predicate on its classical outcome branches. -/
private structure PostselectedCircuit (A B Aout Bout : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout] : Type 1 where
  circuit : Circuit (Geometry.sites Bool) KrausGate
    (bipartiteBasis A B) (bipartiteBasis Aout Bout)
  isTP : circuit.Forall KrausGate.ev KrausFamily.IsTP
  succ : circuit.Index → Prop
  [decSucc : DecidablePred succ]

attribute [instance] PostselectedCircuit.decSucc

namespace PostselectedCircuit

variable {A B Aout Bout : Type}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]

private def branchOp (P : PostselectedCircuit A B Aout Bout) (q : P.circuit.Index) :
    Matrix (Aout × Bout) (A × B) ℂ :=
  (P.circuit.partyKraus KrausGate.ev q false : Matrix Aout A ℂ) ⊗ₖ
    (P.circuit.partyKraus KrausGate.ev q true : Matrix Bout B ℂ)

private def branchMap (P : PostselectedCircuit A B Aout Bout) (q : P.circuit.Index)
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix (Aout × Bout) (Aout × Bout) ℂ :=
  P.branchOp q * ρ * (P.branchOp q)ᴴ

private def succMap (P : PostselectedCircuit A B Aout Bout) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (Aout × Bout) (Aout × Bout) ℂ :=
  ∑ q with P.succ q, P.branchMap q ρ

private def failMap (P : PostselectedCircuit A B Aout Bout) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (Aout × Bout) (Aout × Bout) ℂ :=
  ∑ q with ¬ P.succ q, P.branchMap q ρ

private theorem trace_succMap_add_failMap (P : PostselectedCircuit A B Aout Bout)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (P.succMap ρ).trace + (P.failMap ρ).trace = ρ.trace := by
  have hsum : P.succMap ρ + P.failMap ρ =
      (P.circuit.toSeparableOperation KrausGate.ev : SeparableOperation A B Aout Bout).map ρ := by
    rw [succMap, failMap, Finset.sum_filter_add_sum_filter_not]
    rfl
  rw [← Matrix.trace_add, hsum, SeparableOperation.map]
  exact KrausFamily.trace_map
    (K := (P.circuit.toSeparableOperation KrausGate.ev :
      SeparableOperation A B Aout Bout).toKrausFamily)
    (P.circuit.isTP_toSeparableOperation KrausGate.ev P.isTP) ρ

private theorem succMap_smul (P : PostselectedCircuit A B Aout Bout) (c : ℂ)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    P.succMap (c • ρ) = c • P.succMap ρ := by
  simp only [succMap, branchMap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private def comp {Am Bm : Type} [Fintype Am] [DecidableEq Am] [Fintype Bm] [DecidableEq Bm]
    (P : PostselectedCircuit A B Am Bm) (Q : PostselectedCircuit Am Bm Aout Bout) :
    PostselectedCircuit A B Aout Bout where
  circuit := P.circuit.comp Q.circuit
  isTP := P.isTP.comp KrausGate.ev Q.isTP
  succ r := P.succ (P.circuit.compIndexEquiv Q.circuit r).1 ∧
    Q.succ (P.circuit.compIndexEquiv Q.circuit r).2
  decSucc := inferInstance

private theorem succMap_comp {Am Bm : Type}
    [Fintype Am] [DecidableEq Am] [Fintype Bm] [DecidableEq Bm]
    (P : PostselectedCircuit A B Am Bm) (Q : PostselectedCircuit Am Bm Aout Bout)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (P.comp Q).succMap ρ = Q.succMap (P.succMap ρ) := by
  have hop : ∀ r : (P.circuit.comp Q.circuit).Index,
      (P.comp Q).branchOp r =
        Q.branchOp (P.circuit.compIndexEquiv Q.circuit r).2 *
          P.branchOp (P.circuit.compIndexEquiv Q.circuit r).1 := by
    intro r
    have h1 := P.circuit.toSeparableOperation_op KrausGate.ev
      (P.circuit.compIndexEquiv Q.circuit r).1
    have h2 := Q.circuit.toSeparableOperation_op KrausGate.ev
      (P.circuit.compIndexEquiv Q.circuit r).2
    have h3 := (P.circuit.comp Q.circuit).toSeparableOperation_op KrausGate.ev r
    change ((P.circuit.comp Q.circuit).toSeparableOperation KrausGate.ev).toKrausFamily.op r =
      (Q.circuit.toSeparableOperation KrausGate.ev).toKrausFamily.op _ *
        (P.circuit.toSeparableOperation KrausGate.ev).toKrausFamily.op _
    rw [h3, h2, h1, Circuit.kraus_comp, Matrix.submatrix_mul_equiv]
  rw [succMap, succMap, succMap, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  change (∑ a : (P.circuit.comp Q.circuit).Index,
      if P.succ (P.circuit.compIndexEquiv Q.circuit a).1 ∧
          Q.succ (P.circuit.compIndexEquiv Q.circuit a).2 then
        (P.comp Q).branchMap a ρ
      else 0) = _
  rw [← (P.circuit.compIndexEquiv Q.circuit).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hQ : Q.succ j
  · simp only [hQ, and_true, ↓reduceIte, branchMap, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hP : P.succ i
    · have hop' := hop ((P.circuit.compIndexEquiv Q.circuit).symm (i, j))
      simp only [Equiv.apply_symm_apply] at hop'
      simp only [hP, ↓reduceIte]
      change (P.comp Q).branchOp _ * ρ * ((P.comp Q).branchOp _)ᴴ = _
      rw [hop', Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    · simp [hP]
  · simp [hQ]

private def reindex {A' B' Aout' Bout' : Type}
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    [Fintype Aout'] [DecidableEq Aout'] [Fintype Bout'] [DecidableEq Bout']
    (P : PostselectedCircuit A B Aout Bout)
    (eA : A' ≃ A) (eB : B' ≃ B) (eAout : Aout ≃ Aout') (eBout : Bout ≃ Bout') :
    PostselectedCircuit A' B' Aout' Bout' :=
  let cIn : PostselectedCircuit A' B' A B :=
    { circuit := bipartiteReindexCircuit eA eB
      isTP := forall_isTP_bipartiteReindexCircuit eA eB
      succ := fun _ ↦ True }
  let cOut : PostselectedCircuit Aout Bout Aout' Bout' :=
    { circuit := bipartiteReindexCircuit eAout eBout
      isTP := forall_isTP_bipartiteReindexCircuit eAout eBout
      succ := fun _ ↦ True }
  (cIn.comp P).comp cOut

private theorem succMap_reindex {A' B' Aout' Bout' : Type}
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    [Fintype Aout'] [DecidableEq Aout'] [Fintype Bout'] [DecidableEq Bout']
    (P : PostselectedCircuit A B Aout Bout)
    (eA : A' ≃ A) (eB : B' ≃ B) (eAout : Aout ≃ Aout') (eBout : Bout ≃ Bout')
    (ρ : Matrix (A' × B') (A' × B') ℂ) :
    (P.reindex eA eB eAout eBout).succMap ρ =
      (P.succMap (ρ.submatrix (Equiv.prodCongr eA.symm eB.symm)
        (Equiv.prodCongr eA.symm eB.symm))).submatrix
        (Equiv.prodCongr eAout.symm eBout.symm) (Equiv.prodCongr eAout.symm eBout.symm) := by
  rw [reindex, succMap_comp, succMap_comp]
  have hAll : ∀ {X Y Xout Yout : Type}
      [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype Xout] [DecidableEq Xout] [Fintype Yout] [DecidableEq Yout]
      (c : Circuit (Geometry.sites Bool) KrausGate (bipartiteBasis X Y) (bipartiteBasis Xout Yout))
      (hTP : c.Forall KrausGate.ev KrausFamily.IsTP) (σ : Matrix (X × Y) (X × Y) ℂ),
      (PostselectedCircuit.mk c hTP (fun _ ↦ True)).succMap σ =
        (c.toSeparableOperation KrausGate.ev).map σ := by
    intro X Y Xout Yout _ _ _ _ _ _ _ _ c hTP σ
    simp [succMap, branchMap, branchOp]
    rfl
  rw [hAll, hAll, toSeparableOperation_map_bipartiteReindexCircuit,
    toSeparableOperation_map_bipartiteReindexCircuit]

private noncomputable def tensorRight (P : PostselectedCircuit A B Aout Bout) (C D : Type)
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    PostselectedCircuit (A × C) (B × D) (Aout × C) (Bout × D) where
  circuit := bipartiteTensorRight P.circuit C D
  isTP := forall_isTP_bipartiteTensorRight P.isTP
  succ r := P.succ (bipartiteTensorRightIndexEquiv P.circuit C D r)
  decSucc := inferInstance

private theorem succMap_tensorRight (P : PostselectedCircuit A B Aout Bout) (C D : Type)
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (C × D) (C × D) ℂ) :
    (P.tensorRight C D).succMap (bipartiteTensor ρ σ) =
      bipartiteTensor (P.succMap ρ) σ := by
  rw [succMap, succMap, Finset.sum_filter, Finset.sum_filter]
  change (∑ a : (bipartiteTensorRight P.circuit C D).Index,
      if P.succ (bipartiteTensorRightIndexEquiv P.circuit C D a) then
        (P.tensorRight C D).branchMap a (bipartiteTensor ρ σ)
      else 0) = _
  rw [← (bipartiteTensorRightIndexEquiv P.circuit C D).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  ext ⟨⟨a', c'⟩, ⟨b', d'⟩⟩ ⟨⟨a'', c''⟩, ⟨b'', d''⟩⟩
  simp only [Matrix.sum_apply, bipartiteTensor_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : P.succ q
  · simp only [hq, ↓reduceIte]
    have hb := congrFun (congrFun (branchMap_bipartiteTensorRight P.circuit
      ((bipartiteTensorRightIndexEquiv P.circuit C D).symm q) ρ σ)
      ((a', c'), (b', d'))) ((a'', c''), (b'', d''))
    simpa [tensorRight, branchMap, branchOp, Equiv.apply_symm_apply] using hb
  · simp [hq]

private noncomputable def swapFactors (P : PostselectedCircuit A B Aout Bout) (C D : Type)
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    PostselectedCircuit (C × A) (D × B) (C × Aout) (D × Bout) :=
  (P.tensorRight C D).reindex (Equiv.prodComm C A) (Equiv.prodComm D B)
    (Equiv.prodComm Aout C) (Equiv.prodComm Bout D)

private theorem succMap_swapFactors (P : PostselectedCircuit A B Aout Bout) (C D : Type)
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (σ : Matrix (C × D) (C × D) ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    (P.swapFactors C D).succMap (bipartiteTensor σ ρ) =
      bipartiteTensor σ (P.succMap ρ) := by
  rw [swapFactors, succMap_reindex]
  have hsub :
      (bipartiteTensor σ ρ).submatrix
        (Equiv.prodCongr (Equiv.prodComm C A).symm (Equiv.prodComm D B).symm)
        (Equiv.prodCongr (Equiv.prodComm C A).symm (Equiv.prodComm D B).symm) =
      bipartiteTensor ρ σ := by
    ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
    simp [bipartiteTensor_apply, mul_comm]
  rw [hsub, succMap_tensorRight]
  ext ⟨⟨c, a⟩, ⟨d, b⟩⟩ ⟨⟨c', a'⟩, ⟨d', b'⟩⟩
  simp [bipartiteTensor_apply, mul_comm]

private def finTwoFunEquivProd (X : Type) : (Fin 2 → X) ≃ X × X where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private noncomputable def tensorTwo (P : PostselectedCircuit A B Aout Bout) :
    PostselectedCircuit (Fin 2 → A) (Fin 2 → B) (Fin 2 → Aout) (Fin 2 → Bout) :=
  ((P.tensorRight A B).comp (P.swapFactors Aout Bout)).reindex
    (finTwoFunEquivProd A) (finTwoFunEquivProd B)
    (finTwoFunEquivProd Aout).symm (finTwoFunEquivProd Bout).symm

private theorem succMap_tensorTwo (P : PostselectedCircuit A B Aout Bout)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    P.tensorTwo.succMap (bipartiteCopies 2 ρ) = bipartiteCopies 2 (P.succMap ρ) := by
  rw [tensorTwo, succMap_reindex, succMap_comp]
  have hsub :
      (bipartiteCopies 2 ρ).submatrix
        (Equiv.prodCongr (finTwoFunEquivProd A).symm (finTwoFunEquivProd B).symm)
        (Equiv.prodCongr (finTwoFunEquivProd A).symm (finTwoFunEquivProd B).symm) =
      bipartiteTensor ρ ρ := by
    ext ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ ⟨⟨a0', a1'⟩, ⟨b0', b1'⟩⟩
    simp [bipartiteCopies_apply, Fin.prod_univ_two, finTwoFunEquivProd]
  rw [hsub, succMap_tensorRight, succMap_swapFactors]
  ext ⟨xA, xB⟩ ⟨yA, yB⟩
  simp [bipartiteCopies_apply, Fin.prod_univ_two, finTwoFunEquivProd]

private noncomputable def iterBinary
    (step : PostselectedCircuit (Fin 2 → A) (Fin 2 → B) A B) :
    (n : ℕ) → PostselectedCircuit (Fin (2 ^ n) → A) (Fin (2 ^ n) → B) A B
  | 0 =>
    { circuit := bipartiteReindexCircuit (Equiv.funUnique (Fin 1) A) (Equiv.funUnique (Fin 1) B)
      isTP := forall_isTP_bipartiteReindexCircuit _ _
      succ := fun _ ↦ True }
  | n + 1 =>
    let prev := iterBinary step n
    let splitA : (Fin (2 ^ (n + 1)) → A) ≃ (Fin 2 → Fin (2 ^ n) → A) :=
      (castCopiesEquiv (pow_succ' 2 n) A).trans (flattenCopiesEquiv 2 (2 ^ n) A)
    let splitB : (Fin (2 ^ (n + 1)) → B) ≃ (Fin 2 → Fin (2 ^ n) → B) :=
      (castCopiesEquiv (pow_succ' 2 n) B).trans (flattenCopiesEquiv 2 (2 ^ n) B)
    (prev.tensorTwo.reindex splitA splitB (Equiv.refl _) (Equiv.refl _)).comp step

private theorem succMap_iterBinary_zero
    (step : PostselectedCircuit (Fin 2 → A) (Fin 2 → B) A B) (ρ : Matrix (A × B) (A × B) ℂ) :
    (iterBinary step 0).succMap (bipartiteCopies (2 ^ 0) ρ) = ρ := by
  have h1 : (iterBinary step 0).succMap (bipartiteCopies 1 ρ) =
      ((bipartiteReindexCircuit (Equiv.funUnique (Fin 1) A)
        (Equiv.funUnique (Fin 1) B)).toSeparableOperation KrausGate.ev).map
        (bipartiteCopies 1 ρ) := by
    simp [iterBinary, succMap, branchMap, branchOp]
    rfl
  change (iterBinary step 0).succMap (bipartiteCopies 1 ρ) = ρ
  rw [h1, toSeparableOperation_map_bipartiteReindexCircuit, bipartiteCopies_one_eq_submatrix]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp

private theorem succMap_iterBinary_succ
    (step : PostselectedCircuit (Fin 2 → A) (Fin 2 → B) A B) (n : ℕ)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (iterBinary step (n + 1)).succMap (bipartiteCopies (2 ^ (n + 1)) ρ) =
      step.succMap (bipartiteCopies 2
        ((iterBinary step n).succMap (bipartiteCopies (2 ^ n) ρ))) := by
  dsimp only [iterBinary]
  rw [succMap_comp, succMap_reindex]
  have hsub :
      (bipartiteCopies (2 ^ (n + 1)) ρ).submatrix
        (Equiv.prodCongr ((castCopiesEquiv (pow_succ' 2 n) A).trans
            (flattenCopiesEquiv 2 (2 ^ n) A)).symm
          ((castCopiesEquiv (pow_succ' 2 n) B).trans
            (flattenCopiesEquiv 2 (2 ^ n) B)).symm)
        (Equiv.prodCongr ((castCopiesEquiv (pow_succ' 2 n) A).trans
            (flattenCopiesEquiv 2 (2 ^ n) A)).symm
          ((castCopiesEquiv (pow_succ' 2 n) B).trans
            (flattenCopiesEquiv 2 (2 ^ n) B)).symm) =
      bipartiteCopies 2 (bipartiteCopies (2 ^ n) ρ) := by
    rw [bipartiteCopies_cast_eq_submatrix (pow_succ' 2 n) ρ, bipartiteCopies_mul_eq_submatrix]
    ext ⟨xA, xB⟩ ⟨yA, yB⟩
    simp
  rw [hsub, succMap_tensorTwo]
  rfl

end PostselectedCircuit

/-! ## Section 2: Concrete TP finite-round LOCC purification blocks -/

private noncomputable def filterScale {A : Type} [Fintype A] (K : Matrix (Fin 2) A ℂ) : ℝ :=
  (Real.sqrt ((Kᴴ * K).trace.re + 1))⁻¹

private theorem filterScale_pos {A : Type} [Fintype A] (K : Matrix (Fin 2) A ℂ) :
    0 < filterScale K := by
  have h0 : 0 ≤ (Kᴴ * K).trace.re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self K).trace_nonneg).1
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))

private theorem one_sub_scaled_filter_posSemidef {A : Type} [Fintype A] [DecidableEq A]
    (K : Matrix (Fin 2) A ℂ) :
    (1 - ((filterScale K : ℂ) • K)ᴴ * ((filterScale K : ℂ) • K)).PosSemidef := by
  have htr_nonneg : 0 ≤ (Kᴴ * K).trace.re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self K).trace_nonneg).1
  set s : ℝ := (Kᴴ * K).trace.re + 1
  have hs_pos : 0 < s := by linarith
  have hα2 : ((filterScale K : ℂ)) * ((filterScale K : ℂ)) = (s⁻¹ : ℂ) := by
    rw [filterScale, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hs_pos.le,
      Complex.ofReal_inv]
  have hH : (1 - ((filterScale K : ℂ) • K)ᴴ * ((filterScale K : ℂ) • K)).IsHermitian :=
    Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self _).1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v ↦ ?_⟩
  have hstar_α : star (filterScale K : ℂ) = (filterScale K : ℂ) := Complex.conj_ofReal _
  have hquad_K : (star v ⬝ᵥ (Kᴴ * K) *ᵥ v).re ≤ (Kᴴ * K).trace.re * (star v ⬝ᵥ v).re := by
    have hlhs : (star v ⬝ᵥ (Kᴴ * K) *ᵥ v).re = ∑ j : Fin 2, ‖(K *ᵥ v) j‖ ^ 2 := by
      have h1 : star v ⬝ᵥ (Kᴴ * K) *ᵥ v = star (K *ᵥ v) ⬝ᵥ (K *ᵥ v) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [h1]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have htr : (Kᴴ * K).trace.re = ∑ j : Fin 2, ∑ k : A, ‖K j k‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
      exact Finset.sum_comm
    have hv : (star v ⬝ᵥ v).re = ∑ k : A, ‖v k‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hlhs, htr, hv, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnorm : ‖(K *ᵥ v) j‖ ≤ ∑ k : A, ‖K j k‖ * ‖v k‖ := by
      simp only [Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])
    have hsq : ‖(K *ᵥ v) j‖ ^ 2 ≤ (∑ k : A, ‖K j k‖ * ‖v k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖K j k‖) (fun k ↦ ‖v k‖))
  have hv_nonneg : 0 ≤ (star v ⬝ᵥ v).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have him :
      (star v ⬝ᵥ (1 - ((filterScale K : ℂ) • K)ᴴ * ((filterScale K : ℂ) • K)) *ᵥ v).im = 0 :=
    quadForm_im_eq_zero_of_isHermitian hH v
  rw [Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  have hexp :
      star v ⬝ᵥ (1 - ((filterScale K : ℂ) • K)ᴴ * ((filterScale K : ℂ) • K)) *ᵥ v =
        star v ⬝ᵥ v - (s⁻¹ : ℂ) * (star v ⬝ᵥ (Kᴴ * K) *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, Matrix.conjTranspose_smul, hstar_α,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hα2, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  rw [hexp, Complex.sub_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have hbound : s⁻¹ * (star v ⬝ᵥ (Kᴴ * K) *ᵥ v).re ≤ (star v ⬝ᵥ v).re := by
    rw [inv_mul_le_iff₀ hs_pos]
    nlinarith
  linarith

private noncomputable abbrev localFilterKrausFamily {A : Type} [Fintype A] [DecidableEq A]
    (K : Matrix (Fin 2) A ℂ) : KrausFamily A (Fin 2) where
  Index := Option A
  op
    | none => (filterScale K : ℂ) • K
    | some a =>
        Matrix.single (0 : Fin 2) a (1 : ℂ) *
          CFC.sqrt (1 - ((filterScale K : ℂ) • K)ᴴ * ((filterScale K : ℂ) • K))

private theorem isTP_localFilterKrausFamily {A : Type} [Fintype A] [DecidableEq A]
    (K : Matrix (Fin 2) A ℂ) : (localFilterKrausFamily K).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change (∑ o : Option A, _) = 1
  rw [Fintype.sum_option]
  set M := 1 - ((filterScale K : ℂ) • K)ᴴ * ((filterScale K : ℂ) • K)
  set R := CFC.sqrt M
  have hR_sum :
      (∑ a : A, (Matrix.single (0 : Fin 2) a (1 : ℂ) * R)ᴴ *
        (Matrix.single (0 : Fin 2) a (1 : ℂ) * R)) = Rᴴ * R := by
    have hterm : ∀ a : A,
        (Matrix.single (0 : Fin 2) a (1 : ℂ) * R)ᴴ * (Matrix.single (0 : Fin 2) a (1 : ℂ) * R) =
          Rᴴ * Matrix.single a a (1 : ℂ) * R := by
      intro a
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ R,
        Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one,
        Matrix.mul_assoc]
    simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one, Matrix.mul_one]
  change ((filterScale K : ℂ) • K)ᴴ * ((filterScale K : ℂ) • K) +
      (∑ a : A, (Matrix.single (0 : Fin 2) a (1 : ℂ) * R)ᴴ *
        (Matrix.single (0 : Fin 2) a (1 : ℂ) * R)) = 1
  rw [hR_sum]
  have hR2 : Rᴴ * R = M := by
    have hRh : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
    rw [hRh, CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.mpr
      (one_sub_scaled_filter_posSemidef K))]
  rw [hR2]
  dsimp only [M]
  exact add_sub_cancel _ _

private noncomputable def postselectedLocalFilter {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (K_A : Matrix (Fin 2) A ℂ) (K_B : Matrix (Fin 2) B ℂ) :
    PostselectedCircuit A B (Fin 2) (Fin 2) where
  circuit := Circuit.ofLayer
    (bipartiteOnsiteLayer (localFilterKrausFamily K_A) (localFilterKrausFamily K_B))
  isTP := ⟨forall_isTP_bipartiteOnsiteLayer (isTP_localFilterKrausFamily K_A)
      (isTP_localFilterKrausFamily K_B), fun _ ↦ trivial⟩
  succ q :=
    bipartiteOnsiteIndexEquiv (localFilterKrausFamily K_A) (localFilterKrausFamily K_B) q.1 =
      ((none : Option A), (none : Option B))
  decSucc := inferInstance

private theorem succMap_postselectedLocalFilter {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (K_A : Matrix (Fin 2) A ℂ) (K_B : Matrix (Fin 2) B ℂ)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (postselectedLocalFilter K_A K_B).succMap ρ =
      (((filterScale K_A) ^ 2 * (filterScale K_B) ^ 2 : ℝ) : ℂ) •
        ((K_A ⊗ₖ K_B) * ρ * (K_A ⊗ₖ K_B)ᴴ) := by
  let e : (bipartiteOnsiteLayer (localFilterKrausFamily K_A)
      (localFilterKrausFamily K_B)).Index ≃ Option A × Option B :=
    bipartiteOnsiteIndexEquiv (localFilterKrausFamily K_A) (localFilterKrausFamily K_B)
  let q0 : (postselectedLocalFilter K_A K_B).circuit.Index := ⟨e.symm (none, none), ()⟩
  rw [PostselectedCircuit.succMap, Finset.sum_filter, Finset.sum_eq_single q0]
  · have hsucc : (postselectedLocalFilter K_A K_B).succ q0 := by
      change e (e.symm (none, none)) = (none, none)
      rw [Equiv.apply_symm_apply]
    simp only [hsucc, ↓reduceIte]
    have hA : ((postselectedLocalFilter K_A K_B).circuit.partyKraus KrausGate.ev q0 false :
        Matrix (Fin 2) A ℂ) = (filterScale K_A : ℂ) • K_A := by
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        (bipartiteOnsiteLayer (localFilterKrausFamily K_A)
          (localFilterKrausFamily K_B)).siteKraus KrausGate.ev (e.symm (none, none)) false = _
      rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_false]
      change (localFilterKrausFamily K_A).op (e (e.symm (none, none))).1 = _
      simp only [Equiv.apply_symm_apply]
    have hB : ((postselectedLocalFilter K_A K_B).circuit.partyKraus KrausGate.ev q0 true :
        Matrix (Fin 2) B ℂ) = (filterScale K_B : ℂ) • K_B := by
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        (bipartiteOnsiteLayer (localFilterKrausFamily K_A)
          (localFilterKrausFamily K_B)).siteKraus KrausGate.ev (e.symm (none, none)) true = _
      rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_true]
      change (localFilterKrausFamily K_B).op (e (e.symm (none, none))).2 = _
      simp only [Equiv.apply_symm_apply]
    simp only [PostselectedCircuit.branchMap, PostselectedCircuit.branchOp, hA, hB,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.conjTranspose_smul, Complex.star_def,
      map_mul, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    push_cast
    ring
  · rintro ⟨i, u⟩ _ hne
    have hnot : ¬ (postselectedLocalFilter K_A K_B).succ ⟨i, u⟩ := by
      intro h
      apply hne
      have hi : i = e.symm (none, none) := by
        apply e.injective
        rw [Equiv.apply_symm_apply]
        exact h
      cases u
      exact Sigma.ext hi HEq.rfl
    simp only [hnot, ↓reduceIte]
  · simp

private noncomputable abbrev twirlAliceKraus : KrausFamily (Fin 2) (Fin 2) where
  Index := Fin 3 × Fin 4
  op kp := ((Real.sqrt 12 : ℝ) : ℂ)⁻¹ • ((tetraMatrix kp.1 * pauliMatrix kp.2).map star)

private theorem isTP_twirlAliceKraus : twirlAliceKraus.IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change (∑ kp : Fin 3 × Fin 4, _) = 1
  have hterm : ∀ kp : Fin 3 × Fin 4,
      (twirlAliceKraus.op kp)ᴴ * twirlAliceKraus.op kp =
        (12 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro kp
    have hu :
        (tetraMatrix kp.1 * pauliMatrix kp.2)ᴴ * (tetraMatrix kp.1 * pauliMatrix kp.2) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (tetraMatrix kp.1)ᴴ,
        tetraMatrix_conjTranspose_mul_self, Matrix.one_mul, pauliMatrix_conjTranspose_mul_self]
    have hconj : ((tetraMatrix kp.1 * pauliMatrix kp.2).map star)ᴴ *
        ((tetraMatrix kp.1 * pauliMatrix kp.2).map star) = 1 := by
      ext i j
      have hij := congrArg star (congrFun (congrFun hu i) j)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, star_sum, star_mul',
        apply_ite star] using hij
    have hsc :
        (((Real.sqrt 12 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 12 : ℝ) : ℂ)⁻¹) = (12 : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hsc, hconj]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

private noncomputable def twirlL1 : Layer (Geometry.sites Bool) KrausGate
    (bipartiteBasis (Fin 2) (Fin 2)) (bipartiteBasis (Fin 2) (Fin 2)) :=
  bipartiteOnsiteLayer twirlAliceKraus (KrausFamily.single (1 : Matrix (Fin 2) (Fin 2) ℂ))

private noncomputable def twirlL1Equiv : twirlL1.Index ≃ (Fin 3 × Fin 4) × Unit :=
  bipartiteOnsiteIndexEquiv twirlAliceKraus (KrausFamily.single (1 : Matrix (Fin 2) (Fin 2) ℂ))

private theorem twirlL1_siteKraus_false (i : twirlL1.Index) :
    (twirlL1.siteKraus KrausGate.ev i false : Matrix (Fin 2) (Fin 2) ℂ) =
      twirlAliceKraus.op (twirlL1Equiv i).1 :=
  siteKraus_bipartiteOnsiteLayer_false _ _ i

private theorem twirlL1_siteKraus_true (i : twirlL1.Index) :
    (twirlL1.siteKraus KrausGate.ev i true : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  simpa [twirlL1, KrausFamily.single] using
    siteKraus_bipartiteOnsiteLayer_true twirlAliceKraus
      (KrausFamily.single (1 : Matrix (Fin 2) (Fin 2) ℂ)) i

private noncomputable def twirlNext (i : twirlL1.Index) :
    Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin 2) (Fin 2)) (bipartiteBasis (Fin 2) (Fin 2)) :=
  let kp : Fin 3 × Fin 4 := (twirlL1Equiv i).1
  Circuit.ofLayer (bipartiteOnsiteLayer (KrausFamily.single 1)
    (KrausFamily.single (tetraMatrix kp.1 * pauliMatrix kp.2)))

private theorem isTP_twirlCircuit :
    (Circuit.step twirlL1 twirlNext).Forall KrausGate.ev KrausFamily.IsTP := by
  refine ⟨forall_isTP_bipartiteOnsiteLayer isTP_twirlAliceKraus
      (KrausFamily.isUnitary_single (one_mem _)).isTP, fun i ↦ ?_⟩
  set kp : Fin 3 × Fin 4 := (twirlL1Equiv i).1
  refine ⟨forall_isTP_bipartiteOnsiteLayer (KrausFamily.isUnitary_single (one_mem _)).isTP ?_,
    fun _ ↦ trivial⟩
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (tetraMatrix kp.1)ᴴ,
    tetraMatrix_conjTranspose_mul_self, Matrix.one_mul, pauliMatrix_conjTranspose_mul_self]

private noncomputable def postselectedIsotropicTwirl :
    PostselectedCircuit (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  { circuit := Circuit.step twirlL1 twirlNext
    isTP := isTP_twirlCircuit
    succ := fun _ ↦ True
    decSucc := inferInstance }

private theorem partyKraus_twirlNext_false (i : twirlL1.Index) (r : (twirlNext i).Index) :
    ((twirlNext i).partyKraus KrausGate.ev r false : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  dsimp only [twirlNext, Circuit.ofLayer] at r ⊢
  rcases r with ⟨r1, r2⟩
  rw [Circuit.partyKraus_step, Circuit.partyKraus_done, Matrix.one_mul,
    siteKraus_bipartiteOnsiteLayer_false]
  rfl

private theorem partyKraus_twirlNext_true (i : twirlL1.Index) (r : (twirlNext i).Index) :
    ((twirlNext i).partyKraus KrausGate.ev r true : Matrix (Fin 2) (Fin 2) ℂ) =
      tetraMatrix (twirlL1Equiv i).1.1 * pauliMatrix (twirlL1Equiv i).1.2 := by
  dsimp only [twirlNext, Circuit.ofLayer] at r ⊢
  rcases r with ⟨r1, r2⟩
  rw [Circuit.partyKraus_step, Circuit.partyKraus_done, Matrix.one_mul,
    siteKraus_bipartiteOnsiteLayer_true]
  rfl

private theorem succMap_postselectedIsotropicTwirl_eq_sum
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    postselectedIsotropicTwirl.succMap σ =
      ∑ i : twirlL1.Index,
        let U := tetraMatrix (twirlL1Equiv i).1.1 * pauliMatrix (twirlL1Equiv i).1.2
        (((Real.sqrt 12 : ℝ) : ℂ)⁻¹ • (U.map star ⊗ₖ U)) * σ *
          (((Real.sqrt 12 : ℝ) : ℂ)⁻¹ • (U.map star ⊗ₖ U))ᴴ := by
  let eSig : postselectedIsotropicTwirl.circuit.Index ≃
      Σ i : twirlL1.Index, (twirlNext i).Index := Equiv.refl _
  rw [PostselectedCircuit.succMap]
  change ∑ q ∈ Finset.univ.filter (fun _ ↦ True),
    postselectedIsotropicTwirl.branchMap q σ = _
  rw [Finset.filter_true, ← eSig.symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let kp : Fin 3 × Fin 4 := (twirlL1Equiv i).1
  let L2 := bipartiteOnsiteLayer (KrausFamily.single (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (KrausFamily.single (tetraMatrix kp.1 * pauliMatrix kp.2))
  let e2 : (twirlNext i).Index ≃ Unit :=
    ((Equiv.sigmaEquivProd L2.Index PUnit).trans (Equiv.prodPUnit L2.Index)).trans
      ((bipartiteOnsiteIndexEquiv _ _).trans (Equiv.prodPUnit Unit))
  have hconst : ∀ r : (twirlNext i).Index,
      postselectedIsotropicTwirl.branchMap (eSig.symm ⟨i, r⟩) σ =
        (((Real.sqrt 12 : ℝ) : ℂ)⁻¹ •
            ((tetraMatrix kp.1 * pauliMatrix kp.2).map star ⊗ₖ
              (tetraMatrix kp.1 * pauliMatrix kp.2))) * σ *
          (((Real.sqrt 12 : ℝ) : ℂ)⁻¹ •
            ((tetraMatrix kp.1 * pauliMatrix kp.2).map star ⊗ₖ
              (tetraMatrix kp.1 * pauliMatrix kp.2)))ᴴ := by
    intro r
    have hA : (postselectedIsotropicTwirl.circuit.partyKraus KrausGate.ev
        (eSig.symm ⟨i, r⟩) false : Matrix (Fin 2) (Fin 2) ℂ) =
        ((Real.sqrt 12 : ℝ) : ℂ)⁻¹ • (tetraMatrix kp.1 * pauliMatrix kp.2).map star := by
      change (twirlNext i).partyKraus KrausGate.ev r false *
        twirlL1.siteKraus KrausGate.ev i false = _
      rw [partyKraus_twirlNext_false, Matrix.one_mul, twirlL1_siteKraus_false]
    have hB : (postselectedIsotropicTwirl.circuit.partyKraus KrausGate.ev
        (eSig.symm ⟨i, r⟩) true : Matrix (Fin 2) (Fin 2) ℂ) =
        tetraMatrix kp.1 * pauliMatrix kp.2 := by
      change (twirlNext i).partyKraus KrausGate.ev r true *
        twirlL1.siteKraus KrausGate.ev i true = _
      rw [partyKraus_twirlNext_true, twirlL1_siteKraus_true, Matrix.mul_one]
    simp only [PostselectedCircuit.branchMap, PostselectedCircuit.branchOp, hA, hB,
      Matrix.smul_kronecker]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr e2, Fintype.card_unit, one_smul]

private theorem succMap_postselectedIsotropicTwirl (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    postselectedIsotropicTwirl.succMap σ = (12 : ℂ)⁻¹ • isotropicTwirl12.map σ := by
  rw [succMap_postselectedIsotropicTwirl_eq_sum]
  have hsc : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ),
      (((Real.sqrt 12 : ℝ) : ℂ)⁻¹ • (U.map star ⊗ₖ U)) * σ *
        (((Real.sqrt 12 : ℝ) : ℂ)⁻¹ • (U.map star ⊗ₖ U))ᴴ =
      (12 : ℂ)⁻¹ • ((U.map star ⊗ₖ U) * σ * (U.map star ⊗ₖ U)ᴴ) := by
    intro U
    have h12 :
        ((Real.sqrt 12 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 12 : ℝ) : ℂ)⁻¹) = (12 : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_comm, h12]
  simp_rw [hsc, ← Finset.smul_sum]
  apply congrArg ((12 : ℂ)⁻¹ • ·)
  rw [← twirlL1Equiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, Fintype.sum_unique]
  rw [isotropicTwirl12, SeparableOperation.map_comp, SeparableOperation.map_apply,
    SeparableOperation.map_apply]
  change (∑ kp : Fin 3 × Fin 4, _) = ∑ k : Fin 3, _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hmap : (tetraMatrix k * pauliMatrix p).map star =
      (tetraMatrix k).map star * (pauliMatrix p).map star := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hmap, Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
  simp only [tetraTwirl, pauliTwirl, Matrix.mul_assoc]

abbrev parityKrausFamily : KrausFamily (Fin 2 → Fin 2) (Fin 2) where
  Index := Bool
  op
    | true => evenParityLocal
    | false => oddParityLocal

private theorem isTP_parityKrausFamily : parityKrausFamily.IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change (∑ b : Bool, _) = 1
  rw [Fintype.sum_bool]
  exact evenParityLocal_add_oddParityLocal_isTP

private def postselectedEvenParity :
    PostselectedCircuit (Fin 2 → Fin 2) (Fin 2 → Fin 2) (Fin 2) (Fin 2) where
  circuit := Circuit.ofLayer (bipartiteOnsiteLayer parityKrausFamily parityKrausFamily)
  isTP := ⟨forall_isTP_bipartiteOnsiteLayer isTP_parityKrausFamily isTP_parityKrausFamily,
    fun _ ↦ trivial⟩
  succ q :=
    bipartiteOnsiteIndexEquiv parityKrausFamily parityKrausFamily q.1 = (true, true)
  decSucc := inferInstance

private theorem succMap_postselectedEvenParity
    (σ : Matrix ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) ℂ) :
    postselectedEvenParity.succMap σ = evenParityFilter.map σ := by
  let e : (bipartiteOnsiteLayer parityKrausFamily parityKrausFamily).Index ≃ Bool × Bool :=
    bipartiteOnsiteIndexEquiv parityKrausFamily parityKrausFamily
  let q0 : postselectedEvenParity.circuit.Index := ⟨e.symm (true, true), ()⟩
  rw [PostselectedCircuit.succMap, Finset.sum_filter, Finset.sum_eq_single q0]
  · have hsucc : postselectedEvenParity.succ q0 := by
      change e (e.symm (true, true)) = (true, true)
      rw [Equiv.apply_symm_apply]
    simp only [hsucc, ↓reduceIte]
    have hA : (postselectedEvenParity.circuit.partyKraus KrausGate.ev q0 false :
        Matrix (Fin 2) (Fin 2 → Fin 2) ℂ) = evenParityLocal := by
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        (bipartiteOnsiteLayer parityKrausFamily parityKrausFamily).siteKraus
          KrausGate.ev (e.symm (true, true)) false = _
      rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_false]
      change parityKrausFamily.op (e (e.symm (true, true))).1 = _
      simp only [Equiv.apply_symm_apply]
    have hB : (postselectedEvenParity.circuit.partyKraus KrausGate.ev q0 true :
        Matrix (Fin 2) (Fin 2 → Fin 2) ℂ) = evenParityLocal := by
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        (bipartiteOnsiteLayer parityKrausFamily parityKrausFamily).siteKraus
          KrausGate.ev (e.symm (true, true)) true = _
      rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_true]
      change parityKrausFamily.op (e (e.symm (true, true))).2 = _
      simp only [Equiv.apply_symm_apply]
    simp [PostselectedCircuit.branchMap, PostselectedCircuit.branchOp, hA, hB, evenParityFilter,
      SeparableOperation.map_single]
  · rintro ⟨i, u⟩ _ hne
    have hnot : ¬ postselectedEvenParity.succ ⟨i, u⟩ := by
      intro h
      apply hne
      have hi : i = e.symm (true, true) := by
        apply e.injective
        rw [Equiv.apply_symm_apply]
        exact h
      cases u
      exact Sigma.ext hi HEq.rfl
    simp only [hnot, ↓reduceIte]
  · simp

private noncomputable def postselectedRecurrenceStep :
    PostselectedCircuit (Fin 2 → Fin 2) (Fin 2 → Fin 2) (Fin 2) (Fin 2) :=
  postselectedEvenParity.comp postselectedIsotropicTwirl

private theorem succMap_postselectedRecurrenceStep (f : ℝ) :
    postselectedRecurrenceStep.succMap (bipartiteCopies 2 (isotropicState2 f)) =
      ((qubitRecurrenceDenom f / 18 : ℝ) : ℂ) • isotropicState2 (qubitRecurrence f) := by
  rw [postselectedRecurrenceStep, PostselectedCircuit.succMap_comp, succMap_postselectedEvenParity,
    succMap_postselectedIsotropicTwirl]
  have hrec := recurrenceStep_map_isotropicState2 f
  rw [recurrenceStep, SeparableOperation.map_comp] at hrec
  rw [hrec, smul_smul]
  congr 1
  push_cast
  ring

private theorem exists_pos_smul_postselectedIterRecurrence (n : ℕ) (f : ℝ) :
    ∃ s : ℝ, 0 < s ∧
      (PostselectedCircuit.iterBinary postselectedRecurrenceStep n).succMap
          (bipartiteCopies (2 ^ n) (isotropicState2 f)) =
        (s : ℂ) • isotropicState2 (qubitRecurrence^[n] f) := by
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    rw [PostselectedCircuit.succMap_iterBinary_zero]
    simp
  | succ n ih =>
    rcases ih with ⟨s, hs, hmap⟩
    refine ⟨s ^ 2 * (qubitRecurrenceDenom (qubitRecurrence^[n] f) / 18),
      mul_pos (sq_pos_of_pos hs) (div_pos (qubitRecurrenceDenom_pos _) (by norm_num)), ?_⟩
    rw [PostselectedCircuit.succMap_iterBinary_succ, hmap]
    have hsmul : bipartiteCopies 2 ((s : ℂ) • isotropicState2 (qubitRecurrence^[n] f)) =
        ((s : ℂ) ^ 2) • bipartiteCopies 2 (isotropicState2 (qubitRecurrence^[n] f)) := by
      ext ⟨xA, xB⟩ ⟨yA, yB⟩
      simp [bipartiteCopies_apply, Fin.prod_univ_two, sq]
      ring
    rw [hsmul, PostselectedCircuit.succMap_smul, succMap_postselectedRecurrenceStep, smul_smul,
      Function.iterate_succ_apply']
    congr 1
    push_cast
    ring

/-! ## Section 3: Public constructive finite-round LOCC theorems -/

/-- **2-round adaptive finite-round LOCC realization of the normalized 12-element finite isotropic
twirl** (`(12 : ℂ)⁻¹ • isotropicTwirl12.map`). -/
theorem exists_finiteRoundLOCC_isotropicTwirl12 :
    ∃ circ : Circuit (Geometry.sites Bool) KrausGate
        (bipartiteBasis (Fin 2) (Fin 2)) (bipartiteBasis (Fin 2) (Fin 2)),
      circ.Forall KrausGate.ev KrausFamily.IsTP ∧
      ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        (circ.toSeparableOperation KrausGate.ev).map σ =
          (12 : ℂ)⁻¹ • isotropicTwirl12.map σ := by
  refine ⟨postselectedIsotropicTwirl.circuit, postselectedIsotropicTwirl.isTP, fun σ ↦ ?_⟩
  have h := succMap_postselectedIsotropicTwirl σ
  have hall : postselectedIsotropicTwirl.succMap σ =
      (postselectedIsotropicTwirl.circuit.toSeparableOperation KrausGate.ev).map σ := by
    rw [PostselectedCircuit.succMap]
    change ∑ q ∈ Finset.univ.filter (fun _ ↦ True),
      postselectedIsotropicTwirl.branchMap q σ = _
    rw [Finset.filter_true]
    rfl
  rwa [hall] at h

/-- **Trace-preserving finite-round LOCC realization of one two-qubit recurrence step:**
bilateral even/odd parity measurement followed by the 12-element finite isotropic twirl. -/
theorem exists_finiteRoundLOCC_recurrenceStep :
    ∃ (circ : Circuit (Geometry.sites Bool) KrausGate
        (bipartiteBasis (Fin 2 → Fin 2) (Fin 2 → Fin 2)) (bipartiteBasis (Fin 2) (Fin 2)))
      (succ : circ.Index → Prop) (_ : DecidablePred succ),
      circ.Forall KrausGate.ev KrausFamily.IsTP ∧
      ∀ f : ℝ,
        (∑ q with succ q,
          ((circ.partyKraus KrausGate.ev q false : Matrix (Fin 2) (Fin 2 → Fin 2) ℂ) ⊗ₖ
              (circ.partyKraus KrausGate.ev q true : Matrix (Fin 2) (Fin 2 → Fin 2) ℂ)) *
            bipartiteCopies 2 (isotropicState2 f) *
            ((circ.partyKraus KrausGate.ev q false : Matrix (Fin 2) (Fin 2 → Fin 2) ℂ) ⊗ₖ
              (circ.partyKraus KrausGate.ev q true : Matrix (Fin 2) (Fin 2 → Fin 2) ℂ))ᴴ) =
          ((qubitRecurrenceDenom f / 18 : ℝ) : ℂ) • isotropicState2 (qubitRecurrence f) :=
  ⟨postselectedRecurrenceStep.circuit, postselectedRecurrenceStep.succ,
    postselectedRecurrenceStep.decSucc, postselectedRecurrenceStep.isTP,
    succMap_postselectedRecurrenceStep⟩

/-- **Constructive postselected finite-round LOCC purification from `N`-distillability:**
if a bipartite density matrix `ρ` is `N`-distillable, then for every threshold `c < 1` there exist
a positive copy number `M`, a locally trace-preserving adaptive circuit `circ` on
`Geometry.sites Bool`, a decidable success predicate `succ` on its outcome branches, and reals
`p ∈ (0, 1]` and `f ∈ (c, 1]` such that the sum of postselected output branches on `M` copies of
`ρ` equals `(p : ℂ) • isotropicState2 f`. -/
theorem exists_finiteRoundLOCC_isotropic_gt_of_isNDistillable
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    {N : ℕ} (hN_dist : IsNDistillable N ρ) {c : ℝ} (hc : c < 1) :
    ∃ (M : ℕ) (_ : 0 < M)
      (circ : Circuit (Geometry.sites Bool) KrausGate
        (bipartiteBasis (Fin M → A) (Fin M → B)) (bipartiteBasis (Fin 2) (Fin 2)))
      (succ : circ.Index → Prop) (_ : DecidablePred succ) (p f : ℝ),
      circ.Forall KrausGate.ev KrausFamily.IsTP ∧
      0 < p ∧ p ≤ 1 ∧ c < f ∧ f ≤ 1 ∧
      (∑ q with succ q,
        ((circ.partyKraus KrausGate.ev q false : Matrix (Fin 2) (Fin M → A) ℂ) ⊗ₖ
            (circ.partyKraus KrausGate.ev q true : Matrix (Fin 2) (Fin M → B) ℂ)) *
          bipartiteCopies M ρ *
          ((circ.partyKraus KrausGate.ev q false : Matrix (Fin 2) (Fin M → A) ℂ) ⊗ₖ
            (circ.partyKraus KrausGate.ev q true : Matrix (Fin 2) (Fin M → B) ℂ))ᴴ) =
        (p : ℂ) • isotropicState2 f := by
  obtain ⟨hN, K_A, K_B, htr, hfrac⟩ :=
    (isNDistillable_iff_exists_localFilter_normalized_bellOverlap_gt_half N hρ).mp hN_dist
  set τ := (K_A ⊗ₖ K_B) * bipartiteCopies N ρ * (K_A ⊗ₖ K_B)ᴴ
  have hτ_psd : τ.PosSemidef :=
    (bipartiteCopies_posSemidef N hρ).mul_mul_conjTranspose_same (K_A ⊗ₖ K_B)
  set F : ℝ := Matrix.maxEntangledOverlap 2 τ / τ.trace.re
  have hF1 : 1 / 2 < F := hfrac
  have hF2 : F ≤ 1 :=
    (div_le_one htr).mpr (Matrix.maxEntangledOverlap_le_trace_re_of_posSemidef hτ_psd)
  obtain ⟨n, hn⟩ := exists_iterate_qubitRecurrence_gt hF1 hF2 hc
  have hfn_le : qubitRecurrence^[n] F ≤ 1 := (iterate_qubitRecurrence_mem_Ioc hF1 hF2 n).2
  let P0 : PostselectedCircuit (Fin N → A) (Fin N → B) (Fin 2) (Fin 2) :=
    (postselectedLocalFilter K_A K_B).comp postselectedIsotropicTwirl
  set α : ℝ := (filterScale K_A) ^ 2 * (filterScale K_B) ^ 2
  have hα_pos : 0 < α := mul_pos (sq_pos_of_pos (filterScale_pos K_A))
    (sq_pos_of_pos (filterScale_pos K_B))
  have hP0_map :
      P0.succMap (bipartiteCopies N ρ) = ((α * τ.trace.re : ℝ) : ℂ) • isotropicState2 F := by
    rw [PostselectedCircuit.succMap_comp, succMap_postselectedLocalFilter,
      PostselectedCircuit.succMap_smul, succMap_postselectedIsotropicTwirl,
      isotropicTwirl12_map_of_posSemidef hτ_psd htr, smul_smul, smul_smul]
    congr 1
    dsimp only [α]
    push_cast
    ring
  have hblock : ∀ k : ℕ,
      ∃ (Q : PostselectedCircuit (Fin (2 ^ k * N) → A) (Fin (2 ^ k * N) → B)
          (Fin (2 ^ k) → Fin 2) (Fin (2 ^ k) → Fin 2)),
        Q.succMap (bipartiteCopies (2 ^ k * N) ρ) =
          bipartiteCopies (2 ^ k) (P0.succMap (bipartiteCopies N ρ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨P0.reindex
        (castCopiesEquiv (one_mul N) A) (castCopiesEquiv (one_mul N) B)
        (Equiv.funUnique (Fin 1) (Fin 2)).symm (Equiv.funUnique (Fin 1) (Fin 2)).symm, ?_⟩
      rw [PostselectedCircuit.succMap_reindex]
      have hsub : (bipartiteCopies (2 ^ 0 * N) ρ).submatrix
          (Equiv.prodCongr (castCopiesEquiv (one_mul N) A).symm
            (castCopiesEquiv (one_mul N) B).symm)
          (Equiv.prodCongr (castCopiesEquiv (one_mul N) A).symm
            (castCopiesEquiv (one_mul N) B).symm) = bipartiteCopies N ρ := by
        change (bipartiteCopies (1 * N) ρ).submatrix
          (Equiv.prodCongr (castCopiesEquiv (one_mul N) A).symm
            (castCopiesEquiv (one_mul N) B).symm)
          (Equiv.prodCongr (castCopiesEquiv (one_mul N) A).symm
            (castCopiesEquiv (one_mul N) B).symm) = bipartiteCopies N ρ
        rw [bipartiteCopies_cast_eq_submatrix (one_mul N) ρ]
        ext ⟨xA, xB⟩ ⟨yA, yB⟩; simp
      rw [hsub]
      ext ⟨xA, xB⟩ ⟨yA, yB⟩
      simp [bipartiteCopies_apply]
    | succ k ih =>
      obtain ⟨Qk, hQk⟩ := ih
      have hmul : 2 ^ (k + 1) * N = 2 * (2 ^ k * N) := by ring
      let splitInA : (Fin (2 ^ (k + 1) * N) → A) ≃ (Fin 2 → Fin (2 ^ k * N) → A) :=
        (castCopiesEquiv hmul A).trans (flattenCopiesEquiv 2 (2 ^ k * N) A)
      let splitInB : (Fin (2 ^ (k + 1) * N) → B) ≃ (Fin 2 → Fin (2 ^ k * N) → B) :=
        (castCopiesEquiv hmul B).trans (flattenCopiesEquiv 2 (2 ^ k * N) B)
      let mergeOutA : (Fin 2 → Fin (2 ^ k) → Fin 2) ≃ (Fin (2 ^ (k + 1)) → Fin 2) :=
        (flattenCopiesEquiv 2 (2 ^ k) (Fin 2)).symm.trans (castCopiesEquiv (pow_succ' 2 k) _).symm
      let mergeOutB : (Fin 2 → Fin (2 ^ k) → Fin 2) ≃ (Fin (2 ^ (k + 1)) → Fin 2) :=
        (flattenCopiesEquiv 2 (2 ^ k) (Fin 2)).symm.trans (castCopiesEquiv (pow_succ' 2 k) _).symm
      refine ⟨Qk.tensorTwo.reindex splitInA splitInB mergeOutA mergeOutB, ?_⟩
      rw [PostselectedCircuit.succMap_reindex]
      have hsub : (bipartiteCopies (2 ^ (k + 1) * N) ρ).submatrix
          (Equiv.prodCongr splitInA.symm splitInB.symm)
          (Equiv.prodCongr splitInA.symm splitInB.symm) =
          bipartiteCopies 2 (bipartiteCopies (2 ^ k * N) ρ) := by
        rw [bipartiteCopies_cast_eq_submatrix hmul ρ, bipartiteCopies_mul_eq_submatrix]
        ext ⟨xA, xB⟩ ⟨yA, yB⟩; simp [splitInA, splitInB]
      rw [hsub, PostselectedCircuit.succMap_tensorTwo, hQk]
      rw [bipartiteCopies_cast_eq_submatrix (pow_succ' 2 k) (P0.succMap (bipartiteCopies N ρ)),
        bipartiteCopies_mul_eq_submatrix]
      ext ⟨xA, xB⟩ ⟨yA, yB⟩
      simp [mergeOutA, mergeOutB]
  obtain ⟨Qn, hQn⟩ := hblock n
  let P := Qn.comp (PostselectedCircuit.iterBinary postselectedRecurrenceStep n)
  obtain ⟨s, hs, hiter⟩ := exists_pos_smul_postselectedIterRecurrence n F
  set p : ℝ := (α * τ.trace.re) ^ (2 ^ n) * s
  have hp_pos : 0 < p := mul_pos (pow_pos (mul_pos hα_pos htr) _) hs
  have hPmap : P.succMap (bipartiteCopies (2 ^ n * N) ρ) =
      (p : ℂ) • isotropicState2 (qubitRecurrence^[n] F) := by
    rw [PostselectedCircuit.succMap_comp, hQn, hP0_map]
    have hsmul :
        bipartiteCopies (2 ^ n) (((α * τ.trace.re : ℝ) : ℂ) • isotropicState2 F) =
          (((α * τ.trace.re : ℝ) : ℂ) ^ (2 ^ n)) •
            bipartiteCopies (2 ^ n) (isotropicState2 F) := by
      ext ⟨xA, xB⟩ ⟨yA, yB⟩
      simp [bipartiteCopies_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    rw [hsmul, PostselectedCircuit.succMap_smul, hiter, smul_smul]
    congr 1
    dsimp only [p]
    push_cast
    ring
  have hp_le : p ≤ 1 := by
    have hfail_psd : (P.failMap (bipartiteCopies (2 ^ n * N) ρ)).PosSemidef := by
      rw [PostselectedCircuit.failMap]
      refine Matrix.posSemidef_sum _ fun q _ ↦ ?_
      exact (bipartiteCopies_posSemidef (2 ^ n * N) hρ).mul_mul_conjTranspose_same _
    have hfail_nonneg : 0 ≤ (P.failMap (bipartiteCopies (2 ^ n * N) ρ)).trace.re :=
      (Complex.nonneg_iff.mp hfail_psd.trace_nonneg).1
    have hsum_tr :=
      congrArg Complex.re (P.trace_succMap_add_failMap (bipartiteCopies (2 ^ n * N) ρ))
    rw [hPmap, Matrix.trace_smul, trace_isotropicState2, smul_eq_mul, mul_one,
      trace_bipartiteCopies_eq_one _ hρtr, Complex.add_re, Complex.ofReal_re,
      Complex.one_re] at hsum_tr
    linarith
  exact ⟨2 ^ n * N, Nat.mul_pos (pow_pos two_pos n) hN, P.circuit, P.succ, P.decSucc,
    p, qubitRecurrence^[n] F, P.isTP, hp_pos, hp_le, hn, hfn_le, hPmap⟩

end InternalRecurrence

end QuantumCircuit
