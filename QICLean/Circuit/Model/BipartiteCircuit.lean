/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.BipartiteChoi
public import QICLean.Channel.Entanglement.SeparableOperationTensor
public import QICLean.Circuit.Core.TensorRight
public import QICLean.Circuit.Model.Distillation

/-!
# Bipartite adaptive circuit combinators

This module develops party-major combinators for finite-round bipartite LOCC circuits modeled on
`Circuit (Geometry.sites Bool) KrausGate` with site-basis family `bipartiteBasis A B`:

* `QuantumCircuit.isBipartiteFiniteRoundLOCC_toSeparableOperation` — any locally trace-preserving
  bipartite circuit belongs to `IsBipartiteFiniteRoundLOCC`.
* `QuantumCircuit.toSeparableOperation_map_append` and
  `QuantumCircuit.toSeparableOperation_map_comp` — branchwise and sequential map identities for
  adaptive bipartite circuits.
* `QuantumCircuit.bipartiteOnsiteLayer`, `QuantumCircuit.bipartiteOnsiteIndexEquiv` — one-round
  onsite bipartite LOCC layer and its outcome equivalence.
* `QuantumCircuit.bipartiteReindexCircuit` — local unitary permutation circuit along equivalences
  on Alice and Bob.
* `QuantumCircuit.bipartiteTensorRight`, `QuantumCircuit.bipartiteTensorRightIndexEquiv`,
  `QuantumCircuit.branchMap_bipartiteTensorRight` — embedding a bipartite circuit on the left
  factor alongside idle local spectator registers.
-/

@[expose] public section

open Matrix ManyBody QuantumInfo
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace QuantumCircuit

/-! ### Regrouping copies -/

/-- Equivalence splitting `Fin (k + rem) → X` into prefix and suffix copy tuples. -/
def splitAddCopiesEquiv (k rem : ℕ) (X : Type) :
    (Fin (k + rem) → X) ≃ (Fin k → X) × (Fin rem → X) where
  toFun f := (fun i ↦ f (Fin.castAdd rem i), fun j ↦ f (Fin.natAdd k j))
  invFun p i :=
    if h : (i : ℕ) < k then p.1 ⟨i, h⟩ else p.2 ⟨i - k, by omega⟩
  left_inv f := funext fun i ↦ by
    by_cases h : (i : ℕ) < k
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    refine Prod.ext (funext fun i ↦ by simp [i.isLt]) (funext fun j ↦ ?_)
    have hnot : ¬(k + (j : ℕ) < k) := by omega
    simp [hnot]

/-- Changing the number of copies along an equality. -/
theorem bipartiteCopies_submatrix_cast_symm {A B : Type} {m n : ℕ} (h : m = n)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (bipartiteCopies m ρ).submatrix
        (Equiv.prodCongr (castCopiesEquiv h A).symm (castCopiesEquiv h B).symm)
        (Equiv.prodCongr (castCopiesEquiv h A).symm (castCopiesEquiv h B).symm) =
      bipartiteCopies n ρ := by
  rw [bipartiteCopies_cast_eq_submatrix h ρ]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp

/-- `m * n` copies are `m` copies of `n` copies. -/
theorem bipartiteCopies_submatrix_cast_flatten_symm {A B : Type} {l m n : ℕ} (h : l = m * n)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (bipartiteCopies l ρ).submatrix
        (Equiv.prodCongr ((castCopiesEquiv h A).trans (flattenCopiesEquiv m n A)).symm
          ((castCopiesEquiv h B).trans (flattenCopiesEquiv m n B)).symm)
        (Equiv.prodCongr ((castCopiesEquiv h A).trans (flattenCopiesEquiv m n A)).symm
          ((castCopiesEquiv h B).trans (flattenCopiesEquiv m n B)).symm) =
      bipartiteCopies m (bipartiteCopies n ρ) := by
  rw [bipartiteCopies_cast_eq_submatrix h ρ, bipartiteCopies_mul_eq_submatrix]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp

/-- `k + rem` copies are `k` copies next to `rem` copies. -/
theorem bipartiteCopies_submatrix_splitAdd_symm {A B : Type} (k rem : ℕ)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (bipartiteCopies (k + rem) ρ).submatrix
        (Equiv.prodCongr (splitAddCopiesEquiv k rem A).symm (splitAddCopiesEquiv k rem B).symm)
        (Equiv.prodCongr (splitAddCopiesEquiv k rem A).symm (splitAddCopiesEquiv k rem B).symm) =
      bipartiteTensor (bipartiteCopies k ρ) (bipartiteCopies rem ρ) := by
  ext ⟨⟨x1A, x2A⟩, ⟨x1B, x2B⟩⟩ ⟨⟨y1A, y2A⟩, ⟨y1B, y2B⟩⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
    bipartiteCopies_apply, bipartiteTensor_apply]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ by simp [splitAddCopiesEquiv, i.isLt]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnot : ¬(k + (j : ℕ) < k) := by omega
    simp [splitAddCopiesEquiv, hnot]

/-! ### Circuits of the two parties -/

/-- Any locally trace-preserving bipartite circuit on `Geometry.sites Bool` belongs to
`IsBipartiteFiniteRoundLOCC`. -/
theorem isBipartiteFiniteRoundLOCC_toSeparableOperation {A B Aout Bout : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    (c : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis A B) (bipartiteBasis Aout Bout))
    (hTP : c.Forall KrausGate.ev KrausFamily.IsTP) :
    IsBipartiteFiniteRoundLOCC (c.toSeparableOperation KrausGate.ev).map :=
  ⟨c.map KrausGate.ev, isFiniteRoundLOCC_iff.mpr ⟨c, hTP, rfl⟩,
    c.toSeparableOperation_map KrausGate.ev⟩

/-- Party-major map of `c.append k`: sum over branches `p` of `c` of the continuation `k p`
applied to the `p`-th post-measurement branch of `c`. -/
theorem toSeparableOperation_map_append {A B Am Bm Aout Bout : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Am] [DecidableEq Am] [Fintype Bm] [DecidableEq Bm]
    [Finite Aout] [Finite Bout]
    (c : Circuit (Geometry.sites Bool) KrausGate (bipartiteBasis A B) (bipartiteBasis Am Bm))
    (k : c.Index → Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis Am Bm) (bipartiteBasis Aout Bout))
    (ρ : Matrix (A × B) (A × B) ℂ) :
    ((c.append k).toSeparableOperation KrausGate.ev).map ρ =
      ∑ p : c.Index,
        ((k p).toSeparableOperation KrausGate.ev).map
          (((c.partyKraus KrausGate.ev p false : Matrix Am A ℂ) ⊗ₖ
              (c.partyKraus KrausGate.ev p true : Matrix Bm B ℂ)) * ρ *
            ((c.partyKraus KrausGate.ev p false : Matrix Am A ℂ) ⊗ₖ
              (c.partyKraus KrausGate.ev p true : Matrix Bm B ℂ))ᴴ) := by
  let _ : Fintype Aout := Fintype.ofFinite Aout
  let _ : Fintype Bout := Fintype.ofFinite Bout
  rw [Circuit.toSeparableOperation_map, Circuit.map_append, Matrix.submatrix_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Circuit.toSeparableOperation_map]
  let Mid := Config (bipartiteBasis Am Bm)
  apply congrArg (fun M : Matrix Mid Mid ℂ ↦
    ((k p).map KrausGate.ev M).submatrix (boolConfigEquiv (bipartiteBasis Aout Bout)).symm
      (boolConfigEquiv (bipartiteBasis Aout Bout)).symm)
  have hK : c.kraus KrausGate.ev p =
      ((c.partyKraus KrausGate.ev p false : Matrix Am A ℂ) ⊗ₖ
          (c.partyKraus KrausGate.ev p true : Matrix Bm B ℂ)).submatrix
        (boolConfigEquiv (bipartiteBasis Am Bm)) (boolConfigEquiv (bipartiteBasis A B)) := by
    have h := c.toSeparableOperation_op KrausGate.ev p
    change ((c.partyKraus KrausGate.ev p false : Matrix Am A ℂ) ⊗ₖ
      (c.partyKraus KrausGate.ev p true : Matrix Bm B ℂ)) = _ at h
    have hreindex := congrArg (fun M : Matrix (Am × Bm) (A × B) ℂ ↦
      M.submatrix (boolConfigEquiv (bipartiteBasis Am Bm)) (boolConfigEquiv (bipartiteBasis A B))) h
    simpa only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] using
      hreindex.symm
  rw [hK, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- Party-major map of `c.comp c'` is the composition of their party-major maps. -/
theorem toSeparableOperation_map_comp {A B Am Bm Aout Bout : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Am] [DecidableEq Am] [Fintype Bm] [DecidableEq Bm]
    [Finite Aout] [Finite Bout]
    (c : Circuit (Geometry.sites Bool) KrausGate (bipartiteBasis A B) (bipartiteBasis Am Bm))
    (c' : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis Am Bm) (bipartiteBasis Aout Bout))
    (ρ : Matrix (A × B) (A × B) ℂ) :
    ((c.comp c').toSeparableOperation KrausGate.ev).map ρ =
      (c'.toSeparableOperation KrausGate.ev).map
        ((c.toSeparableOperation KrausGate.ev).map ρ) := by
  rw [Circuit.comp, toSeparableOperation_map_append, ← map_sum]
  rfl

/-- One-layer bipartite onsite LOCC layer applying `KA` on Alice (`false`) and `KB` on Bob
(`true`). -/
def bipartiteOnsiteLayer {A B Aout Bout : Type}
    (KA : KrausFamily A Aout) (KB : KrausFamily B Bout) :
    Layer (Geometry.sites Bool) KrausGate (bipartiteBasis A B) (bipartiteBasis Aout Bout) :=
  Layer.ofOnsite fun b ↦ match b with
    | false => KA
    | true => KB

/-- Outcome equivalence between `(bipartiteOnsiteLayer KA KB).Index` and `KA.Index × KB.Index`. -/
def bipartiteOnsiteIndexEquiv {A B Aout Bout : Type}
    (KA : KrausFamily A Aout) (KB : KrausFamily B Bout) :
    (bipartiteOnsiteLayer KA KB).Index ≃ KA.Index × KB.Index where
  toFun i :=
    (i.2 ⟨false, by simp [bipartiteOnsiteLayer, Layer.ofOnsite]⟩,
     i.2 ⟨true, by simp [bipartiteOnsiteLayer, Layer.ofOnsite]⟩)
  invFun p :=
    (fun b ↦ absurd b.property (Finset.notMem_empty _),
     fun s ↦ match s with
       | ⟨false, _⟩ => p.1
       | ⟨true, _⟩ => p.2)
  left_inv i := by
    refine Prod.ext (funext fun b ↦ absurd b.property (Finset.notMem_empty _)) (funext fun s ↦ ?_)
    rcases s with ⟨b, hb⟩
    cases b <;> rfl
  right_inv _ := rfl

theorem forall_isTP_bipartiteOnsiteLayer {A B Aout Bout : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    {KA : KrausFamily A Aout} {KB : KrausFamily B Bout}
    (hA : KA.IsTP) (hB : KB.IsTP) :
    (bipartiteOnsiteLayer KA KB).Forall KrausGate.ev KrausFamily.IsTP := by
  refine ⟨fun b ↦ absurd b.property (Finset.notMem_empty _), fun s ↦ ?_⟩
  rcases s with ⟨b, hb⟩
  cases b
  · exact hA
  · exact hB

theorem siteKraus_bipartiteOnsiteLayer_false {A B Aout Bout : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    (KA : KrausFamily A Aout) (KB : KrausFamily B Bout)
    (i : (bipartiteOnsiteLayer KA KB).Index) :
    (bipartiteOnsiteLayer KA KB).siteKraus KrausGate.ev i false =
      KA.op (bipartiteOnsiteIndexEquiv KA KB i).1 := by
  simp only [Layer.siteKraus, bipartiteOnsiteLayer, Layer.ofOnsite, bipartiteOnsiteIndexEquiv]
  rfl

theorem siteKraus_bipartiteOnsiteLayer_true {A B Aout Bout : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    (KA : KrausFamily A Aout) (KB : KrausFamily B Bout)
    (i : (bipartiteOnsiteLayer KA KB).Index) :
    (bipartiteOnsiteLayer KA KB).siteKraus KrausGate.ev i true =
      KB.op (bipartiteOnsiteIndexEquiv KA KB i).2 := by
  simp only [Layer.siteKraus, bipartiteOnsiteLayer, Layer.ofOnsite, bipartiteOnsiteIndexEquiv]
  rfl

/-- Alice's Kraus operator of the one-layer circuit `bipartiteOnsiteLayer KA KB`. -/
theorem partyKraus_bipartiteOnsiteLayer_false {X Y Xout Yout : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Xout] [DecidableEq Xout] [Fintype Yout] [DecidableEq Yout]
    (KA : KrausFamily X Xout) (KB : KrausFamily Y Yout)
    (q : (Circuit.ofLayer (bipartiteOnsiteLayer KA KB)).Index) :
    ((Circuit.ofLayer (bipartiteOnsiteLayer KA KB)).partyKraus KrausGate.ev q false :
      Matrix Xout X ℂ) = KA.op (bipartiteOnsiteIndexEquiv KA KB q.1).1 := by
  change (1 : Matrix Xout Xout ℂ) *
    (bipartiteOnsiteLayer KA KB).siteKraus KrausGate.ev q.1 false = _
  rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_false]

/-- Bob's Kraus operator of the one-layer circuit `bipartiteOnsiteLayer KA KB`. -/
theorem partyKraus_bipartiteOnsiteLayer_true {X Y Xout Yout : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Xout] [DecidableEq Xout] [Fintype Yout] [DecidableEq Yout]
    (KA : KrausFamily X Xout) (KB : KrausFamily Y Yout)
    (q : (Circuit.ofLayer (bipartiteOnsiteLayer KA KB)).Index) :
    ((Circuit.ofLayer (bipartiteOnsiteLayer KA KB)).partyKraus KrausGate.ev q true :
      Matrix Yout Y ℂ) = KB.op (bipartiteOnsiteIndexEquiv KA KB q.1).2 := by
  change (1 : Matrix Yout Yout ℂ) *
    (bipartiteOnsiteLayer KA KB).siteKraus KrausGate.ev q.1 true = _
  rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_true]

/-- Sum over the outcomes of the one-layer circuit `bipartiteOnsiteLayer KA KB`, taken over the
outcomes of the two parties. -/
theorem sum_bipartiteOnsiteLayer_index {X Y Xout Yout M : Type} [AddCommMonoid M]
    [Fintype Xout] [DecidableEq Xout] [Fintype Yout] [DecidableEq Yout]
    (KA : KrausFamily X Xout) (KB : KrausFamily Y Yout)
    (f : (Circuit.ofLayer (G := KrausGate) (bipartiteOnsiteLayer KA KB)).Index → M)
    (g : KA.Index → KB.Index → M)
    (h : ∀ q, f q = g (bipartiteOnsiteIndexEquiv KA KB q.1).1
      (bipartiteOnsiteIndexEquiv KA KB q.1).2) :
    ∑ q, f q = ∑ i, ∑ j, g i j := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ((Equiv.sigmaUnique _ fun _ ↦ Unit).trans
    (bipartiteOnsiteIndexEquiv KA KB)) f (fun p ↦ g p.1 p.2) h

/-- Channel action of a single onsite bipartite layer `bipartiteOnsiteLayer KA KB`. -/
theorem toSeparableOperation_map_bipartiteOnsiteLayer {X Y Xout Yout : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Xout] [DecidableEq Xout] [Fintype Yout] [DecidableEq Yout]
    (KA : KrausFamily X Xout) (KB : KrausFamily Y Yout) (ρ : Matrix (X × Y) (X × Y) ℂ) :
    ((Circuit.ofLayer (bipartiteOnsiteLayer KA KB)).toSeparableOperation KrausGate.ev).map ρ =
      ∑ i : KA.Index, ∑ j : KB.Index,
        (KA.op i ⊗ₖ KB.op j) * ρ * (KA.op i ⊗ₖ KB.op j)ᴴ := by
  rw [SeparableOperation.map_apply]
  refine sum_bipartiteOnsiteLayer_index KA KB _ (fun i j ↦
    (KA.op i ⊗ₖ KB.op j) * ρ * (KA.op i ⊗ₖ KB.op j)ᴴ) fun q ↦ ?_
  rw [← partyKraus_bipartiteOnsiteLayer_false, ← partyKraus_bipartiteOnsiteLayer_true]
  rfl

/-- Channel action of an onsite bipartite layer followed by a circuit chosen from the outcomes of
the two parties. -/
theorem toSeparableOperation_map_bipartiteOnsiteLayer_append {X Y Xm Ym Xout Yout : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Xm] [DecidableEq Xm] [Fintype Ym] [DecidableEq Ym] [Finite Xout] [Finite Yout]
    (KA : KrausFamily X Xm) (KB : KrausFamily Y Ym)
    (k : KA.Index × KB.Index → Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis Xm Ym) (bipartiteBasis Xout Yout)) (ρ : Matrix (X × Y) (X × Y) ℂ) :
    (((Circuit.ofLayer (bipartiteOnsiteLayer KA KB)).append fun q ↦
        k (bipartiteOnsiteIndexEquiv KA KB q.1)).toSeparableOperation KrausGate.ev).map ρ =
      ∑ i : KA.Index, ∑ j : KB.Index, ((k (i, j)).toSeparableOperation KrausGate.ev).map
        ((KA.op i ⊗ₖ KB.op j) * ρ * (KA.op i ⊗ₖ KB.op j)ᴴ) := by
  rw [toSeparableOperation_map_append]
  refine sum_bipartiteOnsiteLayer_index KA KB _ (fun i j ↦
    ((k (i, j)).toSeparableOperation KrausGate.ev).map
      ((KA.op i ⊗ₖ KB.op j) * ρ * (KA.op i ⊗ₖ KB.op j)ᴴ)) fun q ↦ ?_
  rw [partyKraus_bipartiteOnsiteLayer_false, partyKraus_bipartiteOnsiteLayer_true]

/-- The Kraus family with one operator, the permutation matrix of the bijection `e`. -/
def equivKrausFamily {α β : Type} [DecidableEq β] (e : α ≃ β) : KrausFamily α β :=
  KrausFamily.single ((1 : Matrix β β ℂ).submatrix id e)

private theorem isTP_equivKrausFamily {α β : Type}
    [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) : (equivKrausFamily e).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, equivKrausFamily, KrausFamily.effect_single]
  change ((1 : Matrix β β ℂ).submatrix (Equiv.refl β) e)ᴴ *
      (1 : Matrix β β ℂ).submatrix (Equiv.refl β) e = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_one,
    Matrix.mul_one, Matrix.submatrix_one_equiv]

/-- Unitary bipartite reindexing circuit along local equivalences on Alice and Bob. -/
def bipartiteReindexCircuit {A B A' B' : Type}
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (eA : A ≃ A') (eB : B ≃ B') :
    Circuit (Geometry.sites Bool) KrausGate (bipartiteBasis A B) (bipartiteBasis A' B') :=
  Circuit.ofLayer (bipartiteOnsiteLayer (equivKrausFamily eA) (equivKrausFamily eB))

theorem forall_isTP_bipartiteReindexCircuit {A B A' B' : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (eA : A ≃ A') (eB : B ≃ B') :
    (bipartiteReindexCircuit eA eB).Forall KrausGate.ev KrausFamily.IsTP :=
  ⟨forall_isTP_bipartiteOnsiteLayer (isTP_equivKrausFamily eA) (isTP_equivKrausFamily eB),
    fun _ ↦ trivial⟩

theorem toSeparableOperation_map_bipartiteReindexCircuit {A B A' B' : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (eA : A ≃ A') (eB : B ≃ B') (ρ : Matrix (A × B) (A × B) ℂ) :
    ((bipartiteReindexCircuit eA eB).toSeparableOperation KrausGate.ev).map ρ =
      ρ.submatrix (Equiv.prodCongr eA.symm eB.symm) (Equiv.prodCongr eA.symm eB.symm) := by
  rw [bipartiteReindexCircuit, toSeparableOperation_map_bipartiteOnsiteLayer]
  change ∑ _ : Unit, ∑ _ : Unit,
    (((1 : Matrix A' A' ℂ).submatrix id eA) ⊗ₖ ((1 : Matrix B' B' ℂ).submatrix id eB)) * ρ *
      (((1 : Matrix A' A' ℂ).submatrix id eA) ⊗ₖ ((1 : Matrix B' B' ℂ).submatrix id eB))ᴴ = _
  rw [Fintype.sum_unique, Fintype.sum_unique]
  have hK : ((1 : Matrix A' A' ℂ).submatrix id eA) ⊗ₖ ((1 : Matrix B' B' ℂ).submatrix id eB) =
      (1 : Matrix (A' × B') (A' × B') ℂ).submatrix (Equiv.refl _) (Equiv.prodCongr eA eB) := by
    ext ⟨a', b'⟩ ⟨a, b⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      Equiv.refl_apply, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hρ : ρ = (ρ.submatrix (Equiv.prodCongr eA.symm eB.symm)
      (Equiv.prodCongr eA.symm eB.symm)).submatrix
      (Equiv.prodCongr eA eB) (Equiv.prodCongr eA eB) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp
  conv_lhs => rw [hK, hρ]
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv,
    Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.mul_one]
  rfl

/-- The circuit with identity gates that reads the basis `(A × C, B × D)` of the two parties as the
product of the bases `(A, B)` and `(C, D)`. -/
def splitProdBasisCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (A × C) (B × D))
      (fun b ↦ bipartiteBasis A B b × bipartiteBasis C D b) :=
  Circuit.ofLayer (Layer.ofOnsite fun b ↦ match b with
    | false => KrausFamily.single (1 : Matrix (A × C) (A × C) ℂ)
    | true => KrausFamily.single (1 : Matrix (B × D) (B × D) ℂ))

/-- The circuit with identity gates that reads the product of the bases `(A, B)` and `(C, D)` of the
two parties as the basis `(A × C, B × D)`. -/
def mergeProdBasisCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    Circuit (Geometry.sites Bool) KrausGate
      (fun b ↦ bipartiteBasis A B b × bipartiteBasis C D b)
      (bipartiteBasis (A × C) (B × D)) :=
  Circuit.ofLayer (Layer.ofOnsite fun b ↦ match b with
    | false => KrausFamily.single (1 : Matrix (A × C) (A × C) ℂ)
    | true => KrausFamily.single (1 : Matrix (B × D) (B × D) ℂ))

private theorem forall_isTP_splitProdBasisCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    (splitProdBasisCircuit A B C D).Forall KrausGate.ev KrausFamily.IsTP := by
  refine ⟨⟨fun b ↦ absurd b.property (Finset.notMem_empty _), fun s ↦ ?_⟩, fun _ ↦ trivial⟩
  rcases s with ⟨b, hb⟩
  cases b <;> exact (KrausFamily.isUnitary_single (one_mem _)).isTP

private theorem forall_isTP_mergeProdBasisCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    (mergeProdBasisCircuit A B C D).Forall KrausGate.ev KrausFamily.IsTP := by
  refine ⟨⟨fun b ↦ absurd b.property (Finset.notMem_empty _), fun s ↦ ?_⟩, fun _ ↦ trivial⟩
  rcases s with ⟨b, hb⟩
  cases b <;> exact (KrausFamily.isUnitary_single (one_mem _)).isTP

private theorem kraus_splitProdBasisCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (p : (splitProdBasisCircuit A B C D).Index) :
    (splitProdBasisCircuit A B C D).kraus KrausGate.ev p =
      Matrix.of fun y x ↦
        if (y false : A × C) = (x false : A × C) ∧ (y true : B × D) = (x true : B × D) then 1
        else 0 := by
  dsimp only [splitProdBasisCircuit] at p ⊢
  ext y x
  rw [Circuit.kraus_ofLayer, Layer.kraus_ofOnsite, Matrix.piKronecker_apply, Matrix.of_apply,
    Fintype.prod_bool, mul_comm]
  simp only [KrausFamily.single, Matrix.one_apply]
  split_ifs <;> simp_all

private theorem kraus_mergeProdBasisCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (p : (mergeProdBasisCircuit A B C D).Index) :
    (mergeProdBasisCircuit A B C D).kraus KrausGate.ev p =
      Matrix.of fun y x ↦
        if (y false : A × C) = (x false : A × C) ∧ (y true : B × D) = (x true : B × D) then 1
        else 0 := by
  dsimp only [mergeProdBasisCircuit] at p ⊢
  ext y x
  rw [Circuit.kraus_ofLayer, Layer.kraus_ofOnsite, Matrix.piKronecker_apply, Matrix.of_apply,
    Fintype.prod_bool, mul_comm]
  simp only [KrausFamily.single, Matrix.one_apply]
  split_ifs <;> simp_all

/-- Tensor a bipartite circuit on the right with idle local spectator registers `C` and `D`. -/
noncomputable def bipartiteTensorRight {A B Aout Bout : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    (c : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis A B) (bipartiteBasis Aout Bout))
    (C D : Type) [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (A × C) (B × D)) (bipartiteBasis (Aout × C) (Bout × D)) :=
  ((splitProdBasisCircuit A B C D).comp (c.tensorRight (bipartiteBasis C D))).comp
    (mergeProdBasisCircuit Aout Bout C D)

/-- Outcome equivalence between `(bipartiteTensorRight c C D).Index` and `c.Index`. -/
noncomputable def bipartiteTensorRightIndexEquiv {A B Aout Bout : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    (c : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis A B) (bipartiteBasis Aout Bout))
    (C D : Type) [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    (bipartiteTensorRight c C D).Index ≃ c.Index := by
  dsimp only [bipartiteTensorRight]
  let cIn := splitProdBasisCircuit A B C D
  let cMid := c.tensorRight (bipartiteBasis C D)
  let cOut := mergeProdBasisCircuit Aout Bout C D
  let pIn : cIn.Index :=
    ⟨(fun b ↦ absurd b.property (Finset.notMem_empty _), fun s ↦ match s with
      | ⟨false, _⟩ => () | ⟨true, _⟩ => ()), ()⟩
  let pOut : cOut.Index :=
    ⟨(fun b ↦ absurd b.property (Finset.notMem_empty _), fun s ↦ match s with
      | ⟨false, _⟩ => () | ⟨true, _⟩ => ()), ()⟩
  refine ((cIn.comp cMid).compIndexEquiv cOut).trans ?_
  refine (Equiv.prodCongr (cIn.compIndexEquiv cMid) (Equiv.refl _)).trans ?_
  exact
    { toFun := fun p ↦ c.mapIndexEquiv (LayerMap.tensorRight (bipartiteBasis C D)) p.1.2
      invFun := fun q ↦
        ((pIn, (c.mapIndexEquiv (LayerMap.tensorRight (bipartiteBasis C D))).symm q), pOut)
      left_inv := by
        rintro ⟨⟨⟨⟨f1, g1⟩, u1⟩, q⟩, ⟨⟨f2, g2⟩, u2⟩⟩
        cases u1; cases u2
        refine Prod.ext (Prod.ext (Sigma.ext ?_ HEq.rfl)
          (Equiv.symm_apply_apply _ _)) (Sigma.ext ?_ HEq.rfl)
        · refine Prod.ext (funext fun b ↦ absurd b.property (Finset.notMem_empty _))
            (funext fun s ↦ ?_)
          rcases s with ⟨b, hb⟩; cases b <;> rfl
        · refine Prod.ext (funext fun b ↦ absurd b.property (Finset.notMem_empty _))
            (funext fun s ↦ ?_)
          rcases s with ⟨b, hb⟩; cases b <;> rfl
      right_inv := fun q ↦ Equiv.apply_symm_apply _ q }

theorem forall_isTP_bipartiteTensorRight {A B Aout Bout C D : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {c : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis A B) (bipartiteBasis Aout Bout)}
    (hTP : c.Forall KrausGate.ev KrausFamily.IsTP) :
    (bipartiteTensorRight c C D).Forall KrausGate.ev KrausFamily.IsTP :=
  ((forall_isTP_splitProdBasisCircuit A B C D).comp _
    (Circuit.forall_isTP_tensorRight (bipartiteBasis C D) hTP)).comp _
    (forall_isTP_mergeProdBasisCircuit Aout Bout C D)

/-- Branchwise action of `bipartiteTensorRight c C D` on a party-grouped tensor product
`bipartiteTensor ρ σ`. -/
theorem branchMap_bipartiteTensorRight {A B Aout Bout C D : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (c : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis A B) (bipartiteBasis Aout Bout))
    (r : (bipartiteTensorRight c C D).Index)
    (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (C × D) (C × D) ℂ) :
    (((bipartiteTensorRight c C D).partyKraus KrausGate.ev r false :
          Matrix (Aout × C) (A × C) ℂ) ⊗ₖ
        ((bipartiteTensorRight c C D).partyKraus KrausGate.ev r true :
          Matrix (Bout × D) (B × D) ℂ)) *
        bipartiteTensor ρ σ *
        (((bipartiteTensorRight c C D).partyKraus KrausGate.ev r false :
            Matrix (Aout × C) (A × C) ℂ) ⊗ₖ
          ((bipartiteTensorRight c C D).partyKraus KrausGate.ev r true :
            Matrix (Bout × D) (B × D) ℂ))ᴴ =
      bipartiteTensor
        (((c.partyKraus KrausGate.ev (bipartiteTensorRightIndexEquiv c C D r) false :
              Matrix Aout A ℂ) ⊗ₖ
            (c.partyKraus KrausGate.ev (bipartiteTensorRightIndexEquiv c C D r) true :
              Matrix Bout B ℂ)) * ρ *
          ((c.partyKraus KrausGate.ev (bipartiteTensorRightIndexEquiv c C D r) false :
              Matrix Aout A ℂ) ⊗ₖ
            (c.partyKraus KrausGate.ev (bipartiteTensorRightIndexEquiv c C D r) true :
              Matrix Bout B ℂ))ᴴ)
        σ := by
  set q := bipartiteTensorRightIndexEquiv c C D r
  set opR : Matrix ((Aout × C) × (Bout × D)) ((A × C) × (B × D)) ℂ :=
    ((bipartiteTensorRight c C D).partyKraus KrausGate.ev r false :
        Matrix (Aout × C) (A × C) ℂ) ⊗ₖ
      ((bipartiteTensorRight c C D).partyKraus KrausGate.ev r true :
        Matrix (Bout × D) (B × D) ℂ)
  set opQ : Matrix (Aout × Bout) (A × B) ℂ :=
    (c.partyKraus KrausGate.ev q false : Matrix Aout A ℂ) ⊗ₖ
      (c.partyKraus KrausGate.ev q true : Matrix Bout B ℂ)
  have hOp : ∀ (a' : Aout) (c' : C) (b' : Bout) (d' : D) (a : A) (c0 : C) (b : B) (d : D),
      opR ((a', c'), (b', d')) ((a, c0), (b, d)) =
        opQ (a', b') (a, b) * (if c' = c0 ∧ d' = d then 1 else 0) := by
    intro a' c' b' d' a c0 b d
    have h1 := (bipartiteTensorRight c C D).toSeparableOperation_op KrausGate.ev r
    have h2 := c.toSeparableOperation_op KrausGate.ev q
    change ((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).toKrausFamily.op r
      ((a', c'), (b', d')) ((a, c0), (b, d)) = _
    rw [h1, Matrix.submatrix_apply]
    have hkraus : (bipartiteTensorRight c C D).kraus KrausGate.ev r =
        (Matrix.of fun y x ↦
          if (y false : Aout × C) = (x false : Aout × C) ∧
              (y true : Bout × D) = (x true : Bout × D) then (1 : ℂ) else 0) *
          (((c.kraus KrausGate.ev q ⊗ₖ (1 : Matrix (Config (bipartiteBasis C D))
                (Config (bipartiteBasis C D)) ℂ)).submatrix
              (Equiv.arrowProdEquivProdArrow Bool (bipartiteBasis Aout Bout) (bipartiteBasis C D))
              (Equiv.arrowProdEquivProdArrow Bool (bipartiteBasis A B) (bipartiteBasis C D))) *
            (Matrix.of fun y x ↦
              if (y false : A × C) = (x false : A × C) ∧
                  (y true : B × D) = (x true : B × D) then (1 : ℂ) else 0)) := by
      dsimp only [bipartiteTensorRight, q, bipartiteTensorRightIndexEquiv] at r ⊢
      rw [Circuit.kraus_comp, Circuit.kraus_comp, kraus_mergeProdBasisCircuit,
        kraus_splitProdBasisCircuit, Circuit.kraus_tensorRight]
      rfl
    rw [hkraus]
    let y0 : Config (fun s ↦ bipartiteBasis Aout Bout s × bipartiteBasis C D s) :=
      fun s ↦ match s with | false => (a', c') | true => (b', d')
    let x0 : Config (fun s ↦ bipartiteBasis A B s × bipartiteBasis C D s) :=
      fun s ↦ match s with | false => (a, c0) | true => (b, d)
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single y0]
    · rw [Finset.sum_eq_single x0]
      · simp only [y0, x0, boolConfigEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, and_self, one_mul,
          mul_one, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          Equiv.arrowProdEquivProdArrow_apply, Matrix.one_apply]
        have hy1 : (fun s ↦ (y0 s).1) =
            (boolConfigEquiv (bipartiteBasis Aout Bout)).symm (a', b') := by
          funext s; cases s <;> rfl
        have hx1 : (fun s ↦ (x0 s).1) =
            (boolConfigEquiv (bipartiteBasis A B)).symm (a, b) := by
          funext s; cases s <;> rfl
        have hPentry : c.kraus KrausGate.ev q (fun s ↦ (y0 s).1) (fun s ↦ (x0 s).1) =
            opQ (a', b') (a, b) := by
          rw [hy1, hx1]
          have h := congrFun (congrFun h2 (a', b')) (a, b)
          simpa [opQ, Circuit.toSeparableOperation] using h.symm
        have hCeq : ((fun s : Bool ↦ (y0 s).2) = (fun s : Bool ↦ (x0 s).2)) ↔
            (c' = c0 ∧ d' = d) := by
          constructor
          · intro h; exact ⟨congrFun h false, congrFun h true⟩
          · rintro ⟨rfl, rfl⟩; funext s; cases s <;> rfl
        rw [hPentry]
        congr 1
        exact if_congr hCeq rfl rfl
      · intro x _ hx
        have hne : ¬((x false : A × C) =
            ((boolConfigEquiv (bipartiteBasis (A × C) (B × D))).symm
              ((a, c0), (b, d)) false : A × C) ∧
            (x true : B × D) =
            ((boolConfigEquiv (bipartiteBasis (A × C) (B × D))).symm
              ((a, c0), (b, d)) true : B × D)) := by
          rintro ⟨hf, ht⟩
          apply hx
          funext s; cases s
          · exact hf
          · exact ht
        simp [hne]
      · simp
    · intro y _ hy
      have hne : ¬(((boolConfigEquiv (bipartiteBasis (Aout × C) (Bout × D))).symm
          ((a', c'), (b', d')) false : Aout × C) = (y false : Aout × C) ∧
          ((boolConfigEquiv (bipartiteBasis (Aout × C) (Bout × D))).symm
          ((a', c'), (b', d')) true : Bout × D) = (y true : Bout × D)) := by
        rintro ⟨hf, ht⟩
        apply hy
        funext s; cases s
        · exact hf.symm
        · exact ht.symm
      simp [hne]
    · simp
  ext ⟨⟨a', c'⟩, ⟨b', d'⟩⟩ ⟨⟨a'', c''⟩, ⟨b'', d''⟩⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bipartiteTensor_apply,
    Fintype.sum_prod_type]
  have hrow : ∀ (xA : A) (xC : C) (xB : B) (xD : D),
      (∑ pA : A, ∑ pC : C, ∑ pB : B, ∑ pD : D,
        opR ((a', c'), (b', d')) ((pA, pC), (pB, pD)) *
          (ρ (pA, pB) (xA, xB) * σ (pC, pD) (xC, xD))) =
      (∑ pA : A, ∑ pB : B, opQ (a', b') (pA, pB) * ρ (pA, pB) (xA, xB)) *
        σ (c', d') (xC, xD) := by
    intro xA xC xB xD
    simp_rw [hOp]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun pA _ ↦ ?_
    rw [Finset.sum_eq_single c']
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun pB _ ↦ ?_
      rw [Finset.sum_eq_single d']
      · simp; ring
      · intro pD _ hpD; simp [Ne.symm hpD]
      · simp
    · intro pC _ hpC
      refine Finset.sum_eq_zero fun pB _ ↦ Finset.sum_eq_zero fun pD _ ↦ ?_
      simp [Ne.symm hpC]
    · simp
  simp_rw [hrow, hOp]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun xA _ ↦ ?_
  rw [Finset.sum_eq_single c'']
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun xB _ ↦ ?_
    rw [Finset.sum_eq_single d'']
    · simp; ring
    · intro xD _ hxD; simp [Ne.symm hxD]
    · simp
  · intro xC _ hxC
    refine Finset.sum_eq_zero fun xB _ ↦ Finset.sum_eq_zero fun xD _ ↦ ?_
    simp [Ne.symm hxC]
  · simp

/-- Channel action of `bipartiteTensorRight c C D` on a party-grouped tensor product. -/
theorem toSeparableOperation_map_bipartiteTensorRight {A B Aout Bout C D : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (c : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis A B) (bipartiteBasis Aout Bout))
    (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (C × D) (C × D) ℂ) :
    ((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).map (bipartiteTensor ρ σ) =
      bipartiteTensor ((c.toSeparableOperation KrausGate.ev).map ρ) σ := by
  rw [SeparableOperation.map_apply]
  have hsum :
      (∑ r : ((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).Index,
        (((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).left r ⊗ₖ
          ((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).right r) *
          bipartiteTensor ρ σ *
        (((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).left r ⊗ₖ
          ((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).right r)ᴴ) =
      ∑ r : (bipartiteTensorRight c C D).Index,
        bipartiteTensor
          ((c.partyKraus KrausGate.ev ((bipartiteTensorRightIndexEquiv c C D) r) false ⊗ₖ
            c.partyKraus KrausGate.ev ((bipartiteTensorRightIndexEquiv c C D) r) true) * ρ *
          (c.partyKraus KrausGate.ev ((bipartiteTensorRightIndexEquiv c C D) r) false ⊗ₖ
            c.partyKraus KrausGate.ev ((bipartiteTensorRightIndexEquiv c C D) r) true)ᴴ) σ :=
    Finset.sum_congr rfl fun r _ ↦ branchMap_bipartiteTensorRight c r ρ σ
  rw [hsum, ← (bipartiteTensorRightIndexEquiv c C D).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  ext ⟨⟨a', c'⟩, ⟨b', d'⟩⟩ ⟨⟨a'', c''⟩, ⟨b'', d''⟩⟩
  simp only [Matrix.sum_apply, bipartiteTensor_apply, SeparableOperation.map_apply, Finset.sum_mul]
  rfl

/-! ### Finite-round LOCC maps -/

namespace IsBipartiteFiniteRoundLOCC

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- A finite-round LOCC map is the map of a trace-preserving circuit of the two parties. -/
theorem exists_circuit {Φ : BipartiteSuperoperator A B C D} (h : IsBipartiteFiniteRoundLOCC Φ) :
    ∃ c : Circuit (Geometry.sites Bool) KrausGate (bipartiteBasis A B) (bipartiteBasis C D),
      c.Forall KrausGate.ev KrausFamily.IsTP ∧ (c.toSeparableOperation KrausGate.ev).map = Φ := by
  obtain ⟨_, hΨ, hΦ⟩ := h
  obtain ⟨c, hc, rfl⟩ := isFiniteRoundLOCC_iff.mp hΨ
  exact ⟨c, hc, LinearMap.ext fun X ↦ (c.toSeparableOperation_map KrausGate.ev X).trans (hΦ X).symm⟩

/-- Finite-round LOCC maps compose. -/
theorem comp {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    {Ψ : BipartiteSuperoperator C D A' B'} {Φ : BipartiteSuperoperator A B C D}
    (hΨ : IsBipartiteFiniteRoundLOCC Ψ) (hΦ : IsBipartiteFiniteRoundLOCC Φ) :
    IsBipartiteFiniteRoundLOCC (Ψ ∘ₗ Φ) := by
  obtain ⟨c, hc, rfl⟩ := hΦ.exists_circuit
  obtain ⟨c', hc', rfl⟩ := hΨ.exists_circuit
  convert isBipartiteFiniteRoundLOCC_toSeparableOperation (c.comp c') (hc.comp _ hc')
  exact LinearMap.ext fun X ↦ (toSeparableOperation_map_comp c c' X).symm

/-- A finite-round LOCC map does not increase the trace norm. -/
theorem traceNorm_map_le {Φ : BipartiteSuperoperator A B C D} (h : IsBipartiteFiniteRoundLOCC Φ)
    (X : Matrix (A × B) (A × B) ℂ) : (Φ X).traceNorm ≤ X.traceNorm := by
  obtain ⟨c, hc, rfl⟩ := h.exists_circuit
  exact (c.isTP_toSeparableOperation KrausGate.ev hc).traceNorm_map_le X

/-- A finite-round LOCC map preserves the trace. -/
theorem trace_map {Φ : BipartiteSuperoperator A B C D} (h : IsBipartiteFiniteRoundLOCC Φ)
    (X : Matrix (A × B) (A × B) ℂ) : (Φ X).trace = X.trace := by
  obtain ⟨c, hc, rfl⟩ := h.exists_circuit
  exact KrausFamily.trace_map (K := (c.toSeparableOperation KrausGate.ev).toKrausFamily)
    (c.isTP_toSeparableOperation KrausGate.ev hc) X

/-- A finite-round LOCC map preserves positivity. -/
theorem posSemidef_map {Φ : BipartiteSuperoperator A B C D} (h : IsBipartiteFiniteRoundLOCC Φ)
    {X : Matrix (A × B) (A × B) ℂ} (hX : X.PosSemidef) : (Φ X).PosSemidef := by
  obtain ⟨c, -, rfl⟩ := h.exists_circuit
  rw [SeparableOperation.map_apply]
  exact Matrix.posSemidef_sum _ fun i _ ↦ hX.mul_mul_conjTranspose_same _

/-- Relabelling the local bases is a finite-round LOCC map. -/
theorem exists_submatrix (e : A ≃ C) (f : B ≃ D) :
    ∃ Φ : BipartiteSuperoperator A B C D, IsBipartiteFiniteRoundLOCC Φ ∧
      ∀ X, Φ X = X.submatrix (e.symm.prodCongr f.symm) (e.symm.prodCongr f.symm) :=
  ⟨_, isBipartiteFiniteRoundLOCC_toSeparableOperation _ (forall_isTP_bipartiteReindexCircuit e f),
    toSeparableOperation_map_bipartiteReindexCircuit e f⟩

/-- Two finite-round LOCC maps act side by side by a finite-round LOCC map. -/
theorem exists_bipartiteTensor {A₁ B₁ C₁ D₁ : Type} [Fintype A₁] [DecidableEq A₁]
    [Fintype B₁] [DecidableEq B₁] [Fintype C₁] [DecidableEq C₁] [Fintype D₁] [DecidableEq D₁]
    {Φ : BipartiteSuperoperator A B C D} {Ψ : BipartiteSuperoperator A₁ B₁ C₁ D₁}
    (hΦ : IsBipartiteFiniteRoundLOCC Φ) (hΨ : IsBipartiteFiniteRoundLOCC Ψ) :
    ∃ Θ : BipartiteSuperoperator (A × A₁) (B × B₁) (C × C₁) (D × D₁),
      IsBipartiteFiniteRoundLOCC Θ ∧
        ∀ X Y, Θ (bipartiteTensor X Y) = bipartiteTensor (Φ X) (Ψ Y) := by
  obtain ⟨c, hc, rfl⟩ := hΦ.exists_circuit
  obtain ⟨c', hc', rfl⟩ := hΨ.exists_circuit
  obtain ⟨S₁, hS₁, h₁⟩ := exists_submatrix (Equiv.prodComm C A₁) (Equiv.prodComm D B₁)
  obtain ⟨S₂, hS₂, h₂⟩ := exists_submatrix (Equiv.prodComm C₁ C) (Equiv.prodComm D₁ D)
  refine ⟨_, hS₂.comp ((isBipartiteFiniteRoundLOCC_toSeparableOperation _
    (forall_isTP_bipartiteTensorRight hc')).comp (hS₁.comp
      (isBipartiteFiniteRoundLOCC_toSeparableOperation _
        (forall_isTP_bipartiteTensorRight hc)))), fun X Y ↦ ?_⟩
  simp only [LinearMap.comp_apply]
  rw [toSeparableOperation_map_bipartiteTensorRight, h₁]
  have hswap : ∀ {A B C D : Type} (M : Matrix (A × B) (A × B) ℂ) (N : Matrix (C × D) (C × D) ℂ),
      (bipartiteTensor M N).submatrix
        ((Equiv.prodComm A C).symm.prodCongr (Equiv.prodComm B D).symm)
        ((Equiv.prodComm A C).symm.prodCongr (Equiv.prodComm B D).symm) = bipartiteTensor N M :=
    fun M N ↦ by
      ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
      simp [bipartiteTensor_apply, mul_comm]
  rw [hswap, toSeparableOperation_map_bipartiteTensorRight, h₂, hswap]

end IsBipartiteFiniteRoundLOCC

end QuantumCircuit
