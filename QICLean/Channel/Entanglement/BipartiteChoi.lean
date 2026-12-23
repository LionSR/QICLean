/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ChoiCertificate
public import QICLean.Channel.Entanglement.SeparableOperationPreservation

/-!
# Bipartite Choi–Jamiołkowski isomorphism and local Bell-contraction implementation

This module builds the party-grouped bipartite Choi–Jamiołkowski representation directly as a
coordinate reindexing of QICLean's canonical unnormalized rectangular Choi isomorphism
`Matrix.rectangularChoiLinearEquiv` (from `QICLean.Channel.Entanglement.ChoiCertificate`),
following Cirac, Dür, Kraus, and Lewenstein, *Entangling operations and their implementation
using a small amount of entanglement*, Phys. Rev. Lett. 86, 544 (2001) (`arXiv:quant-ph/0007057`,
Eqs. (1)–(8)), and Kraus, Lewenstein, and Cirac, Phys. Rev. A 65, 042327 (2002)
(`arXiv:quant-ph/0110174`, Appendix B).

For a bipartite linear map
`Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (Aout × Bout) (Aout × Bout) ℂ`,
its party-grouped Choi operator `bipartiteChoi Φ` acts on `(Aout × A) × (Bout × B)`
(Alice holding `Aout × A`, Bob holding `Bout × B`):

  `bipartiteChoi Φ ((a', a), (b', b)) ((c', c), (d', d)) = Φ (E_{(a,b),(c,d)}) (a', b') (c', d')`.

On `Fin`-indexed spaces, `bipartiteChoiFin Φ` flattens the local pairs via `finProdFinEquiv` so
that `Matrix.IsSeparable`, `Matrix.IsPPT`, and `Matrix.IsDecomposableWitness` apply directly.

## Main definitions

* `QuantumInfo.bipartiteTensor`, `QuantumInfo.bipartiteTensorFin` — party-grouped tensor product
  `O ⊠ X` on `(A × C) × (B × D)` (and its flattened `Fin` form).
* `QuantumInfo.bipartiteChoiEquiv` — regrouping equivalence between input-first Choi coordinates
  `(A × B) × (Aout × Bout)` and party-grouped coordinates `(Aout × A) × (Bout × B)`.
* `QuantumInfo.bipartiteChoi`, `QuantumInfo.bipartiteChoiLinearEquiv` — party-grouped Choi
  operator and linear equivalence (reindexing `Matrix.rectangularChoiLinearEquiv`).
* `QuantumInfo.bipartiteChoiFin`, `QuantumInfo.bipartiteChoiFinLinearEquiv` — flattened `Fin`
  form of the party-grouped Choi equivalence.
* `QuantumInfo.bellFilter`, `QuantumInfo.bellFilterFin` — local Bell-contraction filter realizing
  `Φ(ρ)` from `ρ ⊠ E_Φ` (CDKL Eq. (6)).

## Main results

* `QuantumInfo.bipartiteChoi_posSemidef_iff_isCPMap`,
  `QuantumInfo.bipartiteChoiFin_posSemidef_iff_isCPMap` — complete positivity iff PSD Choi.
* `QuantumInfo.trace_mul_map_eq_trace_bipartiteTensor_mul_bipartiteChoi` — exact trace duality
  `tr(O · Φ(ρ)) = tr((O ⊠ ρᵀ) · E_Φ)` (CDKL Eq. (8)).
* `QuantumInfo.trace_partialTransposeRight_mul_map_eq` — partial-transpose trace duality
  `tr(O^{T_B} · Φ(ρ)) = tr((O ⊠ ρ^{T_A}) · E_Φ^{T_B})`.
* `QuantumInfo.bellFilter_bipartiteTensor_bipartiteChoi`,
  `QuantumInfo.bellFilterFin_bipartiteTensorFin_bipartiteChoiFin` — local Bell-projection
  implementation `(P_A ⊗ P_B) (ρ ⊠ E_Φ) (P_A ⊗ P_B)ᴴ = Φ(ρ)` (CDKL Eq. (6) / KLC Eq. (B3)).
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace QuantumInfo

/-! ## Section 1: Party-grouped bipartite tensor product `O ⊠ X` -/

section BipartiteTensor

/-- Party-grouped tensor product of two bipartite matrices `O` (on `A × B`) and `X` (on `C × D`),
acting on `(A × C) × (B × D)` with Alice holding `A × C` and Bob holding `B × D`. -/
def bipartiteTensor {A B C D : Type*}
    (O : Matrix (A × B) (A × B) ℂ) (X : Matrix (C × D) (C × D) ℂ) :
    Matrix ((A × C) × (B × D)) ((A × C) × (B × D)) ℂ :=
  fun p q => O (p.1.1, p.2.1) (q.1.1, q.2.1) * X (p.1.2, p.2.2) (q.1.2, q.2.2)

@[simp] theorem bipartiteTensor_apply {A B C D : Type*}
    (O : Matrix (A × B) (A × B) ℂ) (X : Matrix (C × D) (C × D) ℂ)
    (a a' : A) (b b' : B) (c c' : C) (d d' : D) :
    bipartiteTensor O X ((a, c), (b, d)) ((a', c'), (b', d')) =
      O (a, b) (a', b') * X (c, d) (c', d') := rfl

/-- Coordinate regrouping equivalence between `(A × C) × (B × D)` and `(A × B) × (C × D)`. -/
def bipartiteTensorEquiv (A B C D : Type*) : ((A × C) × (B × D)) ≃ ((A × B) × (C × D)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem bipartiteTensor_eq_submatrix_kronecker {A B C D : Type*}
    (O : Matrix (A × B) (A × B) ℂ) (X : Matrix (C × D) (C × D) ℂ) :
    bipartiteTensor O X =
      (O ⊗ₖ X).submatrix (bipartiteTensorEquiv A B C D) (bipartiteTensorEquiv A B C D) := by
  ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
  rfl

theorem bipartiteTensor_posSemidef {A B C D : Type*} [Finite A] [Finite B] [Finite C] [Finite D]
    {O : Matrix (A × B) (A × B) ℂ} {X : Matrix (C × D) (C × D) ℂ}
    (hO : O.PosSemidef) (hX : X.PosSemidef) :
    (bipartiteTensor O X).PosSemidef := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have := Fintype.ofFinite C
  have := Fintype.ofFinite D
  rw [bipartiteTensor_eq_submatrix_kronecker]
  exact (hO.kronecker hX).submatrix (bipartiteTensorEquiv A B C D)

theorem bipartiteTensor_isHermitian {A B C D : Type*}
    {O : Matrix (A × B) (A × B) ℂ} {X : Matrix (C × D) (C × D) ℂ}
    (hO : O.IsHermitian) (hX : X.IsHermitian) :
    (bipartiteTensor O X).IsHermitian := by
  ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
  simp only [Matrix.conjTranspose_apply, bipartiteTensor_apply, star_mul']
  rw [← Matrix.conjTranspose_apply O, hO.eq, ← Matrix.conjTranspose_apply X, hX.eq, mul_comm]

theorem trace_bipartiteTensor {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (O : Matrix (A × B) (A × B) ℂ) (X : Matrix (C × D) (C × D) ℂ) :
    (bipartiteTensor O X).trace = O.trace * X.trace := by
  rw [bipartiteTensor_eq_submatrix_kronecker,
    Matrix.trace_submatrix_equiv (bipartiteTensorEquiv A B C D), Matrix.trace_kronecker]

theorem partialTransposeLeft_bipartiteTensor {A B C D : Type*}
    (O : Matrix (A × B) (A × B) ℂ) (X : Matrix (C × D) (C × D) ℂ) :
    Matrix.partialTransposeLeft (bipartiteTensor O X) =
      bipartiteTensor (Matrix.partialTransposeLeft O) (Matrix.partialTransposeLeft X) := by
  ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
  rfl

/-- The rectangular operator-Schmidt map of a party-grouped tensor product of Choi matrices
acts factorwise on Kronecker products. -/
theorem operatorSchmidtMap_bipartiteTensor {A B C D : Type*}
    [Fintype A] [Fintype C]
    (P : Matrix (A × B) (A × B) ℂ) (R : Matrix (C × D) (C × D) ℂ)
    (X : Matrix A A ℂ) (Y : Matrix C C ℂ) :
    Matrix.operatorSchmidtMap (bipartiteTensor P R) (X ⊗ₖ Y) =
      Matrix.operatorSchmidtMap P X ⊗ₖ Matrix.operatorSchmidtMap R Y := by
  ext ⟨b, d⟩ ⟨b', d'⟩
  simp only [Matrix.operatorSchmidtMap_entry, Matrix.kroneckerMap_apply,
    bipartiteTensor_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a' _ =>
    Finset.sum_congr rfl fun c' _ => by ring

/-- Flattened `Fin`-indexed party-grouped tensor product on `Fin (dA * dC) × Fin (dB * dD)`. -/
def bipartiteTensorFin {dA dB dC dD : ℕ}
    (O : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (X : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ) :
    Matrix (Fin (dA * dC) × Fin (dB * dD)) (Fin (dA * dC) × Fin (dB * dD)) ℂ :=
  (bipartiteTensor O X).submatrix
    (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm)
    (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm)

theorem bipartiteTensorFin_posSemidef {dA dB dC dD : ℕ}
    {O : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {X : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ}
    (hO : O.PosSemidef) (hX : X.PosSemidef) :
    (bipartiteTensorFin O X).PosSemidef :=
  (bipartiteTensor_posSemidef hO hX).submatrix _

theorem bipartiteTensorFin_isHermitian {dA dB dC dD : ℕ}
    {O : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {X : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ}
    (hO : O.IsHermitian) (hX : X.IsHermitian) :
    (bipartiteTensorFin O X).IsHermitian :=
  (bipartiteTensor_isHermitian hO hX).submatrix _

theorem trace_bipartiteTensorFin {dA dB dC dD : ℕ}
    (O : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (X : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ) :
    (bipartiteTensorFin O X).trace = O.trace * X.trace := by
  rw [bipartiteTensorFin, Matrix.trace_submatrix_equiv, trace_bipartiteTensor]

theorem partialTransposeLeft_bipartiteTensorFin {dA dB dC dD : ℕ}
    (O : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (X : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ) :
    partialTransposeLeft (bipartiteTensorFin O X) =
      bipartiteTensorFin (partialTransposeLeft O) (partialTransposeLeft X) := by
  ext ⟨p, q⟩ ⟨p', q'⟩
  simp [bipartiteTensorFin, partialTransposeLeft_apply, bipartiteTensor_apply]

theorem partialTransposeRight_bipartiteTensorFin {dA dB dC dD : ℕ}
    (O : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (X : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ) :
    partialTransposeRight (bipartiteTensorFin O X) =
      bipartiteTensorFin (partialTransposeRight O) (partialTransposeRight X) := by
  ext ⟨p, q⟩ ⟨p', q'⟩
  simp [bipartiteTensorFin, partialTransposeRight_apply, bipartiteTensor_apply]

/-- Second-factor partial transpose is self-adjoint for the trace pairing. -/
theorem trace_partialTransposeRight_mul {d d' : ℕ}
    (X Y : Matrix (Fin d × Fin d') (Fin d × Fin d') ℂ) :
    (partialTransposeRight X * Y).trace = (X * partialTransposeRight Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTransposeRight_apply,
    Fintype.sum_prod_type]
  calc
    ∑ i, ∑ j, ∑ k, ∑ l, X (i, l) (k, j) * Y (k, l) (i, j)
      = ∑ i, ∑ k, ∑ j, ∑ l, X (i, l) (k, j) * Y (k, l) (i, j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, X (i, l) (k, j) * Y (k, l) (i, j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ k, ∑ j, X (i, l) (k, j) * Y (k, l) (i, j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm

end BipartiteTensor

/-! ## Section 2: Party-grouped Choi equivalence over `Matrix.rectangularChoiLinearEquiv` -/

section BipartiteChoiCore

/-- Coordinate equivalence regrouping input-first Choi indices `(A × B) × (Aout × Bout)` into
party-grouped Alice-vs-Bob indices `(Aout × A) × (Bout × B)`. -/
def bipartiteChoiEquiv (A B Aout Bout : Type*) :
    ((A × B) × (Aout × Bout)) ≃ ((Aout × A) × (Bout × B)) where
  toFun p := ((p.2.1, p.1.1), (p.2.2, p.1.2))
  invFun q := ((q.1.2, q.2.2), (q.1.1, q.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Party-grouped bipartite Choi–Jamiołkowski linear equivalence, obtained directly by reindexing
QICLean's canonical `Matrix.rectangularChoiLinearEquiv` along `bipartiteChoiEquiv`. -/
noncomputable def bipartiteChoiLinearEquiv (A B Aout Bout : Type*)
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype Aout] [Fintype Bout] :
    (Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (Aout × Bout) (Aout × Bout) ℂ) ≃ₗ[ℂ]
      Matrix ((Aout × A) × (Bout × B)) ((Aout × A) × (Bout × B)) ℂ :=
  (Matrix.rectangularChoiLinearEquiv (α := A × B) (β := Aout × Bout)).trans
    (Matrix.reindexLinearEquiv ℂ ℂ (bipartiteChoiEquiv A B Aout Bout)
      (bipartiteChoiEquiv A B Aout Bout))

/-- Unnormalized bipartite Choi–Jamiołkowski operator `E_Φ` on `(Aout × A) × (Bout × B)`
(Alice holding `Aout × A`, Bob holding `Bout × B`). -/
noncomputable def bipartiteChoi {A B Aout Bout : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype Aout] [Fintype Bout]
    (Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (Aout × Bout) (Aout × Bout) ℂ) :
    Matrix ((Aout × A) × (Bout × B)) ((Aout × A) × (Bout × B)) ℂ :=
  bipartiteChoiLinearEquiv A B Aout Bout Φ

@[simp] theorem bipartiteChoiLinearEquiv_apply {A B Aout Bout : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype Aout] [Fintype Bout]
    (Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (Aout × Bout) (Aout × Bout) ℂ) :
    bipartiteChoiLinearEquiv A B Aout Bout Φ = bipartiteChoi Φ := rfl

/-- Entrywise formula for `bipartiteChoi Φ`. -/
@[simp] theorem bipartiteChoi_apply {A B Aout Bout : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype Aout] [Fintype Bout]
    (Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (Aout × Bout) (Aout × Bout) ℂ)
    (a' c' : Aout) (a c : A) (b' d' : Bout) (b d : B) :
    bipartiteChoi Φ ((a', a), (b', b)) ((c', c), (d', d)) =
      Φ (Matrix.single (a, b) (c, d) 1) (a', b') (c', d') := by
  simp [bipartiteChoi, bipartiteChoiLinearEquiv, bipartiteChoiEquiv, Matrix.rectangularChoi_apply]

/-- Entrywise action of the inverse map `(bipartiteChoiLinearEquiv ...).symm E` (CDKL Eq. (8)). -/
theorem bipartiteChoiLinearEquiv_symm_apply {A B Aout Bout : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype Aout] [Fintype Bout]
    (E : Matrix ((Aout × A) × (Bout × B)) ((Aout × A) × (Bout × B)) ℂ)
    (ρ : Matrix (A × B) (A × B) ℂ) (a' c' : Aout) (b' d' : Bout) :
    (bipartiteChoiLinearEquiv A B Aout Bout).symm E ρ (a', b') (c', d') =
      ∑ p : A × B, ∑ q : A × B,
        E ((a', p.1), (b', p.2)) ((c', q.1), (d', q.2)) * ρ p q := by
  change Matrix.operatorSchmidtMap
    (E.submatrix (bipartiteChoiEquiv A B Aout Bout) (bipartiteChoiEquiv A B Aout Bout))
      ρ (a', b') (c', d') = _
  rw [Matrix.operatorSchmidtMap_entry]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp [bipartiteChoiEquiv, mul_comm]

theorem bipartiteChoi_posSemidef_iff_isCPMap {A B Aout Bout : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype Aout] [Fintype Bout]
    (Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (Aout × Bout) (Aout × Bout) ℂ) :
    (bipartiteChoi Φ).PosSemidef ↔ IsCPMap Φ := by
  classical
  rw [Matrix.isCPMap_iff_rectangularChoi_posSemidef]
  change ((Matrix.rectangularChoi Φ).submatrix (bipartiteChoiEquiv A B Aout Bout).symm
    (bipartiteChoiEquiv A B Aout Bout).symm).PosSemidef ↔ _
  exact Matrix.posSemidef_submatrix_equiv (bipartiteChoiEquiv A B Aout Bout).symm

/-- Entrywise expansion of `Φ ρ` through `bipartiteChoi Φ`. -/
theorem map_apply_eq_sum_bipartiteChoi {A B Aout Bout : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype Aout] [Fintype Bout]
    (Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (Aout × Bout) (Aout × Bout) ℂ)
    (ρ : Matrix (A × B) (A × B) ℂ) (a' c' : Aout) (b' d' : Bout) :
    Φ ρ (a', b') (c', d') =
      ∑ p : A × B, ∑ q : A × B,
        bipartiteChoi Φ ((a', p.1), (b', p.2)) ((c', q.1), (d', q.2)) * ρ p q := by
  conv_lhs => rw [← (bipartiteChoiLinearEquiv A B Aout Bout).symm_apply_apply Φ]
  exact bipartiteChoiLinearEquiv_symm_apply (bipartiteChoi Φ) ρ a' c' b' d'

/-- **Exact trace duality (CDKL Eq. (8) / KLC Eq. (B4)).**
For every bipartite linear map `Φ`, input `ρ`, and output observable `O`:

  `tr(O · Φ(ρ)) = tr((O ⊠ ρᵀ) · E_Φ)`. -/
theorem trace_mul_map_eq_trace_bipartiteTensor_mul_bipartiteChoi {A B Aout Bout : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype Aout] [Fintype Bout]
    (Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (Aout × Bout) (Aout × Bout) ℂ)
    (O : Matrix (Aout × Bout) (Aout × Bout) ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    (O * Φ ρ).trace = (bipartiteTensor O ρᵀ * bipartiteChoi Φ).trace := by
  let e1 : ((Aout × Bout) × (A × B)) ≃ ((Aout × A) × (Bout × B)) :=
    (bipartiteTensorEquiv Aout Bout A B).symm
  have hR :
      (bipartiteTensor O ρᵀ * bipartiteChoi Φ).trace =
      ∑ x : Aout × Bout, ∑ y : Aout × Bout, ∑ p : A × B, ∑ q : A × B,
        O x y * ρ p q * bipartiteChoi Φ ((y.1, p.1), (y.2, p.2)) ((x.1, q.1), (x.2, q.2)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [← Fintype.sum_equiv e1 _ _ fun _ => rfl]
    simp_rw [← Fintype.sum_equiv e1 _ _ fun _ => rfl]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_lhs =>
      arg 2; ext q
      rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp [e1, bipartiteTensorEquiv, bipartiteTensor_apply, Matrix.transpose_apply]
  rw [hR]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [map_apply_eq_sum_bipartiteChoi Φ ρ y.1 x.1 y.2 x.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- Flattened `Fin`-indexed bipartite Choi linear equivalence onto
`Fin (dAout * dA) × Fin (dBout * dB)`. -/
noncomputable def bipartiteChoiFinLinearEquiv (dA dB dAout dBout : ℕ) :
    (Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ) ≃ₗ[ℂ]
      Matrix (Fin (dAout * dA) × Fin (dBout * dB))
        (Fin (dAout * dA) × Fin (dBout * dB)) ℂ :=
  (bipartiteChoiLinearEquiv (Fin dA) (Fin dB) (Fin dAout) (Fin dBout)).trans
    (Matrix.reindexLinearEquiv ℂ ℂ
      (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)
      (Equiv.prodCongr finProdFinEquiv finProdFinEquiv))

/-- Flattened `Fin`-indexed bipartite Choi operator on `Fin (dAout * dA) × Fin (dBout * dB)`. -/
noncomputable def bipartiteChoiFin {dA dB dAout dBout : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ) :
    Matrix (Fin (dAout * dA) × Fin (dBout * dB)) (Fin (dAout * dA) × Fin (dBout * dB)) ℂ :=
  bipartiteChoiFinLinearEquiv dA dB dAout dBout Φ

@[simp] theorem bipartiteChoiFinLinearEquiv_apply {dA dB dAout dBout : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ) :
    bipartiteChoiFinLinearEquiv dA dB dAout dBout Φ = bipartiteChoiFin Φ := rfl

theorem bipartiteChoiFin_eq_submatrix {dA dB dAout dBout : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ) :
    bipartiteChoiFin Φ =
      (bipartiteChoi Φ).submatrix
        (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm)
        (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm) := rfl

theorem bipartiteChoiFin_posSemidef_iff_isCPMap {dA dB dAout dBout : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ) :
    (bipartiteChoiFin Φ).PosSemidef ↔ IsCPMap Φ := by
  rw [← bipartiteChoi_posSemidef_iff_isCPMap, bipartiteChoiFin_eq_submatrix]
  exact Matrix.posSemidef_submatrix_equiv
    (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm)

/-- Exact `Fin`-indexed trace duality: `tr(O · Φ(ρ)) = tr((O ⊠ ρᵀ) · E_Φ)`. -/
theorem trace_mul_map_eq_trace_bipartiteTensorFin_mul_bipartiteChoiFin {dA dB dAout dBout : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ)
    (O : Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (O * Φ ρ).trace = (bipartiteTensorFin O ρᵀ * bipartiteChoiFin Φ).trace := by
  rw [trace_mul_map_eq_trace_bipartiteTensor_mul_bipartiteChoi, bipartiteTensorFin,
    bipartiteChoiFin_eq_submatrix, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv]

/-- **Partial-transpose trace duality (KLC Sec. III.A proof of Theorems 1–2):**
`tr(O^{T_B} · Φ(ρ)) = tr((O ⊠ ρ^{T_A}) · E_Φ^{T_B})`. -/
theorem trace_partialTransposeRight_mul_map_eq {dA dB dAout dBout : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ)
    (O : Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (partialTransposeRight O * Φ ρ).trace =
      (bipartiteTensorFin O (partialTransposeLeft ρ) *
        partialTransposeRight (bipartiteChoiFin Φ)).trace := by
  have hpt :
      partialTransposeRight (bipartiteTensorFin O (partialTransposeLeft ρ)) =
        bipartiteTensorFin (partialTransposeRight O) ρᵀ := by
    rw [partialTransposeRight_bipartiteTensorFin]
    congr 1
  rw [trace_mul_map_eq_trace_bipartiteTensorFin_mul_bipartiteChoiFin,
    ← trace_partialTransposeRight_mul, hpt]

end BipartiteChoiCore

/-! ## Section 3: Local Bell-contraction implementation (CDKL Eq. (6) / KLC Eq. (B3)) -/

section LocalTeleportationImplementation

/-- Local Bell-contraction filter `P : A × (Aout × A) → Aout` projecting the input register `A`
and the Choi input register `A` onto the unnormalized maximally entangled vector `∑_a |a, a⟩`. -/
def bellFilter (Aout A : Type*) [DecidableEq Aout] [DecidableEq A] :
    Matrix Aout (A × (Aout × A)) ℂ :=
  Matrix.of fun a' x => if x.2.1 = a' ∧ x.1 = x.2.2 then 1 else 0

/-- **Local projection implementation of a bipartite map from its Choi operator
(CDKL Eq. (6) / KLC Eq. (B3)).**
Applying `bellFilter Aout A ⊗ bellFilter Bout B` to `ρ ⊠ E_Φ` reproduces `Φ(ρ)` exactly. -/
theorem bellFilter_bipartiteTensor_bipartiteChoi {A B Aout Bout : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype Aout] [Fintype Bout] [DecidableEq Aout] [DecidableEq Bout]
    (Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (Aout × Bout) (Aout × Bout) ℂ)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (bellFilter Aout A ⊗ₖ bellFilter Bout B) * bipartiteTensor ρ (bipartiteChoi Φ) *
        (bellFilter Aout A ⊗ₖ bellFilter Bout B)ᴴ =
      Φ ρ := by
  set E := bipartiteChoi Φ
  ext ⟨a', b'⟩ ⟨c', d'⟩
  rw [map_apply_eq_sum_bipartiteChoi Φ ρ a' c' b' d']
  let fL : A × B → (A × (Aout × A)) × (B × (Bout × B)) :=
    fun p => ((p.1, (a', p.1)), (p.2, (b', p.2)))
  let fR : A × B → (A × (Aout × A)) × (B × (Bout × B)) :=
    fun q => ((q.1, (c', q.1)), (q.2, (d', q.2)))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  have hrow : ∀ v : (A × (Aout × A)) × (B × (Bout × B)),
      (∑ uA1 : A, ∑ uA' : Aout, ∑ uA2 : A, ∑ uB1 : B, ∑ uB' : Bout, ∑ uB2 : B,
        (bellFilter Aout A ⊗ₖ bellFilter Bout B) (a', b')
            ((uA1, (uA', uA2)), (uB1, (uB', uB2))) *
          bipartiteTensor ρ E ((uA1, (uA', uA2)), (uB1, (uB', uB2))) v) =
      ∑ pA : A, ∑ pB : B, bipartiteTensor ρ E (fL (pA, pB)) v := by
    intro v
    refine Finset.sum_congr rfl fun uA1 _ => ?_
    rw [Finset.sum_eq_single a']
    · rw [Finset.sum_eq_single uA1]
      · refine Finset.sum_congr rfl fun uB1 _ => ?_
        rw [Finset.sum_eq_single b']
        · rw [Finset.sum_eq_single uB1]
          · simp [bellFilter, fL]
          · intro uB2 _ hne; simp [bellFilter, Ne.symm hne]
          · simp
        · intro uB' _ hne
          refine Finset.sum_eq_zero fun uB2 _ => ?_
          simp [bellFilter, hne]
        · simp
      · intro uA2 _ hne
        refine Finset.sum_eq_zero fun uB1 _ => Finset.sum_eq_zero fun uB' _ =>
          Finset.sum_eq_zero fun uB2 _ => ?_
        simp [bellFilter, Ne.symm hne]
      · simp
    · intro uA' _ hne
      refine Finset.sum_eq_zero fun uA2 _ => Finset.sum_eq_zero fun uB1 _ =>
        Finset.sum_eq_zero fun uB' _ => Finset.sum_eq_zero fun uB2 _ => ?_
      simp [bellFilter, hne]
    · simp
  simp_rw [hrow]
  have hcol :
      (∑ vA1 : A, ∑ vA' : Aout, ∑ vA2 : A, ∑ vB1 : B, ∑ vB' : Bout, ∑ vB2 : B,
        (∑ pA : A, ∑ pB : B, bipartiteTensor ρ E (fL (pA, pB))
            ((vA1, (vA', vA2)), (vB1, (vB', vB2)))) *
          (bellFilter Aout A ⊗ₖ bellFilter Bout B)ᴴ
            ((vA1, (vA', vA2)), (vB1, (vB', vB2))) (c', d')) =
      ∑ qA : A, ∑ qB : B, ∑ pA : A, ∑ pB : B,
        bipartiteTensor ρ E (fL (pA, pB)) (fR (qA, qB)) := by
    refine Finset.sum_congr rfl fun vA1 _ => ?_
    rw [Finset.sum_eq_single c']
    · rw [Finset.sum_eq_single vA1]
      · refine Finset.sum_congr rfl fun vB1 _ => ?_
        rw [Finset.sum_eq_single d']
        · rw [Finset.sum_eq_single vB1]
          · simp [bellFilter, fR]
          · intro vB2 _ hne; simp [bellFilter, Ne.symm hne]
          · simp
        · intro vB' _ hne
          refine Finset.sum_eq_zero fun vB2 _ => ?_
          simp [bellFilter, hne]
        · simp
      · intro vA2 _ hne
        refine Finset.sum_eq_zero fun vB1 _ => Finset.sum_eq_zero fun vB' _ =>
          Finset.sum_eq_zero fun vB2 _ => ?_
        simp [bellFilter, Ne.symm hne]
      · simp
    · intro vA' _ hne
      refine Finset.sum_eq_zero fun vA2 _ => Finset.sum_eq_zero fun vB1 _ =>
        Finset.sum_eq_zero fun vB' _ => Finset.sum_eq_zero fun vB2 _ => ?_
      simp [bellFilter, hne]
    · simp
  rw [hcol]
  have hswap :
      (∑ qA : A, ∑ qB : B, ∑ pA : A, ∑ pB : B,
          bipartiteTensor ρ E (fL (pA, pB)) (fR (qA, qB))) =
      ∑ pA : A, ∑ pB : B, ∑ qA : A, ∑ qB : B,
          bipartiteTensor ρ E (fL (pA, pB)) (fR (qA, qB)) := by
    calc
      _ = ∑ q : A × B, ∑ p : A × B, bipartiteTensor ρ E (fL p) (fR q) := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ p : A × B, ∑ q : A × B, bipartiteTensor ρ E (fL p) (fR q) := Finset.sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type]
  rw [hswap]
  refine Finset.sum_congr rfl fun pA _ => Finset.sum_congr rfl fun pB _ =>
    Finset.sum_congr rfl fun qA _ => Finset.sum_congr rfl fun qB _ => ?_
  simp [fL, fR, E, mul_comm]

/-- Flattened `Fin`-indexed local Bell-contraction filter. -/
def bellFilterFin (dAout dA : ℕ) :
    Matrix (Fin dAout) (Fin (dA * (dAout * dA))) ℂ :=
  (bellFilter (Fin dAout) (Fin dA)).submatrix id
    (fun k =>
      let p := finProdFinEquiv.symm k
      (p.1, finProdFinEquiv.symm p.2))

theorem bellFilterFin_bipartiteTensorFin_bipartiteChoiFin {dA dB dAout dBout : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (bellFilterFin dAout dA ⊗ₖ bellFilterFin dBout dB) *
        bipartiteTensorFin ρ (bipartiteChoiFin Φ) *
        (bellFilterFin dAout dA ⊗ₖ bellFilterFin dBout dB)ᴴ =
      Φ ρ := by
  let eA : Fin (dA * (dAout * dA)) ≃ Fin dA × (Fin dAout × Fin dA) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  let eB : Fin (dB * (dBout * dB)) ≃ Fin dB × (Fin dBout × Fin dB) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  have hL : bellFilterFin dAout dA ⊗ₖ bellFilterFin dBout dB =
      (bellFilter (Fin dAout) (Fin dA) ⊗ₖ bellFilter (Fin dBout) (Fin dB)).submatrix
        id (Equiv.prodCongr eA eB) := by
    ext ⟨a', b'⟩ ⟨k, l⟩
    rfl
  have hM : bipartiteTensorFin ρ (bipartiteChoiFin Φ) =
      (bipartiteTensor ρ (bipartiteChoi Φ)).submatrix
        (Equiv.prodCongr eA eB) (Equiv.prodCongr eA eB) := by
    ext ⟨k1, l1⟩ ⟨k2, l2⟩
    rcases hk1 : finProdFinEquiv.symm k1 with ⟨a1, c1⟩
    rcases hl1 : finProdFinEquiv.symm l1 with ⟨b1, d1⟩
    rcases hk2 : finProdFinEquiv.symm k2 with ⟨a2, c2⟩
    rcases hl2 : finProdFinEquiv.symm l2 with ⟨b2, d2⟩
    simp only [bipartiteTensorFin, bipartiteTensor, bipartiteChoiFin_eq_submatrix, eA, eB,
      Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.trans_apply,
      Equiv.refl_apply, hk1, hl1, hk2, hl2]
  rw [hL, hM, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  exact bellFilter_bipartiteTensor_bipartiteChoi Φ ρ

end LocalTeleportationImplementation

end QuantumInfo
