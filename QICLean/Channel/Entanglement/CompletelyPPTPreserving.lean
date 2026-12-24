/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.BipartiteChoi
public import QICLean.Channel.Entanglement.Separable
public import QICLean.Channel.Entanglement.SeparableOperation
import QICLean.Channel.Entanglement.SeparableOperationPreservation

/-!
# Separable operations and completely PPT-preserving maps via bipartite Choi states (CDKL 2001)

This module proves Properties (i)–(iii) of Cirac, Dür, Kraus, and Lewenstein,
*Entangling operations and their implementation using a small amount of entanglement*,
Phys. Rev. Lett. 86, 544 (2001) (`arXiv:quant-ph/0007057`), and Appendix B (p1)–(p3) of
Kraus, Lewenstein, and Cirac, Phys. Rev. A 65, 042327 (2002) (`arXiv:quant-ph/0110174`),
built directly over `QuantumInfo.bipartiteChoiFin` and QICLean's canonical `Matrix.omegaProj`,
`Matrix.IsSeparable`, and `Matrix.IsPPT`.

## Main definitions

* `QuantumInfo.vecMatrixFin` — column-major vectorization of a rectangular `Fin` matrix.
* `QuantumInfo.extendWithAncillasFin` — local-ancilla extension `Φ ⊗ id_{A₂ B₂}`.
* `QuantumInfo.partialTransposeLeftLM` — first-factor partial transpose as a `ℂ`-linear map.
* `QuantumInfo.IsCompletelyPPTPreserving` — CP maps `Φ` for which `T_{A'} ∘ Φ ∘ T_A` is also CP.

## Main results

* `QuantumInfo.isSeparableMap_iff_isSeparable_bipartiteChoiFin` — **CDKL Property (i)**:
  `Φ` is realized by a finite product-Kraus `SeparableOperation` iff `bipartiteChoiFin Φ` is
  separable across Alice vs Bob.
* `QuantumInfo.extendWithAncillasFin_omegaProj` — **CDKL Eq. (4)**: applying `Φ ⊗ id_{A₂ B₂}` to
  the product of unnormalized maximally entangled local ancillas `(d_A Ω_{d_A}) ⊗ (d_B Ω_{d_B})`
  produces `bipartiteChoiFin Φ`.
* `QuantumInfo.isSeparableMap_iff_preserves_separable_with_local_ancillas` — **CDKL Property (ii)**:
  `Φ` is separable iff every local-ancilla extension `Φ ⊗ id_{A₂ B₂}` preserves separability.
* `QuantumInfo.isCompletelyPPTPreserving_iff_posSemidef_and_isPPT_bipartiteChoiFin` —
  **CDKL Property (iii) / KLC Appendix B (p3)**: `Φ` is completely PPT-preserving iff
  `bipartiteChoiFin Φ` is PSD and PPT.
* `QuantumInfo.IsCompletelyPPTPreserving.map_isPPT` — completely PPT-preserving maps preserve PPT.
* `QuantumInfo.SeparableOperation.isCompletelyPPTPreserving` — every `SeparableOperation` is
  completely PPT-preserving.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace QuantumInfo

/-! ## Section 1: CDKL Properties (i) and (ii) — Separable maps and local ancillas -/

section SeparableDuality

/-- Vectorization of a `dAout × dA` matrix into a vector on `Fin (dAout * dA)`. -/
def vecMatrixFin {dAout dA : ℕ} (L : Matrix (Fin dAout) (Fin dA) ℂ) :
    Fin (dAout * dA) → ℂ :=
  fun k => L (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Bipartite Choi matrix of a single product Kraus branch `L ⊗ R` is the Kronecker product
of the two vectorized rank-one projectors `|v_L⟩⟨v_L| ⊗ |v_R⟩⟨v_R|`. -/
theorem bipartiteChoiFin_single {dA dB dAout dBout : ℕ}
    (L : Matrix (Fin dAout) (Fin dA) ℂ) (R : Matrix (Fin dBout) (Fin dB) ℂ) :
    bipartiteChoiFin (SeparableOperation.single L R).map =
      Matrix.vecMulVec (vecMatrixFin L) (star (vecMatrixFin L)) ⊗ₖ
        Matrix.vecMulVec (vecMatrixFin R) (star (vecMatrixFin R)) := by
  ext ⟨k, l⟩ ⟨k', l'⟩
  rcases hk : finProdFinEquiv.symm k with ⟨a', a⟩
  rcases hl : finProdFinEquiv.symm l with ⟨b', b⟩
  rcases hk' : finProdFinEquiv.symm k' with ⟨c', c⟩
  rcases hl' : finProdFinEquiv.symm l' with ⟨d', d⟩
  simp only [bipartiteChoiFin_eq_submatrix, Matrix.submatrix_apply, Equiv.prodCongr_apply,
    Prod.map_apply, hk, hl, hk', hl', bipartiteChoi_apply, SeparableOperation.map_single,
    Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, vecMatrixFin]
  rw [Matrix.mul_apply]
  have hsingle : ∀ q : Fin dA × Fin dB,
      ((L ⊗ₖ R) * Matrix.single (a, b) (c, d) (1 : ℂ)) (a', b') q =
        if q = (c, d) then L a' a * R b' b else 0 := by
    intro q
    rw [Matrix.mul_apply, Finset.sum_eq_single (a, b)]
    · by_cases hq : q = (c, d)
      · subst hq; simp [Matrix.kroneckerMap_apply]
      · simp [hq, Ne.symm hq]
    · intro p _ hp
      simp [Ne.symm hp]
    · simp
  simp_rw [hsingle]
  rw [Finset.sum_eq_single (c, d)]
  · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    ring
  · intro q _ hq; simp [hq]
  · simp

/-- Bipartite Choi matrix of a `SeparableOperation` is the sum of its branch Kronecker products. -/
theorem bipartiteChoiFin_separableOperation {dA dB dAout dBout : ℕ}
    (S : SeparableOperation (Fin dA) (Fin dB) (Fin dAout) (Fin dBout)) :
    bipartiteChoiFin S.map =
      ∑ i : S.Index,
        Matrix.vecMulVec (vecMatrixFin (S.left i)) (star (vecMatrixFin (S.left i))) ⊗ₖ
          Matrix.vecMulVec (vecMatrixFin (S.right i)) (star (vecMatrixFin (S.right i))) := by
  have hsum : S.map = ∑ i : S.Index, (SeparableOperation.single (S.left i) (S.right i)).map := by
    apply LinearMap.ext
    intro ρ
    simp [SeparableOperation.map_apply, SeparableOperation.single]
  rw [hsum, ← bipartiteChoiFinLinearEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bipartiteChoiFinLinearEquiv_apply, bipartiteChoiFin_single]

/-- **CDKL Property (i) (Cirac–Dür–Kraus–Lewenstein 2001 / KLC Appendix B (p1)).**
A bipartite linear map `Φ` is realized by a finite product-Kraus `SeparableOperation`
if and only if its bipartite Choi operator `bipartiteChoiFin Φ` is separable across Alice vs Bob. -/
theorem isSeparableMap_iff_isSeparable_bipartiteChoiFin {dA dB dAout dBout : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ) :
    (∃ S : SeparableOperation (Fin dA) (Fin dB) (Fin dAout) (Fin dBout), S.map = Φ) ↔
      Matrix.IsSeparable (bipartiteChoiFin Φ) := by
  constructor
  · rintro ⟨S, rfl⟩
    rw [bipartiteChoiFin_separableOperation]
    exact Matrix.isSeparable_sum Finset.univ fun i _ =>
      Matrix.isSeparable_kronecker
        (Matrix.posSemidef_vecMulVec_self_star _)
        (Matrix.posSemidef_vecMulVec_self_star _)
  · rintro ⟨ι, hι, P, Q, hPQ, hEq⟩
    classical
    choose mA uA huA using fun i => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hPQ i).1
    choose mB uB huB using fun i => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hPQ i).2
    let S : SeparableOperation (Fin dA) (Fin dB) (Fin dAout) (Fin dBout) :=
      { Index := Σ i : ι, Fin (mA i) × Fin (mB i)
        left := fun ⟨i, r, _⟩ => Matrix.of fun a' a => uA i r (finProdFinEquiv (a', a))
        right := fun ⟨i, _, s⟩ => Matrix.of fun b' b => uB i s (finProdFinEquiv (b', b)) }
    refine ⟨S, (bipartiteChoiFinLinearEquiv dA dB dAout dBout).injective ?_⟩
    rw [bipartiteChoiFinLinearEquiv_apply, bipartiteChoiFinLinearEquiv_apply,
      bipartiteChoiFin_separableOperation, hEq]
    change (∑ p : Σ i : ι, Fin (mA i) × Fin (mB i), _) = ∑ i : ι, P i ⊗ₖ Q i
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv : ∀ (r : Fin (mA i)) (s : Fin (mB i)),
        Matrix.vecMulVec (vecMatrixFin (S.left ⟨i, r, s⟩))
            (star (vecMatrixFin (S.left ⟨i, r, s⟩))) ⊗ₖ
          Matrix.vecMulVec (vecMatrixFin (S.right ⟨i, r, s⟩))
            (star (vecMatrixFin (S.right ⟨i, r, s⟩))) =
        Matrix.vecMulVec (uA i r) (star (uA i r)) ⊗ₖ
          Matrix.vecMulVec (uB i s) (star (uB i s)) := by
      intro r s
      have hvL : vecMatrixFin (S.left ⟨i, r, s⟩) = uA i r := by
        funext x
        simp only [vecMatrixFin, S, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      have hvR : vecMatrixFin (S.right ⟨i, r, s⟩) = uB i s := by
        funext y
        simp only [vecMatrixFin, S, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      rw [hvL, hvR]
    rw [Fintype.sum_prod_type]
    simp_rw [hv]
    rw [huA i, huB i]
    ext ⟨k, l⟩ ⟨k', l'⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]

/-- Local-ancilla extension `Φ ⊗ id_{A₂ B₂}` on `Fin (dA * dA2) × Fin (dB * dB2)`. -/
noncomputable def extendWithAncillasFin {dA dB dAout dBout : ℕ} (dA2 dB2 : ℕ)
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ) :
    Matrix (Fin (dA * dA2) × Fin (dB * dB2)) (Fin (dA * dA2) × Fin (dB * dB2)) ℂ →ₗ[ℂ]
      Matrix (Fin (dAout * dA2) × Fin (dBout * dB2))
        (Fin (dAout * dA2) × Fin (dBout * dB2)) ℂ where
  toFun X := Matrix.of fun ⟨k, l⟩ ⟨k', l'⟩ =>
    let pA := finProdFinEquiv.symm k
    let pB := finProdFinEquiv.symm l
    let qA := finProdFinEquiv.symm k'
    let qB := finProdFinEquiv.symm l'
    Φ (Matrix.of fun (r s : Fin dA × Fin dB) =>
      X (finProdFinEquiv (r.1, pA.2), finProdFinEquiv (r.2, pB.2))
        (finProdFinEquiv (s.1, qA.2), finProdFinEquiv (s.2, qB.2)))
      (pA.1, pB.1) (qA.1, qB.1)
  map_add' X Y := by
    ext ⟨k, l⟩ ⟨k', l'⟩
    let pA := finProdFinEquiv.symm k
    let pB := finProdFinEquiv.symm l
    let qA := finProdFinEquiv.symm k'
    let qB := finProdFinEquiv.symm l'
    let MX : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
      Matrix.of fun r s =>
        X (finProdFinEquiv (r.1, pA.2), finProdFinEquiv (r.2, pB.2))
          (finProdFinEquiv (s.1, qA.2), finProdFinEquiv (s.2, qB.2))
    let MY : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
      Matrix.of fun r s =>
        Y (finProdFinEquiv (r.1, pA.2), finProdFinEquiv (r.2, pB.2))
          (finProdFinEquiv (s.1, qA.2), finProdFinEquiv (s.2, qB.2))
    have hadd :
        Matrix.of (fun (r s : Fin dA × Fin dB) =>
          (X + Y) (finProdFinEquiv (r.1, pA.2), finProdFinEquiv (r.2, pB.2))
            (finProdFinEquiv (s.1, qA.2), finProdFinEquiv (s.2, qB.2))) =
        MX + MY := rfl
    change Φ _ (pA.1, pB.1) (qA.1, qB.1) = Φ MX (pA.1, pB.1) (qA.1, qB.1) +
      Φ MY (pA.1, pB.1) (qA.1, qB.1)
    rw [hadd, Φ.map_add, Matrix.add_apply]
  map_smul' c X := by
    ext ⟨k, l⟩ ⟨k', l'⟩
    let pA := finProdFinEquiv.symm k
    let pB := finProdFinEquiv.symm l
    let qA := finProdFinEquiv.symm k'
    let qB := finProdFinEquiv.symm l'
    let MX : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
      Matrix.of fun r s =>
        X (finProdFinEquiv (r.1, pA.2), finProdFinEquiv (r.2, pB.2))
          (finProdFinEquiv (s.1, qA.2), finProdFinEquiv (s.2, qB.2))
    have hsmul :
        Matrix.of (fun (r s : Fin dA × Fin dB) =>
          (c • X) (finProdFinEquiv (r.1, pA.2), finProdFinEquiv (r.2, pB.2))
            (finProdFinEquiv (s.1, qA.2), finProdFinEquiv (s.2, qB.2))) =
        c • MX := rfl
    change Φ _ (pA.1, pB.1) (qA.1, qB.1) = c * Φ MX (pA.1, pB.1) (qA.1, qB.1)
    rw [hsmul, Φ.map_smul, Matrix.smul_apply, smul_eq_mul]

/-- Entrywise evaluation of `extendWithAncillasFin`. -/
theorem extendWithAncillasFin_apply {dA dB dAout dBout : ℕ} (dA2 dB2 : ℕ)
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ)
    (X : Matrix (Fin (dA * dA2) × Fin (dB * dB2)) (Fin (dA * dA2) × Fin (dB * dB2)) ℂ)
    (k k' : Fin (dAout * dA2)) (l l' : Fin (dBout * dB2)) :
    extendWithAncillasFin dA2 dB2 Φ X (k, l) (k', l') =
      let pA := finProdFinEquiv.symm k
      let pB := finProdFinEquiv.symm l
      let qA := finProdFinEquiv.symm k'
      let qB := finProdFinEquiv.symm l'
      Φ (Matrix.of fun (r s : Fin dA × Fin dB) =>
        X (finProdFinEquiv (r.1, pA.2), finProdFinEquiv (r.2, pB.2))
          (finProdFinEquiv (s.1, qA.2), finProdFinEquiv (s.2, qB.2)))
        (pA.1, pB.1) (qA.1, qB.1) := rfl

private theorem smul_omegaProj_apply {d : ℕ} (hd : 0 < d) (i j k l : Fin d) :
    ((d : ℂ) • Matrix.omegaProj d) (i, j) (k, l) =
      if i = j ∧ k = l then 1 else 0 := by
  simp only [Matrix.smul_apply, Matrix.omegaProj_apply, Matrix.omegaVec_apply, smul_eq_mul]
  by_cases h1 : i = j <;> by_cases h2 : k = l
  · simp only [h1, h2, ↓reduceIte, and_self]
    rw [MaximallyEntangled.omegaCoeff_eq_inv hd]
    have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp [hdne]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- **CDKL Eq. (4) operational Choi creation:** applying `Φ ⊗ id_{A₂ B₂}` to the separable product
of local unnormalized maximally entangled ancilla states `(dA • Ω_{dA}) ⊗ (dB • Ω_{dB})` produces
`bipartiteChoiFin Φ`. -/
theorem extendWithAncillasFin_omegaProj {dA dB dAout dBout : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ) :
    extendWithAncillasFin dA dB Φ
        (((dA : ℂ) • Matrix.omegaProj dA).submatrix finProdFinEquiv.symm finProdFinEquiv.symm ⊗ₖ
          ((dB : ℂ) • Matrix.omegaProj dB).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) =
      bipartiteChoiFin Φ := by
  ext ⟨k, l⟩ ⟨k', l'⟩
  rcases hk : finProdFinEquiv.symm k with ⟨a', a⟩
  rcases hl : finProdFinEquiv.symm l with ⟨b', b⟩
  rcases hk' : finProdFinEquiv.symm k' with ⟨c', c⟩
  rcases hl' : finProdFinEquiv.symm l' with ⟨d', d⟩
  have hdA : 0 < dA := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 a
  have hdB : 0 < dB := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 b
  rw [extendWithAncillasFin_apply]
  simp only [hk, hl, hk', hl', bipartiteChoiFin_eq_submatrix, Matrix.submatrix_apply,
    Equiv.prodCongr_apply, Prod.map_apply, bipartiteChoi_apply]
  refine congrArg (fun M => Φ M (a', b') (c', d')) ?_
  ext ⟨r1, r2⟩ ⟨s1, s2⟩
  simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, smul_omegaProj_apply hdA, smul_omegaProj_apply hdB,
    Matrix.single_apply, Prod.mk.injEq]
  by_cases h1 : a = r1 <;> by_cases h2 : b = r2 <;>
    by_cases h3 : c = s1 <;> by_cases h4 : d = s2 <;>
    simp [h1, h2, h3, h4, eq_comm]

/-- Extending a `SeparableOperation` by local identity ancillas preserves `Matrix.IsSeparable`. -/
theorem extendWithAncillasFin_separableOperation_isSeparable {dA dB dAout dBout dA2 dB2 : ℕ}
    (S : SeparableOperation (Fin dA) (Fin dB) (Fin dAout) (Fin dBout))
    {σ : Matrix (Fin (dA * dA2) × Fin (dB * dB2)) (Fin (dA * dA2) × Fin (dB * dB2)) ℂ}
    (hσ : Matrix.IsSeparable σ) :
    Matrix.IsSeparable (extendWithAncillasFin dA2 dB2 S.map σ) := by
  let Sext : SeparableOperation (Fin (dA * dA2)) (Fin (dB * dB2))
      (Fin (dAout * dA2)) (Fin (dBout * dB2)) :=
    { Index := S.Index
      left i := (S.left i ⊗ₖ (1 : Matrix (Fin dA2) (Fin dA2) ℂ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm
      right i := (S.right i ⊗ₖ (1 : Matrix (Fin dB2) (Fin dB2) ℂ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm }
  have heq : extendWithAncillasFin dA2 dB2 S.map σ = Sext.map σ := by
    ext ⟨k, l⟩ ⟨k', l'⟩
    rw [extendWithAncillasFin_apply]
    rcases hk : finProdFinEquiv.symm k with ⟨a', a2⟩
    rcases hl : finProdFinEquiv.symm l with ⟨b', b2⟩
    rcases hk' : finProdFinEquiv.symm k' with ⟨c', c2⟩
    rcases hl' : finProdFinEquiv.symm l' with ⟨d', d2⟩
    simp only [SeparableOperation.map_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Sext, Matrix.submatrix_apply, hk, hl, hk', hl', Matrix.one_apply]
    let eIn : (Fin (dA * dA2) × Fin (dB * dB2)) ≃ ((Fin dA × Fin dA2) × (Fin dB × Fin dB2)) :=
      Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm
    rw [← Fintype.sum_equiv eIn.symm _ _ fun _ => rfl]
    simp_rw [← Fintype.sum_equiv eIn.symm _ _ fun _ => rfl]
    simp only [Fintype.sum_prod_type, eIn, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    have hinner : ∀ (s1 : Fin dA) (s2 : Fin dA2) (t1 : Fin dB) (t2 : Fin dB2),
        (∑ r1 : Fin dA, ∑ r2 : Fin dA2, ∑ u1 : Fin dB, ∑ u2 : Fin dB2,
          (S.left i a' r1 * (if a2 = r2 then (1 : ℂ) else 0)) *
            (S.right i b' u1 * (if b2 = u2 then (1 : ℂ) else 0)) *
            σ (finProdFinEquiv (r1, r2), finProdFinEquiv (u1, u2))
              (finProdFinEquiv (s1, s2), finProdFinEquiv (t1, t2))) =
        ∑ r1 : Fin dA, ∑ u1 : Fin dB,
          S.left i a' r1 * S.right i b' u1 *
            σ (finProdFinEquiv (r1, a2), finProdFinEquiv (u1, b2))
              (finProdFinEquiv (s1, s2), finProdFinEquiv (t1, t2)) := by
      intro s1 s2 t1 t2
      refine Finset.sum_congr rfl fun r1 _ => ?_
      rw [Finset.sum_eq_single a2]
      · refine Finset.sum_congr rfl fun u1 _ => ?_
        rw [Finset.sum_eq_single b2]
        · simp
        · intro u2 _ hne; simp [Ne.symm hne]
        · simp
      · intro r2 _ hne
        refine Finset.sum_eq_zero fun u1 _ => Finset.sum_eq_zero fun u2 _ => ?_
        simp [Ne.symm hne]
      · simp
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    rw [Finset.sum_eq_single c2]
    · refine Finset.sum_congr rfl fun t1 _ => ?_
      rw [Finset.sum_eq_single d2]
      · simp
      · intro t2 _ hne; simp [Ne.symm hne]
      · simp
    · intro s2 _ hne
      refine Finset.sum_eq_zero fun t1 _ => Finset.sum_eq_zero fun t2 _ => ?_
      simp [Ne.symm hne]
    · simp
  rw [heq]
  exact Sext.map_isSeparable hσ

/-- **CDKL Property (ii) (Cirac–Dür–Kraus–Lewenstein 2001).**
A bipartite linear map `Φ` is a separable operation iff its local-ancilla extensions preserve
separability (equivalently, `Φ` cannot create entanglement with local ancillas iff
`bipartiteChoiFin Φ` is separable). -/
theorem isSeparableMap_iff_preserves_separable_with_local_ancillas {dA dB dAout dBout : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ) :
    (∃ S : SeparableOperation (Fin dA) (Fin dB) (Fin dAout) (Fin dBout), S.map = Φ) ↔
      ∀ (dA2 dB2 : ℕ)
        (σ : Matrix (Fin (dA * dA2) × Fin (dB * dB2)) (Fin (dA * dA2) × Fin (dB * dB2)) ℂ),
        Matrix.IsSeparable σ → Matrix.IsSeparable (extendWithAncillasFin dA2 dB2 Φ σ) := by
  constructor
  · rintro ⟨S, rfl⟩ dA2 dB2 σ hσ
    exact extendWithAncillasFin_separableOperation_isSeparable S hσ
  · intro hpres
    rw [isSeparableMap_iff_isSeparable_bipartiteChoiFin, ← extendWithAncillasFin_omegaProj]
    exact hpres dA dB _ (Matrix.isSeparable_kronecker
      (((Matrix.posSemidef_vecMulVec_self_star (Matrix.omegaVec dA)).smul
        (by positivity)).submatrix _)
      (((Matrix.posSemidef_vecMulVec_self_star (Matrix.omegaVec dB)).smul
        (by positivity)).submatrix _))

end SeparableDuality

/-! ## Section 2: CDKL Property (iii) / KLC Appendix B (p3) — Completely PPT-preserving maps -/

section CompletelyPPTPreserving

/-- First-factor partial transpose `X ↦ X^{T_A}` as a `ℂ`-linear map. -/
def partialTransposeLeftLM (dA dB : ℕ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ where
  toFun := partialTransposeLeft
  map_add' := partialTransposeLeft_add
  map_smul' c X := by
    ext p q
    simp [partialTransposeLeft_apply]

@[simp] theorem partialTransposeLeftLM_apply {dA dB : ℕ}
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTransposeLeftLM dA dB X = partialTransposeLeft X := rfl

/-- A bipartite linear map `Φ` is **completely PPT-preserving** (a PPT operation in the sense of
CDKL Property (iii), Rains 2001, and KLC Appendix B (p3)) if both `Φ` and
`T_{A'} ∘ Φ ∘ T_A` are completely positive. -/
def IsCompletelyPPTPreserving {dA dB dAout dBout : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ) : Prop :=
  IsCPMap Φ ∧
    IsCPMap ((partialTransposeLeftLM dAout dBout) ∘ₗ Φ ∘ₗ (partialTransposeLeftLM dA dB))

/-- Conjugating `Φ` by Alice partial transposes takes the Alice partial transpose of
`bipartiteChoiFin Φ`. -/
theorem bipartiteChoiFin_partialTransposeLeft_conj {dA dB dAout dBout : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ) :
    bipartiteChoiFin ((partialTransposeLeftLM dAout dBout) ∘ₗ Φ ∘ₗ (partialTransposeLeftLM dA dB)) =
      partialTransposeLeft (bipartiteChoiFin Φ) := by
  ext ⟨k, l⟩ ⟨k', l'⟩
  rcases hk : finProdFinEquiv.symm k with ⟨a', a⟩
  rcases hl : finProdFinEquiv.symm l with ⟨b', b⟩
  rcases hk' : finProdFinEquiv.symm k' with ⟨c', c⟩
  rcases hl' : finProdFinEquiv.symm l' with ⟨d', d⟩
  have hsingle :
      partialTransposeLeft (Matrix.single (a, b) (c, d) (1 : ℂ)) =
        Matrix.single (c, b) (a, d) (1 : ℂ) := by
    ext ⟨r1, r2⟩ ⟨s1, s2⟩
    simp only [partialTransposeLeft_apply, Matrix.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  simp only [bipartiteChoiFin_eq_submatrix, Matrix.submatrix_apply, Equiv.prodCongr_apply,
    Prod.map_apply, partialTransposeLeft_apply, hk, hl, hk', hl', bipartiteChoi_apply,
    LinearMap.comp_apply, partialTransposeLeftLM_apply, hsingle]

/-- **CDKL Property (iii) / KLC Appendix B (p3).**
A bipartite linear map `Φ` is completely PPT-preserving iff its bipartite Choi operator
`bipartiteChoiFin Φ` is positive semidefinite and PPT. -/
theorem isCompletelyPPTPreserving_iff_posSemidef_and_isPPT_bipartiteChoiFin {dA dB dAout dBout : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ) :
    IsCompletelyPPTPreserving Φ ↔
      (bipartiteChoiFin Φ).PosSemidef ∧ Matrix.IsPPT (bipartiteChoiFin Φ) := by
  rw [IsCompletelyPPTPreserving, ← bipartiteChoiFin_posSemidef_iff_isCPMap,
    ← bipartiteChoiFin_posSemidef_iff_isCPMap, bipartiteChoiFin_partialTransposeLeft_conj,
    Matrix.IsPPT]

/-- Every completely PPT-preserving map preserves the PPT property (CDKL Property (iii)). -/
theorem IsCompletelyPPTPreserving.map_isPPT {dA dB dAout dBout : ℕ}
    {Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ}
    (hΦ : IsCompletelyPPTPreserving Φ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : Matrix.IsPPT ρ) :
    Matrix.IsPPT (Φ ρ) := by
  have hcp := hΦ.2.map_posSemidef hρ
  simpa [Matrix.IsPPT, partialTransposeLeft_partialTransposeLeft] using hcp

/-- Every `SeparableOperation` is completely PPT-preserving. -/
theorem SeparableOperation.isCompletelyPPTPreserving {dA dB dAout dBout : ℕ}
    (S : SeparableOperation (Fin dA) (Fin dB) (Fin dAout) (Fin dBout)) :
    IsCompletelyPPTPreserving S.map := by
  rw [isCompletelyPPTPreserving_iff_posSemidef_and_isPPT_bipartiteChoiFin]
  have hsep : Matrix.IsSeparable (bipartiteChoiFin S.map) :=
    (isSeparableMap_iff_isSeparable_bipartiteChoiFin S.map).mp ⟨S, rfl⟩
  exact ⟨hsep.posSemidef, hsep.isPPT⟩

end CompletelyPPTPreserving

end QuantumInfo
