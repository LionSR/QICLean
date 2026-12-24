/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.DistillationWitness
public import QICLean.Channel.Entanglement.CompletelyPPTPreserving
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.Entanglement.PPTIndecomposable
import QICLean.Channel.Entanglement.SeparableOperationTensor
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues

/-!
# PPT-entangled activation and superactivation via the KLC witness (KLC 2002 / EVWW 2001)

This module formalizes `N`-activability by PPT states and proves Theorem 2, Corollary 1, and
the Section IV.A observation of Kraus, Lewenstein, and Cirac,
*Characterization of Distillable and Activable States using Entanglement Witnesses*,
Phys. Rev. A 65, 042327 (2002) (`arXiv:quant-ph/0110174`), recovering the bipartite
Eggeling–Vollbrecht–Werner–Wolf superactivation theorem (Phys. Rev. Lett. 87, 257902, 2001).

All definitions and theorems build directly on `QuantumInfo.bipartiteCopies`,
`QuantumInfo.bipartiteTensor`, `QuantumInfo.klcWitnessCopies`, `Matrix.IsDecomposableWitness`,
and `Matrix.exists_posSemidef_isPPT_negative_separator_of_not_isDecomposableWitness`.

## Main definitions

* `QuantumInfo.IsNActivable` — `N`-activability of `ρ` via a normalized PPT state `σ`
  (i.e. `bipartiteTensor (bipartiteCopies N ρ) σ` is `1`-distillable).

## Main results

* `QuantumInfo.isNActivable_iff_exists_isCompletelyPPTPreserving_trace_omegaProjPT_neg` —
  **KLC Lemma 6**.
* `QuantumInfo.isNActivable_iff_not_isDecomposableWitness_klcWitnessCopies` — **KLC Theorem 2**:
  a normalized state `ρ` is `N`-activable iff `klcWitnessCopies N ρ` is not a decomposable witness.
* `QuantumInfo.not_isNDistillable_and_not_isNActivable_iff_isDecomposableWitness_klcWitnessCopies`
  — **KLC Corollary 1**: `ρ` is neither `N`-distillable nor `N`-activable iff
  `klcWitnessCopies N ρ` is decomposable (equivalently `ρ` is PPT).
* `QuantumInfo.isNDistillable_or_isNActivable_of_not_isPPT` — **KLC Sec. IV.A / EVWW**: every
  bipartite NPT state is either `N`-distillable or `N`-activable.
* `QuantumInfo.klcWitnessCopies_nonDecomposable_and_exists_ppt_entangled_superactivation` —
  for every `N`-undistillable NPT density matrix `ρ`, `klcWitnessCopies N ρ` is a non-decomposable
  entanglement witness and there exists a normalized PPT **entangled** state `σ` such that
  `bipartiteTensor (bipartiteCopies N ρ) σ` is `1`-distillable.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace QuantumInfo

/-! ## Section 1: `N`-activability and KLC Lemma 6 -/

section Superactivation

/-- **`N`-activability via a PPT state (KLC Sec. II / EVWW 2001):**
`0 < N` and there exists a normalized PPT state `σ` (on some finite bipartite space
`Fin dC × Fin dD`) such that `bipartiteTensor (bipartiteCopies N ρ) σ` is `1`-distillable. -/
def IsNActivable {A B : Type} [Fintype A] [Fintype B] (N : ℕ)
    (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  0 < N ∧
    ∃ (dC dD : ℕ) (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ),
      σ.PosSemidef ∧ σ.trace = 1 ∧ Matrix.IsPPT σ ∧
        IsNDistillable 1 (bipartiteTensor (bipartiteCopies N ρ) σ)

/-- Helper: tensoring on the right with a fixed PSD matrix `σ` is a completely positive linear
map `X ↦ bipartiteTensorFin X σ`. -/
private noncomputable def tensorRightLM {dA dB dC dD : ℕ}
    (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin (dA * dC) × Fin (dB * dD)) (Fin (dA * dC) × Fin (dB * dD)) ℂ where
  toFun X := bipartiteTensorFin X σ
  map_add' X Y := by
    ext ⟨k, l⟩ ⟨k', l'⟩
    simp [bipartiteTensorFin, bipartiteTensor, add_mul]
  map_smul' c X := by
    ext ⟨k, l⟩ ⟨k', l'⟩
    simp [bipartiteTensorFin, bipartiteTensor, mul_assoc]

private theorem isCPMap_tensorRightLM {dA dB dC dD : ℕ}
    {σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ} (hσ : σ.PosSemidef) :
    IsCPMap (tensorRightLM (dA := dA) (dB := dB) σ) := by
  obtain ⟨m, u, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hσ
  refine ⟨m, fun r => Matrix.of fun p q =>
      let pA := finProdFinEquiv.symm p.1
      let pB := finProdFinEquiv.symm p.2
      if pA.1 = q.1 ∧ pB.1 = q.2 then u r (pA.2, pB.2) else 0, ?_⟩
  intro X
  ext ⟨k, l⟩ ⟨k', l'⟩
  rcases hk : finProdFinEquiv.symm k with ⟨a, c⟩
  rcases hl : finProdFinEquiv.symm l with ⟨b, d⟩
  rcases hk' : finProdFinEquiv.symm k' with ⟨a', c'⟩
  rcases hl' : finProdFinEquiv.symm l' with ⟨b', d'⟩
  simp only [tensorRightLM, LinearMap.coe_mk, AddHom.coe_mk, bipartiteTensorFin, bipartiteTensor,
    Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, hk, hl, hk', hl',
    Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, hk, hl, hk', hl']
  rw [Finset.sum_eq_single (a', b')]
  · rw [Finset.sum_eq_single (a, b)]
    · simp; ring
    · rintro ⟨q1, q2⟩ _ hq
      have : ¬(a = q1 ∧ b = q2) := fun ⟨h1, h2⟩ => hq (by rw [h1, h2])
      simp [this]
    · simp
  · rintro ⟨q1, q2⟩ _ hq
    have : ¬(a' = q1 ∧ b' = q2) := fun ⟨h1, h2⟩ => hq (by rw [h1, h2])
    simp [this]
  · simp

private noncomputable def filterTensorRightLM {dA dB dC dD dAout dBout : ℕ}
    (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ)
    (K_A : Matrix (Fin dAout) (Fin (dA * dC)) ℂ)
    (K_B : Matrix (Fin dBout) (Fin (dB * dD)) ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dAout × Fin dBout) (Fin dAout × Fin dBout) ℂ :=
  (SeparableOperation.single K_A K_B).map ∘ₗ tensorRightLM σ

private theorem isCompletelyPPTPreserving_filterTensorRightLM {dA dB dC dD dAout dBout : ℕ}
    {σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ}
    (hσ : σ.PosSemidef) (hσppt : Matrix.IsPPT σ)
    (K_A : Matrix (Fin dAout) (Fin (dA * dC)) ℂ)
    (K_B : Matrix (Fin dBout) (Fin (dB * dD)) ℂ) :
    IsCompletelyPPTPreserving (filterTensorRightLM σ K_A K_B) := by
  have hcomp_single : ∀ (L : Matrix (Fin dAout) (Fin (dA * dC)) ℂ)
      (R : Matrix (Fin dBout) (Fin (dB * dD)) ℂ)
      {Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
        Matrix (Fin (dA * dC) × Fin (dB * dD)) (Fin (dA * dC) × Fin (dB * dD)) ℂ},
      IsCPMap Φ → IsCPMap ((SeparableOperation.single L R).map ∘ₗ Φ) := by
    intro L R Φ ⟨r, A, hΦ⟩
    refine ⟨r, fun i => (L ⊗ₖ R) * A i, fun X => ?_⟩
    simp only [LinearMap.comp_apply, SeparableOperation.map_single, hΦ X,
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  constructor
  · exact hcomp_single K_A K_B (isCPMap_tensorRightLM hσ)
  · have hconj :
        (partialTransposeLeftLM dAout dBout) ∘ₗ filterTensorRightLM σ K_A K_B ∘ₗ
            (partialTransposeLeftLM dA dB) =
          filterTensorRightLM (partialTransposeLeft σ) (K_A.map star) K_B := by
      apply LinearMap.ext
      intro X
      simp only [LinearMap.comp_apply, partialTransposeLeftLM_apply, filterTensorRightLM,
        SeparableOperation.map_single, tensorRightLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.partialTransposeLeft_product_sandwich, partialTransposeLeft_bipartiteTensorFin,
        partialTransposeLeft_partialTransposeLeft]
    rw [hconj]
    exact hcomp_single (K_A.map star) K_B (isCPMap_tensorRightLM hσppt)

/-- Helper equivalence identifying `((Fin N → Fin d) × Fin dC)` with `Fin (d ^ N * dC)`. -/
private noncomputable def copiesTensorFinEquiv (N d dC : ℕ) :
    ((Fin N → Fin d) × Fin dC) ≃ Fin (d ^ N * dC) :=
  (Equiv.prodCongr (copiesFinEquiv N d) (Equiv.refl (Fin dC))).trans finProdFinEquiv

private theorem submatrix_bipartiteTensor_copiesTensorFinEquiv {dA dB dC dD : ℕ} (N : ℕ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ) :
    bipartiteTensorFin
        ((bipartiteCopies N ρ).submatrix
          (Equiv.prodCongr (copiesFinEquiv N dA).symm (copiesFinEquiv N dB).symm)
          (Equiv.prodCongr (copiesFinEquiv N dA).symm (copiesFinEquiv N dB).symm)) σ =
      (bipartiteTensor (bipartiteCopies N ρ) σ).submatrix
        (Equiv.prodCongr (copiesTensorFinEquiv N dA dC).symm (copiesTensorFinEquiv N dB dD).symm)
        (Equiv.prodCongr (copiesTensorFinEquiv N dA dC).symm
          (copiesTensorFinEquiv N dB dD).symm) := by
  ext ⟨k, l⟩ ⟨k', l'⟩
  rcases hk : finProdFinEquiv.symm k with ⟨a, c⟩
  rcases hl : finProdFinEquiv.symm l with ⟨b, d⟩
  rcases hk' : finProdFinEquiv.symm k' with ⟨a', c'⟩
  rcases hl' : finProdFinEquiv.symm l' with ⟨b', d'⟩
  simp [bipartiteTensorFin, bipartiteTensor, copiesTensorFinEquiv, hk, hl, hk', hl']

/-- **KLC Lemma 6 (Kraus–Lewenstein–Cirac 2002, Appendix C):**
For a positive semidefinite state `ρ` and `0 < N`, `ρ` is `N`-activable by a PPT state if and
only if there exists a completely PPT-preserving map `Φ` from `Fin (dA ^ N) × Fin (dB ^ N)` to
two qubits whose action on `bipartiteCopies N ρ` (reindexed via `copiesFinEquiv`) gives
`Re tr(Ω₂^{T_B} · Φ(ρ^{⊗ N})) < 0`. -/
theorem isNActivable_iff_exists_isCompletelyPPTPreserving_trace_omegaProjPT_neg {dA dB : ℕ}
    {N : ℕ} (hN : 0 < N)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) :
    IsNActivable N ρ ↔
      ∃ Φ : Matrix (Fin (dA ^ N) × Fin (dB ^ N)) (Fin (dA ^ N) × Fin (dB ^ N)) ℂ →ₗ[ℂ]
          Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        IsCompletelyPPTPreserving Φ ∧
          (partialTransposeRight (Matrix.omegaProj 2) *
            Φ ((bipartiteCopies N ρ).submatrix
              (Equiv.prodCongr (copiesFinEquiv N dA).symm (copiesFinEquiv N dB).symm)
              (Equiv.prodCongr (copiesFinEquiv N dA).symm
                (copiesFinEquiv N dB).symm))).trace.re < 0 := by
  let eA := copiesFinEquiv N dA
  let eB := copiesFinEquiv N dB
  let ρN := (bipartiteCopies N ρ).submatrix
    (Equiv.prodCongr eA.symm eB.symm) (Equiv.prodCongr eA.symm eB.symm)
  change IsNActivable N ρ ↔
    ∃ Φ : Matrix (Fin (dA ^ N) × Fin (dB ^ N)) (Fin (dA ^ N) × Fin (dB ^ N)) ℂ →ₗ[ℂ]
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      IsCompletelyPPTPreserving Φ ∧
        (partialTransposeRight (Matrix.omegaProj 2) * Φ ρN).trace.re < 0
  constructor
  · rintro ⟨_, dC, dD, σ, hσ, _, hσppt, hdist⟩
    have hXpsd : (bipartiteTensor (bipartiteCopies N ρ) σ).PosSemidef :=
      bipartiteTensor_posSemidef (bipartiteCopies_posSemidef N hρ) hσ
    obtain ⟨S, hneg⟩ :=
      (isNDistillable_iff_exists_separableOperation_trace_omegaProjPT_neg (N := 1) one_pos
        hXpsd.1).mp hdist
    let fA := (copiesTensorFinEquiv N dA dC).symm.trans (Equiv.funUnique (Fin 1) _).symm
    let fB := (copiesTensorFinEquiv N dB dD).symm.trans (Equiv.funUnique (Fin 1) _).symm
    let S1 : SeparableOperation (Fin (dA ^ N * dC)) (Fin (dB ^ N * dD)) (Fin 2) (Fin 2) :=
      S.reindex fA fB (Equiv.refl _) (Equiv.refl _)
    have hS1 : S1.map (bipartiteTensorFin ρN σ) =
        S.map (bipartiteCopies 1 (bipartiteTensor (bipartiteCopies N ρ) σ)) := by
      have hsub : bipartiteTensorFin ρN σ =
          (bipartiteCopies 1 (bipartiteTensor (bipartiteCopies N ρ) σ)).submatrix
            (Equiv.prodCongr fA fB) (Equiv.prodCongr fA fB) := by
        rw [submatrix_bipartiteTensor_copiesTensorFinEquiv, bipartiteCopies_one_eq_submatrix]
        ext ⟨k, l⟩ ⟨k', l'⟩
        simp [fA, fB]
      rw [hsub]
      simpa [S1] using
        SeparableOperation.map_reindex_submatrix S fA fB (Equiv.refl _) (Equiv.refl _)
          (bipartiteCopies 1 (bipartiteTensor (bipartiteCopies N ρ) σ))
    rw [← hS1, SeparableOperation.map_apply, Matrix.mul_sum, Matrix.trace_sum,
      Complex.re_sum] at hneg
    have hex : ∃ i : S1.Index,
        (partialTransposeRight (Matrix.omegaProj 2) *
          ((S1.left i ⊗ₖ S1.right i) * bipartiteTensorFin ρN σ *
            (S1.left i ⊗ₖ S1.right i)ᴴ)).trace.re < 0 := by
      by_contra hno
      push Not at hno
      have hge := Finset.sum_nonneg (s := (Finset.univ : Finset S1.Index)) fun i _ => hno i
      linarith
    obtain ⟨i, hi⟩ := hex
    refine ⟨filterTensorRightLM σ (S1.left i) (S1.right i),
      isCompletelyPPTPreserving_filterTensorRightLM hσ hσppt _ _, ?_⟩
    simpa [filterTensorRightLM, SeparableOperation.map_single, tensorRightLM] using hi
  · rintro ⟨Φ, hΦ, hneg⟩
    obtain ⟨hEpsd, hEppt⟩ :=
      (isCompletelyPPTPreserving_iff_posSemidef_and_isPPT_bipartiteChoiFin Φ).mp hΦ
    set E := bipartiteChoiFin Φ
    have hEne : E ≠ 0 := by
      intro h0
      have hΦ0 : Φ = 0 :=
        (bipartiteChoiFinLinearEquiv (dA ^ N) (dB ^ N) 2 2).injective (by rw [map_zero]; exact h0)
      rw [hΦ0] at hneg
      simp at hneg
    have hEtr_pos : 0 < E.trace.re :=
      (Complex.lt_def.mp (hEpsd.trace_pos_of_ne_zero hEne)).1
    have hEtr_real : E.trace = (E.trace.re : ℂ) :=
      Complex.ext rfl (Complex.lt_def.mp (hEpsd.trace_pos_of_ne_zero hEne)).2.symm
    let σ := ((E.trace.re⁻¹ : ℝ) : ℂ) • E
    have hσpsd : σ.PosSemidef := hEpsd.smul (by exact_mod_cast inv_nonneg.mpr hEtr_pos.le)
    have hσtr : σ.trace = 1 := by
      rw [Matrix.trace_smul, smul_eq_mul, hEtr_real]
      exact_mod_cast inv_mul_cancel₀ hEtr_pos.ne'
    have hσppt : Matrix.IsPPT σ := by
      rw [Matrix.IsPPT, Matrix.partialTransposeLeft_smul]
      exact hEppt.smul (by exact_mod_cast inv_nonneg.mpr hEtr_pos.le)
    refine ⟨hN, 2 * dA ^ N, 2 * dB ^ N, σ, hσpsd, hσtr, hσppt, ?_⟩
    have hXpsd : (bipartiteTensor (bipartiteCopies N ρ) σ).PosSemidef :=
      bipartiteTensor_posSemidef (bipartiteCopies_posSemidef N hρ) hσpsd
    rw [isNDistillable_iff_exists_separableOperation_trace_omegaProjPT_neg one_pos hXpsd.1]
    let gA := (Equiv.funUnique (Fin 1) _).trans (copiesTensorFinEquiv N dA (2 * dA ^ N))
    let gB := (Equiv.funUnique (Fin 1) _).trans (copiesTensorFinEquiv N dB (2 * dB ^ N))
    let B : SeparableOperation
        (Fin 1 → (Fin N → Fin dA) × Fin (2 * dA ^ N))
        (Fin 1 → (Fin N → Fin dB) × Fin (2 * dB ^ N)) (Fin 2) (Fin 2) :=
      (SeparableOperation.single (bellFilterFin 2 (dA ^ N)) (bellFilterFin 2 (dB ^ N))).reindex
        gA gB (Equiv.refl _) (Equiv.refl _)
    refine ⟨B, ?_⟩
    have hBmap : B.map (bipartiteCopies 1 (bipartiteTensor (bipartiteCopies N ρ) σ)) =
        ((E.trace.re⁻¹ : ℝ) : ℂ) • Φ ρN := by
      have hsub : bipartiteCopies 1 (bipartiteTensor (bipartiteCopies N ρ) σ) =
          (bipartiteTensorFin ρN σ).submatrix (Equiv.prodCongr gA gB) (Equiv.prodCongr gA gB) := by
        rw [submatrix_bipartiteTensor_copiesTensorFinEquiv, bipartiteCopies_one_eq_submatrix]
        ext ⟨f1, f2⟩ ⟨h1, h2⟩
        simp [gA, gB]
      have h1 : B.map (bipartiteCopies 1 (bipartiteTensor (bipartiteCopies N ρ) σ)) =
          (bellFilterFin 2 (dA ^ N) ⊗ₖ bellFilterFin 2 (dB ^ N)) * bipartiteTensorFin ρN σ *
            (bellFilterFin 2 (dA ^ N) ⊗ₖ bellFilterFin 2 (dB ^ N))ᴴ := by
        rw [hsub]
        simpa [B, SeparableOperation.map_single] using
          SeparableOperation.map_reindex_submatrix
            (SeparableOperation.single (bellFilterFin 2 (dA ^ N)) (bellFilterFin 2 (dB ^ N)))
            gA gB (Equiv.refl _) (Equiv.refl _) (bipartiteTensorFin ρN σ)
      have hsmul_ten : bipartiteTensorFin ρN σ =
          ((E.trace.re⁻¹ : ℝ) : ℂ) • bipartiteTensorFin ρN (bipartiteChoiFin Φ) := by
        ext ⟨k, l⟩ ⟨k', l'⟩
        simp only [bipartiteTensorFin, bipartiteTensor, Matrix.submatrix_apply, Matrix.smul_apply,
          smul_eq_mul, σ, E]
        ring
      rw [h1, hsmul_ten, Matrix.mul_smul, Matrix.smul_mul,
        bellFilterFin_bipartiteTensorFin_bipartiteChoiFin]
    rw [hBmap, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hEtr_pos) hneg

/-! ## Section 2: KLC Theorem 2, Corollary 1, and EVWW PPT-entangled superactivation -/

/-- **KLC Theorem 2 (Kraus–Lewenstein–Cirac 2002, Sec. III.A.1):**
For a normalized state `ρ` (`ρ ≥ 0`, `tr ρ = 1`) and `0 < N`, `ρ` is `N`-activable by a PPT state
if and only if `klcWitnessCopies N ρ` is NOT a decomposable witness. -/
theorem isNActivable_iff_not_isDecomposableWitness_klcWitnessCopies {dA dB : ℕ}
    {N : ℕ} (hN : 0 < N)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    IsNActivable N ρ ↔ ¬ Matrix.IsDecomposableWitness (klcWitnessCopies N ρ) := by
  have hdA : dA ≠ 0 := by rintro rfl; simp at hρtr
  have hdB : dB ≠ 0 := by rintro rfl; simp at hρtr
  have : NeZero (2 * dA ^ N) := ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero N hdA)⟩
  have : NeZero (2 * dB ^ N) := ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero N hdB)⟩
  rw [isNActivable_iff_exists_isCompletelyPPTPreserving_trace_omegaProjPT_neg hN hρ]
  let ρN := (bipartiteCopies N ρ).submatrix
    (Equiv.prodCongr (copiesFinEquiv N dA).symm (copiesFinEquiv N dB).symm)
    (Equiv.prodCongr (copiesFinEquiv N dA).symm (copiesFinEquiv N dB).symm)
  change (∃ Φ, IsCompletelyPPTPreserving Φ ∧
      (partialTransposeRight (Matrix.omegaProj 2) * Φ ρN).trace.re < 0) ↔
    ¬ Matrix.IsDecomposableWitness (klcWitness ρN)
  constructor
  · rintro ⟨Φ, hΦ, hneg⟩ ⟨P, Q, hP, hQ, hW⟩
    obtain ⟨hEpsd, hEppt⟩ :=
      (isCompletelyPPTPreserving_iff_posSemidef_and_isPPT_bipartiteChoiFin Φ).mp hΦ
    obtain ⟨hRpsd, hRppt⟩ :=
      (posSemidef_and_isPPT_partialTransposeRight_iff (bipartiteChoiFin Φ)).mpr ⟨hEpsd, hEppt⟩
    rw [trace_partialTransposeRight_omegaProj_mul_map_eq, hW, Matrix.add_mul, Matrix.trace_add,
      Complex.add_re, Matrix.trace_partialTransposeLeft_mul_re] at hneg
    have h1 : 0 ≤ (P * partialTransposeRight (bipartiteChoiFin Φ)).trace.re :=
      (Complex.nonneg_iff.mp (hP.trace_mul_nonneg hRpsd)).1
    have h2 :
        0 ≤ (Q * partialTransposeLeft (partialTransposeRight (bipartiteChoiFin Φ))).trace.re :=
      (Complex.nonneg_iff.mp (hQ.trace_mul_nonneg hRppt)).1
    linarith
  · intro hnotdec
    have hWh : (klcWitness ρN).IsHermitian := klcWitnessCopies_isHermitian N hρ.1
    have hWtr : (klcWitness ρN).trace = 1 := by
      change (klcWitnessCopies N ρ).trace = 1
      rw [trace_klcWitnessCopies, hρtr, one_pow]
    obtain ⟨R, hRpsd, hRppt, hRneg⟩ :=
      Matrix.exists_posSemidef_isPPT_negative_separator_of_not_isDecomposableWitness
        hWh hWtr hnotdec
    let Φ := (bipartiteChoiFinLinearEquiv (dA ^ N) (dB ^ N) 2 2).symm (partialTransposeRight R)
    have hΦchoi : bipartiteChoiFin Φ = partialTransposeRight R :=
      (bipartiteChoiFinLinearEquiv (dA ^ N) (dB ^ N) 2 2).apply_symm_apply _
    have hΦppt : IsCompletelyPPTPreserving Φ := by
      rw [isCompletelyPPTPreserving_iff_posSemidef_and_isPPT_bipartiteChoiFin, hΦchoi]
      exact (posSemidef_and_isPPT_partialTransposeRight_iff R).mpr ⟨hRpsd, hRppt⟩
    refine ⟨Φ, hΦppt, ?_⟩
    rw [trace_partialTransposeRight_omegaProj_mul_map_eq, hΦchoi,
      partialTransposeRight_partialTransposeRight]
    exact hRneg

/-- **KLC Corollary 1 (Kraus–Lewenstein–Cirac 2002, Sec. III.A.1):**
A normalized state `ρ` (`ρ ≥ 0`, `tr ρ = 1`, `0 < N`) is neither `N`-distillable nor
`N`-activable if and only if `klcWitnessCopies N ρ` is a decomposable witness (equivalently
positive semidefinite, equivalently `ρ` is PPT). -/
theorem not_isNDistillable_and_not_isNActivable_iff_isDecomposableWitness_klcWitnessCopies
    {dA dB : ℕ} {N : ℕ} (hN : 0 < N)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    (¬ IsNDistillable N ρ ∧ ¬ IsNActivable N ρ) ↔
      Matrix.IsDecomposableWitness (klcWitnessCopies N ρ) := by
  rw [isNActivable_iff_not_isDecomposableWitness_klcWitnessCopies hN hρ hρtr, not_not]
  constructor
  · exact fun h => h.2
  · intro hdec
    have hpsd : (klcWitnessCopies N ρ).PosSemidef :=
      (klcWitness_isDecomposableWitness_iff_posSemidef _).mp hdec
    have hppt : Matrix.IsPPT ρ :=
      (klcWitnessCopies_posSemidef_iff_isPPT hN hρ (by rw [hρtr]; norm_num)).mp hpsd
    exact ⟨(isNUndistillable_iff_not_isNDistillable N ρ).mp
      (isNUndistillable_of_partialTransposeLeft_posSemidef N hppt), hdec⟩

/-- **KLC Sec. IV.A / Eggeling–Vollbrecht–Werner–Wolf (PRL 87, 257902, 2001):**
Every bipartite NPT density matrix `ρ` is either `N`-distillable or `N`-activable
(for every `N > 0`). -/
theorem isNDistillable_or_isNActivable_of_not_isPPT {dA dB : ℕ}
    {N : ℕ} (hN : 0 < N)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) (hnppt : ¬ Matrix.IsPPT ρ) :
    IsNDistillable N ρ ∨ IsNActivable N ρ := by
  by_contra h
  push Not at h
  have hdec :=
    (not_isNDistillable_and_not_isNActivable_iff_isDecomposableWitness_klcWitnessCopies
      hN hρ hρtr).mp h
  have hpsd := (klcWitness_isDecomposableWitness_iff_posSemidef _).mp hdec
  exact hnppt ((klcWitnessCopies_posSemidef_iff_isPPT hN hρ (by rw [hρtr]; norm_num)).mp hpsd)

/-- **Non-decomposable KLC witness and PPT-entangled superactivation:**
For every `N`-undistillable NPT density matrix `ρ` (`ρ ≥ 0`, `tr ρ = 1`, `¬ IsPPT ρ`, `0 < N`):
1. `klcWitnessCopies N ρ` is a Hermitian, trace-one, non-PSD, block-positive (`HasSchmidtRankLE 1`),
   non-decomposable (`¬ Matrix.IsDecomposableWitness`) entanglement witness; and
2. there exists a trace-one PPT **entangled** state `σ` (`σ ≥ 0`, `tr σ = 1`, `IsPPT σ`,
   `¬ IsSeparable σ`) such that `bipartiteTensor (bipartiteCopies N ρ) σ` is `1`-distillable. -/
theorem klcWitnessCopies_nonDecomposable_and_exists_ppt_entangled_superactivation {dA dB : ℕ}
    {N : ℕ} (hN : 0 < N)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hnppt : ¬ Matrix.IsPPT ρ) (hundist : IsNUndistillable N ρ) :
    ((klcWitnessCopies N ρ).IsHermitian ∧
      (klcWitnessCopies N ρ).trace = 1 ∧
      ¬ (klcWitnessCopies N ρ).PosSemidef ∧
      (∀ ψ : Fin (2 * dA ^ N) × Fin (2 * dB ^ N) → ℂ,
        Matrix.HasSchmidtRankLE 1 ψ →
          0 ≤ (klcWitnessCopies N ρ * Matrix.vecMulVec ψ (star ψ)).trace.re) ∧
      ¬ Matrix.IsDecomposableWitness (klcWitnessCopies N ρ)) ∧
    ∃ (dC dD : ℕ) (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ),
      σ.PosSemidef ∧ σ.trace = 1 ∧ Matrix.IsPPT σ ∧ ¬ Matrix.IsSeparable σ ∧
        IsNDistillable 1 (bipartiteTensor (bipartiteCopies N ρ) σ) := by
  have hact : IsNActivable N ρ := by
    rcases isNDistillable_or_isNActivable_of_not_isPPT hN hρ hρtr hnppt with hdist | hact
    · exact absurd hdist ((isNUndistillable_iff_not_isNDistillable N ρ).mp hundist)
    · exact hact
  have hnotdec : ¬ Matrix.IsDecomposableWitness (klcWitnessCopies N ρ) :=
    (isNActivable_iff_not_isDecomposableWitness_klcWitnessCopies hN hρ hρtr).mp hact
  have hnotpsd : ¬ (klcWitnessCopies N ρ).PosSemidef := fun hpsd =>
    hnotdec ((klcWitness_isDecomposableWitness_iff_posSemidef _).mpr hpsd)
  have hbp :=
    (isNUndistillable_iff_forall_hasSchmidtRankLE_one_klcWitnessCopies_nonneg hN hρ.1).mp hundist
  obtain ⟨_, dC, dD, σ, hσpsd, hσtr, hσppt, hdist⟩ := hact
  have hσent : ¬ Matrix.IsSeparable σ := by
    intro hσsep
    have hXpsd : (bipartiteTensor (bipartiteCopies N ρ) σ).PosSemidef :=
      bipartiteTensor_posSemidef (bipartiteCopies_posSemidef N hρ) hσpsd
    obtain ⟨S, hneg⟩ :=
      (isNDistillable_iff_exists_separableOperation_trace_omegaProjPT_neg one_pos hXpsd.1).mp hdist
    let S1 : SeparableOperation
        ((Fin N → Fin dA) × Fin dC) ((Fin N → Fin dB) × Fin dD) (Fin 2) (Fin 2) :=
      S.reindex (Equiv.funUnique (Fin 1) _).symm (Equiv.funUnique (Fin 1) _).symm
        (Equiv.refl _) (Equiv.refl _)
    have hS1 : S1.map (bipartiteTensor (bipartiteCopies N ρ) σ) =
        S.map (bipartiteCopies 1 (bipartiteTensor (bipartiteCopies N ρ) σ)) := by
      rw [bipartiteCopies_one_eq_submatrix]
      simpa [S1] using
        SeparableOperation.map_reindex S (Equiv.funUnique (Fin 1) _).symm
          (Equiv.funUnique (Fin 1) _).symm (Equiv.refl _) (Equiv.refl _)
          (bipartiteTensor (bipartiteCopies N ρ) σ)
    rw [← hS1] at hneg
    obtain ⟨ι, hι, A, B, hAB, hσeq⟩ := hσsep
    classical
    choose mA uA huA using fun i => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hAB i).1
    choose mB uB huB using fun i => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hAB i).2
    let liftA : (i : ι) → Fin (mA i) →
        Matrix ((Fin N → Fin dA) × Fin dC) (Fin N → Fin dA) ℂ :=
      fun i r => Matrix.of fun p a => if p.1 = a then uA i r p.2 else 0
    let liftB : (i : ι) → Fin (mB i) →
        Matrix ((Fin N → Fin dB) × Fin dD) (Fin N → Fin dB) ℂ :=
      fun i s => Matrix.of fun q b => if q.1 = b then uB i s q.2 else 0
    let Tsep : SeparableOperation (Fin N → Fin dA) (Fin N → Fin dB)
        ((Fin N → Fin dA) × Fin dC) ((Fin N → Fin dB) × Fin dD) :=
      { Index := Σ i : ι, Fin (mA i) × Fin (mB i)
        left := fun ⟨i, r, _⟩ => liftA i r
        right := fun ⟨i, _, s⟩ => liftB i s }
    have hTmap : Tsep.map (bipartiteCopies N ρ) = bipartiteTensor (bipartiteCopies N ρ) σ := by
      ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
      rw [SeparableOperation.map_apply, Matrix.sum_apply]
      change (∑ p : Σ i : ι, Fin (mA i) × Fin (mB i), _) = _
      rw [Fintype.sum_sigma]
      simp only [bipartiteTensor_apply, hσeq, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, huA i, huB i, Matrix.sum_kronecker_sum]
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun (r : Fin (mA i)) _ =>
        Finset.sum_congr rfl fun (s : Fin (mB i)) _ => ?_
      simp only [Tsep, liftA, liftB, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (a', b')]
      · rw [Finset.sum_eq_single (a, b)]
        · simp [star_mul']; ring
        · rintro ⟨q1, q2⟩ _ hq
          by_cases h1 : a = q1
          · have h2 : b ≠ q2 := fun h2 => hq (by rw [h1, h2])
            simp [h1, h2]
          · simp [h1]
        · simp
      · rintro ⟨q1, q2⟩ _ hq
        by_cases h1 : a' = q1
        · have h2 : b' ≠ q2 := fun h2 => hq (by rw [h1, h2])
          simp [h1, h2]
        · simp [h1]
      · simp
    have hdistN : IsNDistillable N ρ := by
      rw [isNDistillable_iff_exists_separableOperation_trace_omegaProjPT_neg hN hρ.1]
      refine ⟨S1.comp Tsep, ?_⟩
      rwa [SeparableOperation.map_comp, hTmap]
    exact (isNUndistillable_iff_not_isNDistillable N ρ).mp hundist hdistN
  exact ⟨⟨klcWitnessCopies_isHermitian N hρ.1, by rw [trace_klcWitnessCopies, hρtr, one_pow],
    hnotpsd, hbp, hnotdec⟩, dC, dD, σ, hσpsd, hσtr, hσppt, hσent, hdist⟩

end Superactivation

end QuantumInfo
