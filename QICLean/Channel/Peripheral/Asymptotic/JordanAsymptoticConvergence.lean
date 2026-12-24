/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Radius.SubperipheralSpectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import QICLean.Channel.Peripheral.Projection.SpectralProjection
public import QICLean.Spectral.Jordan.ConditionNumber
import QICLean.Channel.Peripheral.Asymptotic.SchurAsymptoticConvergence
import QICLean.Spectral.Jordan.JordanUniqueness
import QICLean.Analysis.Norm.BlockDiagonalNorm
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Channel.Determinant.Bound
import QICLean.Spectral.Jordan.JordanBasis
import QICLean.Spectral.Jordan.Similarity

/-!
# Jordan-form asymptotic convergence (Wolf Equations (8.106)--(8.109))

This file formalizes Wolf's Theorem "Asymptotic convergence I" and Equations
(8.106)--(8.109) for a positive trace-preserving linear map
`T : M_D(ℂ) → M_D(ℂ)` (`[NeZero D]`).

Following Wolf's Jordan-decomposition route:

1. Any normalized Jordan similarity `T̂ = P J Q` (`P Q = Q P = I`,
   `J = (jordanBlockDirectSum D_b a).submatrix e e`, `∀ i, 0 < D_b i`)
   simultaneously brings `T̂ - T̂_ϕ` to the subperipheral Jordan matrix `J_sub`
   obtained by keeping only blocks with `‖a i‖ < 1` and zeroing out peripheral
   blocks (`‖a i‖ = 1`), where `T_ϕ = T T_φ` is the phase-weighted peripheral
   map (`transferMatrix_sub_peripheralWeightedProjection_eq_conj_subperipheralJordan`).
2. For every positive exponent `0 < n`, `‖J_sub ^ n‖` depends only on the
   multiset of subperipheral Jordan blocks of `T̂`, which is invariant across
   all admissible Jordan bases by `Matrix.jordanBlock_mem_iff_of_similar`.
   Passing through `Matrix.jordanConditionNumber_bounds` (with no minimizing
   Jordan basis assumed) yields Wolf's Equation (8.108) with the actual infimum
   `κ_T = Matrix.jordanConditionNumber (transferMatrix T)`.
3. Identifying the maximal subperipheral modulus `μ = T.subperipheralModulus`
   and maximal Jordan-block dimension `d_μ = T.subperipheralMaxJordanDim` with
   the lexicographically maximal block of `J_sub`, the landed block-direct-sum
   and Eq. (8.104) estimates yield:
   * Wolf Equation (8.106) (lower bound, both the existential `C₁ > 0` for all
     `0 < n` and the explicit displayed `C₁ = κ_T⁻¹ (μ (d_μ - 1))^{-(d_μ - 1)}`
     for `d_μ - 1 ≤ n`, including `C₁ = κ_T⁻¹` when `d_μ = 1`) for `0 < μ`;
   * Wolf Equation (8.107) (upper bound `∃ C₂ > 0` for all `0 < n`) for `0 < μ`;
   * Exact vanishing for `d_μ ≤ n` (`0 < n`) when `μ = 0` (covering both empty
     subperipheral spectrum `d_μ = 0` and nilpotent zero-eigenvalue blocks
     `d_μ ≥ 1`);
   * Wolf Equation (8.109) (`κ_T⁻¹ μ^n ≤ ‖T̂^n - T̂_ϕ^n‖ ≤ κ_T μ^n` for all
     `0 < n`, i.e., `C₁ = κ_T⁻¹` and `C₂ = κ_T`) whenever `T̂` is
     diagonalizable, including `μ = 0` and empty subperipheral spectrum.

## Main definitions

* `Matrix.subperipheralJordanMatrix` — the subperipheral part of a normalized
  Jordan matrix obtained by zeroing out blocks with `¬ ‖a i‖ < 1`.

## Main results

* `IsPositiveMap.transferMatrix_sub_peripheralWeightedProjection_eq_conj_subperipheralJordan`
  — `T̂ - T̂_ϕ = P J_sub Q` in any Jordan basis of `T̂`.
* `IsPositiveMap.l2_opNorm_pow_sub_peripheralWeightedProjection_jordanConditionNumber_bounds`
  — Wolf Equation (8.108) with the actual infimum `κ_T`.
* `IsPositiveMap.le_l2_opNorm_pow_sub_peripheralWeightedProjection_explicit` —
  explicit displayed lower constant `C₁` of Wolf Equation (8.106).
* `IsPositiveMap.exists_pos_le_l2_opNorm_pow_sub_peripheralWeightedProjection` —
  existential lower bound of Wolf Equation (8.106) for all `0 < n`.
* `IsPositiveMap.exists_pos_l2_opNorm_pow_sub_peripheralWeightedProjection_le` —
  upper bound of Wolf Equation (8.107) for all `0 < n`.
* `IsPositiveMap.asymptotic_convergence_jordan` — Wolf Theorem "Asymptotic
  convergence I" (Equations (8.106)--(8.107)) for `0 < μ`.
* `IsPositiveMap.pow_sub_peripheralWeightedProjection_pow_eq_zero_of_subperipheralModulus_eq_zero`
  — exact nilpotence range `d_μ ≤ n` (`0 < n`) for the `μ = 0` qualification.
* `IsPositiveMap.l2_opNorm_pow_sub_peripheralWeightedProjection_of_diagonalizable`
  — Wolf Equation (8.109) (`C₁ = κ_T⁻¹`, `C₂ = κ_T`) for diagonalizable `T̂`.
* `IsPositiveMap.l2_opNorm_pow_sub_peripheralWeightedProjection_of_diagonal_similarity`
  — matrix-similarity form of Wolf Equation (8.109).

## References

* Michael M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 8,
  Theorem "Asymptotic convergence I" and Equations (8.106)--(8.109); local
  source `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines
  1221--1272.
* Qualification record:
  `docs/paper-gaps/wolf_thm823_jordan_scaling_qualifications.tex`.
-/

@[expose] public section

noncomputable section

open Matrix Module
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### Subperipheral Jordan matrix and norm invariance -/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Given a normalized Jordan block direct sum `(D, a)` transported along
`e : ι ≃ Σ i, Fin (D i)`, its **subperipheral Jordan matrix** retains all
blocks with `‖a i‖ < 1` and replaces every other block by zero.
Source: Wolf (2012), Chapter 8, lines 1248--1254. -/
def subperipheralJordanMatrix {K : ℕ} (D : Fin K → ℕ) (a : Fin K → ℂ)
    (e : ι ≃ Σ i : Fin K, Fin (D i)) : Matrix ι ι ℂ :=
  (blockDiagonal' (fun i : Fin K ↦
    if ‖a i‖ < 1 then jordanBlock (D i) (a i) else 0)).submatrix e e

private theorem l2_opNNNorm_subperipheralJordanMatrix_pow {K : ℕ}
    (D : Fin K → ℕ) (a : Fin K → ℂ) (e : ι ≃ Σ i : Fin K, Fin (D i))
    {n : ℕ} (hn : 0 < n) :
    ‖subperipheralJordanMatrix D a e ^ n‖₊ =
      (Finset.univ.filter fun i : Fin K ↦ ‖a i‖ < 1).sup
        (fun i ↦ ‖jordanBlock (D i) (a i) ^ n‖₊) := by
  have hre : subperipheralJordanMatrix D a e =
      Matrix.reindexAlgEquiv ℂ ℂ e.symm
        (blockDiagonal' (fun i : Fin K ↦
          if ‖a i‖ < 1 then jordanBlock (D i) (a i) else 0)) := by
    ext i j; simp [subperipheralJordanMatrix]
  have hnorm_eq :
      ‖subperipheralJordanMatrix D a e ^ n‖ =
        ‖blockDiagonal' (fun i : Fin K ↦
          if ‖a i‖ < 1 then jordanBlock (D i) (a i) else 0) ^ n‖ := by
    rw [hre, ← map_pow (Matrix.reindexAlgEquiv ℂ ℂ e.symm) _ n]
    exact Matrix.l2_opNorm_reindex_equiv e.symm _
  have hnn_eq :
      ‖subperipheralJordanMatrix D a e ^ n‖₊ =
        ‖blockDiagonal' (fun i : Fin K ↦
          if ‖a i‖ < 1 then jordanBlock (D i) (a i) else 0) ^ n‖₊ := by
    exact NNReal.eq hnorm_eq
  rw [hnn_eq, ← blockDiagonal'_pow, l2_opNNNorm_blockDiagonal']
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    change ‖(if ‖a i‖ < 1 then jordanBlock (D i) (a i) else 0) ^ n‖₊ ≤ _
    by_cases hlt : ‖a i‖ < 1
    · rw [ite_eq_left hlt]
      exact Finset.le_sup (f := fun i ↦ ‖jordanBlock (D i) (a i) ^ n‖₊)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    · rw [ite_eq_right hlt, zero_pow hn.ne', nnNorm_zero]
      exact bot_le
  · refine Finset.sup_le fun i hi ↦ ?_
    have hlt : ‖a i‖ < 1 := (Finset.mem_filter.mp hi).2
    have hle := Finset.le_sup
      (f := fun j : Fin K ↦ ‖((fun j ↦
        if ‖a j‖ < 1 then jordanBlock (D j) (a j) else 0) ^ n) j‖₊)
      (Finset.mem_univ i)
    simpa [Pi.pow_apply, hlt] using hle

private theorem finset_filter_sup_eq_subtype_sup {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (g : α → NNReal) :
    (Finset.univ.filter p).sup g = Finset.univ.sup (fun i : {x : α // p x} ↦ g i.val) := by
  apply le_antisymm
  · refine Finset.sup_le fun i hi ↦ ?_
    exact Finset.le_sup (f := fun j : {x : α // p x} ↦ g j.val)
      (Finset.mem_univ ⟨i, (Finset.mem_filter.mp hi).2⟩)
  · refine Finset.sup_le fun i _ ↦ ?_
    exact Finset.le_sup (f := g) (Finset.mem_filter.mpr ⟨Finset.mem_univ i.val, i.property⟩)

private theorem l2_opNorm_subperipheralJordanMatrix_pow_eq_directSum {K : ℕ}
    (D : Fin K → ℕ) (a : Fin K → ℂ) (e : ι ≃ Σ i : Fin K, Fin (D i))
    {n : ℕ} (hn : 0 < n) :
    ‖subperipheralJordanMatrix D a e ^ n‖ =
      ‖jordanBlockDirectSum
        (fun i : {i : Fin K // ‖a i‖ < 1} ↦ D i.val)
        (fun i : {i : Fin K // ‖a i‖ < 1} ↦ a i.val) ^ n‖ := by
  have hnn : ‖subperipheralJordanMatrix D a e ^ n‖₊ =
      ‖jordanBlockDirectSum
        (fun i : {i : Fin K // ‖a i‖ < 1} ↦ D i.val)
        (fun i : {i : Fin K // ‖a i‖ < 1} ↦ a i.val) ^ n‖₊ := by
    rw [l2_opNNNorm_subperipheralJordanMatrix_pow D a e hn,
      l2_opNNNorm_jordanBlockDirectSum_pow]
    exact finset_filter_sup_eq_subtype_sup (fun i : Fin K ↦ ‖a i‖ < 1)
      (fun i ↦ ‖jordanBlock (D i) (a i) ^ n‖₊)
  exact congrArg NNReal.toReal hnn

private theorem l2_opNorm_subperipheralJordanMatrix_pow_eq_of_similar {K₁ K₂ : ℕ}
    (D₁ : Fin K₁ → ℕ) (a₁ : Fin K₁ → ℂ) (e₁ : ι ≃ Σ i : Fin K₁, Fin (D₁ i))
    (D₂ : Fin K₂ → ℕ) (a₂ : Fin K₂ → ℂ) (e₂ : ι ≃ Σ i : Fin K₂, Fin (D₂ i))
    (hD₁ : ∀ i, 0 < D₁ i) (hD₂ : ∀ j, 0 < D₂ j)
    (P₁ Q₁ P₂ Q₂ X : Matrix ι ι ℂ)
    (hPQ₁ : P₁ * Q₁ = 1) (hQP₁ : Q₁ * P₁ = 1)
    (hPQ₂ : P₂ * Q₂ = 1) (hQP₂ : Q₂ * P₂ = 1)
    (hX₁ : X = P₁ * (jordanBlockDirectSum D₁ a₁).submatrix e₁ e₁ * Q₁)
    (hX₂ : X = P₂ * (jordanBlockDirectSum D₂ a₂).submatrix e₂ e₂ * Q₂)
    {n : ℕ} (hn : 0 < n) :
    ‖subperipheralJordanMatrix D₁ a₁ e₁ ^ n‖ =
      ‖subperipheralJordanMatrix D₂ a₂ e₂ ^ n‖ := by
  have hnn : ‖subperipheralJordanMatrix D₁ a₁ e₁ ^ n‖₊ =
      ‖subperipheralJordanMatrix D₂ a₂ e₂ ^ n‖₊ := by
    rw [l2_opNNNorm_subperipheralJordanMatrix_pow D₁ a₁ e₁ hn,
      l2_opNNNorm_subperipheralJordanMatrix_pow D₂ a₂ e₂ hn]
    apply le_antisymm
    · refine Finset.sup_le fun i hi ↦ ?_
      have hlt : ‖a₁ i‖ < 1 := (Finset.mem_filter.mp hi).2
      obtain ⟨j, hj_a, hj_D⟩ := (jordanBlock_mem_iff_of_similar D₁ a₁ e₁ D₂ a₂ e₂ hD₁ hD₂
        P₁ Q₁ P₂ Q₂ X hPQ₁ hQP₁ hPQ₂ hQP₂ hX₁ hX₂ (a₁ i) (D₁ i)).mp ⟨i, rfl, rfl⟩
      rw [← hj_a, ← hj_D]
      exact Finset.le_sup (f := fun j ↦ ‖jordanBlock (D₂ j) (a₂ j) ^ n‖₊)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rwa [hj_a]⟩)
    · refine Finset.sup_le fun j hj ↦ ?_
      have hlt : ‖a₂ j‖ < 1 := (Finset.mem_filter.mp hj).2
      obtain ⟨i, hi_a, hi_D⟩ := (jordanBlock_mem_iff_of_similar D₁ a₁ e₁ D₂ a₂ e₂ hD₁ hD₂
        P₁ Q₁ P₂ Q₂ X hPQ₁ hQP₁ hPQ₂ hQP₂ hX₁ hX₂ (a₂ j) (D₂ j)).mpr ⟨j, rfl, rfl⟩
      rw [← hi_a, ← hi_D]
      exact Finset.le_sup (f := fun i ↦ ‖jordanBlock (D₁ i) (a₁ i) ^ n‖₊)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rwa [hi_a]⟩)
  exact congrArg NNReal.toReal hnn

end Matrix

/-! ### Vectorization intertwining and channel Jordan decomposition -/

section TransferMatrixIntertwining

variable {D : ℕ}

private def vecLinearEquiv (D : ℕ) :
    Matrix (Fin D) (Fin D) ℂ ≃ₗ[ℂ] (Fin D × Fin D → ℂ) where
  toFun := Matrix.vec
  invFun v i j := v (j, i)
  map_add' _ _ := by ext ⟨j, i⟩; rfl
  map_smul' _ _ := by ext ⟨j, i⟩; rfl
  left_inv X := by ext i j; rfl
  right_inv v := by ext ⟨j, i⟩; rfl

private theorem transferMatrix_toLin'_sub_smul_pow_vecLinearEquiv
    (T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) (lam : ℂ) (m : ℕ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    (((transferMatrix T).toLin' - lam • (1 : Module.End ℂ (Fin D × Fin D → ℂ))) ^ m)
        (vecLinearEquiv D X) =
      vecLinearEquiv D (((T - lam • (1 : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ))) ^ m) X) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      Matrix.toLin'_apply', Matrix.mulVecLin_apply, map_sub, map_smul]
    exact congrArg (· - lam • vecLinearEquiv D _) (transferMatrix_mulVec_eq T _)

private theorem mem_genEigenspace_transferMatrix_iff
    (T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) (lam : ℂ) (m : ℕ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    vecLinearEquiv D X ∈ Module.End.genEigenspace (transferMatrix T).toLin' lam m ↔
      X ∈ T.genEigenspace lam m := by
  rw [Module.End.genEigenspace_nat, Module.End.genEigenspace_nat, LinearMap.mem_ker,
    LinearMap.mem_ker, transferMatrix_toLin'_sub_smul_pow_vecLinearEquiv]
  exact ⟨fun h ↦ (vecLinearEquiv D).injective (by simpa using h), fun h ↦ by simp [h]⟩

private theorem mem_maxGenEigenspace_transferMatrix_iff
    (T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) (lam : ℂ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    vecLinearEquiv D X ∈ Module.End.maxGenEigenspace (transferMatrix T).toLin' lam ↔
      X ∈ T.maxGenEigenspace lam := by
  rw [Module.End.mem_maxGenEigenspace, Module.End.mem_maxGenEigenspace]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, (vecLinearEquiv D).injective ?_⟩
    rw [map_zero, ← transferMatrix_toLin'_sub_smul_pow_vecLinearEquiv]
    exact hm
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [transferMatrix_toLin'_sub_smul_pow_vecLinearEquiv, hm, map_zero]⟩

private theorem maxGenEigenspaceIndex_transferMatrix_eq
    (T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) (lam : ℂ) :
    Module.End.maxGenEigenspaceIndex (transferMatrix T).toLin' lam =
      T.maxGenEigenspaceIndex lam := by
  let seqT : ℕ →o Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) :=
    (T.genEigenspace lam).comp WithTop.coeOrderHom.toOrderHom
  let seqM : ℕ →o Submodule ℂ (Fin D × Fin D → ℂ) :=
    (Module.End.genEigenspace (transferMatrix T).toLin' lam).comp WithTop.coeOrderHom.toOrderHom
  change monotonicSequenceLimitIndex seqM = monotonicSequenceLimitIndex seqT
  rw [monotonicSequenceLimitIndex, monotonicSequenceLimitIndex]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  have hiff : ∀ m₁ m₂ : ℕ, seqM m₁ = seqM m₂ ↔ seqT m₁ = seqT m₂ := by
    intro m₁ m₂
    constructor
    · intro h
      ext X
      change X ∈ T.genEigenspace lam m₁ ↔ X ∈ T.genEigenspace lam m₂
      rw [← mem_genEigenspace_transferMatrix_iff T lam m₁ X,
        ← mem_genEigenspace_transferMatrix_iff T lam m₂ X]
      exact SetLike.ext_iff.mp h (vecLinearEquiv D X)
    · intro h
      ext v
      obtain ⟨X, rfl⟩ := (vecLinearEquiv D).surjective v
      change vecLinearEquiv D X ∈ Module.End.genEigenspace (transferMatrix T).toLin' lam m₁ ↔
        vecLinearEquiv D X ∈ Module.End.genEigenspace (transferMatrix T).toLin' lam m₂
      rw [mem_genEigenspace_transferMatrix_iff T lam m₁ X,
        mem_genEigenspace_transferMatrix_iff T lam m₂ X]
      exact SetLike.ext_iff.mp h X
  exact ⟨fun h m hm ↦ (hiff n m).mp (h m hm), fun h m hm ↦ (hiff n m).mpr (h m hm)⟩

private theorem forall_maxGenEigenspace_eq_eigenspace_transferMatrix_iff
    (T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) :
    (∀ lam : ℂ, Module.End.maxGenEigenspace (transferMatrix T).toLin' lam =
        Module.End.eigenspace (transferMatrix T).toLin' lam) ↔
      (∀ lam : ℂ, T.maxGenEigenspace lam = T.eigenspace lam) := by
  have heig : ∀ (lam : ℂ) (X : Matrix (Fin D) (Fin D) ℂ),
      vecLinearEquiv D X ∈ Module.End.eigenspace (transferMatrix T).toLin' lam ↔
        X ∈ T.eigenspace lam := by
    intro lam X
    rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply',
      Matrix.mulVecLin_apply]
    have hmul : transferMatrix T *ᵥ vecLinearEquiv D X = vecLinearEquiv D (T X) :=
      transferMatrix_mulVec_eq T X
    rw [hmul, ← map_smul]
    exact (vecLinearEquiv D).injective.eq_iff
  constructor
  · intro h lam
    ext X
    rw [← mem_maxGenEigenspace_transferMatrix_iff T lam X, ← heig lam X]
    exact SetLike.ext_iff.mp (h lam) (vecLinearEquiv D X)
  · intro h lam
    ext v
    obtain ⟨X, rfl⟩ := (vecLinearEquiv D).surjective v
    rw [mem_maxGenEigenspace_transferMatrix_iff T lam X, heig lam X]
    exact SetLike.ext_iff.mp (h lam) X

end TransferMatrixIntertwining

/-! ### Wolf's Theorem "Asymptotic convergence I" (Equations (8.106)--(8.109)) -/

section JordanAsymptoticConvergence

variable {D : ℕ}

private theorem sub_smul_pow_mul_of_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X P J : Matrix ι ι ℂ) (hXP : X * P = P * J) (lam : ℂ) (m : ℕ) :
    (X - lam • 1) ^ m * P = P * (J - lam • 1) ^ m := by
  have h1 : (X - lam • 1) * P = P * (J - lam • 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hXP]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

private theorem toLin'_sub_smul_pow_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (lam : ℂ) (m : ℕ) (v : ι → ℂ) :
    (((X.toLin' : Module.End ℂ (ι → ℂ)) - lam • (1 : Module.End ℂ (ι → ℂ))) ^ m) v =
      ((X - lam • 1) ^ m) *ᵥ v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', ← Matrix.mulVec_mulVec]
    change X *ᵥ (((X - lam • 1) ^ m) *ᵥ v) - lam • (((X - lam • 1) ^ m) *ᵥ v) =
      (X - lam • 1) *ᵥ (((X - lam • 1) ^ m) *ᵥ v)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem jordanBlockDirectSum_submatrix_sub_smul_pow_single {ι : Type*} [Fintype ι]
    [DecidableEq ι] {K : ℕ} (D_b : Fin K → ℕ) (a : Fin K → ℂ)
    (e : ι ≃ Σ i : Fin K, Fin (D_b i)) (hD_b : ∀ i, 0 < D_b i) (p : ι) :
    (((jordanBlockDirectSum D_b a).submatrix e e - a (e p).1 • 1) ^ D_b (e p).1) *ᵥ
        Pi.single p 1 = 0 := by
  let k : Fin K := (e p).1
  have hre : (jordanBlockDirectSum D_b a).submatrix e e =
      Matrix.reindexAlgEquiv ℂ ℂ e.symm (jordanBlockDirectSum D_b a) := by
    ext i j; simp
  have hsub_pow :
      ((jordanBlockDirectSum D_b a).submatrix e e - a k • 1) ^ D_b k =
        (blockDiagonal' (fun i : Fin K ↦
          (jordanBlock (D_b i) (a i) - a k • 1) ^ D_b k)).submatrix e e := by
    have h1 : (jordanBlockDirectSum D_b a).submatrix e e - a k • 1 =
        Matrix.reindexAlgEquiv ℂ ℂ e.symm (jordanBlockDirectSum D_b a - a k • 1) := by
      rw [map_sub, map_smul, map_one, hre]
    rw [h1, jordanBlockDirectSum_sub_smul, ← map_pow (Matrix.reindexAlgEquiv ℂ ℂ e.symm),
      ← blockDiagonal'_pow]
    ext i j
    simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]
    rfl
  rw [hsub_pow]
  ext i
  rw [Matrix.mulVec_single_one, Pi.zero_apply, Matrix.col_apply, Matrix.submatrix_apply]
  rcases hi : e i with ⟨ii, ri⟩
  rcases hp : e p with ⟨ip, rp⟩
  have hkip : k = ip := by simp [k, hp]
  rw [blockDiagonal'_apply]
  by_cases hii : ii = ip
  · subst hii
    rw [dite_eq_left rfl, cast_eq]
    subst hkip
    have hzero : (jordanBlock (D_b k) (a k) - a k • 1) ^ D_b k = 0 := by
      have : jordanBlock (D_b k) (a k) - a k • 1 = nilpotentShift (D_b k) := by
        simp [jordanBlock]
      rw [this]
      have : NeZero (D_b k) := ⟨(hD_b k).ne'⟩
      exact nilpotentShift_pow_D_eq_zero (D_b k)
    rw [hzero, Matrix.zero_apply]
  · rw [dite_eq_right hii]

/-- In any normalized Jordan similarity `T̂ = P J Q` of a positive
trace-preserving map `T`, removing the phase-weighted peripheral map `T_ϕ`
zeroes out precisely the peripheral Jordan blocks (`‖a i‖ = 1`) and preserves
all subperipheral Jordan blocks (`‖a i‖ < 1`).
Source: Wolf (2012), Chapter 8, proof of Equation (8.108), lines 1248--1250. -/
theorem IsPositiveMap.transferMatrix_sub_peripheralWeightedProjection_eq_conj_subperipheralJordan
    [NeZero D] {T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    {K : ℕ} (D_b : Fin K → ℕ) (a : Fin K → ℂ)
    (e : (Fin D × Fin D) ≃ Σ i : Fin K, Fin (D_b i))
    (hD_b : ∀ i, 0 < D_b i)
    (P Q : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hT : transferMatrix T = P * (jordanBlockDirectSum D_b a).submatrix e e * Q) :
    transferMatrix (T - T.peripheralWeightedProjection) =
      P * subperipheralJordanMatrix D_b a e * Q := by
  let J : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
    (jordanBlockDirectSum D_b a).submatrix e e
  let Jsub : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
    subperipheralJordanMatrix D_b a e
  suffices hmul : transferMatrix (T - T.peripheralWeightedProjection) * P = P * Jsub by
    calc
      transferMatrix (T - T.peripheralWeightedProjection) =
          transferMatrix (T - T.peripheralWeightedProjection) * (P * Q) := by
        rw [hPQ, Matrix.mul_one]
      _ = (transferMatrix (T - T.peripheralWeightedProjection) * P) * Q := by
        rw [Matrix.mul_assoc]
      _ = P * Jsub * Q := by rw [hmul]
  have hcol : ∀ p : Fin D × Fin D,
      transferMatrix (T - T.peripheralWeightedProjection) *ᵥ (P *ᵥ Pi.single p 1) =
        P *ᵥ (Jsub *ᵥ Pi.single p 1) := by
    intro p
    let k : Fin K := (e p).1
    let w : Fin D × Fin D → ℂ := P *ᵥ Pi.single p 1
    let X : Matrix (Fin D) (Fin D) ℂ := (vecLinearEquiv D).symm w
    have hXw : vecLinearEquiv D X = w := (vecLinearEquiv D).apply_symm_apply w
    have hTP_eq : transferMatrix T * P = P * J := by
      calc
        transferMatrix T * P = P * J * (Q * P) := by rw [hT, Matrix.mul_assoc]
        _ = P * J := by rw [hQP, Matrix.mul_one]
    have hX_gen : X ∈ T.maxGenEigenspace (a k) := by
      rw [← mem_maxGenEigenspace_transferMatrix_iff, hXw, Module.End.mem_maxGenEigenspace]
      refine ⟨D_b k, ?_⟩
      rw [toLin'_sub_smul_pow_apply, Matrix.mulVec_mulVec,
        sub_smul_pow_mul_of_mul_eq (transferMatrix T) P J hTP_eq (a k) (D_b k),
        ← Matrix.mulVec_mulVec,
        jordanBlockDirectSum_submatrix_sub_smul_pow_single D_b a e hD_b p, Matrix.mulVec_zero]
    -- Also `a k` is an eigenvalue of `T`, so `‖a k‖ ≤ 1`.
    have hak_eig : T.HasEigenvalue (a k) := by
      rw [transferMatrix_hasEigenvalue_iff]
      exact (hasEigenvalue_iff_exists_jordanBlock D_b a e hD_b P Q (transferMatrix T)
        hPQ hQP hT (a k)).mpr ⟨k, rfl⟩
    have hak_le : ‖a k‖ ≤ 1 := hPos.eigenvalue_norm_le_one_of_tracePreserving hTP (a k) hak_eig
    -- Compare column `p` of `Jsub` and `J`.
    by_cases hlt : ‖a k‖ < 1
    · have hX_nonper : X ∈ T.nonPeripheralSubspace := by
        rw [Module.End.nonPeripheralSubspace]
        have hmem : a k ∈ {w : ℂ | T.HasEigenvalue w ∧ ‖w‖ ≠ 1} := ⟨hak_eig, ne_of_lt hlt⟩
        exact le_biSup T.maxGenEigenspace hmem hX_gen
      have hPX : T.peripheralProjection X = 0 :=
        T.peripheralProjection_apply_eq_zero_iff.mpr hX_nonper
      have hsubX : (T - T.peripheralWeightedProjection) X = T X := by
        rw [LinearMap.sub_apply, Module.End.peripheralWeightedProjection, LinearMap.comp_apply,
          hPX, map_zero, sub_zero]
      have hJsub_col : Jsub *ᵥ Pi.single p 1 = J *ᵥ Pi.single p 1 := by
        ext i
        rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply]
        simp only [Jsub, J, subperipheralJordanMatrix, jordanBlockDirectSum, Matrix.submatrix_apply,
          blockDiagonal'_apply]
        by_cases hik : (e i).1 = (e p).1
        · rw [dite_eq_left hik, dite_eq_left hik]
          have hlt' : ‖a (e i).1‖ < 1 := by simpa only [k, ← hik] using hlt
          rw [ite_eq_left hlt']
        · rw [dite_eq_right hik, dite_eq_right hik]
      calc
        transferMatrix (T - T.peripheralWeightedProjection) *ᵥ w =
            vecLinearEquiv D ((T - T.peripheralWeightedProjection) X) := by
          rw [← hXw]
          exact transferMatrix_mulVec_eq (T - T.peripheralWeightedProjection) X
        _ = vecLinearEquiv D (T X) := by rw [hsubX]
        _ = transferMatrix T *ᵥ w := by
          rw [← hXw]
          exact (transferMatrix_mulVec_eq T X).symm
        _ = P *ᵥ (J *ᵥ Pi.single p 1) := by
          simp only [w, Matrix.mulVec_mulVec, hTP_eq]
        _ = P *ᵥ (Jsub *ᵥ Pi.single p 1) := by rw [hJsub_col]
    · have hak_eq : ‖a k‖ = 1 := le_antisymm hak_le (not_lt.mp hlt)
      have hX_per : X ∈ T.peripheralSubspace := by
        rw [Module.End.peripheralSubspace]
        have hmem : a k ∈ peripheralEigenvalues T := ⟨hak_eig, hak_eq⟩
        exact le_biSup T.maxGenEigenspace hmem hX_gen
      have hPX : T.peripheralProjection X = X := T.peripheralProjection_apply_of_mem hX_per
      have hsubX : (T - T.peripheralWeightedProjection) X = 0 := by
        rw [LinearMap.sub_apply, Module.End.peripheralWeightedProjection, LinearMap.comp_apply,
          hPX, sub_self]
      have hJsub_col : Jsub *ᵥ Pi.single p 1 = 0 := by
        ext i
        rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
        simp only [Jsub, subperipheralJordanMatrix, Matrix.submatrix_apply, blockDiagonal'_apply]
        by_cases hik : (e i).1 = (e p).1
        · rw [dite_eq_left hik]
          have hnot' : ¬ ‖a (e i).1‖ < 1 := by simpa only [k, ← hik] using hlt
          rw [ite_eq_right hnot', Matrix.zero_apply]
        · rw [dite_eq_right hik]
      calc
        transferMatrix (T - T.peripheralWeightedProjection) *ᵥ w =
            vecLinearEquiv D ((T - T.peripheralWeightedProjection) X) := by
          rw [← hXw]
          exact transferMatrix_mulVec_eq (T - T.peripheralWeightedProjection) X
        _ = 0 := by rw [hsubX, map_zero]
        _ = P *ᵥ (Jsub *ᵥ Pi.single p 1) := by rw [hJsub_col, Matrix.mulVec_zero]
  ext i p
  have h1 := congrFun (hcol p) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply] at h1
  exact h1

/-- Wolf Equation (8.108) with the actual Jordan condition infimum `κ_T`:
for any normalized Jordan form `T̂ = P J Q` of a positive trace-preserving map
`T` and every positive power `0 < n`,
`κ_T⁻¹ ‖J_sub ^ n‖ ≤ ‖T̂ ^ n - T̂_ϕ ^ n‖ ≤ κ_T ‖J_sub ^ n‖`.

No minimizing Jordan basis is assumed; the proof passes to the infimum via
`Matrix.jordanConditionNumber_bounds` using invariance of `‖J_sub ^ n‖` across
all admissible Jordan forms of `T̂`.
Source: Wolf (2012), Chapter 8, Equation (8.108), lines 1247--1254. -/
theorem IsPositiveMap.l2_opNorm_pow_sub_peripheralWeightedProjection_jordanConditionNumber_bounds
    [NeZero D] {T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    {K : ℕ} (D_b : Fin K → ℕ) (a : Fin K → ℂ)
    (e : (Fin D × Fin D) ≃ Σ i : Fin K, Fin (D_b i))
    (hD_b : ∀ i, 0 < D_b i)
    (P Q : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hT : transferMatrix T = P * (jordanBlockDirectSum D_b a).submatrix e e * Q)
    {n : ℕ} (hn : 0 < n) :
    (jordanConditionNumber (transferMatrix T))⁻¹ *
        ‖subperipheralJordanMatrix D_b a e ^ n‖ ≤
      ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖ ∧
    ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖ ≤
      jordanConditionNumber (transferMatrix T) *
        ‖subperipheralJordanMatrix D_b a e ^ n‖ := by
  have : Nonempty (Fin D × Fin D) := ⟨(0, 0)⟩
  rw [transferMatrix_pow_sub_peripheralWeightedProjection_pow T hn]
  apply jordanConditionNumber_bounds (transferMatrix T)
    (jordanConditionFactors_nonempty (transferMatrix T)) (norm_nonneg _) (norm_nonneg _)
  rintro c ⟨P', Q', J', hPQ', hQP', ⟨K', D_b', a', e', hD_b', rfl⟩, hT', rfl⟩
  have hsub' :=
    hPos.transferMatrix_sub_peripheralWeightedProjection_eq_conj_subperipheralJordan
      hTP D_b' a' e' hD_b' P' Q' hPQ' hQP' hT'
  have hc : 0 < ‖P'‖ * ‖Q'‖ :=
    zero_lt_one.trans_le (one_le_l2_opNorm_mul_of_mul_eq_one P' Q' hPQ')
  have hb := l2_opNorm_pow_similarity_bounds P' Q'
    (subperipheralJordanMatrix D_b' a' e')
    (transferMatrix (T - T.peripheralWeightedProjection)) hPQ' hQP' hsub' n
  have hinv := l2_opNorm_subperipheralJordanMatrix_pow_eq_of_similar
    D_b' a' e' D_b a e hD_b' hD_b P' Q' P Q (transferMatrix T)
    hPQ' hQP' hPQ hQP hT' hT hn
  rw [hinv] at hb
  exact ⟨(inv_mul_le_iff₀ hc).mp hb.1, hb.2⟩

/-! ### Identification of the maximal subperipheral Jordan block -/

private theorem exists_maximal_subperipheral_block
    [NeZero D] {T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    {K : ℕ} (D_b : Fin K → ℕ) (a : Fin K → ℂ)
    (e : (Fin D × Fin D) ≃ Σ i : Fin K, Fin (D_b i))
    (hD_b : ∀ i, 0 < D_b i)
    (P Q : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hT : transferMatrix T = P * (jordanBlockDirectSum D_b a).submatrix e e * Q)
    (hne : T.subperipheralSpectrum.Nonempty) :
    ∃ k : {i : Fin K // ‖a i‖ < 1},
      ‖a k.val‖ = T.subperipheralModulus ∧
      D_b k.val = T.subperipheralMaxJordanDim ∧
      (∀ i : {i : Fin K // ‖a i‖ < 1}, ‖a i.val‖ ≤ ‖a k.val‖) ∧
      (∀ i : {i : Fin K // ‖a i‖ < 1}, ‖a i.val‖ = ‖a k.val‖ → D_b i.val ≤ D_b k.val) := by
  obtain ⟨z, hz, hz_norm, hz_dim⟩ :=
    T.exists_mem_subperipheralSpectrum_maxGenEigenspaceIndex_eq hne
  have hz_mat : Module.End.HasEigenvalue (transferMatrix T).toLin' z :=
    (transferMatrix_hasEigenvalue_iff T z).mp hz.1
  have hfilter_ne : (Finset.univ.filter fun i : Fin K ↦ a i = z).Nonempty := by
    obtain ⟨i, hi⟩ := (hasEigenvalue_iff_exists_jordanBlock D_b a e hD_b P Q
      (transferMatrix T) hPQ hQP hT z).mp hz_mat
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_sup⟩ := Finset.exists_mem_eq_sup _ hfilter_ne D_b
  have hai₀ : a i₀ = z := (Finset.mem_filter.mp hi₀_mem).2
  have hlt₀ : ‖a i₀‖ < 1 := by rw [hai₀]; exact hz.2
  have hD₀ : D_b i₀ = T.subperipheralMaxJordanDim := by
    rw [← hz_dim, ← maxGenEigenspaceIndex_transferMatrix_eq T z, Matrix.toLin'_apply',
      maxGenEigenspaceIndex_eq_sup_jordanBlock_dim D_b a e P Q (transferMatrix T) hPQ hQP hT z,
      hi₀_sup]
  refine ⟨⟨i₀, hlt₀⟩, by rw [hai₀, hz_norm], hD₀, ?_, ?_⟩
  · intro i
    have hi_eig : T.HasEigenvalue (a i.val) := by
      rw [transferMatrix_hasEigenvalue_iff]
      exact (hasEigenvalue_iff_exists_jordanBlock D_b a e hD_b P Q
        (transferMatrix T) hPQ hQP hT (a i.val)).mpr ⟨i.val, rfl⟩
    rw [hai₀, hz_norm]
    exact T.norm_le_subperipheralModulus ⟨hi_eig, i.property⟩
  · intro i hi_norm
    have hi_eig : T.HasEigenvalue (a i.val) := by
      rw [transferMatrix_hasEigenvalue_iff]
      exact (hasEigenvalue_iff_exists_jordanBlock D_b a e hD_b P Q
        (transferMatrix T) hPQ hQP hT (a i.val)).mpr ⟨i.val, rfl⟩
    have hi_norm_μ : ‖a i.val‖ = T.subperipheralModulus := by
      rwa [hai₀, hz_norm] at hi_norm
    have h1 : D_b i.val ≤ Module.End.maxGenEigenspaceIndex (transferMatrix T).toLin' (a i.val) := by
      rw [Matrix.toLin'_apply',
        maxGenEigenspaceIndex_eq_sup_jordanBlock_dim D_b a e P Q (transferMatrix T)
          hPQ hQP hT (a i.val)]
      exact Finset.le_sup (f := D_b) (Finset.mem_filter.mpr ⟨Finset.mem_univ i.val, rfl⟩)
    rw [maxGenEigenspaceIndex_transferMatrix_eq] at h1
    rw [hD₀]
    exact h1.trans (T.maxGenEigenspaceIndex_le_subperipheralMaxJordanDim ⟨hi_eig,
      i.property⟩ hi_norm_μ)

/-! ### Wolf Equations (8.106) and (8.107) for positive subperipheral modulus -/

/-- Explicit displayed lower constant of Wolf Equation (8.106):
for a positive trace-preserving map `T` with `0 < μ = T.subperipheralModulus`,
for every positive integer `n` with `d_μ - 1 ≤ n` (equivalently `d_μ ≤ n + 1`),
`κ_T⁻¹ * ((μ * (d_μ - 1))⁻¹)^(d_μ - 1) * μ^n * n^(d_μ - 1) ≤ ‖T̂^n - T̂_ϕ^n‖`.
When `d_μ = 1`, the `(d_μ - 1)`-th power factors equal `1`, yielding `κ_T⁻¹ * μ^n`.
Source: Wolf (2012), Chapter 8, Equation (8.106), lines 1228--1239. -/
theorem IsPositiveMap.le_l2_opNorm_pow_sub_peripheralWeightedProjection_explicit
    [NeZero D] {T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    (hμ : 0 < T.subperipheralModulus)
    {n : ℕ} (hn_pos : 0 < n) (hn : T.subperipheralMaxJordanDim - 1 ≤ n) :
    (jordanConditionNumber (transferMatrix T))⁻¹ *
        ((T.subperipheralModulus * (T.subperipheralMaxJordanDim - 1 : ℕ))⁻¹) ^
          (T.subperipheralMaxJordanDim - 1) *
        T.subperipheralModulus ^ n * (n : ℝ) ^ (T.subperipheralMaxJordanDim - 1) ≤
      ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖ := by
  have hne : T.subperipheralSpectrum.Nonempty :=
    T.subperipheralSpectrum_nonempty_of_subperipheralModulus_pos hμ
  obtain ⟨P, Q, J, hPQ, hQP, ⟨K, D_b, a, e, hD_b, rfl⟩, hT⟩ :=
    exists_jordanNormalForm (transferMatrix T)
  obtain ⟨k, hk_norm, hk_dim, -, -⟩ :=
    exists_maximal_subperipheral_block D_b a e hD_b P Q hPQ hQP hT hne
  have hb :=
    hPos.l2_opNorm_pow_sub_peripheralWeightedProjection_jordanConditionNumber_bounds
      hTP D_b a e hD_b P Q hPQ hQP hT hn_pos
  have : ∀ i : {i : Fin K // ‖a i‖ < 1}, NeZero (D_b i.val) := fun i ↦ ⟨(hD_b i.val).ne'⟩
  have hblock_lb := le_l2_opNorm_jordanBlockDirectSum_pow_polynomial
    (fun i : {i : Fin K // ‖a i‖ < 1} ↦ D_b i.val)
    (fun i : {i : Fin K // ‖a i‖ < 1} ↦ a i.val) k (by rwa [hk_norm]) n (by rwa [hk_dim])
  rw [← l2_opNorm_subperipheralJordanMatrix_pow_eq_directSum D_b a e hn_pos, hk_norm, hk_dim]
    at hblock_lb
  have : Nonempty (Fin D × Fin D) := ⟨(0, 0)⟩
  have hκ_pos : 0 < jordanConditionNumber (transferMatrix T) :=
    lt_of_lt_of_le zero_lt_one (one_le_jordanConditionNumber_of_nonempty _)
  refine le_trans ?_ hb.1
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hblock_lb (inv_nonneg.mpr hκ_pos.le)

/-- Existential lower bound of Wolf Equation (8.106) for all positive exponents
`0 < n` when `0 < μ = T.subperipheralModulus`.
Source: Wolf (2012), Chapter 8, Equation (8.106), lines 1228--1239. -/
theorem IsPositiveMap.exists_pos_le_l2_opNorm_pow_sub_peripheralWeightedProjection
    [NeZero D] {T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    (hμ : 0 < T.subperipheralModulus) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 0 < n →
      C₁ * T.subperipheralModulus ^ n * (n : ℝ) ^ (T.subperipheralMaxJordanDim - 1) ≤
        ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖ := by
  have hne : T.subperipheralSpectrum.Nonempty :=
    T.subperipheralSpectrum_nonempty_of_subperipheralModulus_pos hμ
  have : Nonempty (Fin D × Fin D) := ⟨(0, 0)⟩
  have hκ_pos : 0 < jordanConditionNumber (transferMatrix T) :=
    lt_of_lt_of_le zero_lt_one (one_le_jordanConditionNumber_of_nonempty _)
  let d := T.subperipheralMaxJordanDim
  let cLarge : ℝ :=
    (jordanConditionNumber (transferMatrix T))⁻¹ *
      ((T.subperipheralModulus * (d - 1 : ℕ))⁻¹) ^ (d - 1)
  have hcLarge_pos : 0 < cLarge := by
    by_cases hd1 : d - 1 = 0
    · simp only [cLarge, hd1, pow_zero, mul_one]
      positivity
    · have hd_pos : 0 < ((d - 1 : ℕ) : ℝ) := by positivity
      positivity
  let cSmall : ℝ :=
    (jordanConditionNumber (transferMatrix T))⁻¹ * (((d - 1 : ℕ) : ℝ) ^ (d - 1))⁻¹
  have hcSmall_pos : 0 < cSmall := by
    by_cases hd1 : d - 1 = 0
    · simp only [cSmall, hd1, pow_zero, inv_one, mul_one]
      positivity
    · have hd_pos : 0 < ((d - 1 : ℕ) : ℝ) := by positivity
      positivity
  refine ⟨min cLarge cSmall, lt_min hcLarge_pos hcSmall_pos, fun n hn_pos ↦ ?_⟩
  by_cases hn_ge : d - 1 ≤ n
  · have h1 := hPos.le_l2_opNorm_pow_sub_peripheralWeightedProjection_explicit
      hTP hμ hn_pos hn_ge
    refine le_trans ?_ h1
    have hmin : min cLarge cSmall ≤ cLarge := min_le_left _ _
    have hnonneg : 0 ≤ T.subperipheralModulus ^ n * (n : ℝ) ^ (d - 1) := by positivity
    simpa only [cLarge, d, mul_assoc] using mul_le_mul_of_nonneg_right hmin hnonneg
  · -- Small-exponent range `0 < n < d - 1`: use the `(0, 0)` entry `|λ|^n = μ^n`.
    obtain ⟨P, Q, J, hPQ, hQP, ⟨K, D_b, a, e, hD_b, rfl⟩, hT⟩ :=
      exists_jordanNormalForm (transferMatrix T)
    obtain ⟨k, hk_norm, hk_dim, -, -⟩ :=
      exists_maximal_subperipheral_block D_b a e hD_b P Q hPQ hQP hT hne
    have hb :=
      hPos.l2_opNorm_pow_sub_peripheralWeightedProjection_jordanConditionNumber_bounds
        hTP D_b a e hD_b P Q hPQ hQP hT hn_pos
    have : ∀ i : {i : Fin K // ‖a i‖ < 1}, NeZero (D_b i.val) := fun i ↦ ⟨(hD_b i.val).ne'⟩
    have hdiag : T.subperipheralModulus ^ n ≤ ‖subperipheralJordanMatrix D_b a e ^ n‖ := by
      rw [l2_opNorm_subperipheralJordanMatrix_pow_eq_directSum D_b a e hn_pos, ← hk_norm]
      have h0 : ‖a k.val‖ ^ n ≤ ‖jordanBlock (D_b k.val) (a k.val) ^ n‖ := by
        simpa using le_l2_opNorm_jordanBlock_pow (D_b k.val) (a k.val) n 0 (Nat.zero_le _)
      refine h0.trans ?_
      rw [jordanBlockDirectSum, ← blockDiagonal'_pow]
      exact l2_opNorm_block_le_blockDiagonal'
        (fun i : {i : Fin K // ‖a i‖ < 1} ↦ jordanBlock (D_b i.val) (a i.val) ^ n) k
    have hlb_n : (jordanConditionNumber (transferMatrix T))⁻¹ * T.subperipheralModulus ^ n ≤
        ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖ :=
      (mul_le_mul_of_nonneg_left hdiag (inv_nonneg.mpr hκ_pos.le)).trans hb.1
    have hd1_pos : 0 < d - 1 := by omega
    have hnd : (n : ℝ) ^ (d - 1) ≤ ((d - 1 : ℕ) : ℝ) ^ (d - 1) := by
      gcongr
      exact_mod_cast Nat.le_of_lt (not_le.mp hn_ge)
    have hden_pos : 0 < ((d - 1 : ℕ) : ℝ) ^ (d - 1) := by positivity
    calc
      min cLarge cSmall * T.subperipheralModulus ^ n * (n : ℝ) ^ (d - 1) ≤
          cSmall * T.subperipheralModulus ^ n * (n : ℝ) ^ (d - 1) := by
        have hnonneg : 0 ≤ T.subperipheralModulus ^ n * (n : ℝ) ^ (d - 1) := by positivity
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (min_le_right cLarge cSmall) hnonneg
      _ ≤ cSmall * T.subperipheralModulus ^ n * ((d - 1 : ℕ) : ℝ) ^ (d - 1) := by
        gcongr
      _ = (jordanConditionNumber (transferMatrix T))⁻¹ * T.subperipheralModulus ^ n := by
        simp only [cSmall]
        field_simp [hden_pos.ne']
      _ ≤ ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖ := hlb_n

/-- Upper bound of Wolf Equation (8.107) for all positive exponents `0 < n`
when `0 < μ = T.subperipheralModulus`.
Source: Wolf (2012), Chapter 8, Equation (8.107), lines 1240--1264. -/
theorem IsPositiveMap.exists_pos_l2_opNorm_pow_sub_peripheralWeightedProjection_le
    [NeZero D] {T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    (hμ : 0 < T.subperipheralModulus) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, 0 < n →
      ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖ ≤
        C₂ * T.subperipheralModulus ^ n * (n : ℝ) ^ (T.subperipheralMaxJordanDim - 1) := by
  have hne : T.subperipheralSpectrum.Nonempty :=
    T.subperipheralSpectrum_nonempty_of_subperipheralModulus_pos hμ
  obtain ⟨P, Q, J, hPQ, hQP, ⟨K, D_b, a, e, hD_b, rfl⟩, hT⟩ :=
    exists_jordanNormalForm (transferMatrix T)
  obtain ⟨k, hk_norm, hk_dim, hk_mod, hk_maxdim⟩ :=
    exists_maximal_subperipheral_block D_b a e hD_b P Q hPQ hQP hT hne
  have : ∀ i : {i : Fin K // ‖a i‖ < 1}, NeZero (D_b i.val) := fun i ↦ ⟨(hD_b i.val).ne'⟩
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_pos_jordanBlockDirectSum_pow_le_polynomial
    (fun i : {i : Fin K // ‖a i‖ < 1} ↦ D_b i.val)
    (fun i : {i : Fin K // ‖a i‖ < 1} ↦ a i.val) k
    hk_mod hk_maxdim (by rwa [hk_norm]) (by rw [hk_norm]; exact T.subperipheralModulus_le_one)
  have : Nonempty (Fin D × Fin D) := ⟨(0, 0)⟩
  have hκ_pos : 0 < jordanConditionNumber (transferMatrix T) :=
    lt_of_lt_of_le zero_lt_one (one_le_jordanConditionNumber_of_nonempty _)
  refine ⟨jordanConditionNumber (transferMatrix T) * C, mul_pos hκ_pos hC_pos, fun n hn ↦ ?_⟩
  have hb :=
    hPos.l2_opNorm_pow_sub_peripheralWeightedProjection_jordanConditionNumber_bounds
      hTP D_b a e hD_b P Q hPQ hQP hT hn
  have hJ_le := hC_bound n hn
  rw [← l2_opNorm_subperipheralJordanMatrix_pow_eq_directSum D_b a e hn, hk_norm, hk_dim] at hJ_le
  exact hb.2.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hJ_le hκ_pos.le)

/-- Wolf Theorem "Asymptotic convergence I" (Equations (8.106)--(8.107)) for
positive subperipheral modulus `0 < μ`: packages the existential lower bound
for all `0 < n`, the displayed explicit constant `C₁` for `d_μ - 1 ≤ n`, and
the existential upper bound for all `0 < n`.

**Corrected (false-source, zero subperipheral modulus):** Wolf prints Equation
(8.107) without excluding `μ = 0`, where it fails at `n = 1` as soon as zero has
a Jordan block of dimension at least two. The corrected statement assumes
`0 < μ`; for `μ = 0` it is replaced by
`IsPositiveMap.pow_sub_peripheralWeightedProjection_pow_eq_zero_of_subperipheralModulus_eq_zero`.
Documented in
`docs/paper-gaps/wolf_thm823_jordan_scaling_qualifications.tex`.
Source: Wolf (2012), Chapter 8, Equations (8.106)--(8.107), lines 1225--1267. -/
theorem IsPositiveMap.asymptotic_convergence_jordan
    [NeZero D] {T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    (hμ : 0 < T.subperipheralModulus) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 0 < n →
      C₁ * T.subperipheralModulus ^ n * (n : ℝ) ^ (T.subperipheralMaxJordanDim - 1) ≤
        ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖) ∧
    (∀ n : ℕ, 0 < n → T.subperipheralMaxJordanDim - 1 ≤ n →
      (jordanConditionNumber (transferMatrix T))⁻¹ *
          ((T.subperipheralModulus * (T.subperipheralMaxJordanDim - 1 : ℕ))⁻¹) ^
            (T.subperipheralMaxJordanDim - 1) *
          T.subperipheralModulus ^ n * (n : ℝ) ^ (T.subperipheralMaxJordanDim - 1) ≤
        ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, 0 < n →
      ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖ ≤
        C₂ * T.subperipheralModulus ^ n * (n : ℝ) ^ (T.subperipheralMaxJordanDim - 1)) :=
  ⟨hPos.exists_pos_le_l2_opNorm_pow_sub_peripheralWeightedProjection hTP hμ,
    fun _ hn_pos hn ↦ hPos.le_l2_opNorm_pow_sub_peripheralWeightedProjection_explicit
      hTP hμ hn_pos hn,
    hPos.exists_pos_l2_opNorm_pow_sub_peripheralWeightedProjection_le hTP hμ⟩

/-! ### Degenerate `μ = 0` qualification and diagonalizable Equation (8.109) -/

/-- Exact nilpotence range for the `μ = 0` case: when the subperipheral
spectrum is empty (`d_μ = 0`) or contains only zero (`d_μ ≥ 1`),
`T̂^n - T̂_ϕ^n = 0` for every positive exponent `n ≥ d_μ`.
Source qualification: documented in
`docs/paper-gaps/wolf_thm823_jordan_scaling_qualifications.tex`. -/
theorem
    IsPositiveMap.pow_sub_peripheralWeightedProjection_pow_eq_zero_of_subperipheralModulus_eq_zero
    [NeZero D] {T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    (hμ : T.subperipheralModulus = 0)
    {n : ℕ} (hn_pos : 0 < n) (hn : T.subperipheralMaxJordanDim ≤ n) :
    transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n = 0 := by
  obtain ⟨P, Q, J, hPQ, hQP, ⟨K, D_b, a, e, hD_b, rfl⟩, hT⟩ :=
    exists_jordanNormalForm (transferMatrix T)
  have hb :=
    hPos.l2_opNorm_pow_sub_peripheralWeightedProjection_jordanConditionNumber_bounds
      hTP D_b a e hD_b P Q hPQ hQP hT hn_pos
  have : ∀ i : {i : Fin K // ‖a i‖ < 1}, NeZero (D_b i.val) := fun i ↦ ⟨(hD_b i.val).ne'⟩
  have hJ_zero : ‖subperipheralJordanMatrix D_b a e ^ n‖ = 0 := by
    rw [l2_opNorm_subperipheralJordanMatrix_pow_eq_directSum D_b a e hn_pos]
    by_cases hne : T.subperipheralSpectrum.Nonempty
    · obtain ⟨k, hk_norm, hk_dim, hk_mod, hk_maxdim⟩ :=
        exists_maximal_subperipheral_block D_b a e hD_b P Q hPQ hQP hT hne
      rw [jordanBlockDirectSum_pow_eq_zero_of_maximal_zero
        (fun i : {i : Fin K // ‖a i‖ < 1} ↦ D_b i.val)
        (fun i : {i : Fin K // ‖a i‖ < 1} ↦ a i.val) k
        hk_mod hk_maxdim (by rw [hk_norm, hμ]) n (by rwa [hk_dim]), norm_zero]
    · have hempty : IsEmpty {i : Fin K // ‖a i‖ < 1} := by
        refine ⟨fun i ↦ hne ⟨a i.val, ?_, i.property⟩⟩
        rw [transferMatrix_hasEigenvalue_iff]
        exact (hasEigenvalue_iff_exists_jordanBlock D_b a e hD_b P Q
          (transferMatrix T) hPQ hQP hT (a i.val)).mpr ⟨i.val, rfl⟩
      have hpow0 :
          jordanBlockDirectSum
            (fun i : {i : Fin K // ‖a i‖ < 1} ↦ D_b i.val)
            (fun i : {i : Fin K // ‖a i‖ < 1} ↦ a i.val) ^ n = 0 := by
        ext x _
        exact hempty.elim x.1
      rw [hpow0, norm_zero]
  simp only [hJ_zero, mul_zero] at hb
  exact norm_eq_zero.mp (le_antisymm hb.2 (norm_nonneg _))

/-- Wolf Equation (8.109) for a diagonalizable transfer matrix: if every
generalized eigenspace of `T` equals its eigenspace (equivalently, `T̂` is
similar to a diagonal matrix), then for every positive integer `0 < n`
(including `μ = 0` and empty subperipheral spectrum),
`κ_T⁻¹ * μ^n ≤ ‖T̂^n - T̂_ϕ^n‖ ≤ κ_T * μ^n`.
Source: Wolf (2012), Chapter 8, Equation (8.109), lines 1244 and 1269--1272. -/
theorem IsPositiveMap.l2_opNorm_pow_sub_peripheralWeightedProjection_of_diagonalizable
    [NeZero D] {T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    (hdiag : ∀ lam : ℂ, T.maxGenEigenspace lam = T.eigenspace lam)
    {n : ℕ} (hn : 0 < n) :
    (jordanConditionNumber (transferMatrix T))⁻¹ * T.subperipheralModulus ^ n ≤
      ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖ ∧
    ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖ ≤
      jordanConditionNumber (transferMatrix T) * T.subperipheralModulus ^ n := by
  have hdiag_mat : ∀ lam : ℂ, Module.End.maxGenEigenspace (transferMatrix T).toLin' lam =
      Module.End.eigenspace (transferMatrix T).toLin' lam :=
    (forall_maxGenEigenspace_eq_eigenspace_transferMatrix_iff T).mpr hdiag
  obtain ⟨P, Q, J, hPQ, hQP, ⟨K, D_b, a, e, hD_b, rfl⟩, hT⟩ :=
    exists_jordanNormalForm (transferMatrix T)
  have hD1 : ∀ i : Fin K, D_b i = 1 :=
    forall_jordanBlock_dim_eq_one_of_forall_maxGenEigenspace_eq_eigenspace
      D_b a e hD_b P Q (transferMatrix T) hPQ hQP hT hdiag_mat
  have hb :=
    hPos.l2_opNorm_pow_sub_peripheralWeightedProjection_jordanConditionNumber_bounds
      hTP D_b a e hD_b P Q hPQ hQP hT hn
  have hnorm_eq :
      ‖subperipheralJordanMatrix D_b a e ^ n‖ = T.subperipheralModulus ^ n := by
    have hblock1 : ∀ (i : Fin K), ‖jordanBlock (D_b i) (a i) ^ n‖ = ‖a i‖ ^ n := by
      intro i
      have hJ1 : jordanBlock (D_b i) (a i) = diagonal (fun _ : Fin (D_b i) ↦ a i) := by
        ext r s
        have hr0 : (r : ℕ) = 0 := by have := r.isLt; have := hD1 i; omega
        have hs0 : (s : ℕ) = 0 := by have := s.isLt; have := hD1 i; omega
        have hrs : r = s := Fin.ext (by omega)
        subst hrs
        simp [jordanBlock, nilpotentShift_apply]
      rw [hJ1, diagonal_pow, Matrix.l2_opNorm_diagonal]
      have : Nonempty (Fin (D_b i)) := ⟨⟨0, hD_b i⟩⟩
      simp [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
    have hnn : ‖subperipheralJordanMatrix D_b a e ^ n‖₊ =
        ⟨T.subperipheralModulus ^ n, pow_nonneg T.subperipheralModulus_nonneg n⟩ := by
      rw [l2_opNNNorm_subperipheralJordanMatrix_pow D_b a e hn]
      apply le_antisymm
      · refine Finset.sup_le fun i hi ↦ ?_
        have hlt : ‖a i‖ < 1 := (Finset.mem_filter.mp hi).2
        have heig : T.HasEigenvalue (a i) := by
          rw [transferMatrix_hasEigenvalue_iff]
          exact (hasEigenvalue_iff_exists_jordanBlock D_b a e hD_b P Q
            (transferMatrix T) hPQ hQP hT (a i)).mpr ⟨i, rfl⟩
        have hle : ‖a i‖ ≤ T.subperipheralModulus :=
          T.norm_le_subperipheralModulus ⟨heig, hlt⟩
        change (‖jordanBlock (D_b i) (a i) ^ n‖ : ℝ) ≤ T.subperipheralModulus ^ n
        rw [hblock1 i]
        exact pow_le_pow_left₀ (norm_nonneg _) hle n
      · by_cases hne : T.subperipheralSpectrum.Nonempty
        · obtain ⟨z, hz, hz_norm⟩ := T.exists_norm_eq_subperipheralModulus hne
          obtain ⟨i, hi⟩ :=
            (hasEigenvalue_iff_exists_jordanBlock D_b a e hD_b P Q
              (transferMatrix T) hPQ hQP hT z).mp
              ((transferMatrix_hasEigenvalue_iff T z).mp hz.1)
          have hi_mem : i ∈ Finset.univ.filter (fun j : Fin K ↦ ‖a j‖ < 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hi]; exact hz.2⟩
          have hle := Finset.le_sup
            (f := fun j : Fin K ↦ ‖jordanBlock (D_b j) (a j) ^ n‖₊) hi_mem
          have hval :
              (⟨T.subperipheralModulus ^ n,
                pow_nonneg T.subperipheralModulus_nonneg n⟩ : NNReal) =
                ‖jordanBlock (D_b i) (a i) ^ n‖₊ := by
            apply Subtype.ext
            change T.subperipheralModulus ^ n = ‖jordanBlock (D_b i) (a i) ^ n‖
            rw [hblock1 i, hi, hz_norm]
          exact hval.le.trans hle
        · have hμ0 : T.subperipheralModulus = 0 :=
            T.subperipheralModulus_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)
          have h0 : (⟨T.subperipheralModulus ^ n, pow_nonneg T.subperipheralModulus_nonneg n⟩ :
              NNReal) = 0 :=
            Subtype.ext (by simp [hμ0, zero_pow hn.ne'])
          rw [h0]
          exact bot_le
    exact congrArg NNReal.toReal hnn
  rwa [hnorm_eq] at hb

/-- Matrix-similarity form of Wolf Equation (8.109): if `T̂ = P * diagonal d * Q`
with `P * Q = 1` and `Q * P = 1`, then for every positive integer `0 < n`,
`κ_T⁻¹ * μ^n ≤ ‖T̂^n - T̂_ϕ^n‖ ≤ κ_T * μ^n`.
Source: Wolf (2012), Chapter 8, Equation (8.109), lines 1244 and 1269--1272. -/
theorem IsPositiveMap.l2_opNorm_pow_sub_peripheralWeightedProjection_of_diagonal_similarity
    [NeZero D] {T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    {P Q : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ} {d : (Fin D × Fin D) → ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hT : transferMatrix T = P * diagonal d * Q)
    {n : ℕ} (hn : 0 < n) :
    (jordanConditionNumber (transferMatrix T))⁻¹ * T.subperipheralModulus ^ n ≤
      ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖ ∧
    ‖transferMatrix T ^ n - transferMatrix T.peripheralWeightedProjection ^ n‖ ≤
      jordanConditionNumber (transferMatrix T) * T.subperipheralModulus ^ n :=
  hPos.l2_opNorm_pow_sub_peripheralWeightedProjection_of_diagonalizable hTP
    ((forall_maxGenEigenspace_eq_eigenspace_transferMatrix_iff T).mp
      ((exists_diagonal_similarity_iff_forall_maxGenEigenspace_eq_eigenspace
        (transferMatrix T)).mp ⟨P, Q, d, hPQ, hQP, hT⟩)) hn

end JordanAsymptoticConvergence
