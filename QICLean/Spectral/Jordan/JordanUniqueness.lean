/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import QICLean.Spectral.Jordan.ConditionNumber
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Spectral.Jordan.JordanBasis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Uniqueness of complex Jordan normal form, norm invariance, and block dimensions

This file establishes uniqueness of the Jordan block multiplicities via the
Weyr characteristic `Module.finrank ℂ (LinearMap.ker ((X - λ • 1) ^ m).mulVecLin)`.
Each Jordan block of eigenvalue `λ` and dimension `d` contributes `min d m`, so
the second finite difference in `m` recovers the exact count of `(λ, d)` blocks.

From uniqueness we deduce:

* Invariance of `‖J ^ n‖` across all normalized Jordan forms `J` similar to `X`,
  discharging the invariance hypothesis of
  `Matrix.l2_opNorm_pow_jordanConditionNumber_bounds`.
* Identification of `Module.End.maxGenEigenspaceIndex X.mulVecLin λ` with the
  largest Jordan-block dimension for eigenvalue `λ`.
* Equivalence between similarity to a diagonal matrix and equality of every
  generalized eigenspace with its eigenspace (all Jordan blocks one-dimensional).

## Main results

* `Matrix.jordanBlockDirectSum_sub_smul` — blockwise subtraction of a scalar
  multiple of the identity from a Jordan block direct sum.
* `Matrix.finrank_ker_jordanBlock_sub_smul_pow` — kernel dimensions of
  `(J_d(a) - λ I)^m`.
* `Matrix.finrank_ker_jordanBlockDirectSum_sub_smul_pow` — Weyr characteristic
  of a Jordan block direct sum.
* `Matrix.finrank_ker_sub_smul_pow_of_jordanSimilarity` — Weyr characteristic
  under similarity to a normalized Jordan matrix.
* `Matrix.jordanBlock_count_eq_of_similar` — uniqueness of Jordan block
  multiplicities up to permutation.
* `Matrix.jordanBlock_mem_iff_of_similar` — invariance of the set of
  `(eigenvalue, dimension)` block pairs.
* `Matrix.l2_opNorm_pow_eq_of_isJordanMatrix_similar` — invariance of
  `‖J ^ n‖` across all normalized Jordan forms of `X`.
* `Matrix.l2_opNorm_pow_jordanConditionNumber_bounds_of_isJordanMatrix` —
  unconditional similarity bounds with `Matrix.jordanConditionNumber X`.
* `Matrix.maxGenEigenspaceIndex_eq_sup_jordanBlock_dim` — identification of
  `maxGenEigenspaceIndex` with the largest Jordan-block dimension.
* `Matrix.hasEigenvalue_iff_exists_jordanBlock` — eigenvalues are exactly the
  Jordan block eigenvalues.
* `Matrix.forall_jordanBlock_dim_eq_one_of_forall_maxGenEigenspace_eq_eigenspace`
  — trivial generalized eigenspaces force every Jordan block to have dimension
  `1`.
* `Matrix.exists_diagonal_similarity_iff_forall_maxGenEigenspace_eq_eigenspace`
  — diagonalizability characterization.

## References

* Michael M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 8,
  Equation (8.108), lines 1247--1254
  (`Notes/WolfNoteTexSource/ch08_distance_measures.tex`).
-/

@[expose] public section

noncomputable section

open Matrix Module
open scoped BigOperators Matrix.Norms.L2Operator

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Weyr characteristic and uniqueness of block multiplicities -/

private theorem finrank_ker_nilpotentShift_pow (d m : ℕ) :
    Module.finrank ℂ (LinearMap.ker ((nilpotentShift d ^ m).mulVecLin)) = min d m := by
  let S : Submodule ℂ (Fin d → ℂ) := LinearMap.ker ((nilpotentShift d ^ m).mulVecLin)
  have hmem : ∀ v : Fin d → ℂ, v ∈ S ↔ ∀ j : Fin d, m ≤ (j : ℕ) → v j = 0 := by
    intro v
    rw [LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro hv j hj
      have hi : (j : ℕ) - m < d := by omega
      have h0 := congrFun hv ⟨(j : ℕ) - m, hi⟩
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
      have hsingle :
          ∑ x : Fin d, (nilpotentShift d ^ m) ⟨(j : ℕ) - m, hi⟩ x * v x = v j := by
        rw [Finset.sum_eq_single j]
        · rw [nilpotentShift_pow_apply]
          have heq : (j : ℕ) = (j : ℕ) - m + m := by omega
          rw [ite_eq_left heq, one_mul]
        · intro x _ hxj
          rw [nilpotentShift_pow_apply]
          have hne : (x : ℕ) ≠ (j : ℕ) - m + m := by
            intro heq
            exact hxj (Fin.ext (by omega))
          rw [ite_eq_right hne, zero_mul]
        · intro hj_not
          exact absurd (Finset.mem_univ j) hj_not
      rwa [hsingle] at h0
    · intro hv
      ext i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [nilpotentShift_pow_apply]
      split_ifs with hx
      · rw [one_mul, hv x (by omega)]
      · rw [zero_mul]
  let emb : Fin (min d m) → Fin d := fun r ↦ ⟨r, lt_of_lt_of_le r.isLt (min_le_left d m)⟩
  let f : Fin (min d m) → S := fun r ↦
    ⟨Pi.single (emb r) (1 : ℂ), by
      rw [hmem]
      intro j hj
      have hne : j ≠ emb r := by
        intro heq
        have := congrArg Fin.val heq
        have hr : (r : ℕ) < m := lt_of_lt_of_le r.isLt (min_le_right d m)
        dsimp [emb] at this
        omega
      exact Pi.single_eq_of_ne hne _⟩
  have hf_indep : LinearIndependent ℂ f := by
    have h_emb_inj : Function.Injective emb := by
      intro r₁ r₂ h
      have hval : (emb r₁ : ℕ) = (emb r₂ : ℕ) := congrArg Fin.val h
      exact Fin.ext hval
    have hV : LinearIndependent ℂ (fun r : Fin (min d m) ↦ (f r : Fin d → ℂ)) := by
      have hcomp := (Pi.basisFun ℂ (Fin d)).linearIndependent.comp emb h_emb_inj
      have heq : (⇑(Pi.basisFun ℂ (Fin d)) ∘ emb) = fun r ↦ (f r : Fin d → ℂ) := by
        funext r
        simp [f, Pi.basisFun_apply]
      rwa [heq] at hcomp
    exact LinearIndependent.of_comp S.subtype hV
  have hf_span : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    rintro ⟨v, hv⟩ _
    have hv_eq : v = ∑ r : Fin (min d m), v (emb r) • (f r : Fin d → ℂ) := by
      ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, f]
      by_cases hj : (j : ℕ) < m
      · have hj_min : (j : ℕ) < min d m := lt_min j.isLt hj
        let r₀ : Fin (min d m) := ⟨j, hj_min⟩
        rw [Finset.sum_eq_single r₀]
        · have heq : emb r₀ = j := Fin.ext rfl
          simp [heq]
        · intro r _ hr
          have hne : j ≠ emb r := fun heq ↦ hr (Fin.ext (congrArg Fin.val heq).symm)
          simp [Pi.single_eq_of_ne hne]
        · intro hnot
          exact absurd (Finset.mem_univ r₀) hnot
      · rw [(hmem v).mp hv j (by omega)]
        symm
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : j ≠ emb r := by
          intro heq
          have := congrArg Fin.val heq
          have hr : (r : ℕ) < m := lt_of_lt_of_le r.isLt (min_le_right d m)
          dsimp [emb] at this
          omega
        simp [Pi.single_eq_of_ne hne]
    have hv_sub : (⟨v, hv⟩ : S) = ∑ r : Fin (min d m), v (emb r) • f r := by
      apply Subtype.val_injective
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hv_eq
    rw [hv_sub]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))
  let bS : Module.Basis (Fin (min d m)) ℂ S := Module.Basis.mk hf_indep hf_span
  change Module.finrank ℂ S = min d m
  simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis bS

/-- For a single Jordan block `J_d(a)`, the kernel dimension of
`(J_d(a) - λ I)^m` is `min d m` when `a = λ` and `0` when `a ≠ λ`. -/
theorem finrank_ker_jordanBlock_sub_smul_pow (d : ℕ) (a lam : ℂ) (m : ℕ) :
    Module.finrank ℂ (LinearMap.ker (((jordanBlock d a - lam • 1) ^ m).mulVecLin)) =
      if a = lam then min d m else 0 := by
  by_cases h : a = lam
  · subst h
    have hsub : jordanBlock d a - a • 1 = nilpotentShift d := by
      simp [jordanBlock]
    rw [ite_eq_left rfl, hsub]
    exact finrank_ker_nilpotentShift_pow d m
  · rw [ite_eq_right h]
    have htri : (jordanBlock d a - lam • 1).BlockTriangular id := by
      intro i j hij
      simp only [jordanBlock, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, nilpotentShift_apply]
      have hne : i ≠ j := ne_of_gt hij
      have hne1 : ¬ (j : ℕ) = (i : ℕ) + 1 := by
        change (j : ℕ) < (i : ℕ) at hij
        omega
      simp [hne, hne1]
    have hdet : (jordanBlock d a - lam • 1).det = (a - lam) ^ d := by
      rw [Matrix.det_of_isUpperTriangular htri]
      have hdiag : ∀ i : Fin d, (jordanBlock d a - lam • 1) i i = a - lam := by
        intro i
        simp [jordanBlock, nilpotentShift_apply]
      simp [hdiag]
    have hdet_ne : ((jordanBlock d a - lam • 1) ^ m).det ≠ 0 := by
      rw [Matrix.det_pow, hdet, ← pow_mul]
      exact pow_ne_zero _ (sub_ne_zero.mpr h)
    have hker : LinearMap.ker (((jordanBlock d a - lam • 1) ^ m).mulVecLin) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      exact Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_ne))
    rw [hker, finrank_bot]

/-- Subtracting a scalar multiple of the identity from a Jordan block direct
sum acts blockwise. -/
theorem jordanBlockDirectSum_sub_smul {β : Type*} [DecidableEq β]
    (D : β → ℕ) (a : β → ℂ) (lam : ℂ) :
    jordanBlockDirectSum D a - lam • 1 =
      blockDiagonal' (fun i ↦ jordanBlock (D i) (a i) - lam • 1) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases hij : i = j
  · subst hij
    simp [jordanBlockDirectSum, blockDiagonal'_apply, Matrix.one_apply]
  · simp [jordanBlockDirectSum, blockDiagonal'_apply, hij]

/-- Weyr characteristic of a Jordan block direct sum: the kernel dimension of
`(J - λ I)^m` sums `min (D i) m` over all blocks with eigenvalue `λ`. -/
theorem finrank_ker_jordanBlockDirectSum_sub_smul_pow {β : Type*} [Fintype β] [DecidableEq β]
    (D : β → ℕ) (a : β → ℂ) (lam : ℂ) (m : ℕ) :
    Module.finrank ℂ (LinearMap.ker (((jordanBlockDirectSum D a - lam • 1) ^ m).mulVecLin)) =
      ∑ i : β, if a i = lam then min (D i) m else 0 := by
  have hpow : (jordanBlockDirectSum D a - lam • 1) ^ m =
      blockDiagonal' (fun i ↦ (jordanBlock (D i) (a i) - lam • 1) ^ m) := by
    rw [jordanBlockDirectSum_sub_smul, ← blockDiagonal'_pow]
    rfl
  rw [hpow]
  let M : ∀ i : β, Matrix (Fin (D i)) (Fin (D i)) ℂ :=
    fun i ↦ (jordanBlock (D i) (a i) - lam • 1) ^ m
  have hmulVec_block : ∀ (v : (Σ i, Fin (D i)) → ℂ) (i : β) (r : Fin (D i)),
      (blockDiagonal' M *ᵥ v) ⟨i, r⟩ = (M i *ᵥ (fun s ↦ v ⟨i, s⟩)) r := by
    intro v i r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, blockDiagonal'_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [Ne.symm hji]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  let e : LinearMap.ker (blockDiagonal' M).mulVecLin ≃ₗ[ℂ]
      ∀ i : β, LinearMap.ker (M i).mulVecLin :=
    { toFun := fun v i ↦
        ⟨fun r ↦ v.val ⟨i, r⟩, by
          rw [LinearMap.mem_ker, mulVecLin_apply]
          ext r
          have hv := congrFun (LinearMap.mem_ker.mp v.property) ⟨i, r⟩
          rw [mulVecLin_apply, hmulVec_block] at hv
          exact hv⟩
      invFun := fun w ↦
        ⟨fun x ↦ (w x.1).val x.2, by
          rw [LinearMap.mem_ker, mulVecLin_apply]
          ext ⟨i, r⟩
          rw [hmulVec_block]
          exact congrFun (LinearMap.mem_ker.mp (w i).property) r⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact finrank_ker_jordanBlock_sub_smul_pow (D i) (a i) lam m

private theorem finrank_ker_sub_smul_pow_submatrix {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (e : ι ≃ α) (lam : ℂ) (m : ℕ) :
    Module.finrank ℂ (LinearMap.ker (((A.submatrix e e - lam • 1) ^ m).mulVecLin)) =
      Module.finrank ℂ (LinearMap.ker (((A - lam • 1) ^ m).mulVecLin)) := by
  have hre : A.submatrix e e = Matrix.reindex e.symm e.symm A := by
    ext i j; simp
  have hpow : (A.submatrix e e - lam • 1) ^ m =
      Matrix.reindex e.symm e.symm ((A - lam • 1) ^ m) := by
    rw [hre]
    have h1 : Matrix.reindex e.symm e.symm A - lam • (1 : Matrix ι ι ℂ) =
        Matrix.reindex e.symm e.symm (A - lam • 1) := by
      ext i j
      simp [Matrix.one_apply]
    rw [h1]
    exact (map_pow (Matrix.reindexAlgEquiv ℂ ℂ e.symm) (A - lam • 1) m).symm
  rw [hpow]
  let B : Matrix α α ℂ := (A - lam • 1) ^ m
  let L : (ι → ℂ) ≃ₗ[ℂ] (α → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  have hconj : ∀ v : ι → ℂ,
      L ((Matrix.reindex e.symm e.symm B) *ᵥ v) = B *ᵥ (L v) := by
    intro v
    ext x
    change ((Matrix.reindex e.symm e.symm B) *ᵥ v) (e.symm x) =
      (B *ᵥ fun y ↦ v (e.symm y)) x
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply]
    exact (Equiv.sum_comp e.symm (fun i : ι ↦ B x (e i) * v i)).symm.trans (by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp)
  let eKer : LinearMap.ker (Matrix.reindex e.symm e.symm B).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker B.mulVecLin :=
    { toFun := fun v ↦ ⟨L v.val, by
        rw [LinearMap.mem_ker, mulVecLin_apply, ← hconj]
        have hv : (Matrix.reindex e.symm e.symm B) *ᵥ v.val = 0 := v.property
        rw [hv, map_zero]⟩
      invFun := fun w ↦ ⟨L.symm w.val, by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        apply L.injective
        rw [hconj, L.apply_symm_apply, map_zero]
        exact w.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add L _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul L _ _)
      left_inv := fun v ↦ Subtype.ext (L.symm_apply_apply v.val)
      right_inv := fun w ↦ Subtype.ext (L.apply_symm_apply w.val) }
  exact LinearEquiv.finrank_eq eKer

private theorem finrank_ker_sub_smul_pow_conj (P Q J : Matrix ι ι ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (lam : ℂ) (m : ℕ) :
    Module.finrank ℂ (LinearMap.ker (((P * J * Q - lam • 1) ^ m).mulVecLin)) =
      Module.finrank ℂ (LinearMap.ker (((J - lam • 1) ^ m).mulVecLin)) := by
  have hsub : P * J * Q - lam • 1 = P * (J - lam • 1) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPQ]
  have hpow : (P * J * Q - lam • 1) ^ m = P * (J - lam • 1) ^ m * Q := by
    rw [hsub]
    induction m with
    | zero => simpa using hPQ.symm
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        P * (J - lam • 1) ^ k * Q * (P * (J - lam • 1) * Q) =
            P * (J - lam • 1) ^ k * (Q * P) * (J - lam • 1) * Q := by
          simp only [Matrix.mul_assoc]
        _ = P * ((J - lam • 1) ^ k * (J - lam • 1)) * Q := by
          rw [hQP]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hpow]
  let L : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
    { toFun := Q.mulVecLin
      invFun := P.mulVecLin
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun v ↦ by
        simp only [mulVecLin_apply, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        simp only [mulVecLin_apply, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec] }
  let eKer : LinearMap.ker (P * (J - lam • 1) ^ m * Q).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker ((J - lam • 1) ^ m).mulVecLin :=
    { toFun := fun v ↦ ⟨L v.val, by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        have hv : (P * (J - lam • 1) ^ m * Q) *ᵥ v.val = 0 := v.property
        have hmul := congrArg (Q *ᵥ ·) hv
        simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at hmul
        have hsimp : Q * (P * (J - lam • 1) ^ m * Q) = (J - lam • 1) ^ m * Q := by
          calc
            Q * (P * (J - lam • 1) ^ m * Q) = (Q * P) * (J - lam • 1) ^ m * Q := by
              simp only [Matrix.mul_assoc]
            _ = (J - lam • 1) ^ m * Q := by rw [hQP, Matrix.one_mul]
        rw [hsimp, ← Matrix.mulVec_mulVec] at hmul
        exact hmul⟩
      invFun := fun w ↦ ⟨L.symm w.val, by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        have hw : (J - lam • 1) ^ m *ᵥ w.val = 0 := w.property
        calc
          (P * (J - lam • 1) ^ m * Q) *ᵥ (P *ᵥ w.val) =
              P *ᵥ ((J - lam • 1) ^ m *ᵥ ((Q * P) *ᵥ w.val)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = P *ᵥ ((J - lam • 1) ^ m *ᵥ w.val) := by rw [hQP, Matrix.one_mulVec]
          _ = 0 := by rw [hw, Matrix.mulVec_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add L _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul L _ _)
      left_inv := fun v ↦ Subtype.ext (L.symm_apply_apply v.val)
      right_inv := fun w ↦ Subtype.ext (L.apply_symm_apply w.val) }
  exact LinearEquiv.finrank_eq eKer

/-- Weyr characteristic of a matrix in Jordan normal form: the kernel dimension
of `(X - λ I)^m` sums `min (D i) m` over blocks with eigenvalue `λ`. -/
theorem finrank_ker_sub_smul_pow_of_jordanSimilarity {K : ℕ}
    (D : Fin K → ℕ) (a : Fin K → ℂ) (e : ι ≃ Σ i : Fin K, Fin (D i))
    (P Q X : Matrix ι ι ℂ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hX : X = P * (jordanBlockDirectSum D a).submatrix e e * Q)
    (lam : ℂ) (m : ℕ) :
    Module.finrank ℂ (LinearMap.ker (((X - lam • 1) ^ m).mulVecLin)) =
      ∑ i : Fin K, if a i = lam then min (D i) m else 0 := by
  rw [hX, finrank_ker_sub_smul_pow_conj P Q _ hPQ hQP,
    finrank_ker_sub_smul_pow_submatrix _ e,
    finrank_ker_jordanBlockDirectSum_sub_smul_pow]

private theorem jordanBlock_count_identity {K : ℕ} (D : Fin K → ℕ) (a : Fin K → ℂ)
    (lam : ℂ) {d : ℕ} (hd : 0 < d) :
    (Finset.univ.filter fun i : Fin K ↦ a i = lam ∧ D i = d).card +
      (∑ i : Fin K, if a i = lam then min (D i) (d + 1) else 0) +
      (∑ i : Fin K, if a i = lam then min (D i) (d - 1) else 0) =
      2 * (∑ i : Fin K, if a i = lam then min (D i) d else 0) := by
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases ha : a i = lam
  · simp only [ha, true_and, ↓reduceIte]
    by_cases hdi : D i = d
    · simp only [hdi, ↓reduceIte]; omega
    · simp only [hdi, ↓reduceIte]; omega
  · simp [ha]

/-- Uniqueness of Jordan normal form: any two normalized Jordan forms similar
to the same matrix `X` have the same number of blocks of every eigenvalue `λ`
and positive dimension `d`. -/
theorem jordanBlock_count_eq_of_similar {K₁ K₂ : ℕ}
    (D₁ : Fin K₁ → ℕ) (a₁ : Fin K₁ → ℂ) (e₁ : ι ≃ Σ i : Fin K₁, Fin (D₁ i))
    (D₂ : Fin K₂ → ℕ) (a₂ : Fin K₂ → ℂ) (e₂ : ι ≃ Σ i : Fin K₂, Fin (D₂ i))
    (P₁ Q₁ P₂ Q₂ X : Matrix ι ι ℂ)
    (hPQ₁ : P₁ * Q₁ = 1) (hQP₁ : Q₁ * P₁ = 1)
    (hPQ₂ : P₂ * Q₂ = 1) (hQP₂ : Q₂ * P₂ = 1)
    (hX₁ : X = P₁ * (jordanBlockDirectSum D₁ a₁).submatrix e₁ e₁ * Q₁)
    (hX₂ : X = P₂ * (jordanBlockDirectSum D₂ a₂).submatrix e₂ e₂ * Q₂)
    (lam : ℂ) {d : ℕ} (hd : 0 < d) :
    (Finset.univ.filter fun i : Fin K₁ ↦ a₁ i = lam ∧ D₁ i = d).card =
      (Finset.univ.filter fun j : Fin K₂ ↦ a₂ j = lam ∧ D₂ j = d).card := by
  have hweyr : ∀ m : ℕ,
      (∑ i : Fin K₁, if a₁ i = lam then min (D₁ i) m else 0) =
      (∑ j : Fin K₂, if a₂ j = lam then min (D₂ j) m else 0) := by
    intro m
    rw [← finrank_ker_sub_smul_pow_of_jordanSimilarity D₁ a₁ e₁ P₁ Q₁ X hPQ₁ hQP₁ hX₁ lam m,
      finrank_ker_sub_smul_pow_of_jordanSimilarity D₂ a₂ e₂ P₂ Q₂ X hPQ₂ hQP₂ hX₂ lam m]
  have h1 := jordanBlock_count_identity D₁ a₁ lam hd
  have h2 := jordanBlock_count_identity D₂ a₂ lam hd
  rw [hweyr (d + 1), hweyr (d - 1), hweyr d] at h1
  omega

/-- Two normalized Jordan forms similar to the same matrix `X` contain the same
set of `(eigenvalue, dimension)` block pairs. -/
theorem jordanBlock_mem_iff_of_similar {K₁ K₂ : ℕ}
    (D₁ : Fin K₁ → ℕ) (a₁ : Fin K₁ → ℂ) (e₁ : ι ≃ Σ i : Fin K₁, Fin (D₁ i))
    (D₂ : Fin K₂ → ℕ) (a₂ : Fin K₂ → ℂ) (e₂ : ι ≃ Σ i : Fin K₂, Fin (D₂ i))
    (hD₁ : ∀ i, 0 < D₁ i) (hD₂ : ∀ j, 0 < D₂ j)
    (P₁ Q₁ P₂ Q₂ X : Matrix ι ι ℂ)
    (hPQ₁ : P₁ * Q₁ = 1) (hQP₁ : Q₁ * P₁ = 1)
    (hPQ₂ : P₂ * Q₂ = 1) (hQP₂ : Q₂ * P₂ = 1)
    (hX₁ : X = P₁ * (jordanBlockDirectSum D₁ a₁).submatrix e₁ e₁ * Q₁)
    (hX₂ : X = P₂ * (jordanBlockDirectSum D₂ a₂).submatrix e₂ e₂ * Q₂)
    (lam : ℂ) (d : ℕ) :
    (∃ i : Fin K₁, a₁ i = lam ∧ D₁ i = d) ↔ (∃ j : Fin K₂, a₂ j = lam ∧ D₂ j = d) := by
  by_cases hd : 0 < d
  · have hcard := jordanBlock_count_eq_of_similar D₁ a₁ e₁ D₂ a₂ e₂ P₁ Q₁ P₂ Q₂ X
      hPQ₁ hQP₁ hPQ₂ hQP₂ hX₁ hX₂ lam hd
    constructor
    · rintro ⟨i, hi⟩
      have hpos : 0 < (Finset.univ.filter fun j : Fin K₂ ↦ a₂ j = lam ∧ D₂ j = d).card := by
        rw [← hcard]
        exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    · rintro ⟨j, hj⟩
      have hpos : 0 < (Finset.univ.filter fun i : Fin K₁ ↦ a₁ i = lam ∧ D₁ i = d).card := by
        rw [hcard]
        exact Finset.card_pos.mpr ⟨j, by simp [hj]⟩
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · have hd0 : d = 0 := by omega
    subst hd0
    constructor
    · rintro ⟨i, _, hi⟩; exact absurd hi (Nat.ne_of_gt (hD₁ i))
    · rintro ⟨j, _, hj⟩; exact absurd hj (Nat.ne_of_gt (hD₂ j))

private theorem l2_opNorm_submatrix_pow {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (e : ι ≃ α) (n : ℕ) :
    ‖A.submatrix e e ^ n‖ = ‖A ^ n‖ := by
  have hre : A.submatrix e e = Matrix.reindexAlgEquiv ℂ ℂ e.symm A := by
    ext i j; simp
  rw [hre, ← map_pow (Matrix.reindexAlgEquiv ℂ ℂ e.symm) A n]
  exact Matrix.l2_opNorm_reindex_equiv e.symm (A ^ n)

/-- Invariance of the Jordan-power operator norm: any two admissible normalized
Jordan forms similar to the same matrix `X` satisfy `‖J₁ ^ n‖ = ‖J₂ ^ n‖` for
every exponent `n`. -/
theorem l2_opNorm_pow_eq_of_isJordanMatrix_similar
    (X P₁ Q₁ J₁ P₂ Q₂ J₂ : Matrix ι ι ℂ)
    (hPQ₁ : P₁ * Q₁ = 1) (hQP₁ : Q₁ * P₁ = 1) (hJ₁ : IsJordanMatrix J₁)
    (hX₁ : X = P₁ * J₁ * Q₁)
    (hPQ₂ : P₂ * Q₂ = 1) (hQP₂ : Q₂ * P₂ = 1) (hJ₂ : IsJordanMatrix J₂)
    (hX₂ : X = P₂ * J₂ * Q₂) (n : ℕ) :
    ‖J₁ ^ n‖ = ‖J₂ ^ n‖ := by
  rcases hJ₁ with ⟨K₁, D₁, a₁, e₁, hD₁, rfl⟩
  rcases hJ₂ with ⟨K₂, D₂, a₂, e₂, hD₂, rfl⟩
  rw [l2_opNorm_submatrix_pow, l2_opNorm_submatrix_pow]
  have hnn : ‖jordanBlockDirectSum D₁ a₁ ^ n‖₊ = ‖jordanBlockDirectSum D₂ a₂ ^ n‖₊ := by
    rw [l2_opNNNorm_jordanBlockDirectSum_pow, l2_opNNNorm_jordanBlockDirectSum_pow]
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      obtain ⟨j, hj_a, hj_D⟩ := (jordanBlock_mem_iff_of_similar D₁ a₁ e₁ D₂ a₂ e₂ hD₁ hD₂
        P₁ Q₁ P₂ Q₂ X hPQ₁ hQP₁ hPQ₂ hQP₂ hX₁ hX₂ (a₁ i) (D₁ i)).mp ⟨i, rfl, rfl⟩
      rw [← hj_a, ← hj_D]
      exact Finset.le_sup (f := fun j ↦ ‖jordanBlock (D₂ j) (a₂ j) ^ n‖₊) (Finset.mem_univ j)
    · refine Finset.sup_le fun j _ ↦ ?_
      obtain ⟨i, hi_a, hi_D⟩ := (jordanBlock_mem_iff_of_similar D₁ a₁ e₁ D₂ a₂ e₂ hD₁ hD₂
        P₁ Q₁ P₂ Q₂ X hPQ₁ hQP₁ hPQ₂ hQP₂ hX₁ hX₂ (a₂ j) (D₂ j)).mpr ⟨j, rfl, rfl⟩
      rw [← hi_a, ← hi_D]
      exact Finset.le_sup (f := fun i ↦ ‖jordanBlock (D₁ i) (a₁ i) ^ n‖₊) (Finset.mem_univ i)
  exact congrArg NNReal.toReal hnn

/-- Unconditional power-norm comparison with Wolf's infimum
`Matrix.jordanConditionNumber X`, discharging both existence and norm
invariance of normalized Jordan forms.
Source: Wolf (2012), Chapter 8, Equation (8.108), lines 1247--1254. -/
theorem l2_opNorm_pow_jordanConditionNumber_bounds_of_isJordanMatrix [Nonempty ι]
    (X P Q J : Matrix ι ι ℂ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hJ : IsJordanMatrix J) (hX : X = P * J * Q) (n : ℕ) :
    (jordanConditionNumber X)⁻¹ * ‖J ^ n‖ ≤ ‖X ^ n‖ ∧
      ‖X ^ n‖ ≤ jordanConditionNumber X * ‖J ^ n‖ := by
  refine l2_opNorm_pow_jordanConditionNumber_bounds X (jordanConditionFactors_nonempty X) n
    ‖J ^ n‖ (norm_nonneg _) ?_
  intro P' Q' J' hPQ' hQP' hJ' hX'
  exact l2_opNorm_pow_eq_of_isJordanMatrix_similar X P' Q' J' P Q J
    hPQ' hQP' hJ' hX' hPQ hQP hJ hX n

/-! ### Identification of `maxGenEigenspaceIndex` and diagonalizability -/

omit [DecidableEq ι] in
private theorem eigenspace_eq_genEigenspace_one (X : Matrix ι ι ℂ) (lam : ℂ) :
    Module.End.eigenspace X.mulVecLin lam = Module.End.genEigenspace X.mulVecLin lam (1 : ℕ) := by
  rw [Module.End.genEigenspace_nat, pow_one]
  ext v
  simp [sub_eq_zero]

private theorem genEigenspace_toLin'_eq_ker_sub_smul_pow (X : Matrix ι ι ℂ) (lam : ℂ) (m : ℕ) :
    Module.End.genEigenspace X.mulVecLin lam m = LinearMap.ker (((X - lam • 1) ^ m).mulVecLin) := by
  rw [Module.End.genEigenspace_nat]
  congr 1
  have h1 : (X.mulVecLin : Module.End ℂ (ι → ℂ)) - lam • (1 : Module.End ℂ (ι → ℂ)) =
      (X - lam • 1).mulVecLin := by
    ext v i
    simp
  rw [h1]
  induction m with
  | zero =>
    ext v i
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, Matrix.mulVecLin_mul]
    rfl

/-- For any matrix in Jordan normal form, `maxGenEigenspaceIndex` at `λ` equals
the largest Jordan-block dimension for eigenvalue `λ` (and `0` when `λ` is not
an eigenvalue). -/
theorem maxGenEigenspaceIndex_eq_sup_jordanBlock_dim {K : ℕ}
    (D : Fin K → ℕ) (a : Fin K → ℂ) (e : ι ≃ Σ i : Fin K, Fin (D i))
    (P Q X : Matrix ι ι ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hX : X = P * (jordanBlockDirectSum D a).submatrix e e * Q) (lam : ℂ) :
    Module.End.maxGenEigenspaceIndex X.mulVecLin lam =
      (Finset.univ.filter fun i : Fin K ↦ a i = lam).sup D := by
  let M : ℕ := (Finset.univ.filter fun i : Fin K ↦ a i = lam).sup D
  let seq : ℕ →o Submodule ℂ (ι → ℂ) :=
    (Module.End.genEigenspace X.mulVecLin lam).comp WithTop.coeOrderHom.toOrderHom
  change monotonicSequenceLimitIndex seq = M
  rw [monotonicSequenceLimitIndex]
  have hfin : ∀ m : ℕ, Module.finrank ℂ (seq m) =
      ∑ i : Fin K, if a i = lam then min (D i) m else 0 := by
    intro m
    change Module.finrank ℂ (Module.End.genEigenspace X.mulVecLin lam m) = _
    rw [genEigenspace_toLin'_eq_ker_sub_smul_pow]
    exact finrank_ker_sub_smul_pow_of_jordanSimilarity D a e P Q X hPQ hQP hX lam m
  have hM_mem : M ∈ {n : ℕ | ∀ m, n ≤ m → seq n = seq m} := by
    intro m hm
    apply Submodule.eq_of_le_of_finrank_eq (seq.monotone hm)
    rw [hfin M, hfin m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with ha
    · have hiM : D i ≤ M := Finset.le_sup (f := D) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha⟩)
      rw [min_eq_left hiM, min_eq_left (hiM.trans hm)]
    · rfl
  apply le_antisymm
  · exact Nat.sInf_le hM_mem
  · refine le_csInf ⟨M, hM_mem⟩ ?_
    intro n hn
    by_contra hlt
    have hnM : n < M := lt_of_not_ge hlt
    have hne : (Finset.univ.filter fun i : Fin K ↦ a i = lam).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [M, hempty] at hnM
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_mem_eq_sup _ hne D
    have ha₀ : a i₀ = lam := (Finset.mem_filter.mp hi₀_mem).2
    have hn_lt : n < D i₀ := by
      simpa only [M, hi₀_max] using hnM
    have hseq_eq : seq n = seq (n + 1) := hn (n + 1) (Nat.le_succ n)
    have hfin_eq : Module.finrank ℂ (seq n) = Module.finrank ℂ (seq (n + 1)) :=
      congrArg (fun S : Submodule ℂ (ι → ℂ) ↦ Module.finrank ℂ S) hseq_eq
    rw [hfin n, hfin (n + 1)] at hfin_eq
    have hstrict :
        (∑ i : Fin K, if a i = lam then min (D i) n else 0) <
        (∑ i : Fin K, if a i = lam then min (D i) (n + 1) else 0) := by
      apply Finset.sum_lt_sum
      · intro i _
        split_ifs
        · exact min_le_min_left _ (Nat.le_succ n)
        · exact le_rfl
      · refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
        rw [ite_eq_left ha₀, ite_eq_left ha₀]
        omega
    exact (ne_of_lt hstrict) hfin_eq

/-- For a matrix in Jordan normal form, `λ` is an eigenvalue if and only if
some Jordan block has eigenvalue `λ`. -/
theorem hasEigenvalue_iff_exists_jordanBlock {K : ℕ}
    (D : Fin K → ℕ) (a : Fin K → ℂ) (e : ι ≃ Σ i : Fin K, Fin (D i))
    (hD : ∀ i, 0 < D i) (P Q X : Matrix ι ι ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hX : X = P * (jordanBlockDirectSum D a).submatrix e e * Q) (lam : ℂ) :
    Module.End.HasEigenvalue X.mulVecLin lam ↔ ∃ i : Fin K, a i = lam := by
  have h1 : Module.finrank ℂ (Module.End.eigenspace X.mulVecLin lam) =
      ∑ i : Fin K, if a i = lam then 1 else 0 := by
    rw [eigenspace_eq_genEigenspace_one, genEigenspace_toLin'_eq_ker_sub_smul_pow,
      finrank_ker_sub_smul_pow_of_jordanSimilarity D a e P Q X hPQ hQP hX lam 1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · exact min_eq_right (hD i)
    · rfl
  constructor
  · intro hlam
    have hpos : 0 < Module.finrank ℂ (Module.End.eigenspace X.mulVecLin lam) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hlam)
    rw [h1] at hpos
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact ⟨i, by by_contra hne; simp [hne] at hi⟩
  · rintro ⟨i, rfl⟩
    have hpos : 0 < Module.finrank ℂ (Module.End.eigenspace X.mulVecLin (a i)) := by
      rw [h1]
      exact Finset.sum_pos' (fun j _ ↦ by split_ifs <;> omega)
        ⟨i, Finset.mem_univ i, by simp⟩
    exact Submodule.nontrivial_iff_ne_bot.mp (Module.finrank_pos_iff.mp hpos)

/-- If every maximal generalized eigenspace of `X` equals its eigenspace, then
every Jordan block in any normalized Jordan form of `X` has dimension `1`. -/
theorem forall_jordanBlock_dim_eq_one_of_forall_maxGenEigenspace_eq_eigenspace {K : ℕ}
    (D : Fin K → ℕ) (a : Fin K → ℂ) (e : ι ≃ Σ i : Fin K, Fin (D i))
    (hD : ∀ i, 0 < D i) (P Q X : Matrix ι ι ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hX : X = P * (jordanBlockDirectSum D a).submatrix e e * Q)
    (hdiag : ∀ lam : ℂ, Module.End.maxGenEigenspace X.mulVecLin lam =
      Module.End.eigenspace X.mulVecLin lam) :
    ∀ i : Fin K, D i = 1 := by
  intro i
  have hidx : Module.End.maxGenEigenspaceIndex X.mulVecLin (a i) ≤ 1 := by
    let seq : ℕ →o Submodule ℂ (ι → ℂ) :=
      (Module.End.genEigenspace X.mulVecLin (a i)).comp WithTop.coeOrderHom.toOrderHom
    change monotonicSequenceLimitIndex seq ≤ 1
    rw [monotonicSequenceLimitIndex]
    refine Nat.sInf_le ?_
    intro m hm
    have hle1 : seq 1 ≤ seq m := seq.monotone hm
    have hle2 : seq m ≤ seq 1 := by
      calc
        Module.End.genEigenspace X.mulVecLin (a i) m ≤
            Module.End.maxGenEigenspace X.mulVecLin (a i) :=
          Module.End.genEigenspace_le_maximal X.mulVecLin (a i) m
        _ = Module.End.eigenspace X.mulVecLin (a i) := hdiag (a i)
        _ = Module.End.genEigenspace X.mulVecLin (a i) (1 : ℕ) :=
          eigenspace_eq_genEigenspace_one X (a i)
    exact le_antisymm hle1 hle2
  rw [maxGenEigenspaceIndex_eq_sup_jordanBlock_dim D a e P Q X hPQ hQP hX (a i)] at hidx
  have hle : D i ≤ (Finset.univ.filter fun j : Fin K ↦ a j = a i).sup D :=
    Finset.le_sup (f := D) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  have hpos := hD i
  omega

/-- A complex square matrix is similar to a diagonal matrix if and only if
every generalized eigenspace equals the corresponding eigenspace (equivalently,
every Jordan block has dimension `1`). -/
theorem exists_diagonal_similarity_iff_forall_maxGenEigenspace_eq_eigenspace
    (X : Matrix ι ι ℂ) :
    (∃ P Q : Matrix ι ι ℂ, ∃ d : ι → ℂ,
        P * Q = 1 ∧ Q * P = 1 ∧ X = P * diagonal d * Q) ↔
      ∀ lam : ℂ, Module.End.maxGenEigenspace X.mulVecLin lam =
        Module.End.eigenspace X.mulVecLin lam := by
  constructor
  · rintro ⟨P, Q, d, hPQ, hQP, hX⟩ lam
    apply le_antisymm _ Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.maxGenEigenspace_eq, eigenspace_eq_genEigenspace_one]
    by_cases h0 : Module.End.maxGenEigenspaceIndex X.mulVecLin lam = 0
    · rw [h0]
      exact (Module.End.genEigenspace X.mulVecLin lam).monotone (by simp)
    · set m : ℕ := Module.End.maxGenEigenspaceIndex X.mulVecLin lam
      have hle : Module.End.genEigenspace X.mulVecLin lam (1 : ℕ) ≤
          Module.End.genEigenspace X.mulVecLin lam m :=
        (Module.End.genEigenspace X.mulVecLin lam).monotone
          (by exact_mod_cast Nat.pos_of_ne_zero h0)
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).ge
      rw [genEigenspace_toLin'_eq_ker_sub_smul_pow, genEigenspace_toLin'_eq_ker_sub_smul_pow,
        hX, finrank_ker_sub_smul_pow_conj P Q _ hPQ hQP,
        finrank_ker_sub_smul_pow_conj P Q _ hPQ hQP]
      have hker_eq : LinearMap.ker (((diagonal d - lam • 1) ^ m).mulVecLin) =
            LinearMap.ker ((diagonal d - lam • 1).mulVecLin) := by
        have hsub : diagonal d - lam • (1 : Matrix ι ι ℂ) = diagonal (fun i ↦ d i - lam) := by
          ext i j
          by_cases h : i = j <;> simp [h]
        rw [hsub, diagonal_pow]
        ext v
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal,
          funext_iff, Pi.zero_apply, Pi.pow_apply, mul_eq_zero, pow_eq_zero_iff h0]
      rw [pow_one, hker_eq]
  · intro hdiag
    obtain ⟨P, Q, J, hPQ, hQP, ⟨K, D, a, e, hD, rfl⟩, hX⟩ := exists_jordanNormalForm X
    have hD1 : ∀ i : Fin K, D i = 1 :=
      forall_jordanBlock_dim_eq_one_of_forall_maxGenEigenspace_eq_eigenspace
        D a e hD P Q X hPQ hQP hX hdiag
    have hJdiag : (jordanBlockDirectSum D a).submatrix e e = diagonal (fun x ↦ a (e x).1) := by
      ext x y
      simp only [submatrix_apply, jordanBlockDirectSum, blockDiagonal'_apply, diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        simp [jordanBlock, nilpotentShift_apply]
      · by_cases h1 : (e x).1 = (e y).1
        · exfalso
          apply hxy
          apply e.injective
          have hDx : D (e x).1 = 1 := hD1 (e x).1
          have hDy : D (e y).1 = 1 := hD1 (e y).1
          have hx0 : ((e x).2 : ℕ) = 0 := by have := (e x).2.isLt; omega
          have hy0 : ((e y).2 : ℕ) = 0 := by have := (e y).2.isLt; omega
          have hpair : e x = e y := by
            rcases hx : e x with ⟨ix, rx⟩
            rcases hy : e y with ⟨iy, ry⟩
            rw [hx] at h1 hx0
            rw [hy] at h1 hy0
            dsimp at h1 hx0 hy0
            subst h1
            exact congrArg (Sigma.mk ix) (Fin.ext (by omega))
          exact hpair
        · simp [h1, hxy]
    exact ⟨P, Q, fun x ↦ a (e x).1, hPQ, hQP, by rwa [hJdiag] at hX⟩

end Matrix
