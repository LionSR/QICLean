/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Order
public import QICLean.Analysis.Majorization.KyFanDominance
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Compound matrices and weak log-majorization

This module defines the `k`-th compound matrix `Matrix.compoundMatrix k A` of a complex `d × d`
matrix `A`, indexed by `k`-element subsets `I, J : CompoundIndex d k` of `Fin d`. Each entry is the
minor `det (A.submatrix (compoundEmb I) (compoundEmb J))` obtained from the strictly increasing
enumerations of `I` and `J`.

Cauchy--Binet multiplicativity, adjoint compatibility, and the singular-value product identity
`‖compoundMatrix k A‖ = ∏_{i < k} s_i↓(A)` lift operator-norm bounds on compound matrices to weak
log-majorization, thence to weak submajorization, and by Ky Fan dominance to every unitarily
invariant norm on `M_d(ℂ)`.

## Main definitions

* `Matrix.CompoundIndex`: the finite type `{s : Finset (Fin d) // s.card = k}` of `k`-element
  subsets of `Fin d`.
* `Matrix.compoundEmb`: the strictly increasing enumeration `Fin k ↪o Fin d` of a `CompoundIndex`.
* `Matrix.compoundMatrix`: the `k`-th compound matrix on `CompoundIndex d k`.

## Main results

* `Matrix.compoundMatrix_mul`: Cauchy--Binet multiplicativity.
* `Matrix.compoundMatrix_one`, `Matrix.compoundMatrix_conjTranspose`,
  `Matrix.compoundMatrix_mem_unitaryGroup`, `Matrix.compoundMatrix_diagonal`,
  `Matrix.compoundMatrix_posSemidef`, `Matrix.compoundMatrix_rpow`: algebraic and spectral
  functoriality of compound matrices.
* `Matrix.l2_opNorm_compoundMatrix`: `‖compoundMatrix k A‖` equals the product of the `k` largest
  singular values of `A`.
* `Matrix.vectorSubmajorized_of_prod_decreasingSort_le`: weak log-majorization implies weak
  submajorization for nonnegative vectors.
* `Matrix.IsUnitarilyInvariantNorm.le_of_l2_opNorm_compoundMatrix_le`: compound operator-norm
  dominance implies dominance in every unitarily invariant norm.
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace Matrix

variable {d : ℕ}

/-- The index set of the `k`-th compound matrix on `Fin d`: `k`-element subsets of `Fin d`. -/
abbrev CompoundIndex (d k : ℕ) : Type := {s : Finset (Fin d) // s.card = k}

/-- The strictly increasing enumeration `Fin k ↪o Fin d` of a `k`-element subset of `Fin d`. -/
def compoundEmb {k : ℕ} (I : CompoundIndex d k) : Fin k ↪o Fin d :=
  I.val.orderEmbOfFin I.property

private lemma compoundEmb_map_univ {k : ℕ} (I : CompoundIndex d k) :
    Finset.univ.map (compoundEmb I).toEmbedding = I.val := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨r, rfl⟩
    exact Finset.orderEmbOfFin_mem I.val I.property r
  · intro hx
    have hrange := Finset.range_orderEmbOfFin I.val I.property
    have : x ∈ Set.range (compoundEmb I) := by rw [compoundEmb, hrange]; exact hx
    exact this

/-- The `k`-th **compound matrix** of `A : Matrix (Fin d) (Fin d) ℂ`, with entry `(I, J)` given by
the `k × k` minor `det (A.submatrix (compoundEmb I) (compoundEmb J))`. -/
def compoundMatrix (k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (CompoundIndex d k) (CompoundIndex d k) ℂ :=
  fun I J ↦ (A.submatrix (compoundEmb I) (compoundEmb J)).det

/-- Every injective function `Fin k → Fin d` factors uniquely as a `k`-element subset paired with
a permutation of `Fin k`. -/
private def injEquivCompoundProdPerm (k d : ℕ) :
    {f : Fin k → Fin d // Function.Injective f} ≃ CompoundIndex d k × Equiv.Perm (Fin k) where
  toFun f :=
    let s : Finset (Fin d) := Finset.univ.image f.val
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ f.property, Finset.card_fin]
    let K : CompoundIndex d k := ⟨s, hs⟩
    let σ : Fin k ≃ Fin k := Equiv.ofBijective
      (fun r ↦ (s.orderIsoOfFin hs).symm
        ⟨f.val r, Finset.mem_image_of_mem f.val (Finset.mem_univ r)⟩)
      (by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun r₁ r₂ h ↦ ?_, rfl⟩
        have h' : (s.orderIsoOfFin hs
            ((s.orderIsoOfFin hs).symm ⟨f.val r₁,
                Finset.mem_image_of_mem f.val (Finset.mem_univ r₁)⟩)
            : Fin d) =
            (s.orderIsoOfFin hs
            ((s.orderIsoOfFin hs).symm ⟨f.val r₂,
                Finset.mem_image_of_mem f.val (Finset.mem_univ r₂)⟩)
            : Fin d) := congrArg (fun j ↦ (s.orderIsoOfFin hs j : Fin d)) h
        simp only [OrderIso.apply_symm_apply] at h'
        exact f.property h')
    (K, σ)
  invFun p := ⟨fun r ↦ compoundEmb p.1 (p.2 r), (compoundEmb p.1).injective.comp p.2.injective⟩
  left_inv f := by
    refine Subtype.ext (funext fun r ↦ ?_)
    change ((Finset.univ.image f.val).orderIsoOfFin
        (by rw [Finset.card_image_of_injective _ f.property, Finset.card_fin])
      (((Finset.univ.image f.val).orderIsoOfFin
        (by rw [Finset.card_image_of_injective _ f.property, Finset.card_fin])).symm
        ⟨f.val r, Finset.mem_image_of_mem f.val (Finset.mem_univ r)⟩) : Fin d) = f.val r
    simp only [OrderIso.apply_symm_apply]
  right_inv p := by
    rcases p with ⟨K, σ⟩
    have hinj : Function.Injective (fun r ↦ compoundEmb K (σ r)) :=
      (compoundEmb K).injective.comp σ.injective
    have hs : Finset.univ.image (fun r ↦ compoundEmb K (σ r)) = K.val := by
      rw [← compoundEmb_map_univ K]
      ext x
      simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨σ r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨σ.symm r, by simp [hr]⟩⟩
    have hcard : (Finset.univ.image (fun r ↦ compoundEmb K (σ r))).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hK : (⟨Finset.univ.image (fun r ↦ compoundEmb K (σ r)), hcard⟩ : CompoundIndex d k) = K :=
      Subtype.ext hs
    apply Prod.ext hK
    refine Equiv.ext fun r ↦ ?_
    apply (compoundEmb K).injective
    let s := Finset.univ.image (fun j ↦ compoundEmb K (σ j))
    have h1 := congrArg (fun L : CompoundIndex d k ↦ compoundEmb L
      ((s.orderIsoOfFin hcard).symm
        ⟨compoundEmb K (σ r), Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)) hK
    have h2 : compoundEmb ⟨s, hcard⟩
        ((s.orderIsoOfFin hcard).symm
          ⟨compoundEmb K (σ r), Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩) =
        compoundEmb K (σ r) := by
      change (s.orderIsoOfFin hcard ((s.orderIsoOfFin hcard).symm
        ⟨compoundEmb K (σ r), Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩) : Fin d) = _
      simp only [OrderIso.apply_symm_apply]
    simpa [Equiv.ofBijective_apply, s] using h1.symm.trans h2

/-- **Cauchy--Binet theorem:** the `k`-th compound matrix is multiplicative. -/
theorem compoundMatrix_mul (k : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B := by
  classical
  ext I J
  simp only [compoundMatrix, Matrix.mul_apply]
  have h1 : ((A * B).submatrix (compoundEmb I) (compoundEmb J)).det =
      ∑ f : Fin k → Fin d,
        (∏ r : Fin k, A (compoundEmb I r) (f r)) * (B.submatrix f (compoundEmb J)).det := by
    rw [Matrix.det_apply]
    have hrow (σ : Equiv.Perm (Fin k)) :
        ∏ r : Fin k, (A * B) (compoundEmb I (σ r)) (compoundEmb J r) =
          ∑ f : Fin k → Fin d,
            ∏ r : Fin k, (A (compoundEmb I (σ r)) (f r) * B (f r) (compoundEmb J r)) := by
      simp_rw [Matrix.mul_apply]
      exact Fintype.prod_sum fun r l ↦ A (compoundEmb I (σ r)) l * B l (compoundEmb J r)
    simp_rw [submatrix_apply, hrow, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hreidx :
        ∑ f : Fin k → Fin d, ∑ σ : Equiv.Perm (Fin k),
            Equiv.Perm.sign σ •
              ∏ r : Fin k, (A (compoundEmb I (σ r)) (f r) * B (f r) (compoundEmb J r)) =
          ∑ σ : Equiv.Perm (Fin k), ∑ g : Fin k → Fin d,
            Equiv.Perm.sign σ •
              ((∏ r : Fin k, A (compoundEmb I r) (g r)) *
                ∏ r : Fin k, B (g (σ r)) (compoundEmb J r)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      let e : (Fin k → Fin d) ≃ (Fin k → Fin d) :=
        { toFun := fun f r ↦ f (σ.symm r)
          invFun := fun g r ↦ g (σ r)
          left_inv := fun f ↦ funext fun r ↦ by simp
          right_inv := fun g ↦ funext fun r ↦ by simp }
      refine Fintype.sum_equiv e _ _ fun f ↦ ?_
      congr 1
      rw [Finset.prod_mul_distrib]
      congr 1
      · calc ∏ r : Fin k, A (compoundEmb I (σ r)) (f r)
            = ∏ r : Fin k, A (compoundEmb I (σ r)) (f (σ.symm (σ r))) :=
                Finset.prod_congr rfl fun r _ ↦ by rw [Equiv.symm_apply_apply]
          _ = ∏ r : Fin k, A (compoundEmb I r) (f (σ.symm r)) :=
                Equiv.prod_comp σ fun r ↦ A (compoundEmb I r) (f (σ.symm r))
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        change B (f r) (compoundEmb J r) = B (f (σ.symm (σ r))) (compoundEmb J r)
        rw [Equiv.symm_apply_apply]
    rw [hreidx, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [submatrix_apply, Units.smul_def, zsmul_eq_mul]
    ring
  rw [h1]
  have hdrop :
      ∑ f : Fin k → Fin d,
          (∏ r : Fin k, A (compoundEmb I r) (f r)) * (B.submatrix f (compoundEmb J)).det =
        ∑ f : {f : Fin k → Fin d // Function.Injective f},
          (∏ r : Fin k, A (compoundEmb I r) (f.val r)) *
            (B.submatrix f.val (compoundEmb J)).det := by
    let F : (Fin k → Fin d) → ℂ := fun f ↦
      (∏ r : Fin k, A (compoundEmb I r) (f r)) * (B.submatrix f (compoundEmb J)).det
    change ∑ f : Fin k → Fin d, F f = ∑ f : {f : Fin k → Fin d // Function.Injective f}, F f.val
    rw [← Finset.sum_subtype (Finset.univ.filter fun f : Fin k → Fin d ↦ Function.Injective f)
      (fun _ ↦ by simp)]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rw [Function.Injective] at hf
    push Not at hf
    obtain ⟨r₁, r₂, hfr, hne⟩ := hf
    have hdet : (B.submatrix f (compoundEmb J)).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun c ↦ by simp [hfr])
    simp only [F, hdet, mul_zero]
  rw [hdrop]
  have hfac := Fintype.sum_equiv (injEquivCompoundProdPerm k d)
    (fun f : {f : Fin k → Fin d // Function.Injective f} ↦
      (∏ r : Fin k, A (compoundEmb I r) (f.val r)) * (B.submatrix f.val (compoundEmb J)).det)
    (fun p : CompoundIndex d k × Equiv.Perm (Fin k) ↦
      (∏ r : Fin k, A (compoundEmb I r) (compoundEmb p.1 (p.2 r))) *
        (B.submatrix (fun r ↦ compoundEmb p.1 (p.2 r)) (compoundEmb J)).det)
    (fun f ↦ by
      have hval : (fun r ↦ compoundEmb (injEquivCompoundProdPerm k d f).1
          ((injEquivCompoundProdPerm k d f).2 r)) = f.val :=
        congrArg Subtype.val ((injEquivCompoundProdPerm k d).left_inv f)
      have hpt : ∀ r, compoundEmb (injEquivCompoundProdPerm k d f).1
          ((injEquivCompoundProdPerm k d f).2 r) = f.val r := congrFun hval
      simp_rw [hpt])
  rw [hfac, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hperm (σ : Equiv.Perm (Fin k)) :
      (B.submatrix (fun r ↦ compoundEmb K (σ r)) (compoundEmb J)).det =
        (Equiv.Perm.sign σ : ℂ) * (B.submatrix (compoundEmb K) (compoundEmb J)).det := by
    have hsub : B.submatrix (fun r ↦ compoundEmb K (σ r)) (compoundEmb J) =
        (B.submatrix (compoundEmb K) (compoundEmb J)).submatrix σ id := rfl
    rw [hsub, Matrix.det_permute]
  simp_rw [hperm]
  have hdetA : (A.submatrix (compoundEmb I) (compoundEmb K)).det =
      ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℂ) * ∏ r : Fin k, A (compoundEmb I r) (compoundEmb K (σ r)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [transpose_apply, submatrix_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdetA, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ by ring

private lemma exists_not_mem_of_ne {k : ℕ} {I J : CompoundIndex d k} (hIJ : I ≠ J) :
    ∃ r : Fin k, ∀ c : Fin k, compoundEmb I r ≠ compoundEmb J c := by
  by_contra hall
  push Not at hall
  have hsub : I.val ⊆ J.val := by
    intro x hx
    rw [← compoundEmb_map_univ I] at hx
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding] at hx
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hall r
    rw [hc]
    exact Finset.orderEmbOfFin_mem J.val J.property c
  exact hIJ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.property, J.property])))

/-- The `k`-th compound matrix of the identity is the identity. -/
theorem compoundMatrix_one (k : ℕ) :
    compoundMatrix k (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext I J
  by_cases hIJ : I = J
  · subst hIJ
    simp only [compoundMatrix, Matrix.one_apply_eq]
    have hsub : (1 : Matrix (Fin d) (Fin d) ℂ).submatrix (compoundEmb I) (compoundEmb I) = 1 := by
      ext r c; simp [Matrix.one_apply, (compoundEmb I).injective.eq_iff]
    rw [hsub, Matrix.det_one]
  · simp only [compoundMatrix, Matrix.one_apply_ne hIJ]
    obtain ⟨r, hr⟩ := exists_not_mem_of_ne hIJ
    exact Matrix.det_eq_zero_of_row_eq_zero r fun c ↦ by simp [hr c]

/-- The `k`-th compound matrix commutes with conjugate transpose. -/
theorem compoundMatrix_conjTranspose (k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    compoundMatrix k Aᴴ = (compoundMatrix k A)ᴴ := by
  ext I J
  simp only [compoundMatrix, conjTranspose_apply]
  have hsub : Aᴴ.submatrix (compoundEmb I) (compoundEmb J) =
      (A.submatrix (compoundEmb J) (compoundEmb I))ᴴ := by
    ext r c; simp [conjTranspose_apply]
  rw [hsub, Matrix.det_conjTranspose]

/-- The `k`-th compound matrix of a unitary matrix is unitary. -/
theorem compoundMatrix_mem_unitaryGroup (k : ℕ) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) :
    compoundMatrix k U ∈ unitaryGroup (CompoundIndex d k) ℂ := by
  rw [mem_unitaryGroup_iff'] at hU ⊢
  rw [star_eq_conjTranspose, ← compoundMatrix_conjTranspose, ← compoundMatrix_mul,
    ← star_eq_conjTranspose, hU, compoundMatrix_one]

/-- The `k`-th compound matrix of a diagonal matrix is diagonal with `k`-fold products along the
diagonal. -/
theorem compoundMatrix_diagonal (k : ℕ) (x : Fin d → ℂ) :
    compoundMatrix k (diagonal x) =
      diagonal (fun I : CompoundIndex d k ↦ ∏ r : Fin k, x (compoundEmb I r)) := by
  ext I J
  by_cases hIJ : I = J
  · subst hIJ
    simp only [compoundMatrix, diagonal_apply_eq]
    have hsub : (diagonal x).submatrix (compoundEmb I) (compoundEmb I) =
        diagonal (fun r ↦ x (compoundEmb I r)) := by
      ext r c; simp [diagonal_apply, (compoundEmb I).injective.eq_iff]
    rw [hsub, Matrix.det_diagonal]
  · simp only [compoundMatrix, diagonal_apply_ne _ hIJ]
    obtain ⟨r, hr⟩ := exists_not_mem_of_ne hIJ
    exact Matrix.det_eq_zero_of_row_eq_zero r fun c ↦ by simp [hr c]

/-- The `k`-th compound matrix of a positive semidefinite matrix is positive semidefinite. -/
theorem compoundMatrix_posSemidef (k : ℕ) {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    (compoundMatrix k A).PosSemidef := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  have hspec : A = U * diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, star_eq_conjTranspose] using hA.isHermitian.spectral_form
  rw [hspec, compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_conjTranspose,
    compoundMatrix_diagonal]
  have hdiag : (diagonal (fun I : CompoundIndex d k ↦
      ∏ r : Fin k, (hA.isHermitian.eigenvalues (compoundEmb I r) : ℂ))).PosSemidef := by
    refine PosSemidef.diagonal fun I ↦ ?_
    change (0 : ℂ) ≤ ∏ r : Fin k, (hA.isHermitian.eigenvalues (compoundEmb I r) : ℂ)
    have hprod : (∏ r : Fin k, (hA.isHermitian.eigenvalues (compoundEmb I r) : ℂ)) =
        ((∏ r : Fin k, hA.isHermitian.eigenvalues (compoundEmb I r) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod]
    exact Complex.le_def.mpr
      ⟨by rw [Complex.zero_re, Complex.ofReal_re]
          exact Finset.prod_nonneg fun r _ ↦ hA.eigenvalues_nonneg _,
        rfl⟩
  simpa [conjTranspose_conjTranspose] using
    hdiag.conjTranspose_mul_mul_same (compoundMatrix k U)ᴴ

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- The `k`-th compound matrix commutes with real powers of positive semidefinite
matrices: `compoundMatrix k (A ^ p) = (compoundMatrix k A) ^ p`. -/
theorem compoundMatrix_rpow (k : ℕ) {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (p : ℝ) :
    compoundMatrix k (A ^ p) = (compoundMatrix k A) ^ p := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  have hUmem : compoundMatrix k U ∈ unitaryGroup (CompoundIndex d k) ℂ :=
    compoundMatrix_mem_unitaryGroup k hA.isHermitian.eigenvectorUnitary.property
  let Uc : unitary (Matrix (CompoundIndex d k) (CompoundIndex d k) ℂ) := ⟨compoundMatrix k U, hUmem⟩
  have hAeq : compoundMatrix k A =
      (Uc : Matrix _ _ ℂ) *
        diagonal (fun I : CompoundIndex d k ↦
          ((∏ r : Fin k, hA.isHermitian.eigenvalues (compoundEmb I r) : ℝ) : ℂ)) *
        star (Uc : Matrix _ _ ℂ) := by
    have hspec : A = U * diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, star_eq_conjTranspose] using hA.isHermitian.spectral_form
    conv_lhs => rw [hspec]
    rw [compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_conjTranspose,
      compoundMatrix_diagonal, star_eq_conjTranspose]
    congr 2; ext I; push_cast; rfl
  have hAp : A ^ p = U * diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i ^ p : ℝ) : ℂ)) * Uᴴ := by
    rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq, hA.isHermitian.cfc_form,
      star_eq_conjTranspose]
  have hCA_psd : (compoundMatrix k A).PosSemidef := compoundMatrix_posSemidef k hA
  rw [hAp, compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_conjTranspose,
    compoundMatrix_diagonal, CFC.rpow_eq_cfc_real hCA_psd.nonneg, hAeq]
  have hDh : (diagonal (fun I : CompoundIndex d k ↦
      ((∏ r : Fin k, hA.isHermitian.eigenvalues (compoundEmb I r) : ℝ) : ℂ))).IsHermitian := by
    ext I J
    by_cases hIJ : I = J
    · subst hIJ; simp [conjTranspose_apply]
    · simp [conjTranspose_apply, diagonal_apply_ne _ hIJ, diagonal_apply_ne _ (Ne.symm hIJ)]
  rw [cfc_conj_unitary hDh (fun x : ℝ ↦ x ^ p) Uc,
    cfc_diagonal _ (fun x : ℝ ↦ x ^ p) ((Set.finite_range _).continuousOn _)]
  simp only [Uc, star_eq_conjTranspose]
  congr 2
  ext I J
  by_cases hIJ : I = J
  · subst hIJ
    simp only [diagonal_apply_eq]
    rw [finset_prod_rpow Finset.univ _ (fun r _ ↦ hA.eigenvalues_nonneg _) p]
    push_cast
    rfl
  · simp [diagonal_apply_ne _ hIJ]

/-- Product of the `k` largest entries of a nonnegative vector equals the maximum `k`-fold product
over `k`-element subsets. -/
private lemma prod_le_prod_decreasingSort {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) {k : ℕ}
    (hk : k ≤ d) (I : CompoundIndex d k) :
    ∏ r : Fin k, x (compoundEmb I r) ≤
      ∏ r : Fin k, TNLean.decreasingSort x ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ := by
  let σ := TNLean.decreasingPerm x
  have hinj : Function.Injective (fun r : Fin k ↦ σ.symm (compoundEmb I r)) :=
    σ.symm.injective.comp (compoundEmb I).injective
  let S : Finset (Fin d) := Finset.univ.image (fun r : Fin k ↦ σ.symm (compoundEmb I r))
  have hS : S.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let J : CompoundIndex d k := ⟨S, hS⟩
  have hprod_eq : ∏ r : Fin k, x (compoundEmb I r) =
      ∏ r : Fin k, TNLean.decreasingSort x (compoundEmb J r) := by
    calc ∏ r : Fin k, x (compoundEmb I r)
        = ∏ i ∈ S, TNLean.decreasingSort x i := by
            rw [Finset.prod_image (fun a _ b _ h ↦ hinj h)]
            refine Finset.prod_congr rfl fun r _ ↦ ?_
            simp [TNLean.decreasingSort, σ]
      _ = ∏ i ∈ Finset.univ.map (compoundEmb J).toEmbedding, TNLean.decreasingSort x i := by
            rw [compoundEmb_map_univ J]
      _ = ∏ r : Fin k, TNLean.decreasingSort x (compoundEmb J r) := by
            rw [Finset.prod_map]; rfl
  rw [hprod_eq]
  refine Finset.prod_le_prod₀ (fun r _ ↦ hx _) fun r _ ↦ ?_
  have hge : ∀ (n : ℕ) (hn : n < k), n ≤ (compoundEmb J ⟨n, hn⟩).val := fun n ↦ by
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hlt : (compoundEmb J ⟨n, Nat.lt_of_succ_lt hn⟩).val < (compoundEmb J ⟨n + 1, hn⟩).val :=
        (compoundEmb J).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
      have := ih (Nat.lt_of_succ_lt hn)
      omega
  exact TNLean.antitone_decreasingSort x (show (⟨r.val, lt_of_lt_of_le r.isLt hk⟩ : Fin d) ≤
    compoundEmb J r from hge r.val r.isLt)

/-- The operator norm of `compoundMatrix k A` equals the product of the `k` largest singular
values of `A`. -/
theorem l2_opNorm_compoundMatrix (A : Matrix (Fin d) (Fin d) ℂ) {k : ℕ} (hk : k ≤ d) :
    ‖compoundMatrix k A‖ =
      ∏ r : Fin k, TNLean.decreasingSort (singularValues A) ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ := by
  obtain ⟨U, hU, V, hV, hA⟩ := exists_unitary_mul_diagonal_singularValues_mul A
  have hnorm_eq : ‖compoundMatrix k A‖ =
      ‖diagonal (fun I : CompoundIndex d k ↦
        ∏ r : Fin k, (singularValues A (compoundEmb I r) : ℂ))‖ := by
    conv_lhs => rw [hA]
    rw [compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_diagonal,
      CStarRing.norm_mul_mem_unitary _ (compoundMatrix_mem_unitaryGroup k hV),
      CStarRing.norm_mem_unitary_mul _ (compoundMatrix_mem_unitaryGroup k hU)]
  rw [hnorm_eq, l2_opNorm_diagonal]
  have hnonneg : 0 ≤ ∏ r : Fin k,
      TNLean.decreasingSort (singularValues A) ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ :=
    Finset.prod_nonneg fun r _ ↦ singularValues_nonneg A _
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg hnonneg]
    intro I
    rw [norm_prod]
    have h1 : ∏ r : Fin k, ‖(singularValues A (compoundEmb I r) : ℂ)‖ =
        ∏ r : Fin k, singularValues A (compoundEmb I r) :=
      Finset.prod_congr rfl fun r _ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (singularValues_nonneg A _)]
    rw [h1]
    exact prod_le_prod_decreasingSort (singularValues_nonneg A) hk I
  · let σ := TNLean.decreasingPerm (singularValues A)
    have hinj : Function.Injective (fun r : Fin k ↦ σ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) :=
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val (σ.injective h))
    let S : Finset (Fin d) :=
      Finset.univ.image (fun r : Fin k ↦ σ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩)
    have hS : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let I0 : CompoundIndex d k := ⟨S, hS⟩
    have hprodI0 : ∏ r : Fin k, singularValues A (compoundEmb I0 r) =
        ∏ r : Fin k, TNLean.decreasingSort (singularValues A)
            ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ := by
      calc ∏ r : Fin k, singularValues A (compoundEmb I0 r)
          = ∏ i ∈ Finset.univ.map (compoundEmb I0).toEmbedding, singularValues A i := by
              rw [Finset.prod_map]; rfl
        _ = ∏ i ∈ S, singularValues A i := by rw [compoundEmb_map_univ I0]
        _ = ∏ r : Fin k, singularValues A (σ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) := by
              rw [Finset.prod_image fun a _ b _ h ↦ hinj h]
        _ = ∏ r : Fin k,
              TNLean.decreasingSort (singularValues A) ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ := rfl
    have hle := norm_le_pi_norm
      (fun I : CompoundIndex d k ↦ ∏ r : Fin k, (singularValues A (compoundEmb I r) : ℂ)) I0
    rw [norm_prod] at hle
    have h1 : ∏ r : Fin k, ‖(singularValues A (compoundEmb I0 r) : ℂ)‖ =
        ∏ r : Fin k, singularValues A (compoundEmb I0 r) :=
      Finset.prod_congr rfl fun r _ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (singularValues_nonneg A _)]
    rwa [h1, hprodI0] at hle

/-! ### Weak log-majorization implies weak submajorization -/

private lemma vectorPrefix_eq_sum_fin (v : Fin d → ℝ) {m : ℕ} (hm : m ≤ d) :
    TNLean.vectorPrefix v m = ∑ r : Fin m, v ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ := by
  simp only [TNLean.vectorPrefix]
  refine (Finset.sum_nbij (fun r : Fin m ↦ (⟨r.val, lt_of_lt_of_le r.isLt hm⟩ : Fin d))
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
    (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩

/-- **Weak log-majorization implies weak submajorization** for nonnegative vectors:
if `∏_{i < k} x↓_i ≤ ∏_{i < k} y↓_i` for all `k ≤ d`, then `x ≺_w y`. -/
theorem vectorSubmajorized_of_prod_decreasingSort_le {x y : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hprod : ∀ k (hk : k ≤ d),
      ∏ r : Fin k, TNLean.decreasingSort x ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ ≤
        ∏ r : Fin k, TNLean.decreasingSort y ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) :
    TNLean.VectorSubmajorized x y := by
  intro k hk
  set xd := TNLean.decreasingSort x
  set yd := TNLean.decreasingSort y
  have hxd_nn : ∀ i, 0 ≤ xd i := fun i ↦ hx _
  have hyd_nn : ∀ i, 0 ≤ yd i := fun i ↦ hy _
  have hxd_anti : Antitone xd := TNLean.antitone_decreasingSort x
  have hyd_anti : Antitone yd := TNLean.antitone_decreasingSort y
  suffices hpos_prefix : ∀ m (hm : m ≤ k),
      (∀ r : Fin m, 0 < xd ⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt hm) hk⟩) →
      ∑ r : Fin m, xd ⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt hm) hk⟩ ≤
        ∑ r : Fin m, yd ⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt hm) hk⟩ by
    by_cases hall : ∀ r : Fin k, 0 < xd ⟨r.val, lt_of_lt_of_le r.isLt hk⟩
    · rw [vectorPrefix_eq_sum_fin xd hk, vectorPrefix_eq_sum_fin yd hk]
      exact hpos_prefix k le_rfl hall
    · push Not at hall
      let S : Finset (Fin k) :=
        Finset.univ.filter fun r : Fin k ↦ xd ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ = 0
      have hSne : S.Nonempty := by
        obtain ⟨r, hr⟩ := hall
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_antisymm hr (hxd_nn _)⟩⟩
      let r0 : Fin k := S.min' hSne
      have hr0_zero : xd ⟨r0.val, lt_of_lt_of_le r0.isLt hk⟩ = 0 :=
        (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hpos : ∀ r : Fin r0.val,
          0 < xd ⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt r0.isLt.le) hk⟩ := by
        intro r
        have hnot : (⟨r.val, lt_trans r.isLt r0.isLt⟩ : Fin k) ∉ S := fun hm ↦
          not_lt_of_ge (Finset.min'_le S _ hm) r.isLt
        have hne : xd ⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt r0.isLt.le) hk⟩ ≠ 0 := by
          simpa [S] using hnot
        exact lt_of_le_of_ne (hxd_nn _) hne.symm
      have hsub := hpos_prefix r0.val r0.isLt.le hpos
      have hL : TNLean.vectorPrefix xd k =
          ∑ r : Fin r0.val, xd ⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt r0.isLt.le) hk⟩ := by
        rw [← vectorPrefix_eq_sum_fin xd (le_trans r0.isLt.le hk)]
        simp only [TNLean.vectorPrefix]
        symm
        refine Finset.sum_subset (fun i hi ↦ ?_) fun i hi hnot ↦ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact lt_trans hi r0.isLt
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi hnot
          exact le_antisymm (hr0_zero ▸ hxd_anti (show (⟨r0.val, _⟩ : Fin d) ≤ i from hnot))
            (hxd_nn i)
      have hR : ∑ r : Fin r0.val, yd ⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt r0.isLt.le) hk⟩ ≤
          TNLean.vectorPrefix yd k := by
        rw [← vectorPrefix_eq_sum_fin yd (le_trans r0.isLt.le hk)]
        simp only [TNLean.vectorPrefix]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun i _ _ ↦ hyd_nn i)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact lt_trans hi r0.isLt
      exact hL.le.trans (hsub.trans hR)
  intro m hm hpos
  let u : Fin m → ℝ := fun r ↦ Real.log (xd ⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt hm) hk⟩)
  let v : Fin m → ℝ := fun r ↦ Real.log (yd ⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt hm) hk⟩)
  have hyd_pos : ∀ r : Fin m,
      0 < yd ⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt hm) hk⟩ := by
    intro r
    have hpr := hprod m (le_trans hm hk)
    have hlhs_pos : 0 < ∏ j : Fin m, xd ⟨j.val, lt_of_lt_of_le j.isLt (le_trans hm hk)⟩ :=
      Finset.prod_pos fun j _ ↦ hpos j
    have hrhs_pos : 0 < ∏ j : Fin m, yd ⟨j.val, lt_of_lt_of_le j.isLt (le_trans hm hk)⟩ :=
      lt_of_lt_of_le hlhs_pos hpr
    by_contra hle
    have hzero : yd ⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt hm) hk⟩ = 0 :=
      le_antisymm (not_lt.mp hle) (hyd_nn _)
    have hp0 : ∏ j : Fin m, yd ⟨j.val, lt_of_lt_of_le j.isLt (le_trans hm hk)⟩ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) hzero
    linarith
  have hu_anti : Antitone u := fun a b hab ↦
    Real.log_le_log (hpos b) (hxd_anti (show (⟨a.val, _⟩ : Fin d) ≤ ⟨b.val, _⟩ from hab))
  have hv_anti : Antitone v := fun a b hab ↦
    Real.log_le_log (hyd_pos b) (hyd_anti (show (⟨a.val, _⟩ : Fin d) ≤ ⟨b.val, _⟩ from hab))
  have huv : TNLean.VectorSubmajorized u v := by
    intro j hj
    rw [TNLean.decreasingSort_eq_self hu_anti, TNLean.decreasingSort_eq_self hv_anti,
      vectorPrefix_eq_sum_fin u hj, vectorPrefix_eq_sum_fin v hj]
    have hlogL : ∑ r : Fin j, u ⟨r.val, lt_of_lt_of_le r.isLt hj⟩ =
        Real.log (∏ r : Fin j, xd ⟨r.val, lt_of_lt_of_le r.isLt (le_trans hj (le_trans hm hk))⟩) :=
      (Real.log_prod fun r _ ↦ (hpos ⟨r.val, lt_of_lt_of_le r.isLt hj⟩).ne').symm
    have hlogR : ∑ r : Fin j, v ⟨r.val, lt_of_lt_of_le r.isLt hj⟩ =
        Real.log (∏ r : Fin j, yd ⟨r.val, lt_of_lt_of_le r.isLt (le_trans hj (le_trans hm hk))⟩) :=
      (Real.log_prod fun r _ ↦ (hyd_pos ⟨r.val, lt_of_lt_of_le r.isLt hj⟩).ne').symm
    rw [hlogL, hlogR]
    exact Real.log_le_log
      (Finset.prod_pos fun r _ ↦ hpos ⟨r.val, lt_of_lt_of_le r.isLt hj⟩)
      (hprod j (le_trans hj (le_trans hm hk)))
  obtain ⟨z, hz, hle⟩ := huv.exists_majorized_ge
  have hexp := TNLean.sum_le_of_le_of_vectorMajorized hz hle Real.exp_monotone convexOn_exp
  have hL : ∑ r : Fin m, Real.exp (u r) =
      ∑ r : Fin m, xd ⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt hm) hk⟩ :=
    Finset.sum_congr rfl fun r _ ↦ Real.exp_log (hpos r)
  have hR : ∑ r : Fin m, Real.exp (v r) =
      ∑ r : Fin m, yd ⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt hm) hk⟩ :=
    Finset.sum_congr rfl fun r _ ↦ Real.exp_log (hyd_pos r)
  rwa [hL, hR] at hexp

/-- Compound operator-norm dominance implies dominance in every unitarily invariant norm. -/
theorem IsUnitarilyInvariantNorm.le_of_l2_opNorm_compoundMatrix_le
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ k ≤ d, ‖compoundMatrix k B‖ ≤ ‖compoundMatrix k A‖) :
    N B ≤ N A := by
  rw [hN.apply_eq_diagonal_singularValues A, hN.apply_eq_diagonal_singularValues B]
  refine hN.diagonal_le_of_vectorSubmajorized (singularValues_nonneg B) ?_
  refine vectorSubmajorized_of_prod_decreasingSort_le
    (singularValues_nonneg B) (singularValues_nonneg A) fun k hk ↦ ?_
  simpa only [l2_opNorm_compoundMatrix B hk, l2_opNorm_compoundMatrix A hk] using h k hk

end Matrix
