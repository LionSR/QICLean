/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.Matrix
public import QICLean.Algebra.Kronecker.PiKronecker
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Norm.KroneckerNormExact
import QICLean.Analysis.Norm.KroneckerOperatorNorm

/-!
# The operator norm of a Kronecker product of a finite family

The Kronecker product `⊗ₖ K k` of a finite family of rectangular complex matrices has operator
norm equal to the product of the operator norms of its factors; in particular a Kronecker product
of contractions is a contraction.

## Main results

* `Matrix.piKronecker_eq_reindex_kronecker` — one factor split off along `Equiv.piSplitAt`.
* `Matrix.l2_opNorm_piKronecker`: exact norm formula.
* `Matrix.l2_opNorm_piKronecker_le`, `Matrix.l2_opNorm_piKronecker_le_one`: norm bounds.
-/

@[expose] public section

open scoped Kronecker Matrix.Norms.L2Operator

namespace Matrix

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {ι κ : ν → Type*}

/-- The Kronecker product of a family with one factor split off along `Equiv.piSplitAt`. -/
theorem piKronecker_eq_reindex_kronecker (K : (k : ν) → Matrix (ι k) (κ k) ℂ) (v : ν) :
    piKronecker K =
      reindex (Equiv.piSplitAt v ι).symm (Equiv.piSplitAt v κ).symm
        (K v ⊗ₖ piKronecker fun j : {j // j ≠ v} ↦ K j) := by
  ext x y
  simp only [piKronecker_apply, reindex_apply, submatrix_apply, Equiv.symm_symm,
    kroneckerMap_apply, Equiv.piSplitAt_apply]
  exact Fintype.prod_eq_mul_prod_subtype_ne _ v

/-- Norm multiplicativity for a dependent finite family of rectangular
matrices. The empty family gives the identity on the singleton product. -/
theorem l2_opNorm_piKronecker [∀ k, Fintype (ι k)] [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (K : (k : ν) → Matrix (ι k) (κ k) ℂ) : ‖piKronecker K‖ = ∏ k, ‖K k‖ := by
  classical
  induction h : Fintype.card ν generalizing ν with
  | zero =>
    have : IsEmpty ν := Fintype.card_eq_zero_iff.mp h
    have e : piKronecker K = reindex (Equiv.ofUnique Unit _) (Equiv.ofUnique Unit _)
        (1 : Matrix Unit Unit ℂ) := by
      ext x y
      simp
    rw [e, l2_opNorm_reindex_rect, CStarRing.norm_one, Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    obtain ⟨v⟩ : Nonempty ν := Fintype.card_pos_iff.mp (h ▸ Nat.succ_pos k)
    have hcard : Fintype.card {j // j ≠ v} = k := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, h, Nat.add_sub_cancel]
    rw [piKronecker_eq_reindex_kronecker K v, l2_opNorm_reindex_rect, l2_opNorm_kronecker,
      ih (fun j : {j // j ≠ v} ↦ K j) hcard, Fintype.prod_eq_mul_prod_subtype_ne _ v]

/-- The operator norm of a Kronecker product is bounded by the product of its factor norms. -/
theorem l2_opNorm_piKronecker_le [∀ k, Fintype (ι k)] [∀ k, Fintype (κ k)]
    [∀ k, DecidableEq (κ k)] (K : (k : ν) → Matrix (ι k) (κ k) ℂ) :
    ‖piKronecker K‖ ≤ ∏ k, ‖K k‖ :=
  (l2_opNorm_piKronecker K).le

/-- A Kronecker product of contractions is a contraction. -/
theorem l2_opNorm_piKronecker_le_one [∀ k, Fintype (ι k)] [∀ k, Fintype (κ k)]
    [∀ k, DecidableEq (κ k)] {K : (k : ν) → Matrix (ι k) (κ k) ℂ} (hK : ∀ k, ‖K k‖ ≤ 1) :
    ‖piKronecker K‖ ≤ 1 :=
  (l2_opNorm_piKronecker_le K).trans
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hK k)

end Matrix
