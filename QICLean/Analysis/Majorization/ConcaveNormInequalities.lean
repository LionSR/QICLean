/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import QICLean.Analysis.Majorization.KyFanDominance
public import QICLean.Init.Irreducible
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Cos
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Matrix.MatrixReindex
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Analysis.Majorization.DensityMatrixMajorization
import QICLean.Analysis.Majorization.LidskiiInequalities
import QICLean.Analysis.Majorization.MultiplicativeNormInequalities
import QICLean.Analysis.Majorization.PiecewiseLinearBounds

/-!
# Bourin--Uchiyama and Kosem inequalities for unitarily invariant norms

This module formalizes Wolf Theorem 8.2(4) (Equation (8.4)): for positive semidefinite
`A, B ∈ M_d(ℂ)` and any unitarily invariant norm `N` on `M_d(ℂ)`,

* **Concave inequality (Bourin--Uchiyama):** for every nonnegative concave function `f` on `[0, ∞)`,
  `N (cfc f (A + B)) ≤ N (cfc f A + cfc f B)`.
* **Convex inequality (Kosem):** for every nonnegative convex function `f` on `[0, ∞)` with
  `f 0 = 0`, `N (cfc f A + cfc f B) ≤ N (cfc f (A + B))`.

The proof is entirely finite and elementary:
1. Block pinching on `M_{2d}(ℂ)` yields the Rotfel'd/Kosem trace inequality
   `Re tr(h(A)) + Re tr(h(B)) ≤ Re tr(h(A + B))` for every globally convex `h` with `h 0 = 0`.
2. Applying this to hinge functions `h_t(x) = max (x - t) 0` (`t ≥ 0`) together with a
   two-piece linear upper bound at `s = λ_k↓(A + B)` gives the Ky Fan dominance
   `∑_{i < k} λ_i↓(h_t(A) + h_t(B)) ≤ ∑_{i < k} h_t(λ_i↓(A + B))`.
3. On the finite set `S = spec(A) ∪ spec(B) ∪ spec(A + B)`, `PiecewiseLinearBounds` writes every
   nonnegative convex `f` with `f 0 = 0` as a nonnegative linear combination of hinges `h_t`,
   giving Kosem's inequality by Ky Fan subadditivity; every nonnegative concave `f` is `f(0)` plus
   a nonnegative linear combination of caps `min(x, t) = x - h_t(x)`, and testing against the
   fixed top-`k` spectral projection `P` of `A + B` gives Bourin--Uchiyama by linearity.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 8.1, local source
  `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, Theorem "Unitarily invariant norms",
  item 4 (Equation (8.4)), lines 127--132.
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace Matrix

variable {d : ℕ}

/-! ### Block pinching and Rotfel'd/Kosem trace inequality -/

private def blk (P Q R S : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d + d)) (Fin (d + d)) ℂ :=
  (Matrix.fromBlocks P Q R S).reindex finSumFinEquiv finSumFinEquiv

private lemma blk_mul (P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ S₂ : Matrix (Fin d) (Fin d) ℂ) :
    blk P₁ Q₁ R₁ S₁ * blk P₂ Q₂ R₂ S₂ =
      blk (P₁ * P₂ + Q₁ * R₂) (P₁ * Q₂ + Q₁ * S₂)
        (R₁ * P₂ + S₁ * R₂) (R₁ * Q₂ + S₁ * S₂) := by
  simp only [blk, ← Matrix.reindex_mul, Matrix.fromBlocks_multiply]

private lemma blk_conjTranspose (P Q R S : Matrix (Fin d) (Fin d) ℂ) :
    (blk P Q R S)ᴴ = blk Pᴴ Rᴴ Qᴴ Sᴴ := by
  ext i j
  simp only [blk, Matrix.reindex_apply, conjTranspose_apply, Matrix.submatrix_apply]
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
    simp [Matrix.fromBlocks]

private lemma blk_one : blk (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 1 = 1 := by
  ext i j
  simp only [blk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_one,
    Matrix.one_apply, finSumFinEquiv.symm.injective.eq_iff]

private lemma blk_add (P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ S₂ : Matrix (Fin d) (Fin d) ℂ) :
    blk P₁ Q₁ R₁ S₁ + blk P₂ Q₂ R₂ S₂ =
      blk (P₁ + P₂) (Q₁ + Q₂) (R₁ + R₂) (S₁ + S₂) := by
  ext i j
  simp only [blk, Matrix.reindex_apply, Matrix.add_apply, Matrix.submatrix_apply]
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
    simp [Matrix.fromBlocks]

private lemma blk_smul (c : ℂ) (P Q R S : Matrix (Fin d) (Fin d) ℂ) :
    c • blk P Q R S = blk (c • P) (c • Q) (c • R) (c • S) := by
  ext i j
  simp only [blk, Matrix.reindex_apply, Matrix.smul_apply, Matrix.submatrix_apply]
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
    simp [Matrix.fromBlocks]

private lemma blk_trace (P Q R S : Matrix (Fin d) (Fin d) ℂ) :
    (blk P Q R S).trace = P.trace + S.trace := by
  rw [blk, Matrix.trace_reindex]
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma blk_diag_isHermitian {P S : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.IsHermitian) (hS : S.IsHermitian) : (blk P 0 0 S).IsHermitian := by
  rw [IsHermitian, blk_conjTranspose, hP.eq, hS.eq, conjTranspose_zero]

private lemma cfc_blk_diag {P S : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.IsHermitian) (hS : S.IsHermitian) (h : ℝ → ℝ) :
    cfc h (blk P 0 0 S) = blk (cfc h P) 0 0 (cfc h S) := by
  let U₁ : Matrix (Fin d) (Fin d) ℂ := hP.eigenvectorUnitary
  let U₂ : Matrix (Fin d) (Fin d) ℂ := hS.eigenvectorUnitary
  have hU₁' : U₁ᴴ * U₁ = 1 := by
    simpa [U₁, star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hP.eigenvectorUnitary.prop
  have hU₂' : U₂ᴴ * U₂ = 1 := by
    simpa [U₂, star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hS.eigenvectorUnitary.prop
  let U : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := blk U₁ 0 0 U₂
  have hUmem : U ∈ unitaryGroup (Fin (d + d)) ℂ := by
    rw [mem_unitaryGroup_iff']
    simp only [U, star_eq_conjTranspose, blk_conjTranspose, conjTranspose_zero, blk_mul,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hU₁', hU₂', blk_one]
  let Uc : unitary (Matrix (Fin (d + d)) (Fin (d + d)) ℂ) := ⟨U, hUmem⟩
  let lam : Fin (d + d) → ℝ := fun i ↦
    Sum.elim hP.eigenvalues hS.eigenvalues (finSumFinEquiv.symm i)
  have hdiag_gen (g : ℝ → ℝ) :
      blk (diagonal (fun i ↦ (g (hP.eigenvalues i) : ℂ))) 0 0
        (diagonal (fun i ↦ (g (hS.eigenvalues i) : ℂ))) =
        diagonal (fun i ↦ (g (lam i) : ℂ)) := by
    ext i j
    simp only [blk, Matrix.reindex_apply, Matrix.submatrix_apply, diagonal_apply, lam]
    cases hi : finSumFinEquiv.symm i with
    | inl a =>
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        have hij : (i = j) ↔ (a = b) := by
          constructor
          · intro h'; subst h'; rw [hi] at hj; exact Sum.inl.inj hj
          · intro h'; subst h'; exact finSumFinEquiv.symm.injective (hi.trans hj.symm)
        simp only [Matrix.fromBlocks_apply₁₁, diagonal_apply, Sum.elim_inl, hij]
      | inr b =>
        have hne : i ≠ j := fun h' ↦ by subst h'; rw [hi] at hj; cases hj
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hne, ↓reduceIte]
    | inr a =>
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        have hne : i ≠ j := fun h' ↦ by subst h'; rw [hi] at hj; cases hj
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hne, ↓reduceIte]
      | inr b =>
        have hij : (i = j) ↔ (a = b) := by
          constructor
          · intro h'; subst h'; rw [hi] at hj; exact Sum.inr.inj hj
          · intro h'; subst h'; exact finSumFinEquiv.symm.injective (hi.trans hj.symm)
        simp only [Matrix.fromBlocks_apply₂₂, diagonal_apply, Sum.elim_inr, hij]
  have hdiag_eq : blk (diagonal (fun i ↦ (hP.eigenvalues i : ℂ))) 0 0
      (diagonal (fun i ↦ (hS.eigenvalues i : ℂ))) = diagonal (fun i ↦ (lam i : ℂ)) :=
    hdiag_gen id
  have hdiag_h : blk (diagonal (fun i ↦ (h (hP.eigenvalues i) : ℂ))) 0 0
      (diagonal (fun i ↦ (h (hS.eigenvalues i) : ℂ))) =
      diagonal (fun i ↦ (h (lam i) : ℂ)) :=
    hdiag_gen h
  have hblk_spec : blk P 0 0 S = (Uc : Matrix _ _ ℂ) * diagonal (fun i ↦ (lam i : ℂ)) *
      star (Uc : Matrix _ _ ℂ) := by
    have hPs : P = U₁ * diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) * U₁ᴴ := by
      simpa [U₁, star_eq_conjTranspose] using hP.spectral_form
    have hSs : S = U₂ * diagonal (fun i ↦ (hS.eigenvalues i : ℂ)) * U₂ᴴ := by
      simpa [U₂, star_eq_conjTranspose] using hS.spectral_form
    rw [← hdiag_eq]
    simp only [Uc, U, star_eq_conjTranspose, blk_conjTranspose, conjTranspose_zero, blk_mul,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    exact congrArg₂ (fun x y ↦ blk x 0 0 y) hPs hSs
  have hDh : (diagonal (fun i ↦ (lam i : ℂ))).IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [conjTranspose_apply]
    · simp [conjTranspose_apply, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
  rw [hblk_spec, cfc_conj_unitary hDh h Uc,
    cfc_diagonal lam h ((Set.finite_range lam).continuousOn _), ← hdiag_h]
  have hPh : cfc h P = U₁ * diagonal (fun i ↦ (h (hP.eigenvalues i) : ℂ)) * U₁ᴴ := by
    rw [hP.cfc_eq, hP.cfc_form, star_eq_conjTranspose]
  have hSh : cfc h S = U₂ * diagonal (fun i ↦ (h (hS.eigenvalues i) : ℂ)) * U₂ᴴ := by
    rw [hS.cfc_eq, hS.cfc_form, star_eq_conjTranspose]
  simp only [Uc, U, star_eq_conjTranspose, blk_conjTranspose, conjTranspose_zero, blk_mul,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hPh, hSh]

/-- **Rotfel'd/Kosem trace inequality:** for positive semidefinite `A, B` and globally convex
`h : ℝ → ℝ` with `h 0 = 0`, `Re tr(h(A)) + Re tr(h(B)) ≤ Re tr(h(A + B))`. -/
theorem PosSemidef.trace_cfc_add_le_of_convexOn {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {h : ℝ → ℝ}
    (hh : ConvexOn ℝ Set.univ h) (hh0 : h 0 = 0) :
    (cfc h A).trace.re + (cfc h B).trace.re ≤ (cfc h (A + B)).trace.re := by
  let X : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := blk (CFC.sqrt A) 0 (CFC.sqrt B) 0
  let Z : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := X * Xᴴ
  let W : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := Xᴴ * X
  let D : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := blk A 0 0 B
  have hsA : (CFC.sqrt A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsB : (CFC.sqrt B).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hZ_eq : Z = blk A (CFC.sqrt A * CFC.sqrt B) (CFC.sqrt B * CFC.sqrt A) B := by
    simp only [Z, X, blk_conjTranspose, conjTranspose_zero, blk_mul, Matrix.mul_zero, add_zero,
      hsA.isHermitian.eq, hsB.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  have hW_eq : W = blk (A + B) 0 0 0 := by
    simp only [W, X, blk_conjTranspose, conjTranspose_zero, blk_mul, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, hsA.isHermitian.eq, hsB.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  have hZ : Z.IsHermitian := by
    simpa [Z, conjTranspose_conjTranspose] using (posSemidef_conjTranspose_mul_self Xᴴ).isHermitian
  have hW : W.IsHermitian := (posSemidef_conjTranspose_mul_self X).isHermitian
  have hD : D.IsHermitian := blk_diag_isHermitian hA.isHermitian hB.isHermitian
  -- Express `D` as the uniform mixture of `Z` and `J Z Jᴴ` for the block-sign unitary `J`.
  let J : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := blk 1 0 0 (-1)
  have hJ : J ∈ unitaryGroup (Fin (d + d)) ℂ := by
    rw [mem_unitaryGroup_iff']
    simp only [J, star_eq_conjTranspose, blk_conjTranspose, conjTranspose_zero, conjTranspose_one,
      conjTranspose_neg, blk_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, blk_one]
  have hJ_conj : J * Z * star J =
      blk A (-(CFC.sqrt A * CFC.sqrt B)) (-(CFC.sqrt B * CFC.sqrt A)) B := by
    rw [hZ_eq]
    simp only [J, star_eq_conjTranspose, blk_conjTranspose, conjTranspose_zero, conjTranspose_one,
      conjTranspose_neg, blk_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hmix : TNLean.IsRandomUnitaryImage Z D := by
    refine ⟨2, fun _ ↦ (1 / 2 : ℝ), ![⟨1, one_mem _⟩, ⟨J, hJ⟩],
      fun _ ↦ by positivity, by simp, ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
      Matrix.one_mul, Matrix.mul_one]
    rw [hJ_conj, hZ_eq, blk_smul, blk_smul, blk_add]
    change blk A 0 0 B = _
    congr 1
    · ext i j; simp; ring
    · ext i j; simp
    · ext i j; simp
    · ext i j; simp; ring
  have hDZ : (cfc h D).trace.re ≤ (cfc h Z).trace.re :=
    (hZ.majorizes_iff_trace_convex hD).mp (hZ.majorizes_of_randomUnitaryImage hD hmix) h hh
  have hZW : (cfc h Z).trace.re = (cfc h W).trace.re := by
    have hsort := hZ.decreasingSort_eigenvalues_eq_of_charpoly hW (Matrix.charpoly_mul_comm X Xᴴ)
    rw [hZ.re_trace_cfc, hW.re_trace_cfc]
    calc ∑ i, h (hZ.eigenvalues i)
        = ∑ i, h (TNLean.decreasingSort hZ.eigenvalues i) :=
          (Equiv.sum_comp (TNLean.decreasingPerm hZ.eigenvalues) fun i ↦ h (hZ.eigenvalues i)).symm
      _ = ∑ i, h (TNLean.decreasingSort hW.eigenvalues i) := by rw [hsort]
      _ = ∑ i, h (hW.eigenvalues i) :=
          Equiv.sum_comp (TNLean.decreasingPerm hW.eigenvalues) fun i ↦ h (hW.eigenvalues i)
  have hD_tr : (cfc h D).trace.re = (cfc h A).trace.re + (cfc h B).trace.re := by
    simp only [D, cfc_blk_diag hA.isHermitian hB.isHermitian h, blk_trace, Complex.add_re]
  have hW_tr : (cfc h W).trace.re = (cfc h (A + B)).trace.re := by
    have h0h : (0 : Matrix (Fin d) (Fin d) ℂ).IsHermitian := isHermitian_zero
    have hcfc0 : cfc h (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
      rw [← map_zero (algebraMap ℝ _), cfc_algebraMap, hh0, map_zero]
    rw [hW_eq, cfc_blk_diag (hA.add hB).isHermitian h0h h, hcfc0, blk_trace, Matrix.trace_zero,
      add_zero]
  linarith

/-! ### Kosem's hinge inequality -/

/-- **Kosem's hinge inequality:** for `A, B ≥ 0`, `t ≥ 0`, `k ≤ d`, and `h_t(x) = max (x - t) 0`,
`∑_{i < k} λ_i↓(h_t(A) + h_t(B)) ≤ ∑_{i < k} h_t(λ_i↓(A + B))`. -/
theorem PosSemidef.vectorPrefix_cfc_hinge_add_le {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ d) :
    TNLean.vectorPrefix
        (TNLean.decreasingSort
          ((IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t) 0) (a := A)).isHermitian.add
            (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t) 0)
              (a := B)).isHermitian).eigenvalues)
        k ≤
      TNLean.vectorPrefix
        (TNLean.decreasingSort
          (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t) 0)
            (a := A + B)).isHermitian.eigenvalues)
        k := by
  let htFn (u : ℝ) : ℝ → ℝ := fun x ↦ max (x - u) 0
  have hht_mono (u : ℝ) : Monotone (htFn u) := fun a b hab ↦
    max_le_max_right 0 (sub_le_sub_right hab u)
  have hht_conv (u : ℝ) : ConvexOn ℝ Set.univ (htFn u) := by
    have h1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x - u) :=
      (convexOn_id convex_univ).sub (concaveOn_const u convex_univ)
    exact h1.sup (convexOn_const 0 convex_univ)
  have hht_zero {u : ℝ} (hu : 0 ≤ u) : htFn u 0 = 0 := by
    simp [htFn, max_eq_right (by linarith : (0 : ℝ) - u ≤ 0)]
  have hht_psd (u : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) : (cfc (htFn u) M).PosSemidef :=
    nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right _ _)
  have htr_sum (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.IsHermitian) :
      ∑ j : Fin d, TNLean.decreasingSort hM.eigenvalues j = M.trace.re := by
    have h1 := congrArg Complex.re hM.trace_eq_sum_eigenvalues
    simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at h1
    rw [h1]
    exact Equiv.sum_comp (TNLean.decreasingPerm hM.eigenvalues) hM.eigenvalues
  have htail_case : ∀ u : ℝ, 0 ≤ u →
      (∀ i : Fin d, k ≤ i.val →
        TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues i ≤ u) →
      TNLean.vectorPrefix
          (TNLean.decreasingSort
            ((IsSelfAdjoint.cfc (f := htFn u) (a := A)).isHermitian.add
              (IsSelfAdjoint.cfc (f := htFn u) (a := B)).isHermitian).eigenvalues) k ≤
        TNLean.vectorPrefix
          (TNLean.decreasingSort
            (IsSelfAdjoint.cfc (f := htFn u) (a := A + B)).isHermitian.eigenvalues) k := by
    intro u hu hle_u
    have hLHS_le_tr :
        TNLean.vectorPrefix
            (TNLean.decreasingSort
              ((IsSelfAdjoint.cfc (f := htFn u) (a := A)).isHermitian.add
                (IsSelfAdjoint.cfc (f := htFn u) (a := B)).isHermitian).eigenvalues) k ≤
          (cfc (htFn u) A).trace.re + (cfc (htFn u) B).trace.re := by
      have hpsd : (cfc (htFn u) A + cfc (htFn u) B).PosSemidef :=
        (hht_psd u A).add (hht_psd u B)
      calc TNLean.vectorPrefix
              (TNLean.decreasingSort
                ((IsSelfAdjoint.cfc (f := htFn u) (a := A)).isHermitian.add
                  (IsSelfAdjoint.cfc (f := htFn u) (a := B)).isHermitian).eigenvalues) k
          ≤ ∑ i : Fin d,
              TNLean.decreasingSort
                ((IsSelfAdjoint.cfc (f := htFn u) (a := A)).isHermitian.add
                  (IsSelfAdjoint.cfc (f := htFn u) (a := B)).isHermitian).eigenvalues i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun i _ _ ↦ hpsd.eigenvalues_nonneg _
        _ = (cfc (htFn u) A + cfc (htFn u) B).trace.re := htr_sum _ _
        _ = (cfc (htFn u) A).trace.re + (cfc (htFn u) B).trace.re := by
            rw [Matrix.trace_add, Complex.add_re]
    have htr_le : (cfc (htFn u) A).trace.re + (cfc (htFn u) B).trace.re ≤
        (cfc (htFn u) (A + B)).trace.re :=
      hA.trace_cfc_add_le_of_convexOn hB (hht_conv u) (hht_zero hu)
    have hRHS_eq_tr : (cfc (htFn u) (A + B)).trace.re =
        TNLean.vectorPrefix
          (TNLean.decreasingSort
            (IsSelfAdjoint.cfc (f := htFn u) (a := A + B)).isHermitian.eigenvalues) k := by
      rw [← htr_sum _ (IsSelfAdjoint.cfc (f := htFn u) (a := A + B)).isHermitian]
      simp only [TNLean.vectorPrefix]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      rw [(hA.add hB).isHermitian.decreasingSort_eigenvalues_cfc_monotone (htFn u) (hht_mono u) i]
      exact max_eq_right (sub_nonpos.mpr (hle_u i hi))
    linarith
  by_cases hkd : k = d
  · subst hkd
    exact htail_case t ht fun i hi ↦ absurd hi (not_le.mpr i.isLt)
  · have hk_lt : k < d := lt_of_le_of_ne hk hkd
    set s : ℝ := TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues ⟨k, hk_lt⟩
    have hs_nn : 0 ≤ s := (hA.add hB).eigenvalues_nonneg _
    by_cases hst : s ≤ t
    · exact htail_case t ht fun i hi ↦
        (TNLean.antitone_decreasingSort (hA.add hB).isHermitian.eigenvalues
          (show (⟨k, hk_lt⟩ : Fin d) ≤ i from hi)).trans hst
    · have hts : t < s := not_le.mp hst
      have hs_pos : 0 < s := lt_of_le_of_lt ht hts
      set α : ℝ := (s - t) / s
      set β : ℝ := t / s
      have hα_nn : 0 ≤ α := div_nonneg (sub_nonneg.mpr hts.le) hs_pos.le
      have hβ_nn : 0 ≤ β := div_nonneg ht hs_pos.le
      have hscalar : ∀ x : ℝ, 0 ≤ x → htFn t x ≤ α * x + β * htFn s x := by
        intro x hx
        simp only [htFn, α, β]
        by_cases hxt : x ≤ t
        · rw [max_eq_right (sub_nonpos.mpr hxt)]
          exact add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hts.le) hs_pos.le) hx)
            (mul_nonneg (div_nonneg ht hs_pos.le) (le_max_right _ _))
        · by_cases hxs : x ≤ s
          · rw [max_eq_left (by linarith), max_eq_right (sub_nonpos.mpr hxs), mul_zero, add_zero]
            have h1 : (x - t) * s ≤ (s - t) * x := by nlinarith
            have h2 : x - t ≤ (s - t) * x / s := (le_div_iff₀ hs_pos).mpr h1
            simpa [mul_div_right_comm] using h2
          · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
            have : (s - t) / s * x + t / s * (x - s) = x - t := by field_simp; ring
            linarith
      have hmat_le (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) :
          cfc (htFn t) M ≤ α • M + β • cfc (htFn s) M := by
        have hrhs : α • M + β • cfc (htFn s) M = cfc (fun x : ℝ ↦ α * x + β * htFn s x) M := by
          rw [cfc_add M (fun x : ℝ ↦ α * x) (fun x : ℝ ↦ β * htFn s x)
              (M.finite_real_spectrum.continuousOn _) (M.finite_real_spectrum.continuousOn _),
            cfc_const_mul_id α M hM.isHermitian.isSelfAdjoint,
            cfc_const_mul β (htFn s) M (M.finite_real_spectrum.continuousOn _)]
        rw [hrhs]
        exact cfc_mono (hf := M.finite_real_spectrum.continuousOn _)
          (hg := M.finite_real_spectrum.continuousOn _)
          fun x hx ↦ hscalar x (spectrum_nonneg_of_nonneg hM.nonneg hx)
      have hsum_le : cfc (htFn t) A + cfc (htFn t) B ≤
          α • (A + B) + β • (cfc (htFn s) A + cfc (htFn s) B) := by
        calc cfc (htFn t) A + cfc (htFn t) B
            ≤ (α • A + β • cfc (htFn s) A) + (α • B + β • cfc (htFn s) B) :=
              add_le_add (hmat_le A hA) (hmat_le B hB)
          _ = α • (A + B) + β • (cfc (htFn s) A + cfc (htFn s) B) := by
              rw [smul_add, smul_add]; abel
      have hHsA := (IsSelfAdjoint.cfc (f := htFn s) (a := A)).isHermitian
      have hHsB := (IsSelfAdjoint.cfc (f := htFn s) (a := B)).isHermitian
      have hHtA := (IsSelfAdjoint.cfc (f := htFn t) (a := A)).isHermitian
      have hHtB := (IsSelfAdjoint.cfc (f := htFn t) (a := B)).isHermitian
      have h1 : TNLean.vectorPrefix (TNLean.decreasingSort (hHtA.add hHtB).eigenvalues) k ≤
          TNLean.vectorPrefix
            (TNLean.decreasingSort
              (((hA.add hB).isHermitian.smul (IsSelfAdjoint.all α)).add
                ((hHsA.add hHsB).smul (IsSelfAdjoint.all β))).eigenvalues) k := by
        simp only [TNLean.vectorPrefix]
        exact Finset.sum_le_sum fun i _ ↦ IsHermitian.decreasingSort_eigenvalues_mono _ _ hsum_le i
      have h2 :=
        ((hA.add hB).isHermitian.smul
          (IsSelfAdjoint.all α)).vectorPrefix_decreasingSort_eigenvalues_add_le
          ((hHsA.add hHsB).smul (IsSelfAdjoint.all β)) hk
      have hsmul1 : TNLean.vectorPrefix
          (TNLean.decreasingSort
            ((hA.add hB).isHermitian.smul (IsSelfAdjoint.all α)).eigenvalues) k =
          α * TNLean.vectorPrefix
            (TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues) k := by
        simp only [TNLean.vectorPrefix, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦
          (hA.add hB).isHermitian.decreasingSort_eigenvalues_smul hα_nn i
      have hsmul2 : TNLean.vectorPrefix
          (TNLean.decreasingSort ((hHsA.add hHsB).smul (IsSelfAdjoint.all β)).eigenvalues) k =
          β * TNLean.vectorPrefix (TNLean.decreasingSort (hHsA.add hHsB).eigenvalues) k := by
        simp only [TNLean.vectorPrefix, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦
          (hHsA.add hHsB).decreasingSort_eigenvalues_smul hβ_nn i
      have htail_s := htail_case s hs_nn fun i hi ↦
        TNLean.antitone_decreasingSort (hA.add hB).isHermitian.eigenvalues
          (show (⟨k, hk_lt⟩ : Fin d) ≤ i from hi)
      have hcombine :
          α * TNLean.vectorPrefix (TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues) k +
            β * TNLean.vectorPrefix
              (TNLean.decreasingSort
                (IsSelfAdjoint.cfc (f := htFn s) (a := A + B)).isHermitian.eigenvalues) k =
          TNLean.vectorPrefix
            (TNLean.decreasingSort
              (IsSelfAdjoint.cfc (f := htFn t) (a := A + B)).isHermitian.eigenvalues) k := by
        simp only [TNLean.vectorPrefix, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [(hA.add hB).isHermitian.decreasingSort_eigenvalues_cfc_monotone (htFn s) (hht_mono s) i,
          (hA.add hB).isHermitian.decreasingSort_eigenvalues_cfc_monotone (htFn t) (hht_mono t) i]
        have hge : s ≤ TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues i :=
          TNLean.antitone_decreasingSort (hA.add hB).isHermitian.eigenvalues
            (show i ≤ ⟨k, hk_lt⟩ from hi.le)
        simp only [htFn, α, β, max_eq_left (sub_nonneg.mpr hge),
          max_eq_left (sub_nonneg.mpr (hts.le.trans hge))]
        field_simp; ring
      calc TNLean.vectorPrefix (TNLean.decreasingSort (hHtA.add hHtB).eigenvalues) k
          ≤ α * TNLean.vectorPrefix (TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues) k +
              β * TNLean.vectorPrefix (TNLean.decreasingSort (hHsA.add hHsB).eigenvalues) k := by
            rw [← hsmul1, ← hsmul2]; exact h1.trans h2
        _ ≤ α * TNLean.vectorPrefix (TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues) k +
              β * TNLean.vectorPrefix
                (TNLean.decreasingSort
                  (IsSelfAdjoint.cfc (f := htFn s) (a := A + B)).isHermitian.eigenvalues) k :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left htail_s hβ_nn)
        _ = TNLean.vectorPrefix
              (TNLean.decreasingSort
                (IsSelfAdjoint.cfc (f := htFn t) (a := A + B)).isHermitian.eigenvalues) k :=
            hcombine

/-! ### Wolf Theorem 8.2(4): Kosem and Bourin--Uchiyama inequalities -/

private lemma isHermitian_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cfc_eq_sum_smul {M : Matrix (Fin d) (Fin d) ℂ}
    {m : ℕ} (c : Fin m → ℝ) (g : Fin m → ℝ → ℝ) (f : ℝ → ℝ)
    (hfg : ∀ x ∈ spectrum ℝ M, f x = ∑ r : Fin m, c r * g r x) :
    cfc f M = ∑ r : Fin m, c r • cfc (g r) M := by
  have h1 : cfc f M = cfc (fun x ↦ ∑ r : Fin m, c r * g r x) M := cfc_congr hfg
  rw [h1]
  have hsum : ∀ s : Finset (Fin m),
      cfc (fun x ↦ ∑ r ∈ s, c r * g r x) M = ∑ r ∈ s, c r • cfc (g r) M := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact cfc_zero ℝ M
    | @insert a t hat ih =>
      simp only [Finset.sum_insert hat]
      rw [cfc_add M (fun x ↦ c a * g a x) (fun x ↦ ∑ r ∈ t, c r * g r x)
          (M.finite_real_spectrum.continuousOn _) (M.finite_real_spectrum.continuousOn _),
        cfc_const_mul (c a) (g a) M (M.finite_real_spectrum.continuousOn _), ih]
  exact hsum Finset.univ

private lemma vectorPrefix_sum_smul_le {m : ℕ} (c : Fin m → ℝ) (hc : ∀ r, 0 ≤ c r)
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ r, (X r).IsHermitian)
    {k : ℕ} (hk : k ≤ d) :
    TNLean.vectorPrefix
        (TNLean.decreasingSort
          (isHermitian_sum Finset.univ (fun r ↦ c r • X r) fun r _ ↦
            (hX r).smul (IsSelfAdjoint.all (c r))).eigenvalues) k ≤
      ∑ r : Fin m, c r * TNLean.vectorPrefix (TNLean.decreasingSort (hX r).eigenvalues) k := by
  obtain ⟨P, hP0, hP1, _, hPtr, hPeq⟩ :=
    (isHermitian_sum Finset.univ (fun r ↦ c r • X r) fun r _ ↦
      (hX r).smul (IsSelfAdjoint.all (c r))).exists_proj_re_trace_mul_eq_vectorPrefix hk
  rw [← hPeq, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left ((hX r).re_trace_proj_mul_le_vectorPrefix hP0 hP1 hk hPtr) (hc r)

/-- **Wolf Theorem 8.2(4), convex half (Kosem's inequality, Equation (8.4)):**
for every nonnegative convex function `f` on `[0, ∞)` with `f 0 = 0`, positive semidefinite
`A, B ∈ M_d(ℂ)`, and unitarily invariant norm `N`,
`N (cfc f A + cfc f B) ≤ N (cfc f (A + B))`. -/
theorem IsUnitarilyInvariantNorm.cfc_add_cfc_le_cfc_add_of_convexOn
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Ici 0) f)
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf0 : f 0 = 0) :
    N (cfc f A + cfc f B) ≤ N (cfc f (A + B)) := by
  let S : Finset ℝ :=
    Finset.univ.image hA.isHermitian.eigenvalues ∪
      Finset.univ.image hB.isHermitian.eigenvalues ∪
      Finset.univ.image (hA.add hB).isHermitian.eigenvalues
  have hS_nn : ∀ x ∈ S, 0 ≤ x := by
    intro x hx
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hA.eigenvalues_nonneg i
    · exact hB.eigenvalues_nonneg i
    · exact (hA.add hB).eigenvalues_nonneg i
  obtain ⟨m, c, t, hc, ht, hf_rep⟩ := hf_conv.exists_hinge_representation hf_nn hf0 S hS_nn
  have hspec_mem (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.IsHermitian)
      (hsub : ∀ i, hM.eigenvalues i ∈ S) : ∀ x ∈ spectrum ℝ M, x ∈ S := by
    intro x hx
    rw [hM.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hsub i
  have hspecA : ∀ x ∈ spectrum ℝ A, x ∈ S := hspec_mem A hA.isHermitian fun i ↦ by simp [S]
  have hspecB : ∀ x ∈ spectrum ℝ B, x ∈ S := hspec_mem B hB.isHermitian fun i ↦ by simp [S]
  have hfA_eq : cfc f A = ∑ r : Fin m, c r • cfc (fun x : ℝ ↦ max (x - t r) 0) A :=
    cfc_eq_sum_smul c (fun r x ↦ max (x - t r) 0) f fun x hx ↦ hf_rep x (hspecA x hx)
  have hfB_eq : cfc f B = ∑ r : Fin m, c r • cfc (fun x : ℝ ↦ max (x - t r) 0) B :=
    cfc_eq_sum_smul c (fun r x ↦ max (x - t r) 0) f fun x hx ↦ hf_rep x (hspecB x hx)
  have hfA_psd : (cfc f A).PosSemidef :=
    nonneg_iff_posSemidef.mp
      (cfc_nonneg fun x hx ↦ hf_nn x (spectrum_nonneg_of_nonneg hA.nonneg hx))
  have hfB_psd : (cfc f B).PosSemidef :=
    nonneg_iff_posSemidef.mp
      (cfc_nonneg fun x hx ↦ hf_nn x (spectrum_nonneg_of_nonneg hB.nonneg hx))
  have hfAB_psd : (cfc f (A + B)).PosSemidef :=
    nonneg_iff_posSemidef.mp
      (cfc_nonneg fun x hx ↦ hf_nn x (spectrum_nonneg_of_nonneg (hA.add hB).nonneg hx))
  refine hN.le_of_kyFanNorm_le fun k _ hk ↦ ?_
  rw [kyFanNorm, kyFanNorm, (hfA_psd.add hfB_psd).decreasingSort_singularValues_eq_eigenvalues,
    hfAB_psd.decreasingSort_singularValues_eq_eigenvalues]
  have hsum_eq : cfc f A + cfc f B =
      ∑ r : Fin m, c r • (cfc (fun x : ℝ ↦ max (x - t r) 0) A +
        cfc (fun x : ℝ ↦ max (x - t r) 0) B) := by
    rw [hfA_eq, hfB_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ (smul_add _ _ _).symm
  let X (r : Fin m) : Matrix (Fin d) (Fin d) ℂ :=
    cfc (fun x : ℝ ↦ max (x - t r) 0) A + cfc (fun x : ℝ ↦ max (x - t r) 0) B
  have hX (r : Fin m) : (X r).IsHermitian :=
    (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t r) 0) (a := A)).isHermitian.add
      (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t r) 0) (a := B)).isHermitian
  have hLHS_eq : TNLean.vectorPrefix
        (TNLean.decreasingSort (hfA_psd.add hfB_psd).isHermitian.eigenvalues) k =
      TNLean.vectorPrefix
        (TNLean.decreasingSort
          (isHermitian_sum Finset.univ (fun r ↦ c r • X r) fun r _ ↦
            (hX r).smul (IsSelfAdjoint.all (c r))).eigenvalues) k := by
    congr 3
  rw [hLHS_eq]
  have hf_ext_mono : Monotone (fun x : ℝ ↦ f (max x 0)) := fun a b hab ↦
    hf_conv.monotoneOn_of_nonneg_zero hf_nn hf0 (le_max_right a 0) (le_max_right b 0)
      (max_le_max_right 0 hab)
  have hfAB_eig (i : Fin d) :
      TNLean.decreasingSort hfAB_psd.isHermitian.eigenvalues i =
        f (TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues i) := by
    have hcfc_eq : cfc f (A + B) = cfc (fun x : ℝ ↦ f (max x 0)) (A + B) :=
      cfc_congr fun x hx ↦ by rw [max_eq_left (spectrum_nonneg_of_nonneg (hA.add hB).nonneg hx)]
    have h1 := (hA.add hB).isHermitian.decreasingSort_eigenvalues_cfc_monotone
      (fun x : ℝ ↦ f (max x 0)) hf_ext_mono i
    have h2 : TNLean.decreasingSort hfAB_psd.isHermitian.eigenvalues i =
        TNLean.decreasingSort
          (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ f (max x 0))
            (a := A + B)).isHermitian.eigenvalues i := by
      congr 2
    rw [h2, h1]
    exact congrArg f (max_eq_left ((hA.add hB).eigenvalues_nonneg _))
  calc TNLean.vectorPrefix
          (TNLean.decreasingSort
            (isHermitian_sum Finset.univ (fun r ↦ c r • X r) fun r _ ↦
              (hX r).smul (IsSelfAdjoint.all (c r))).eigenvalues) k
      ≤ ∑ r : Fin m, c r * TNLean.vectorPrefix (TNLean.decreasingSort (hX r).eigenvalues) k :=
        vectorPrefix_sum_smul_le c hc X hX hk
    _ ≤ ∑ r : Fin m, c r * TNLean.vectorPrefix
          (TNLean.decreasingSort
            (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t r) 0)
              (a := A + B)).isHermitian.eigenvalues) k :=
        Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (hA.vectorPrefix_cfc_hinge_add_le hB (ht r) hk) (hc r)
    _ = TNLean.vectorPrefix (TNLean.decreasingSort hfAB_psd.isHermitian.eigenvalues) k := by
        simp only [TNLean.vectorPrefix, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hfAB_eig i]
        have himem : TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues i ∈ S := by
          simp [TNLean.decreasingSort, S]
        rw [hf_rep _ himem]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hmono : Monotone (fun x : ℝ ↦ max (x - t r) 0) := fun a b hab ↦
          max_le_max_right 0 (sub_le_sub_right hab (t r))
        rw [(hA.add hB).isHermitian.decreasingSort_eigenvalues_cfc_monotone
          (fun x : ℝ ↦ max (x - t r) 0) hmono i]

/-- **Wolf Theorem 8.2(4), concave half (Bourin--Uchiyama inequality, Equation (8.4)):**
for every nonnegative concave function `f` on `[0, ∞)`, positive semidefinite `A, B ∈ M_d(ℂ)`,
and unitarily invariant norm `N`, `N (cfc f (A + B)) ≤ N (cfc f A + cfc f B)`. -/
theorem IsUnitarilyInvariantNorm.cfc_add_le_cfc_add_cfc_of_concaveOn
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) :
    N (cfc f (A + B)) ≤ N (cfc f A + cfc f B) := by
  let S : Finset ℝ :=
    Finset.univ.image hA.isHermitian.eigenvalues ∪
      Finset.univ.image hB.isHermitian.eigenvalues ∪
      Finset.univ.image (hA.add hB).isHermitian.eigenvalues
  have hS_nn : ∀ x ∈ S, 0 ≤ x := by
    intro x hx
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hA.eigenvalues_nonneg i
    · exact hB.eigenvalues_nonneg i
    · exact (hA.add hB).eigenvalues_nonneg i
  obtain ⟨m, c, t, hc, ht, hf_rep⟩ := hf_conc.exists_cap_representation hf_nn S hS_nn
  have hspec_mem (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.IsHermitian)
      (hsub : ∀ i, hM.eigenvalues i ∈ S) : ∀ x ∈ spectrum ℝ M, x ∈ S := by
    intro x hx
    rw [hM.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hsub i
  have hspecA : ∀ x ∈ spectrum ℝ A, x ∈ S := hspec_mem A hA.isHermitian fun i ↦ by simp [S]
  have hspecB : ∀ x ∈ spectrum ℝ B, x ∈ S := hspec_mem B hB.isHermitian fun i ↦ by simp [S]
  have hf_mat (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.IsHermitian)
      (hsp : ∀ x ∈ spectrum ℝ M, x ∈ S) :
      cfc f M = f 0 • (1 : Matrix (Fin d) (Fin d) ℂ) +
        ∑ r : Fin m, c r • cfc (fun x : ℝ ↦ min x (t r)) M := by
    have h1 : cfc f M = cfc (fun x ↦ f 0 + ∑ r : Fin m, c r * min x (t r)) M :=
      cfc_congr fun x hx ↦ hf_rep x (hsp x hx)
    rw [h1, cfc_const_add (f 0) (fun x ↦ ∑ r : Fin m, c r * min x (t r)) M
        (M.finite_real_spectrum.continuousOn _) hM.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one,
      cfc_eq_sum_smul c (fun r x ↦ min x (t r)) _ fun _ _ ↦ rfl]
  have hfA_eq := hf_mat A hA.isHermitian hspecA
  have hfB_eq := hf_mat B hB.isHermitian hspecB
  have hfA_psd : (cfc f A).PosSemidef :=
    nonneg_iff_posSemidef.mp
      (cfc_nonneg fun x hx ↦ hf_nn x (spectrum_nonneg_of_nonneg hA.nonneg hx))
  have hfB_psd : (cfc f B).PosSemidef :=
    nonneg_iff_posSemidef.mp
      (cfc_nonneg fun x hx ↦ hf_nn x (spectrum_nonneg_of_nonneg hB.nonneg hx))
  have hfAB_psd : (cfc f (A + B)).PosSemidef :=
    nonneg_iff_posSemidef.mp
      (cfc_nonneg fun x hx ↦ hf_nn x (spectrum_nonneg_of_nonneg (hA.add hB).nonneg hx))
  have hf_ext_mono : Monotone (fun x : ℝ ↦ f (max x 0)) := fun a b hab ↦
    hf_conc.monotoneOn_of_nonneg hf_nn (le_max_right a 0) (le_max_right b 0)
      (max_le_max_right 0 hab)
  have hfAB_eig (i : Fin d) :
      TNLean.decreasingSort hfAB_psd.isHermitian.eigenvalues i =
        f (TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues i) := by
    have hcfc_eq : cfc f (A + B) = cfc (fun x : ℝ ↦ f (max x 0)) (A + B) :=
      cfc_congr fun x hx ↦ by rw [max_eq_left (spectrum_nonneg_of_nonneg (hA.add hB).nonneg hx)]
    have h1 := (hA.add hB).isHermitian.decreasingSort_eigenvalues_cfc_monotone
      (fun x : ℝ ↦ f (max x 0)) hf_ext_mono i
    have h2 : TNLean.decreasingSort hfAB_psd.isHermitian.eigenvalues i =
        TNLean.decreasingSort
          (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ f (max x 0))
            (a := A + B)).isHermitian.eigenvalues i := by
      congr 2
    rw [h2, h1]
    exact congrArg f (max_eq_left ((hA.add hB).eigenvalues_nonneg _))
  have hcap_sub (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) (u : ℝ) :
      cfc (fun x : ℝ ↦ min x u) M = M - cfc (fun x : ℝ ↦ max (x - u) 0) M := by
    have h1 : M - cfc (fun x : ℝ ↦ max (x - u) 0) M =
        cfc (fun x : ℝ ↦ x - max (x - u) 0) M := by
      rw [cfc_sub (a := M) (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ max (x - u) 0)
          (hf := M.finite_real_spectrum.continuousOn _)
          (hg := M.finite_real_spectrum.continuousOn _),
        show (fun x : ℝ ↦ x) = id from rfl, _root_.cfc_id ℝ M hM.isHermitian.isSelfAdjoint]
    rw [h1]
    refine cfc_congr fun x _ ↦ ?_
    by_cases hxu : x ≤ u
    · rw [min_eq_left hxu, max_eq_right (sub_nonpos.mpr hxu), sub_zero]
    · rw [min_eq_right (le_of_not_ge hxu), max_eq_left (by linarith)]; ring
  refine hN.le_of_kyFanNorm_le fun k _ hk ↦ ?_
  rw [kyFanNorm, kyFanNorm, (hfA_psd.add hfB_psd).decreasingSort_singularValues_eq_eigenvalues,
    hfAB_psd.decreasingSort_singularValues_eq_eigenvalues]
  obtain ⟨P, hP0, hP1, _, hPtr, hPeq⟩ :=
    (hA.add hB).isHermitian.exists_proj_re_trace_mul_eq_vectorPrefix hk
  have htop : (P * (cfc f A + cfc f B)).trace.re ≤
      TNLean.vectorPrefix
        (TNLean.decreasingSort (hfA_psd.add hfB_psd).isHermitian.eigenvalues) k :=
    (hfA_psd.add hfB_psd).isHermitian.re_trace_proj_mul_le_vectorPrefix hP0 hP1 hk hPtr
  have hcap_P (r : Fin m) :
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
          min (TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues i) (t r) ≤
        (P * (cfc (fun x : ℝ ↦ min x (t r)) A + cfc (fun x : ℝ ↦ min x (t r)) B)).trace.re := by
    rw [hcap_sub A hA (t r), hcap_sub B hB (t r)]
    have hrearr :
        (A - cfc (fun x : ℝ ↦ max (x - t r) 0) A) + (B - cfc (fun x : ℝ ↦ max (x - t r) 0) B) =
          (A + B) - (cfc (fun x : ℝ ↦ max (x - t r) 0) A +
            cfc (fun x : ℝ ↦ max (x - t r) 0) B) := by
      abel
    rw [hrearr, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hPeq]
    have hH_ht :=
      (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t r) 0) (a := A)).isHermitian.add
        (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t r) 0) (a := B)).isHermitian
    have h1 := hH_ht.re_trace_proj_mul_le_vectorPrefix hP0 hP1 hk hPtr
    have h2 := hA.vectorPrefix_cfc_hinge_add_le hB (ht r) hk
    have h3 : TNLean.vectorPrefix (TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues) k -
        TNLean.vectorPrefix
          (TNLean.decreasingSort
            (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t r) 0)
              (a := A + B)).isHermitian.eigenvalues) k =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
          min (TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues i) (t r) := by
      simp only [TNLean.vectorPrefix, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmono : Monotone (fun x : ℝ ↦ max (x - t r) 0) := fun a b hab ↦
        max_le_max_right 0 (sub_le_sub_right hab (t r))
      rw [(hA.add hB).isHermitian.decreasingSort_eigenvalues_cfc_monotone
        (fun x : ℝ ↦ max (x - t r) 0) hmono i]
      by_cases hle : TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues i ≤ t r
      · rw [max_eq_right (sub_nonpos.mpr hle), min_eq_left hle, sub_zero]
      · rw [max_eq_left (by linarith), min_eq_right (le_of_not_ge hle)]; ring
    linarith
  have hP_eval : (P * (cfc f A + cfc f B)).trace.re =
      (2 * f 0) * (k : ℝ) +
        ∑ r : Fin m, c r *
          (P * (cfc (fun x : ℝ ↦ min x (t r)) A + cfc (fun x : ℝ ↦ min x (t r)) B)).trace.re := by
    have hsplit : cfc f A + cfc f B =
        (2 * f 0) • (1 : Matrix (Fin d) (Fin d) ℂ) +
          ∑ r : Fin m, c r • (cfc (fun x : ℝ ↦ min x (t r)) A +
            cfc (fun x : ℝ ↦ min x (t r)) B) := by
      rw [hfA_eq, hfB_eq, two_mul, add_smul]
      have hsum : (∑ r : Fin m, c r • cfc (fun x : ℝ ↦ min x (t r)) A) +
          (∑ r : Fin m, c r • cfc (fun x : ℝ ↦ min x (t r)) B) =
          ∑ r : Fin m, c r • (cfc (fun x : ℝ ↦ min x (t r)) A +
            cfc (fun x : ℝ ↦ min x (t r)) B) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ (smul_add _ _ _).symm
      rw [← hsum]; abel
    rw [hsplit, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hPtr, Matrix.mul_sum,
      Matrix.trace_sum, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hScard : ((Finset.univ.filter (fun i : Fin d ↦ i.val < k)).card : ℝ) = (k : ℝ) := by
    have hc : (Finset.univ.filter fun i : Fin d ↦ i.val < k).card = k := by
      rw [show Finset.univ.filter (fun i : Fin d ↦ i.val < k) =
          Finset.univ.map ⟨fun r : Fin k ↦ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩,
            fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)⟩ from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩]
      simp
    exact_mod_cast hc
  have hf0_nn : 0 ≤ f 0 := hf_nn 0 le_rfl
  calc TNLean.vectorPrefix (TNLean.decreasingSort hfAB_psd.isHermitian.eigenvalues) k
      = (k : ℝ) * f 0 +
          ∑ r : Fin m, c r *
            ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
              min (TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues i) (t r) := by
        simp only [TNLean.vectorPrefix]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
              TNLean.decreasingSort hfAB_psd.isHermitian.eigenvalues i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
              (f 0 + ∑ r : Fin m, c r *
                min (TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues i) (t r)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hfAB_eig i]
          have himem : TNLean.decreasingSort (hA.add hB).isHermitian.eigenvalues i ∈ S := by
            simp [TNLean.decreasingSort, S]
          exact hf_rep _ himem
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hScard, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * f 0) * (k : ℝ) +
          ∑ r : Fin m, c r *
            (P * (cfc (fun x : ℝ ↦ min x (t r)) A + cfc (fun x : ℝ ↦ min x (t r)) B)).trace.re :=
        add_le_add (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
          (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hcap_P r) (hc r))
    _ = (P * (cfc f A + cfc f B)).trace.re := hP_eval.symm
    _ ≤ TNLean.vectorPrefix
          (TNLean.decreasingSort (hfA_psd.add hfB_psd).isHermitian.eigenvalues) k := htop

end Matrix
