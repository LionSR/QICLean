/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Order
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Analysis.Majorization.MultiplicativeNormInequalities
import QICLean.Analysis.Order.WeylMonotonicity

/-!
# Ky Fan eigenvalue maximum principle and Lidskii's inequalities

This module proves the Ky Fan eigenvalue maximum principle, Ky Fan eigenvalue subadditivity,
and both halves of Wolf Theorem 8.2(2) (Lidskii's inequalities, Equation (8.3)) for arbitrary
unitarily invariant norms on `M_d(ℂ)`:

* `Matrix.IsHermitian.re_trace_proj_mul_le_vectorPrefix` and
  `Matrix.IsHermitian.exists_proj_re_trace_mul_eq_vectorPrefix`: variational characterization of
  the sum of the `k` largest eigenvalues of a Hermitian matrix.
* `Matrix.IsHermitian.vectorPrefix_decreasingSort_eigenvalues_add_le`: Ky Fan eigenvalue
  subadditivity `∑_{i < k} λ_i↓(A + B) ≤ ∑_{i < k} λ_i↓(A) + ∑_{i < k} λ_i↓(B)`.
* `Matrix.IsUnitarilyInvariantNorm.sub_le_diagonal_decreasingSort_sub_increasingSort`: Lidskii's
  upper bound `N (A - B) ≤ N (E↓(A) - E↑(B))`.
* `Matrix.IsUnitarilyInvariantNorm.diagonal_sub_decreasingSort_le`: Lidskii's lower bound
  `N (E↓(A) - E↓(B)) ≤ N (A - B)`.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 8.1, local source
  `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, Theorem "Unitarily invariant norms",
  item 2 (Equation (8.3)), lines 114--123.
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace Matrix

variable {d : ℕ}

/-! ### Ordered eigenvalues on `Fin d` and Ky Fan eigenvalue maximum principle -/

lemma IsHermitian.decreasingSort_eigenvalues_mono {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hle : A ≤ B) (i : Fin d) :
    TNLean.decreasingSort hA.eigenvalues i ≤ TNLean.decreasingSort hB.eigenvalues i := by
  rw [hA.decreasingSort_eigenvalues_eq_eigenvalues₀, hB.decreasingSort_eigenvalues_eq_eigenvalues₀]
  exact IsHermitian.eigenvalues₀_mono hA hB hle _

lemma IsHermitian.decreasingSort_eigenvalues_cfc_monotone {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) (hf : Monotone f) (i : Fin d) :
    TNLean.decreasingSort (IsSelfAdjoint.cfc (f := f) (a := A)).isHermitian.eigenvalues i =
      f (TNLean.decreasingSort hA.eigenvalues i) := by
  rw [(IsSelfAdjoint.cfc (f := f) (a := A)).isHermitian.decreasingSort_eigenvalues_eq_eigenvalues₀,
    hA.decreasingSort_eigenvalues_eq_eigenvalues₀]
  exact hA.eigenvalues₀_cfc_monotone f hf _

private lemma IsHermitian.decreasingSort_eigenvalues_add_algebraMap {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (r : ℝ) (i : Fin d) :
    TNLean.decreasingSort
        (hA.add ((IsSelfAdjoint.all r).algebraMap
          (Matrix (Fin d) (Fin d) ℂ)).isHermitian).eigenvalues i =
      TNLean.decreasingSort hA.eigenvalues i + r := by
  rw [IsHermitian.decreasingSort_eigenvalues_eq_eigenvalues₀,
    hA.decreasingSort_eigenvalues_eq_eigenvalues₀]
  exact hA.eigenvalues₀_add_algebraMap r _

lemma IsHermitian.decreasingSort_eigenvalues_smul {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {r : ℝ} (hr : 0 ≤ r) (i : Fin d) :
    TNLean.decreasingSort (hA.smul (IsSelfAdjoint.all r)).eigenvalues i =
      r * TNLean.decreasingSort hA.eigenvalues i := by
  rw [IsHermitian.decreasingSort_eigenvalues_eq_eigenvalues₀,
    hA.decreasingSort_eigenvalues_eq_eigenvalues₀]
  exact hA.eigenvalues₀_smul hr _

/-- Two Hermitian matrices with the same characteristic polynomial have the same decreasing
eigenvalue tuple. -/
lemma IsHermitian.decreasingSort_eigenvalues_eq_of_charpoly {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcp : A.charpoly = B.charpoly) :
    TNLean.decreasingSort hA.eigenvalues = TNLean.decreasingSort hB.eigenvalues := by
  have heq : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hcp]
  have h0 : hA.eigenvalues₀ = hB.eigenvalues₀ := List.ofFn_inj.mp heq
  ext i
  rw [hA.decreasingSort_eigenvalues_eq_eigenvalues₀, hB.decreasingSort_eigenvalues_eq_eigenvalues₀,
    h0]

/-- If `M` is Hermitian with characteristic polynomial `∏ i, (X - C (x i))`, its decreasing
eigenvalues equal `TNLean.decreasingSort x`. -/
private lemma IsHermitian.decreasingSort_eigenvalues_eq_of_charpoly_prod
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) (x : Fin d → ℝ)
    (hcp : M.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (x i : ℂ))) :
    TNLean.decreasingSort hM.eigenvalues = TNLean.decreasingSort x := by
  have hroots : M.charpoly.roots =
      Multiset.map (Complex.ofReal ∘ TNLean.decreasingSort x ∘ finCongr (Fintype.card_fin d))
        Finset.univ.val := by
    have hprod : ∏ i : Fin d, (Polynomial.X - Polynomial.C (x i : ℂ)) =
        ∏ i : Fin d, (Polynomial.X - Polynomial.C (TNLean.decreasingSort x i : ℂ)) :=
      (Equiv.prod_comp (TNLean.decreasingPerm x) fun i ↦
        Polynomial.X - Polynomial.C (x i : ℂ)).symm
    rw [hcp, hprod, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      change Multiset.map (Complex.ofReal ∘ TNLean.decreasingSort x) Finset.univ.val = _
      rw [← Multiset.map_univ_val_equiv (finCongr (Fintype.card_fin d)), Multiset.map_map]
      rfl
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hanti : Antitone (TNLean.decreasingSort x ∘ finCongr (Fintype.card_fin d)) := fun a b hab ↦
    TNLean.antitone_decreasingSort x (Fin.le_def.mpr (by simpa using Fin.le_def.mp hab))
  have hlist : List.ofFn hM.eigenvalues₀ =
      List.ofFn (TNLean.decreasingSort x ∘ finCongr (Fintype.card_fin d)) := by
    rw [← hM.sort_roots_charpoly_eq_eigenvalues₀, hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  have h0 : hM.eigenvalues₀ = TNLean.decreasingSort x ∘ finCongr (Fintype.card_fin d) :=
    List.ofFn_inj.mp hlist
  ext i
  rw [hM.decreasingSort_eigenvalues_eq_eigenvalues₀, h0]
  simp

/-- Spectral decomposition with decreasingly ordered eigenvalues `TNLean.decreasingSort`. -/
theorem IsHermitian.exists_unitary_mul_diagonal_decreasingSort {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) :
    ∃ U ∈ unitaryGroup (Fin d) ℂ,
      H = U * diagonal (fun i ↦ (TNLean.decreasingSort hH.eigenvalues i : ℂ)) * Uᴴ := by
  let σ : Equiv.Perm (Fin d) := TNLean.decreasingPerm hH.eigenvalues
  let E : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  let P : Matrix (Fin d) (Fin d) ℂ := σ⁻¹.permMatrix ℂ
  have hP : P ∈ unitaryGroup (Fin d) ℂ := σ⁻¹.permMatrix_mem_unitaryGroup
  refine ⟨E * P, Submonoid.mul_mem _ hH.eigenvectorUnitary.property hP, ?_⟩
  have hdiag : P * diagonal (fun i ↦ (TNLean.decreasingSort hH.eigenvalues i : ℂ)) * Pᴴ =
      diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
    simp only [P, conjTranspose_permMatrix, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [submatrix_apply, diagonal_apply, Equiv.Perm.inv_def, TNLean.decreasingSort, σ]
  calc H = E * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Eᴴ := by
        simpa [E, star_eq_conjTranspose] using hH.spectral_form
    _ = E * (P * diagonal (fun i ↦ (TNLean.decreasingSort hH.eigenvalues i : ℂ)) * Pᴴ) * Eᴴ := by
        rw [hdiag]
    _ = (E * P) * diagonal (fun i ↦ (TNLean.decreasingSort hH.eigenvalues i : ℂ)) * (E * P)ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

private lemma card_filter_lt {k : ℕ} (hk : k ≤ d) :
    (Finset.univ.filter fun i : Fin d ↦ i.val < k).card = k := by
  rw [show Finset.univ.filter (fun i : Fin d ↦ i.val < k) =
      Finset.univ.map ⟨fun r : Fin k ↦ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩,
        fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)⟩ from by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ by
      have : r.val = i.val := congrArg Fin.val hr
      exact this ▸ r.isLt⟩]
  simp

/-- **Ky Fan eigenvalue maximum principle:** for any Hermitian `H`, operator `0 ≤ P ≤ 1` with
`Re tr(P) = k`, and `k ≤ d`, `Re tr(P * H) ≤ ∑_{i < k} λ_i↓(H)`. -/
theorem IsHermitian.re_trace_proj_mul_le_vectorPrefix {H P : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    {k : ℕ} (hk : k ≤ d) (hPtr : P.trace.re = (k : ℝ)) :
    (P * H).trace.re ≤ TNLean.vectorPrefix (TNLean.decreasingSort hH.eigenvalues) k := by
  set lam : Fin d → ℝ := TNLean.decreasingSort hH.eigenvalues
  have hanti : Antitone lam := TNLean.antitone_decreasingSort hH.eigenvalues
  obtain ⟨U, hU, hHU⟩ := hH.exists_unitary_mul_diagonal_decreasingSort
  let Q : Matrix (Fin d) (Fin d) ℂ := Uᴴ * P * U
  have hQ0 : Q.PosSemidef := hP0.conjTranspose_mul_mul_same U
  have hQ1 : (1 - Q).PosSemidef := by
    have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
    have heq : 1 - Q = Uᴴ * (1 - P) * U := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
    rw [heq]
    exact hP1.conjTranspose_mul_mul_same U
  let q : Fin d → ℝ := fun i ↦ (Q i i).re
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ (hQ0.diag_nonneg (i := i)).1
  have hq1 : ∀ i, q i ≤ 1 := fun i ↦ by
    have h := (hQ1.diag_nonneg (i := i)).1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
      Complex.zero_re] at h
    linarith
  have hqsum : ∑ i : Fin d, q i = (k : ℝ) := by
    have htr : Q.trace = P.trace := by
      rw [Matrix.trace_mul_cycle, show U * Uᴴ = 1 from by
        simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU, Matrix.one_mul]
    rw [show ∑ i : Fin d, q i = Q.trace.re by simp [q, Matrix.trace, Complex.re_sum], htr, hPtr]
  have htrPH : (P * H).trace.re = ∑ i : Fin d, q i * lam i := by
    have h1 : (P * H).trace = (Q * diagonal (fun i ↦ (lam i : ℂ))).trace := by
      conv_lhs => rw [hHU]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp only [Q, Matrix.mul_assoc, lam]
    rw [h1, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [q, Complex.mul_re]
  rw [htrPH]
  by_cases hkd : k = d
  · have hq_eq : ∀ i, q i = 1 := by
      intro i
      by_contra hne
      have hlt : q i < 1 := lt_of_le_of_ne (hq1 i) hne
      have hsum_lt : ∑ j : Fin d, q j < ∑ _j : Fin d, (1 : ℝ) :=
        Finset.sum_lt_sum (fun j _ ↦ hq1 j) ⟨i, Finset.mem_univ i, hlt⟩
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hsum_lt
      rw [hqsum, hkd] at hsum_lt
      exact lt_irrefl _ hsum_lt
    simp only [hq_eq, one_mul, TNLean.vectorPrefix, hkd]
    have hfilt : Finset.univ.filter (fun i : Fin d ↦ i.val < d) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ ↦ i.isLt
    rw [hfilt]
  · have hk_lt : k < d := lt_of_le_of_ne hk hkd
    set t : ℝ := lam ⟨k, hk_lt⟩
    let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.val < k
    have hScard : (S.card : ℝ) = (k : ℝ) := by exact_mod_cast card_filter_lt hk
    have hdiff :
        (∑ i : Fin d, q i * lam i) - TNLean.vectorPrefix lam k =
          ∑ i ∈ S, (q i - 1) * (lam i - t) + ∑ i ∈ Sᶜ, q i * (lam i - t) := by
      have hsplit : ∑ i : Fin d, q i * (lam i - t) =
          ∑ i ∈ S, q i * (lam i - t) + ∑ i ∈ Sᶜ, q i * (lam i - t) :=
        (Finset.sum_add_sum_compl S _).symm
      have h1 : ∑ i : Fin d, q i * (lam i - t) = (∑ i : Fin d, q i * lam i) - (k : ℝ) * t := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hqsum]
      have h2 : ∑ i ∈ S, (lam i - t) = TNLean.vectorPrefix lam k - (k : ℝ) * t := by
        simp only [TNLean.vectorPrefix, S, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          hScard]
      have h3 : ∑ i ∈ S, (q i - 1) * (lam i - t) =
          ∑ i ∈ S, q i * (lam i - t) - ∑ i ∈ S, (lam i - t) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hle1 : ∑ i ∈ S, (q i - 1) * (lam i - t) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hge : t ≤ lam i := hanti (show i ≤ ⟨k, hk_lt⟩ from hi.le)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hq1 i)) (sub_nonneg.mpr hge)
    have hle2 : ∑ i ∈ Sᶜ, q i * (lam i - t) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have hle : lam i ≤ t := hanti (show (⟨k, hk_lt⟩ : Fin d) ≤ i from hi)
      exact mul_nonpos_of_nonneg_of_nonpos (hq0 i) (sub_nonpos.mpr hle)
    linarith

/-- Attainment in the Ky Fan eigenvalue maximum principle: for every Hermitian `H` and `k ≤ d`,
there is an orthogonal projection `P` (`0 ≤ P ≤ 1`, `P * P = P`) of trace `k` with
`Re tr(P * H) = ∑_{i < k} λ_i↓(H)`. -/
theorem IsHermitian.exists_proj_re_trace_mul_eq_vectorPrefix {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {k : ℕ} (hk : k ≤ d) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧ P * P = P ∧
      P.trace.re = (k : ℝ) ∧
      (P * H).trace.re = TNLean.vectorPrefix (TNLean.decreasingSort hH.eigenvalues) k := by
  obtain ⟨U, hU, hHU⟩ := hH.exists_unitary_mul_diagonal_decreasingSort
  let D : Matrix (Fin d) (Fin d) ℂ := diagonal fun i : Fin d ↦ if i.val < k then (1 : ℂ) else 0
  let P : Matrix (Fin d) (Fin d) ℂ := U * D * Uᴴ
  have hD0 : D.PosSemidef := PosSemidef.diagonal fun i ↦ by
    change (0 : ℂ) ≤ if i.val < k then 1 else 0
    split_ifs <;> simp
  have hD1 : (1 - D).PosSemidef := by
    have heq : 1 - D = diagonal fun i : Fin d ↦ if i.val < k then (0 : ℂ) else 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hik : i.val < k <;> simp [D, hik]
      · simp [D, hij]
    rw [heq]
    exact PosSemidef.diagonal fun i ↦ by
      change (0 : ℂ) ≤ if i.val < k then 0 else 1
      split_ifs <;> simp
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
  have hU'U : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  have hDD : D * D = D := by
    rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; by_cases hik : i.val < k <;> simp [D, hik]
    · simp [D, hij]
  refine ⟨P, by simpa [P, conjTranspose_conjTranspose] using hD0.conjTranspose_mul_mul_same Uᴴ,
    ?_, ?_, ?_, ?_⟩
  · have heq : 1 - P = U * (1 - D) * Uᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
    rw [heq]
    simpa [conjTranspose_conjTranspose] using hD1.conjTranspose_mul_mul_same Uᴴ
  · calc P * P = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [P, Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P := by rw [hDD]
  · have htr : P.trace = D.trace := by
      rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul]
    rw [htr, Matrix.trace]
    simp only [D, Matrix.diag_apply, diagonal_apply_eq, Finset.sum_boole]
    rw [Complex.natCast_re, card_filter_lt hk]
  · have hmul : P * H =
        U * (D * diagonal (fun i ↦ (TNLean.decreasingSort hH.eigenvalues i : ℂ))) * Uᴴ := by
      conv_lhs => rw [hHU]
      simp only [P]
      calc (U * D * Uᴴ) *
              (U * diagonal (fun i ↦ (TNLean.decreasingSort hH.eigenvalues i : ℂ)) * Uᴴ)
          = U * D * (Uᴴ * U) *
              diagonal (fun i ↦ (TNLean.decreasingSort hH.eigenvalues i : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (D * diagonal (fun i ↦ (TNLean.decreasingSort hH.eigenvalues i : ℂ))) * Uᴴ := by
              rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace]
    simp only [D, diagonal_mul_diagonal, Matrix.diag_apply, diagonal_apply_eq, Complex.re_sum,
      TNLean.vectorPrefix]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-- **Ky Fan eigenvalue subadditivity:** for Hermitian `A, B` and `k ≤ d`,
`∑_{i < k} λ_i↓(A + B) ≤ ∑_{i < k} λ_i↓(A) + ∑_{i < k} λ_i↓(B)`. -/
theorem IsHermitian.vectorPrefix_decreasingSort_eigenvalues_add_le
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {k : ℕ} (hk : k ≤ d) :
    TNLean.vectorPrefix (TNLean.decreasingSort (hA.add hB).eigenvalues) k ≤
      TNLean.vectorPrefix (TNLean.decreasingSort hA.eigenvalues) k +
        TNLean.vectorPrefix (TNLean.decreasingSort hB.eigenvalues) k := by
  obtain ⟨P, hP0, hP1, _, hPtr, hPeq⟩ := (hA.add hB).exists_proj_re_trace_mul_eq_vectorPrefix hk
  rw [← hPeq, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (hA.re_trace_proj_mul_le_vectorPrefix hP0 hP1 hk hPtr)
    (hB.re_trace_proj_mul_le_vectorPrefix hP0 hP1 hk hPtr)

/-! ### Singular values and prefix sums of Hermitian matrices -/

private lemma sum_subset_le_vectorPrefix (v : Fin d → ℝ) {S : Finset (Fin d)} :
    ∑ i ∈ S, v i ≤ TNLean.vectorPrefix (TNLean.decreasingSort v) S.card := by
  let σ := TNLean.decreasingPerm v
  let T : Finset (Fin d) := S.image σ.symm
  have hTcard : T.card = S.card := Finset.card_image_of_injective S σ.symm.injective
  have hsum : ∑ i ∈ S, v i = ∑ j ∈ T, TNLean.decreasingSort v j := by
    rw [Finset.sum_image (fun a _ b _ h ↦ σ.symm.injective h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [TNLean.decreasingSort, σ]
  rw [hsum, ← hTcard]
  let k := T.card
  let e : Fin k ↪o Fin d := T.orderEmbOfFin rfl
  have hTmap : Finset.univ.map e.toEmbedding = T := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨r, rfl⟩; exact Finset.orderEmbOfFin_mem T rfl r
    · intro hj
      have hr := Finset.range_orderEmbOfFin T rfl
      have : j ∈ Set.range e := by rw [hr]; exact hj
      exact this
  conv_lhs => rw [← hTmap, Finset.sum_map]
  have hhk : k ≤ d := by simpa [k] using (Finset.card_le_univ T)
  have hpref : TNLean.vectorPrefix (TNLean.decreasingSort v) k =
      ∑ r : Fin k, TNLean.decreasingSort v ⟨r.val, lt_of_lt_of_le r.isLt hhk⟩ := by
    simp only [TNLean.vectorPrefix]
    refine (Finset.sum_nbij (fun r : Fin k ↦ (⟨r.val, lt_of_lt_of_le r.isLt hhk⟩ : Fin d))
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
  rw [show T.card = k from rfl, hpref]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hge : ∀ (n : ℕ) (hn : n < k), n ≤ (e ⟨n, hn⟩).val := fun n ↦ by
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hlt : (e ⟨n, Nat.lt_of_succ_lt hn⟩).val < (e ⟨n + 1, hn⟩).val :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
      have := ih (Nat.lt_of_succ_lt hn)
      omega
  exact TNLean.antitone_decreasingSort v
    (show (⟨r.val, lt_of_lt_of_le r.isLt hhk⟩ : Fin d) ≤ e r from
    hge r.val r.isLt)

private lemma exists_subset_sum_eq_vectorPrefix_abs (v : Fin d → ℝ) {k : ℕ} (hk : k ≤ d) :
    ∃ S : Finset (Fin d), S.card = k ∧
      TNLean.vectorPrefix (TNLean.decreasingSort (fun i ↦ |v i|)) k = ∑ i ∈ S, |v i| := by
  let σ := TNLean.decreasingPerm (fun i ↦ |v i|)
  have hinj : Function.Injective (fun r : Fin k ↦ σ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) :=
    fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val (σ.injective h))
  let S : Finset (Fin d) := Finset.univ.image fun r : Fin k ↦ σ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩
  refine ⟨S, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin], ?_⟩
  rw [Finset.sum_image fun a _ b _ h ↦ hinj h]
  simp only [TNLean.vectorPrefix]
  refine (Finset.sum_nbij (fun r : Fin k ↦ (⟨r.val, lt_of_lt_of_le r.isLt hk⟩ : Fin d))
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
    (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩

private lemma decreasingSort_singularValues_of_isHermitian {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) :
    TNLean.decreasingSort (singularValues H) =
      TNLean.decreasingSort (fun i ↦ |TNLean.decreasingSort hH.eigenvalues i|) := by
  set lam : Fin d → ℝ := TNLean.decreasingSort hH.eigenvalues
  have hchar : (Hᴴ * H).charpoly =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C ((lam i ^ 2 : ℝ) : ℂ)) := by
    obtain ⟨U, hU, hHU⟩ := hH.exists_unitary_mul_diagonal_decreasingSort
    have hU'U : Uᴴ * U = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
    have hsq : Hᴴ * H = U * diagonal (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [hH.eq]
      conv_lhs => rw [hHU]
      calc (U * diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ) *
            (U * diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ)
          = U * diagonal (fun i ↦ (lam i : ℂ)) * (Uᴴ * U) *
              diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i ↦ (lam i : ℂ)) * diagonal (fun i ↦ (lam i : ℂ))) * Uᴴ := by
              rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by
              rw [diagonal_mul_diagonal]
              congr 2; ext i j; by_cases hij : i = j <;> simp [hij, sq]
    rw [hsq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hsq_sort :=
    (posSemidef_conjTranspose_mul_self H).isHermitian.decreasingSort_eigenvalues_eq_of_charpoly_prod
      (fun i ↦ lam i ^ 2) hchar
  have hsqrt_sort (v : Fin d → ℝ) :
      TNLean.decreasingSort (fun i ↦ √(v i)) = fun i ↦ √(TNLean.decreasingSort v i) := by
    have hanti : Antitone (fun i ↦ √(TNLean.decreasingSort v i)) :=
      fun a b hab ↦ Real.sqrt_le_sqrt (TNLean.antitone_decreasingSort v hab)
    have hcomp : (fun i ↦ √(TNLean.decreasingSort v i)) =
        (fun i ↦ √(v i)) ∘ TNLean.decreasingPerm v := rfl
    rw [← TNLean.decreasingSort_comp_perm _ (TNLean.decreasingPerm v), ← hcomp,
      TNLean.decreasingSort_eq_self hanti]
  have h1 := hsqrt_sort (posSemidef_conjTranspose_mul_self H).isHermitian.eigenvalues
  have h2 := hsqrt_sort (fun i ↦ lam i ^ 2)
  have h3 : (fun i ↦ √(lam i ^ 2)) = fun i ↦ |lam i| := funext fun i ↦ Real.sqrt_sq_eq_abs _
  change TNLean.decreasingSort
      (fun i ↦ √((posSemidef_conjTranspose_mul_self H).isHermitian.eigenvalues i)) = _
  rw [h1, hsq_sort, ← h2, h3]

private lemma decreasingSort_eigenvalues_neg {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (i : Fin d) :
    TNLean.decreasingSort hH.neg.eigenvalues i = -TNLean.decreasingSort hH.eigenvalues i.rev := by
  set lam : Fin d → ℝ := TNLean.decreasingSort hH.eigenvalues
  have hchar : (-H).charpoly =
      ∏ j : Fin d, (Polynomial.X - Polynomial.C ((-lam j.rev : ℝ) : ℂ)) := by
    obtain ⟨U, hU, hHU⟩ := hH.exists_unitary_mul_diagonal_decreasingSort
    have hU'U : Uᴴ * U = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
    have hneg : -H = U * diagonal (fun j : Fin d ↦ ((-lam j : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hHU]
      rw [← Matrix.neg_mul, ← Matrix.mul_neg]
      congr 2; ext a b; by_cases hab : a = b <;> simp [hab, lam]
    rw [hneg, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    exact (Equiv.prod_comp Fin.revPerm fun j ↦
      Polynomial.X - Polynomial.C ((-lam j : ℝ) : ℂ)).symm
  have hanti : Antitone (fun j : Fin d ↦ -lam j.rev) := fun a b hab ↦
    neg_le_neg (TNLean.antitone_decreasingSort hH.eigenvalues (Fin.rev_le_rev.mpr hab))
  have hsort := hH.neg.decreasingSort_eigenvalues_eq_of_charpoly_prod (fun j ↦ -lam j.rev) hchar
  rw [TNLean.decreasingSort_eq_self hanti] at hsort
  exact congrFun hsort i

private lemma kyFanNorm_diagonal_real (x : Fin d → ℝ) (k : ℕ) :
    kyFanNorm (diagonal (fun i ↦ (x i : ℂ))) k =
      TNLean.vectorPrefix (TNLean.decreasingSort (fun i ↦ |x i|)) k := by
  have hH : (diagonal (fun i ↦ (x i : ℂ))).IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [conjTranspose_apply]
    · simp [conjTranspose_apply, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
  have hsort := hH.decreasingSort_eigenvalues_eq_of_charpoly_prod x (Matrix.charpoly_diagonal _)
  rw [kyFanNorm, decreasingSort_singularValues_of_isHermitian hH, hsort]
  have hc : (fun i ↦ |TNLean.decreasingSort x i|) = (fun i ↦ |x i|) ∘ TNLean.decreasingPerm x := rfl
  rw [hc, TNLean.decreasingSort_comp_perm]

/-! ### Wolf Theorem 8.2(2): Lidskii's upper and lower bounds -/

private lemma sum_prefix_add_sum_suffix_le_abs (u : Fin d → ℝ) {p q : ℕ} (hpq : p + q ≤ d) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < p), u i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < q), (-u j.rev)) ≤
      TNLean.vectorPrefix (TNLean.decreasingSort (fun i ↦ |u i|)) (p + q) := by
  let S₁ : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.val < p
  let S₂ : Finset (Fin d) := (Finset.univ.filter fun j : Fin d ↦ j.val < q).image Fin.rev
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁
    simp only [S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi₂
    obtain ⟨j, hj, rfl⟩ := hi₂
    simp only [Fin.val_rev] at hi₁
    omega
  have hcard₁ : S₁.card = p := card_filter_lt (by omega)
  have hcard₂ : S₂.card = q := by
    rw [Finset.card_image_of_injective _ Fin.rev_injective]
    exact card_filter_lt (by omega)
  have hsum₂ : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < q), (-u j.rev) =
      ∑ i ∈ S₂, (-u i) := by
    rw [Finset.sum_image fun a _ b _ h ↦ Fin.rev_injective h]
  calc (∑ i ∈ S₁, u i) + (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < q), (-u j.rev))
      = (∑ i ∈ S₁, u i) + (∑ i ∈ S₂, (-u i)) := by rw [hsum₂]
    _ ≤ (∑ i ∈ S₁, |u i|) + (∑ i ∈ S₂, |u i|) :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ le_abs_self _)
          (Finset.sum_le_sum fun i _ ↦ neg_le_abs _)
    _ = ∑ i ∈ S₁ ∪ S₂, |u i| := (Finset.sum_union hdisj).symm
    _ ≤ TNLean.vectorPrefix (TNLean.decreasingSort (fun i ↦ |u i|)) (S₁ ∪ S₂).card :=
        sum_subset_le_vectorPrefix (fun i ↦ |u i|)
    _ = TNLean.vectorPrefix (TNLean.decreasingSort (fun i ↦ |u i|)) (p + q) := by
        rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂]

/-- **Lidskii's upper bound (Wolf Theorem 8.2(2), Equation (8.3)):**
for Hermitian `A, B ∈ M_d(ℂ)` and every unitarily invariant norm `N`,
`N (A - B) ≤ N (E↓(A) - E↑(B))`. -/
theorem IsUnitarilyInvariantNorm.sub_le_diagonal_decreasingSort_sub_increasingSort
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    N (A - B) ≤
      N (diagonal (fun i : Fin d ↦ (TNLean.decreasingSort hA.eigenvalues i : ℂ)) -
        diagonal (fun i : Fin d ↦ (TNLean.decreasingSort hB.eigenvalues i.rev : ℂ))) := by
  have hAB : (A - B).IsHermitian := hA.sub hB
  set lamA := TNLean.decreasingSort hA.eigenvalues
  set lamB := TNLean.decreasingSort hB.eigenvalues
  set lamAB := TNLean.decreasingSort hAB.eigenvalues
  have hdiag_eq :
      diagonal (fun i : Fin d ↦ (lamA i : ℂ)) - diagonal (fun i : Fin d ↦ (lamB i.rev : ℂ)) =
      diagonal (fun i : Fin d ↦ ((lamA i - lamB i.rev : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag_eq]
  refine hN.le_of_kyFanNorm_le fun k _ hk ↦ ?_
  rw [kyFanNorm, decreasingSort_singularValues_of_isHermitian hAB, kyFanNorm_diagonal_real]
  obtain ⟨S, hScard, hLHS⟩ := exists_subset_sum_eq_vectorPrefix_abs lamAB hk
  rw [hLHS]
  let S₁ : Finset (Fin d) := S.filter fun i ↦ 0 ≤ lamAB i
  let S₂ : Finset (Fin d) := S.filter fun i ↦ ¬(0 ≤ lamAB i)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : S₁ ∪ S₂ = S := Finset.filter_union_filter_not_eq _ S
  have hcard : S₁.card + S₂.card = k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
  have hp_le : S₁.card ≤ d := by omega
  have hq_le : S₂.card ≤ d := by omega
  have hsum_split : ∑ i ∈ S, |lamAB i| =
      (∑ i ∈ S₁, lamAB i) + (∑ i ∈ S₂, (-lamAB i)) := by
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (Finset.mem_filter.mp hi).2
    · refine Finset.sum_congr rfl fun i hi ↦
        abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)
  have hpart₁ : ∑ i ∈ S₁, lamAB i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < S₁.card), (lamA i - lamB i.rev) := by
    have h1 := sum_subset_le_vectorPrefix lamAB (S := S₁)
    rw [TNLean.decreasingSort_eq_self (TNLean.antitone_decreasingSort hAB.eigenvalues)] at h1
    have h2 : TNLean.vectorPrefix lamAB S₁.card ≤
        TNLean.vectorPrefix lamA S₁.card +
          TNLean.vectorPrefix (TNLean.decreasingSort hB.neg.eigenvalues) S₁.card := by
      have heq : lamAB = TNLean.decreasingSort (hA.add hB.neg).eigenvalues :=
        hAB.decreasingSort_eigenvalues_eq_of_charpoly (hA.add hB.neg) (by rw [sub_eq_add_neg])
      rw [heq]
      exact hA.vectorPrefix_decreasingSort_eigenvalues_add_le hB.neg hp_le
    refine (h1.trans h2).trans_eq ?_
    simp only [TNLean.vectorPrefix, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [decreasingSort_eigenvalues_neg hB i, sub_eq_add_neg]
  have hpart₂ : ∑ i ∈ S₂, (-lamAB i) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < S₂.card), (-(lamA j.rev - lamB j)) := by
    have h1 := sum_subset_le_vectorPrefix (fun i ↦ -lamAB i) (S := S₂)
    have hsort : TNLean.decreasingSort (fun i ↦ -lamAB i) =
        TNLean.decreasingSort hAB.neg.eigenvalues := by
      have hcomp : (fun i : Fin d ↦ -lamAB i) =
          TNLean.decreasingSort hAB.neg.eigenvalues ∘ Fin.revPerm := by
        ext i; simp [lamAB, decreasingSort_eigenvalues_neg hAB]
      rw [hcomp, TNLean.decreasingSort_comp_perm,
        TNLean.decreasingSort_eq_self (TNLean.antitone_decreasingSort hAB.neg.eigenvalues)]
    rw [hsort] at h1
    have h2 : TNLean.vectorPrefix (TNLean.decreasingSort hAB.neg.eigenvalues) S₂.card ≤
        TNLean.vectorPrefix lamB S₂.card +
          TNLean.vectorPrefix (TNLean.decreasingSort hA.neg.eigenvalues) S₂.card := by
      have heq : TNLean.decreasingSort hAB.neg.eigenvalues =
          TNLean.decreasingSort (hB.add hA.neg).eigenvalues := by
        congr 2; abel
      rw [heq]
      exact hB.vectorPrefix_decreasingSort_eigenvalues_add_le hA.neg hq_le
    refine (h1.trans h2).trans_eq ?_
    simp only [TNLean.vectorPrefix, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [decreasingSort_eigenvalues_neg hA j]; ring
  calc ∑ i ∈ S, |lamAB i|
      = (∑ i ∈ S₁, lamAB i) + (∑ i ∈ S₂, (-lamAB i)) := hsum_split
    _ ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < S₁.card), (lamA i - lamB i.rev)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < S₂.card),
          (-(lamA j.rev - lamB j.rev.rev))) := by
        have hpart₂' : ∑ i ∈ S₂, (-lamAB i) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < S₂.card),
              (-(lamA j.rev - lamB j.rev.rev)) := by
          simpa only [Fin.rev_rev] using hpart₂
        exact add_le_add hpart₁ hpart₂'
    _ ≤ TNLean.vectorPrefix (TNLean.decreasingSort (fun i ↦ |lamA i - lamB i.rev|))
          (S₁.card + S₂.card) :=
        sum_prefix_add_sum_suffix_le_abs (fun i ↦ lamA i - lamB i.rev) (by omega)
    _ = TNLean.vectorPrefix (TNLean.decreasingSort (fun i ↦ |lamA i - lamB i.rev|)) k := by
        rw [hcard]

/-- **Lidskii's inequality for a positive semidefinite perturbation:** for Hermitian `H`,
positive semidefinite `P`, and any subset `I ⊆ Fin d`,
`∑_{j ∈ I} (λ_j↓(H + P) - λ_j↓(H)) ≤ ∑_{r < |I|} λ_r↓(P)`. -/
private theorem IsHermitian.sum_sub_decreasingSort_eigenvalues_le_vectorPrefix_of_posSemidef
    {H P : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hP : P.PosSemidef)
    (I : Finset (Fin d)) :
    ∑ j ∈ I, (TNLean.decreasingSort (hH.add hP.isHermitian).eigenvalues j -
        TNLean.decreasingSort hH.eigenvalues j) ≤
      TNLean.vectorPrefix (TNLean.decreasingSort hP.isHermitian.eigenvalues) I.card := by
  have htr_sum (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.IsHermitian) :
      ∑ j : Fin d, TNLean.decreasingSort hM.eigenvalues j = M.trace.re := by
    have h1 := congrArg Complex.re hM.trace_eq_sum_eigenvalues
    simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at h1
    rw [h1]
    exact Equiv.sum_comp (TNLean.decreasingPerm hM.eigenvalues) hM.eigenvalues
  by_cases hId : I.card = d
  · have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hId)
    subst hIuniv
    rw [Finset.sum_sub_distrib, htr_sum _ (hH.add hP.isHermitian), htr_sum _ hH,
      Matrix.trace_add, Complex.add_re, add_sub_cancel_left]
    simp only [TNLean.vectorPrefix, Finset.card_univ, Fintype.card_fin]
    rw [Finset.filter_true_of_mem fun i _ ↦ i.isLt, htr_sum _ hP.isHermitian]
  · have hIlt : I.card < d := lt_of_le_of_ne (by simpa using Finset.card_le_univ I) hId
    set p : ℕ := I.card
    set t : ℝ := TNLean.decreasingSort hP.isHermitian.eigenvalues ⟨p, hIlt⟩
    let R : Matrix (Fin d) (Fin d) ℂ := cfc (fun x : ℝ ↦ max (x - t) 0) P
    have hR : R.PosSemidef :=
      nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right _ _)
    have hP_le : P ≤ R + algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) t := by
      have h1 : R + algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) t =
          cfc (fun x : ℝ ↦ max (x - t) 0 + t) P := by
        rw [cfc_add_const t (fun x : ℝ ↦ max (x - t) 0) P
          (P.finite_real_spectrum.continuousOn _) hP.isHermitian.isSelfAdjoint]
      have h2 : P = cfc (fun x : ℝ ↦ x) P :=
        (_root_.cfc_id ℝ P hP.isHermitian.isSelfAdjoint).symm
      rw [h1]
      conv_lhs => rw [h2]
      exact cfc_mono (hf := P.finite_real_spectrum.continuousOn _)
        (hg := P.finite_real_spectrum.continuousOn _) fun x _ ↦ by
          have := le_max_left (x - t) 0; linarith
    have hHP_le : H + P ≤ (H + R) + algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) t := by
      rw [add_assoc]
      exact add_le_add le_rfl hP_le
    have hHR_ge : H ≤ H + R := by
      simpa using add_le_add (le_refl H) (nonneg_iff_posSemidef.mpr hR)
    have hstep1 : ∀ j : Fin d,
        TNLean.decreasingSort (hH.add hP.isHermitian).eigenvalues j ≤
          TNLean.decreasingSort (hH.add hR.isHermitian).eigenvalues j + t := by
      intro j
      have h1 := IsHermitian.decreasingSort_eigenvalues_mono (hH.add hP.isHermitian)
        ((hH.add hR.isHermitian).add ((IsSelfAdjoint.all t).algebraMap _).isHermitian) hHP_le j
      rwa [(hH.add hR.isHermitian).decreasingSort_eigenvalues_add_algebraMap t j] at h1
    have hstep2 : ∀ j : Fin d,
        0 ≤ TNLean.decreasingSort (hH.add hR.isHermitian).eigenvalues j -
          TNLean.decreasingSort hH.eigenvalues j := fun j ↦
      sub_nonneg.mpr (IsHermitian.decreasingSort_eigenvalues_mono hH (hH.add hR.isHermitian)
        hHR_ge j)
    have hR_tr : R.trace.re =
        TNLean.vectorPrefix (TNLean.decreasingSort hP.isHermitian.eigenvalues) p - (p : ℝ) * t := by
      have hR_eig : ∀ j : Fin d, TNLean.decreasingSort hR.isHermitian.eigenvalues j =
          max (TNLean.decreasingSort hP.isHermitian.eigenvalues j - t) 0 := by
        intro j
        have hmono : Monotone (fun x : ℝ ↦ max (x - t) 0) := fun a b hab ↦
          max_le_max_right 0 (sub_le_sub_right hab t)
        simpa [R] using hP.isHermitian.decreasingSort_eigenvalues_cfc_monotone
          (fun x : ℝ ↦ max (x - t) 0) hmono j
      rw [← htr_sum R hR.isHermitian]
      simp_rw [hR_eig]
      let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ j.val < p
      rw [← Finset.sum_add_sum_compl S]
      have hS1 : ∑ j ∈ S, max (TNLean.decreasingSort hP.isHermitian.eigenvalues j - t) 0 =
          TNLean.vectorPrefix (TNLean.decreasingSort hP.isHermitian.eigenvalues) p -
            (p : ℝ) * t := by
        have hScard : (S.card : ℝ) = (p : ℝ) := by exact_mod_cast card_filter_lt hIlt.le
        have hpos : ∀ j ∈ S, max (TNLean.decreasingSort hP.isHermitian.eigenvalues j - t) 0 =
            TNLean.decreasingSort hP.isHermitian.eigenvalues j - t := fun j hj ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact max_eq_left (sub_nonneg.mpr
            (TNLean.antitone_decreasingSort hP.isHermitian.eigenvalues
              (show j ≤ ⟨p, hIlt⟩ from hj.le)))
        rw [Finset.sum_congr rfl hpos, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          hScard]
        rfl
      have hS2 : ∑ j ∈ Sᶜ, max (TNLean.decreasingSort hP.isHermitian.eigenvalues j - t) 0 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact max_eq_right (sub_nonpos.mpr
          (TNLean.antitone_decreasingSort hP.isHermitian.eigenvalues
            (show (⟨p, hIlt⟩ : Fin d) ≤ j from hj)))
      rw [hS1, hS2, add_zero]
    calc ∑ j ∈ I, (TNLean.decreasingSort (hH.add hP.isHermitian).eigenvalues j -
            TNLean.decreasingSort hH.eigenvalues j)
        ≤ ∑ j ∈ I, ((TNLean.decreasingSort (hH.add hR.isHermitian).eigenvalues j -
              TNLean.decreasingSort hH.eigenvalues j) + t) :=
          Finset.sum_le_sum fun j _ ↦ by linarith [hstep1 j]
      _ = (∑ j ∈ I, (TNLean.decreasingSort (hH.add hR.isHermitian).eigenvalues j -
              TNLean.decreasingSort hH.eigenvalues j)) + (p : ℝ) * t := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ j : Fin d, (TNLean.decreasingSort (hH.add hR.isHermitian).eigenvalues j -
              TNLean.decreasingSort hH.eigenvalues j)) + (p : ℝ) * t :=
          add_le_add
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun j _ _ ↦ hstep2 j)
            le_rfl
      _ = R.trace.re + (p : ℝ) * t := by
          rw [Finset.sum_sub_distrib, htr_sum _ (hH.add hR.isHermitian), htr_sum _ hH,
            Matrix.trace_add, Complex.add_re, add_sub_cancel_left]
      _ = TNLean.vectorPrefix (TNLean.decreasingSort hP.isHermitian.eigenvalues) p := by
          linarith [hR_tr]

/-- **Lidskii's lower bound (Wolf Theorem 8.2(2), Equation (8.3)):**
for Hermitian `A, B ∈ M_d(ℂ)` and every unitarily invariant norm `N`,
`N (E↓(A) - E↓(B)) ≤ N (A - B)`. -/
theorem IsUnitarilyInvariantNorm.diagonal_sub_decreasingSort_le
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    N (diagonal (fun i : Fin d ↦ (TNLean.decreasingSort hA.eigenvalues i : ℂ)) -
        diagonal (fun i : Fin d ↦ (TNLean.decreasingSort hB.eigenvalues i : ℂ))) ≤
      N (A - B) := by
  have hAB : (A - B).IsHermitian := hA.sub hB
  set lamA := TNLean.decreasingSort hA.eigenvalues
  set lamB := TNLean.decreasingSort hB.eigenvalues
  set lamAB := TNLean.decreasingSort hAB.eigenvalues
  have hdiag_eq :
      diagonal (fun i : Fin d ↦ (lamA i : ℂ)) - diagonal (fun i : Fin d ↦ (lamB i : ℂ)) =
      diagonal (fun i : Fin d ↦ ((lamA i - lamB i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag_eq]
  let C : Matrix (Fin d) (Fin d) ℂ := A - B
  let Cp : Matrix (Fin d) (Fin d) ℂ := cfc (fun x : ℝ ↦ max x 0) C
  let Cm : Matrix (Fin d) (Fin d) ℂ := cfc (fun x : ℝ ↦ max (-x) 0) C
  have hCp : Cp.PosSemidef := nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right x 0)
  have hCm : Cm.PosSemidef := nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right (-x) 0)
  have hC_split : Cp - Cm = C := by
    have h1 : Cp - Cm = cfc (fun x : ℝ ↦ max x 0 - max (-x) 0) C :=
      (cfc_sub (fun x : ℝ ↦ max x 0) (fun x : ℝ ↦ max (-x) 0) C
        (C.finite_real_spectrum.continuousOn _) (C.finite_real_spectrum.continuousOn _)).symm
    have h2 : cfc (fun x : ℝ ↦ max x 0 - max (-x) 0) C = cfc (fun x : ℝ ↦ x) C := by
      refine cfc_congr fun x _ ↦ ?_
      by_cases hx : 0 ≤ x
      · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_sub, neg_neg]
    rw [h1, h2, show (fun x : ℝ ↦ x) = id from rfl, _root_.cfc_id ℝ C hAB.isSelfAdjoint]
  have hA_le : A ≤ B + Cp := by
    rw [Matrix.le_iff]
    have heq : B + Cp - A = Cm := by
      have : Cp - Cm = A - B := hC_split
      calc B + Cp - A = Cp - (A - B) := by abel
        _ = Cp - (Cp - Cm) := by rw [this]
        _ = Cm := by abel
    rw [heq]; exact hCm
  have hB_le : B ≤ A + Cm := by
    rw [Matrix.le_iff]
    have heq : A + Cm - B = Cp := by
      have : Cp - Cm = A - B := hC_split
      calc A + Cm - B = (A - B) + Cm := by abel
        _ = (Cp - Cm) + Cm := by rw [this]
        _ = Cp := by abel
    rw [heq]; exact hCp
  have hCp_eig : ∀ i : Fin d,
      TNLean.decreasingSort hCp.isHermitian.eigenvalues i = max (lamAB i) 0 := by
    intro i
    have hmono : Monotone (fun x : ℝ ↦ max x 0) := fun a b hab ↦ max_le_max_right 0 hab
    simpa [Cp, C, lamAB] using hAB.decreasingSort_eigenvalues_cfc_monotone
      (fun x : ℝ ↦ max x 0) hmono i
  have hCm_eq_neg : Cm = cfc (fun x : ℝ ↦ max x 0) (-C) := by
    have hcomp := cfc_comp' (fun x : ℝ ↦ max x 0) (fun x : ℝ ↦ -x) C
      ((C.finite_real_spectrum.image _).continuousOn _)
      (C.finite_real_spectrum.continuousOn _) hAB.isSelfAdjoint
    have hneg_cfc : cfc (fun x : ℝ ↦ -x) C = -C := by
      rw [cfc_neg (fun x : ℝ ↦ x) C, show (fun x : ℝ ↦ x) = id from rfl,
        _root_.cfc_id ℝ C hAB.isSelfAdjoint]
    simpa [Cm, hneg_cfc] using hcomp
  have hCm_eig : ∀ i : Fin d,
      TNLean.decreasingSort hCm.isHermitian.eigenvalues i = max (-lamAB i.rev) 0 := by
    intro i
    have hmono : Monotone (fun x : ℝ ↦ max x 0) := fun a b hab ↦ max_le_max_right 0 hab
    have h1 := hAB.neg.decreasingSort_eigenvalues_cfc_monotone (fun x : ℝ ↦ max x 0) hmono i
    have h2 : TNLean.decreasingSort hCm.isHermitian.eigenvalues i =
        TNLean.decreasingSort
          (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max x 0) (a := -C)).isHermitian.eigenvalues i := by
      congr 2
    rw [h2, h1, decreasingSort_eigenvalues_neg hAB i]
  refine hN.le_of_kyFanNorm_le fun k _ hk ↦ ?_
  rw [kyFanNorm_diagonal_real, kyFanNorm, decreasingSort_singularValues_of_isHermitian hAB]
  obtain ⟨S, hScard, hLHS⟩ := exists_subset_sum_eq_vectorPrefix_abs (fun i ↦ lamA i - lamB i) hk
  rw [hLHS]
  let S₁ : Finset (Fin d) := S.filter fun i ↦ 0 ≤ lamA i - lamB i
  let S₂ : Finset (Fin d) := S.filter fun i ↦ ¬(0 ≤ lamA i - lamB i)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : S₁ ∪ S₂ = S := Finset.filter_union_filter_not_eq _ S
  have hcard : S₁.card + S₂.card = k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
  have hsum_split : ∑ i ∈ S, |lamA i - lamB i| =
      (∑ i ∈ S₁, (lamA i - lamB i)) + (∑ i ∈ S₂, (lamB i - lamA i)) := by
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (Finset.mem_filter.mp hi).2
    · refine Finset.sum_congr rfl fun i hi ↦ by
        rw [abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)]; ring
  have hpart₁ : ∑ i ∈ S₁, (lamA i - lamB i) ≤
      TNLean.vectorPrefix (TNLean.decreasingSort hCp.isHermitian.eigenvalues) S₁.card := by
    calc ∑ i ∈ S₁, (lamA i - lamB i)
        ≤ ∑ i ∈ S₁, (TNLean.decreasingSort (hB.add hCp.isHermitian).eigenvalues i - lamB i) :=
          Finset.sum_le_sum fun i _ ↦
            sub_le_sub_right (IsHermitian.decreasingSort_eigenvalues_mono hA
              (hB.add hCp.isHermitian) hA_le i) _
      _ ≤ TNLean.vectorPrefix (TNLean.decreasingSort hCp.isHermitian.eigenvalues) S₁.card :=
          hB.sum_sub_decreasingSort_eigenvalues_le_vectorPrefix_of_posSemidef hCp S₁
  have hpart₂ : ∑ i ∈ S₂, (lamB i - lamA i) ≤
      TNLean.vectorPrefix (TNLean.decreasingSort hCm.isHermitian.eigenvalues) S₂.card := by
    calc ∑ i ∈ S₂, (lamB i - lamA i)
        ≤ ∑ i ∈ S₂, (TNLean.decreasingSort (hA.add hCm.isHermitian).eigenvalues i - lamA i) :=
          Finset.sum_le_sum fun i _ ↦
            sub_le_sub_right (IsHermitian.decreasingSort_eigenvalues_mono hB
              (hA.add hCm.isHermitian) hB_le i) _
      _ ≤ TNLean.vectorPrefix (TNLean.decreasingSort hCm.isHermitian.eigenvalues) S₂.card :=
          hA.sum_sub_decreasingSort_eigenvalues_le_vectorPrefix_of_posSemidef hCm S₂
  let T₁ : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.val < S₁.card
  let T₂ : Finset (Fin d) := (Finset.univ.filter fun j : Fin d ↦ j.val < S₂.card).image Fin.rev
  have hTdisj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁
    simp only [T₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi₂
    obtain ⟨j, hj, rfl⟩ := hi₂
    simp only [Fin.val_rev] at hi₁
    omega
  have hTcard₁ : T₁.card = S₁.card := card_filter_lt (by omega)
  have hTcard₂ : T₂.card = S₂.card := by
    rw [Finset.card_image_of_injective _ Fin.rev_injective]
    exact card_filter_lt (by omega)
  have hCp_le : TNLean.vectorPrefix (TNLean.decreasingSort hCp.isHermitian.eigenvalues) S₁.card ≤
      ∑ i ∈ T₁, |lamAB i| := by
    simp only [TNLean.vectorPrefix, T₁]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hCp_eig i]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hCm_le : TNLean.vectorPrefix (TNLean.decreasingSort hCm.isHermitian.eigenvalues) S₂.card ≤
      ∑ i ∈ T₂, |lamAB i| := by
    rw [Finset.sum_image fun a _ b _ h ↦ Fin.rev_injective h]
    simp only [TNLean.vectorPrefix]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hCm_eig j]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  calc ∑ i ∈ S, |lamA i - lamB i|
      = (∑ i ∈ S₁, (lamA i - lamB i)) + (∑ i ∈ S₂, (lamB i - lamA i)) := hsum_split
    _ ≤ TNLean.vectorPrefix (TNLean.decreasingSort hCp.isHermitian.eigenvalues) S₁.card +
          TNLean.vectorPrefix (TNLean.decreasingSort hCm.isHermitian.eigenvalues) S₂.card :=
        add_le_add hpart₁ hpart₂
    _ ≤ (∑ i ∈ T₁, |lamAB i|) + (∑ i ∈ T₂, |lamAB i|) := add_le_add hCp_le hCm_le
    _ = ∑ i ∈ T₁ ∪ T₂, |lamAB i| := (Finset.sum_union hTdisj).symm
    _ ≤ TNLean.vectorPrefix (TNLean.decreasingSort (fun i ↦ |lamAB i|)) (T₁ ∪ T₂).card :=
        sum_subset_le_vectorPrefix (fun i ↦ |lamAB i|)
    _ = TNLean.vectorPrefix (TNLean.decreasingSort (fun i ↦ |lamAB i|)) k := by
        rw [Finset.card_union_of_disjoint hTdisj, hTcard₁, hTcard₂, hcard]

end Matrix
