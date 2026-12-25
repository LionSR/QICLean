/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import QICLean.Analysis.Majorization.KyFanDominance
import QICLean.Analysis.Majorization.MultiplicativeNormInequalities
import QICLean.Analysis.Majorization.VectorMajorizationOrthostochastic
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import QICLean.Analysis.FunctionalCalculus.TraceCFC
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

open Finset Majorization
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace Matrix

variable {d : ℕ}

/-! ### Ordered eigenvalues on `Fin d` and Ky Fan eigenvalue maximum principle -/

lemma IsHermitian.decreasingSort_eigenvalues_mono {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hle : A ≤ B) (i : Fin d) :
    decreasingSort hA.eigenvalues i ≤ decreasingSort hB.eigenvalues i := by
  rw [hA.decreasingSort_eigenvalues_eq_eigenvalues₀, hB.decreasingSort_eigenvalues_eq_eigenvalues₀]
  exact IsHermitian.eigenvalues₀_mono hA hB hle _

lemma IsHermitian.decreasingSort_eigenvalues_cfc_monotone {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) (hf : Monotone f) (i : Fin d) :
    decreasingSort (IsSelfAdjoint.cfc (f := f) (a := A)).isHermitian.eigenvalues i =
      f (decreasingSort hA.eigenvalues i) := by
  rw [(IsSelfAdjoint.cfc (f := f) (a := A)).isHermitian.decreasingSort_eigenvalues_eq_eigenvalues₀,
    hA.decreasingSort_eigenvalues_eq_eigenvalues₀]
  exact hA.eigenvalues₀_cfc_monotone f hf _

private lemma IsHermitian.decreasingSort_eigenvalues_add_algebraMap {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (r : ℝ) (i : Fin d) :
    decreasingSort
        (hA.add ((IsSelfAdjoint.all r).algebraMap
          (Matrix (Fin d) (Fin d) ℂ)).isHermitian).eigenvalues i =
      decreasingSort hA.eigenvalues i + r := by
  rw [IsHermitian.decreasingSort_eigenvalues_eq_eigenvalues₀,
    hA.decreasingSort_eigenvalues_eq_eigenvalues₀]
  exact hA.eigenvalues₀_add_algebraMap r _

lemma IsHermitian.decreasingSort_eigenvalues_smul {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {r : ℝ} (hr : 0 ≤ r) (i : Fin d) :
    decreasingSort (hA.smul (IsSelfAdjoint.all r)).eigenvalues i =
      r * decreasingSort hA.eigenvalues i := by
  rw [IsHermitian.decreasingSort_eigenvalues_eq_eigenvalues₀,
    hA.decreasingSort_eigenvalues_eq_eigenvalues₀]
  exact hA.eigenvalues₀_smul hr _

/-- Two Hermitian matrices with the same characteristic polynomial have the same decreasing
eigenvalue tuple. -/
lemma IsHermitian.decreasingSort_eigenvalues_eq_of_charpoly {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcp : A.charpoly = B.charpoly) :
    decreasingSort hA.eigenvalues = decreasingSort hB.eigenvalues := by
  have heq : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hcp]
  have h0 : hA.eigenvalues₀ = hB.eigenvalues₀ := List.ofFn_inj.mp heq
  ext i
  rw [hA.decreasingSort_eigenvalues_eq_eigenvalues₀, hB.decreasingSort_eigenvalues_eq_eigenvalues₀,
    h0]

/-- If `M` is Hermitian with characteristic polynomial `∏ i, (X - C (x i))`, its decreasing
eigenvalues equal `Majorization.decreasingSort x`. -/
private lemma IsHermitian.decreasingSort_eigenvalues_eq_of_charpoly_prod
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) (x : Fin d → ℝ)
    (hcp : M.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (x i : ℂ))) :
    decreasingSort hM.eigenvalues = decreasingSort x := by
  have hroots : M.charpoly.roots =
      Multiset.map (Complex.ofReal ∘ decreasingSort x ∘ finCongr (Fintype.card_fin d))
        Finset.univ.val := by
    have hprod : ∏ i : Fin d, (Polynomial.X - Polynomial.C (x i : ℂ)) =
        ∏ i : Fin d, (Polynomial.X - Polynomial.C (decreasingSort x i : ℂ)) :=
      (Equiv.prod_comp (decreasingPerm x) fun i ↦
        Polynomial.X - Polynomial.C (x i : ℂ)).symm
    rw [hcp, hprod, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      change Multiset.map (Complex.ofReal ∘ decreasingSort x) Finset.univ.val = _
      rw [← Multiset.map_univ_val_equiv (finCongr (Fintype.card_fin d)), Multiset.map_map]
      rfl
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hanti : Antitone (decreasingSort x ∘ finCongr (Fintype.card_fin d)) := fun a b hab ↦
    antitone_decreasingSort x (Fin.le_def.mpr (by simpa using Fin.le_def.mp hab))
  have hlist : List.ofFn hM.eigenvalues₀ =
      List.ofFn (decreasingSort x ∘ finCongr (Fintype.card_fin d)) := by
    rw [← hM.sort_roots_charpoly_eq_eigenvalues₀, hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  have h0 : hM.eigenvalues₀ = decreasingSort x ∘ finCongr (Fintype.card_fin d) :=
    List.ofFn_inj.mp hlist
  ext i
  rw [hM.decreasingSort_eigenvalues_eq_eigenvalues₀, h0]
  simp

/-- Spectral decomposition with decreasingly ordered eigenvalues `Majorization.decreasingSort`. -/
theorem IsHermitian.exists_unitary_mul_diagonal_decreasingSort {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) :
    ∃ U ∈ unitaryGroup (Fin d) ℂ,
      H = U * diagonal (fun i ↦ (decreasingSort hH.eigenvalues i : ℂ)) * Uᴴ := by
  let σ : Equiv.Perm (Fin d) := decreasingPerm hH.eigenvalues
  let E : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  let P : Matrix (Fin d) (Fin d) ℂ := σ⁻¹.permMatrix ℂ
  have hP : P ∈ unitaryGroup (Fin d) ℂ := σ⁻¹.permMatrix_mem_unitaryGroup
  refine ⟨E * P, Submonoid.mul_mem _ hH.eigenvectorUnitary.property hP, ?_⟩
  have hdiag : P * diagonal (fun i ↦ (decreasingSort hH.eigenvalues i : ℂ)) * Pᴴ =
      diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
    simp only [P, conjTranspose_permMatrix, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [submatrix_apply, diagonal_apply, Equiv.Perm.inv_def, decreasingSort, σ]
  calc H = E * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Eᴴ := by
        simpa [E, star_eq_conjTranspose] using hH.spectral_form
    _ = E * (P * diagonal (fun i ↦ (decreasingSort hH.eigenvalues i : ℂ)) * Pᴴ) * Eᴴ := by
        rw [hdiag]
    _ = (E * P) * diagonal (fun i ↦ (decreasingSort hH.eigenvalues i : ℂ)) * (E * P)ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

private lemma card_filter_lt {k : ℕ} (hk : k ≤ d) :
    (Finset.univ.filter fun i : Fin d ↦ i.val < k).card = k := by
  rw [Fin.card_filter_val_lt, min_eq_right hk]

/-- **Ky Fan eigenvalue maximum principle:** for any Hermitian `H`, operator `0 ≤ P ≤ 1` with
`Re tr(P) = k`, and `k ≤ d`, `Re tr(P * H) ≤ ∑_{i < k} λ_i↓(H)`. -/
theorem IsHermitian.re_trace_proj_mul_le_vectorPrefix {H P : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    {k : ℕ} (hk : k ≤ d) (hPtr : P.trace.re = (k : ℝ)) :
    (P * H).trace.re ≤ vectorPrefix (decreasingSort hH.eigenvalues) k := by
  set lam : Fin d → ℝ := decreasingSort hH.eigenvalues
  have hanti : Antitone lam := antitone_decreasingSort hH.eigenvalues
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
    simp only [hq_eq, one_mul, vectorPrefix, hkd]
    have hfilt : Finset.univ.filter (fun i : Fin d ↦ i.val < d) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ ↦ i.isLt
    rw [hfilt]
  · have hk_lt : k < d := lt_of_le_of_ne hk hkd
    set t : ℝ := lam ⟨k, hk_lt⟩
    let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.val < k
    have hScard : (S.card : ℝ) = (k : ℝ) := by exact_mod_cast card_filter_lt hk
    have hdiff :
        (∑ i : Fin d, q i * lam i) - vectorPrefix lam k =
          ∑ i ∈ S, (q i - 1) * (lam i - t) + ∑ i ∈ Sᶜ, q i * (lam i - t) := by
      have hsplit : ∑ i : Fin d, q i * (lam i - t) =
          ∑ i ∈ S, q i * (lam i - t) + ∑ i ∈ Sᶜ, q i * (lam i - t) :=
        (Finset.sum_add_sum_compl S _).symm
      have h1 : ∑ i : Fin d, q i * (lam i - t) = (∑ i : Fin d, q i * lam i) - (k : ℝ) * t := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hqsum]
      have h2 : ∑ i ∈ S, (lam i - t) = vectorPrefix lam k - (k : ℝ) * t := by
        simp only [vectorPrefix, S, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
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
      (P * H).trace.re = vectorPrefix (decreasingSort hH.eigenvalues) k := by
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
        U * (D * diagonal (fun i ↦ (decreasingSort hH.eigenvalues i : ℂ))) * Uᴴ := by
      conv_lhs => rw [hHU]
      simp only [P]
      calc (U * D * Uᴴ) *
              (U * diagonal (fun i ↦ (decreasingSort hH.eigenvalues i : ℂ)) * Uᴴ)
          = U * D * (Uᴴ * U) *
              diagonal (fun i ↦ (decreasingSort hH.eigenvalues i : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (D * diagonal (fun i ↦ (decreasingSort hH.eigenvalues i : ℂ))) * Uᴴ := by
              rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace]
    simp only [D, diagonal_mul_diagonal, Matrix.diag_apply, diagonal_apply_eq, Complex.re_sum,
      vectorPrefix]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-- **Ky Fan eigenvalue subadditivity:** for Hermitian `A, B` and `k ≤ d`,
`∑_{i < k} λ_i↓(A + B) ≤ ∑_{i < k} λ_i↓(A) + ∑_{i < k} λ_i↓(B)`. -/
theorem IsHermitian.vectorPrefix_decreasingSort_eigenvalues_add_le
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {k : ℕ} (hk : k ≤ d) :
    vectorPrefix (decreasingSort (hA.add hB).eigenvalues) k ≤
      vectorPrefix (decreasingSort hA.eigenvalues) k +
        vectorPrefix (decreasingSort hB.eigenvalues) k := by
  obtain ⟨P, hP0, hP1, _, hPtr, hPeq⟩ := (hA.add hB).exists_proj_re_trace_mul_eq_vectorPrefix hk
  rw [← hPeq, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (hA.re_trace_proj_mul_le_vectorPrefix hP0 hP1 hk hPtr)
    (hB.re_trace_proj_mul_le_vectorPrefix hP0 hP1 hk hPtr)

/-! ### Singular values and prefix sums of Hermitian matrices -/

private lemma exists_subset_sum_eq_vectorPrefix_abs (v : Fin d → ℝ) {k : ℕ} (hk : k ≤ d) :
    ∃ S : Finset (Fin d), S.card = k ∧
      vectorPrefix (decreasingSort (fun i ↦ |v i|)) k = ∑ i ∈ S, |v i| := by
  let σ := decreasingPerm (fun i ↦ |v i|)
  have hinj : Function.Injective (fun r : Fin k ↦ σ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) :=
    fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val (σ.injective h))
  let S : Finset (Fin d) := Finset.univ.image fun r : Fin k ↦ σ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩
  refine ⟨S, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin], ?_⟩
  rw [Finset.sum_image fun a _ b _ h ↦ hinj h]
  simp only [vectorPrefix]
  refine (Finset.sum_nbij (fun r : Fin k ↦ (⟨r.val, lt_of_lt_of_le r.isLt hk⟩ : Fin d))
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
    (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩

private lemma decreasingSort_singularValues_of_isHermitian {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) :
    decreasingSort (singularValues H) =
      decreasingSort (fun i ↦ |decreasingSort hH.eigenvalues i|) := by
  set lam : Fin d → ℝ := decreasingSort hH.eigenvalues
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
      decreasingSort (fun i ↦ √(v i)) = fun i ↦ √(decreasingSort v i) := by
    have hanti : Antitone (fun i ↦ √(decreasingSort v i)) :=
      fun a b hab ↦ Real.sqrt_le_sqrt (antitone_decreasingSort v hab)
    have hcomp : (fun i ↦ √(decreasingSort v i)) =
        (fun i ↦ √(v i)) ∘ decreasingPerm v := rfl
    rw [← decreasingSort_comp_perm _ (decreasingPerm v), ← hcomp,
      decreasingSort_eq_self hanti]
  have h1 := hsqrt_sort (posSemidef_conjTranspose_mul_self H).isHermitian.eigenvalues
  have h2 := hsqrt_sort (fun i ↦ lam i ^ 2)
  have h3 : (fun i ↦ √(lam i ^ 2)) = fun i ↦ |lam i| := funext fun i ↦ Real.sqrt_sq_eq_abs _
  change decreasingSort
      (fun i ↦ √((posSemidef_conjTranspose_mul_self H).isHermitian.eigenvalues i)) = _
  rw [h1, hsq_sort, ← h2, h3]

private lemma decreasingSort_eigenvalues_neg {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (i : Fin d) :
    decreasingSort hH.neg.eigenvalues i = -decreasingSort hH.eigenvalues i.rev := by
  set lam : Fin d → ℝ := decreasingSort hH.eigenvalues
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
    neg_le_neg (antitone_decreasingSort hH.eigenvalues (Fin.rev_le_rev.mpr hab))
  have hsort := hH.neg.decreasingSort_eigenvalues_eq_of_charpoly_prod (fun j ↦ -lam j.rev) hchar
  rw [decreasingSort_eq_self hanti] at hsort
  exact congrFun hsort i

private lemma kyFanNorm_diagonal_real (x : Fin d → ℝ) (k : ℕ) :
    kyFanNorm (diagonal (fun i ↦ (x i : ℂ))) k =
      vectorPrefix (decreasingSort (fun i ↦ |x i|)) k := by
  have hH : (diagonal (fun i ↦ (x i : ℂ))).IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [conjTranspose_apply]
    · simp [conjTranspose_apply, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
  have hsort := hH.decreasingSort_eigenvalues_eq_of_charpoly_prod x (Matrix.charpoly_diagonal _)
  rw [kyFanNorm, decreasingSort_singularValues_of_isHermitian hH, hsort]
  have hc : (fun i ↦ |decreasingSort x i|) = (fun i ↦ |x i|) ∘ decreasingPerm x := rfl
  rw [hc, decreasingSort_comp_perm]

/-! ### Wolf Theorem 8.2(2): Lidskii's upper and lower bounds -/

private lemma sum_prefix_add_sum_suffix_le_abs (u : Fin d → ℝ) {p q : ℕ} (hpq : p + q ≤ d) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < p), u i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < q), (-u j.rev)) ≤
      vectorPrefix (decreasingSort (fun i ↦ |u i|)) (p + q) := by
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
    _ ≤ vectorPrefix (decreasingSort (fun i ↦ |u i|)) (S₁ ∪ S₂).card :=
        sum_le_vectorPrefix_decreasingSort (fun i ↦ |u i|) _
    _ = vectorPrefix (decreasingSort (fun i ↦ |u i|)) (p + q) := by
        rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂]

private lemma decreasingSort_eigenvalues_sub_swap {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin d) :
    decreasingSort (hB.sub hA).eigenvalues i = -decreasingSort (hA.sub hB).eigenvalues i.rev := by
  rw [← decreasingSort_eigenvalues_neg (hA.sub hB)]
  congr 2; abel

/-- If the sum of `x` over every set `T` is at most the sum of the first `|T|` entries of `u`, and
the sum of `-x` at most minus the sum of the last `|T|` entries, then `|x|` is weakly
submajorized by `|u|`. -/
private lemma vectorPrefix_abs_le_of_sum_le (x u : Fin d → ℝ)
    (hpos : ∀ T : Finset (Fin d),
      ∑ i ∈ T, x i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < T.card), u i)
    (hneg : ∀ T : Finset (Fin d),
      ∑ i ∈ T, -x i ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < T.card), -u j.rev)
    {k : ℕ} (hk : k ≤ d) :
    vectorPrefix (decreasingSort fun i ↦ |x i|) k ≤
      vectorPrefix (decreasingSort fun i ↦ |u i|) k := by
  obtain ⟨S, hS, hsum⟩ := exists_subset_sum_eq_vectorPrefix_abs x hk
  have hcard : (S.filter fun i ↦ 0 ≤ x i).card + (S.filter fun i ↦ ¬0 ≤ x i).card = k := by
    rw [Finset.card_filter_add_card_filter_not, hS]
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not S fun i ↦ 0 ≤ x i,
    Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (Finset.mem_filter.mp hi).2,
    Finset.sum_congr rfl fun i hi ↦ abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)]
  refine (add_le_add (hpos _) (hneg _)).trans ?_
  rw [← hcard]
  exact sum_prefix_add_sum_suffix_le_abs u (hcard.trans_le hk)

private lemma sum_decreasingSort_eigenvalues_sub_le {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (T : Finset (Fin d)) :
    ∑ i ∈ T, decreasingSort (hA.sub hB).eigenvalues i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < T.card),
        (decreasingSort hA.eigenvalues i - decreasingSort hB.eigenvalues i.rev) := by
  have h := sum_le_vectorPrefix_decreasingSort (decreasingSort (hA.sub hB).eigenvalues) T
  rw [decreasingSort_eq_self (antitone_decreasingSort _),
    (hA.sub hB).decreasingSort_eigenvalues_eq_of_charpoly (hA.add hB.neg)
      (by rw [sub_eq_add_neg])] at h
  rw [(hA.sub hB).decreasingSort_eigenvalues_eq_of_charpoly (hA.add hB.neg)
    (by rw [sub_eq_add_neg])]
  refine (h.trans (hA.vectorPrefix_decreasingSort_eigenvalues_add_le hB.neg
    (by simpa using Finset.card_le_univ T))).trans_eq ?_
  simp only [vectorPrefix, ← Finset.sum_add_distrib, decreasingSort_eigenvalues_neg hB,
    sub_eq_add_neg]

/-- **Lidskii's upper bound (Wolf Theorem 8.2(2), Equation (8.3)):**
for Hermitian `A, B ∈ M_d(ℂ)` and every unitarily invariant norm `N`,
`N (A - B) ≤ N (E↓(A) - E↑(B))`. -/
theorem IsUnitarilyInvariantNorm.sub_le_diagonal_decreasingSort_sub_increasingSort
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    N (A - B) ≤
      N (diagonal (fun i : Fin d ↦ (decreasingSort hA.eigenvalues i : ℂ)) -
        diagonal (fun i : Fin d ↦ (decreasingSort hB.eigenvalues i.rev : ℂ))) := by
  rw [diagonal_sub]
  simp only [← Complex.ofReal_sub]
  refine hN.le_of_kyFanNorm_le fun k _ hk ↦ ?_
  rw [kyFanNorm, decreasingSort_singularValues_of_isHermitian (hA.sub hB),
    kyFanNorm_diagonal_real]
  refine vectorPrefix_abs_le_of_sum_le _ _ (sum_decreasingSort_eigenvalues_sub_le hA hB)
    (fun T ↦ ?_) hk
  have h := sum_decreasingSort_eigenvalues_sub_le hB hA (T.image Fin.rev)
  simpa only [Finset.sum_image Fin.rev_injective.injOn, Finset.card_image_of_injective _
    Fin.rev_injective, decreasingSort_eigenvalues_sub_swap hA hB, Fin.rev_rev, neg_sub] using h

/-- **Lidskii's perturbation inequality:** for Hermitian `H`, `P` and any subset `I ⊆ Fin d`,
`∑_{j ∈ I} (λ_j↓(H + P) - λ_j↓(H)) ≤ ∑_{r < |I|} λ_r↓(P)`. -/
private theorem IsHermitian.sum_sub_decreasingSort_eigenvalues_le_vectorPrefix
    {H P : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hP : P.IsHermitian)
    (I : Finset (Fin d)) :
    ∑ j ∈ I, (decreasingSort (hH.add hP).eigenvalues j - decreasingSort hH.eigenvalues j) ≤
      vectorPrefix (decreasingSort hP.eigenvalues) I.card := by
  have htr_sum (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.IsHermitian) :
      ∑ j : Fin d, decreasingSort hM.eigenvalues j = M.trace.re := by
    have h1 := congrArg Complex.re hM.trace_eq_sum_eigenvalues
    simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at h1
    rw [h1]
    exact Equiv.sum_comp (decreasingPerm hM.eigenvalues) hM.eigenvalues
  by_cases hId : I.card = d
  · have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hId)
    subst hIuniv
    rw [Finset.sum_sub_distrib, htr_sum _ (hH.add hP), htr_sum _ hH,
      Matrix.trace_add, Complex.add_re, add_sub_cancel_left]
    simp only [vectorPrefix, Finset.card_univ, Fintype.card_fin]
    rw [Finset.filter_true_of_mem fun i _ ↦ i.isLt, htr_sum _ hP]
  · have hIlt : I.card < d := lt_of_le_of_ne (by simpa using Finset.card_le_univ I) hId
    set p : ℕ := I.card
    set t : ℝ := decreasingSort hP.eigenvalues ⟨p, hIlt⟩
    let R : Matrix (Fin d) (Fin d) ℂ := cfc (fun x : ℝ ↦ max (x - t) 0) P
    have hR : R.PosSemidef :=
      nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right _ _)
    have hP_le : P ≤ R + algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) t := by
      have h1 : R + algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) t =
          cfc (fun x : ℝ ↦ max (x - t) 0 + t) P := by
        rw [cfc_add_const t (fun x : ℝ ↦ max (x - t) 0) P
          (P.finite_real_spectrum.continuousOn _) hP.isSelfAdjoint]
      have h2 : P = cfc (fun x : ℝ ↦ x) P :=
        (_root_.cfc_id ℝ P hP.isSelfAdjoint).symm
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
        decreasingSort (hH.add hP).eigenvalues j ≤
          decreasingSort (hH.add hR.isHermitian).eigenvalues j + t := by
      intro j
      have h1 := IsHermitian.decreasingSort_eigenvalues_mono (hH.add hP)
        ((hH.add hR.isHermitian).add ((IsSelfAdjoint.all t).algebraMap _).isHermitian) hHP_le j
      rwa [(hH.add hR.isHermitian).decreasingSort_eigenvalues_add_algebraMap t j] at h1
    have hstep2 : ∀ j : Fin d,
        0 ≤ decreasingSort (hH.add hR.isHermitian).eigenvalues j -
          decreasingSort hH.eigenvalues j := fun j ↦
      sub_nonneg.mpr (IsHermitian.decreasingSort_eigenvalues_mono hH (hH.add hR.isHermitian)
        hHR_ge j)
    have hR_tr : R.trace.re =
        vectorPrefix (decreasingSort hP.eigenvalues) p - (p : ℝ) * t := by
      have hR_eig : ∀ j : Fin d, decreasingSort hR.isHermitian.eigenvalues j =
          max (decreasingSort hP.eigenvalues j - t) 0 := by
        intro j
        have hmono : Monotone (fun x : ℝ ↦ max (x - t) 0) := fun a b hab ↦
          max_le_max_right 0 (sub_le_sub_right hab t)
        simpa [R] using hP.decreasingSort_eigenvalues_cfc_monotone
          (fun x : ℝ ↦ max (x - t) 0) hmono j
      rw [← htr_sum R hR.isHermitian]
      simp_rw [hR_eig]
      let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ j.val < p
      rw [← Finset.sum_add_sum_compl S]
      have hS1 : ∑ j ∈ S, max (decreasingSort hP.eigenvalues j - t) 0 =
          vectorPrefix (decreasingSort hP.eigenvalues) p -
            (p : ℝ) * t := by
        have hScard : (S.card : ℝ) = (p : ℝ) := by exact_mod_cast card_filter_lt hIlt.le
        have hpos : ∀ j ∈ S, max (decreasingSort hP.eigenvalues j - t) 0 =
            decreasingSort hP.eigenvalues j - t := fun j hj ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact max_eq_left (sub_nonneg.mpr
            (antitone_decreasingSort hP.eigenvalues
              (show j ≤ ⟨p, hIlt⟩ from hj.le)))
        rw [Finset.sum_congr rfl hpos, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          hScard]
        rfl
      have hS2 : ∑ j ∈ Sᶜ, max (decreasingSort hP.eigenvalues j - t) 0 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact max_eq_right (sub_nonpos.mpr
          (antitone_decreasingSort hP.eigenvalues
            (show (⟨p, hIlt⟩ : Fin d) ≤ j from hj)))
      rw [hS1, hS2, add_zero]
    calc ∑ j ∈ I, (decreasingSort (hH.add hP).eigenvalues j -
            decreasingSort hH.eigenvalues j)
        ≤ ∑ j ∈ I, ((decreasingSort (hH.add hR.isHermitian).eigenvalues j -
              decreasingSort hH.eigenvalues j) + t) :=
          Finset.sum_le_sum fun j _ ↦ by linarith [hstep1 j]
      _ = (∑ j ∈ I, (decreasingSort (hH.add hR.isHermitian).eigenvalues j -
              decreasingSort hH.eigenvalues j)) + (p : ℝ) * t := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ j : Fin d, (decreasingSort (hH.add hR.isHermitian).eigenvalues j -
              decreasingSort hH.eigenvalues j)) + (p : ℝ) * t :=
          add_le_add
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun j _ _ ↦ hstep2 j)
            le_rfl
      _ = R.trace.re + (p : ℝ) * t := by
          rw [Finset.sum_sub_distrib, htr_sum _ (hH.add hR.isHermitian), htr_sum _ hH,
            Matrix.trace_add, Complex.add_re, add_sub_cancel_left]
      _ = vectorPrefix (decreasingSort hP.eigenvalues) p := by
          linarith [hR_tr]

/-- **Lidskii's lower bound (Wolf Theorem 8.2(2), Equation (8.3)):**
for Hermitian `A, B ∈ M_d(ℂ)` and every unitarily invariant norm `N`,
`N (E↓(A) - E↓(B)) ≤ N (A - B)`. -/
theorem IsUnitarilyInvariantNorm.diagonal_sub_decreasingSort_le
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    N (diagonal (fun i : Fin d ↦ (decreasingSort hA.eigenvalues i : ℂ)) -
        diagonal (fun i : Fin d ↦ (decreasingSort hB.eigenvalues i : ℂ))) ≤
      N (A - B) := by
  have hsum {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
      (T : Finset (Fin d)) :
      ∑ i ∈ T, (decreasingSort hA.eigenvalues i - decreasingSort hB.eigenvalues i) ≤
        vectorPrefix (decreasingSort (hA.sub hB).eigenvalues) T.card := by
    rw [hA.decreasingSort_eigenvalues_eq_of_charpoly (hB.add (hA.sub hB))
      (by rw [add_sub_cancel])]
    exact hB.sum_sub_decreasingSort_eigenvalues_le_vectorPrefix (hA.sub hB) T
  rw [diagonal_sub]
  simp only [← Complex.ofReal_sub]
  refine hN.le_of_kyFanNorm_le fun k _ hk ↦ ?_
  rw [kyFanNorm_diagonal_real, kyFanNorm, decreasingSort_singularValues_of_isHermitian (hA.sub hB)]
  refine vectorPrefix_abs_le_of_sum_le _ _ (hsum hA hB) (fun T ↦ ?_) hk
  simpa only [vectorPrefix, decreasingSort_eigenvalues_sub_swap hA hB, neg_sub] using hsum hB hA T

end Matrix
