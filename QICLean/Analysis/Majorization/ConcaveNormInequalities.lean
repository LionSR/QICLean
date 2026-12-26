/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import QICLean.Analysis.Majorization.KyFanDominance
import QICLean.Analysis.TraceNorm.JordanSupport
import QICLean.Analysis.Majorization.DensityMatrixMajorization
import QICLean.Analysis.Majorization.LidskiiInequalities
import QICLean.Analysis.Majorization.PiecewiseLinearBounds
import QICLean.Algebra.Matrix.MatrixReindex
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Analysis.Majorization.MultiplicativeNormInequalities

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

open Finset Majorization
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
  simp only [blk, reindex_apply, conjTranspose_submatrix, fromBlocks_conjTranspose]

private lemma blk_one : blk (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 1 = 1 := by
  simp only [blk, fromBlocks_one, reindex_apply, submatrix_one_equiv]

private lemma blk_add (P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ S₂ : Matrix (Fin d) (Fin d) ℂ) :
    blk P₁ Q₁ R₁ S₁ + blk P₂ Q₂ R₂ S₂ =
      blk (P₁ + P₂) (Q₁ + Q₂) (R₁ + R₂) (S₁ + S₂) := by
  rw [blk, blk, blk, ← fromBlocks_add]; rfl

private lemma blk_smul (c : ℂ) (P Q R S : Matrix (Fin d) (Fin d) ℂ) :
    c • blk P Q R S = blk (c • P) (c • Q) (c • R) (c • S) := by
  rw [blk, blk, ← fromBlocks_smul]; rfl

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
  simp only [blk, reindex_apply]
  rw [cfc_submatrix_equiv (hP.fromBlocks (conjTranspose_zero) hS), cfc_fromBlocks_diag hP hS]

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
  have hmix : IsRandomUnitaryImage Z D := by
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
        = ∑ i, h (decreasingSort hZ.eigenvalues i) :=
          (Equiv.sum_comp (decreasingPerm hZ.eigenvalues) fun i ↦ h (hZ.eigenvalues i)).symm
      _ = ∑ i, h (decreasingSort hW.eigenvalues i) := by rw [hsort]
      _ = ∑ i, h (hW.eigenvalues i) :=
          Equiv.sum_comp (decreasingPerm hW.eigenvalues) fun i ↦ h (hW.eigenvalues i)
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

private lemma vectorPrefix_eigenvalues_cfc {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) (hfM : (cfc f M).IsHermitian) (k : ℕ) :
    vectorPrefix (decreasingSort hfM.eigenvalues) k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        f (decreasingSort hM.isHermitian.eigenvalues i) := by
  have hmono : Monotone fun x : ℝ ↦ f (max x 0) := fun a b hab ↦
    hf (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
  have hcfc : cfc f M = cfc (fun x : ℝ ↦ f (max x 0)) M :=
    cfc_congr fun x hx ↦ by rw [max_eq_left (spectrum_nonneg_of_nonneg hM.nonneg hx)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := hM.isHermitian.decreasingSort_eigenvalues_cfc_monotone _ hmono i
  rw [max_eq_left (show 0 ≤ decreasingSort hM.isHermitian.eigenvalues i from
    hM.eigenvalues_nonneg _)] at h
  rw [← h]
  congr 2

private lemma re_trace_mul_real_smul (P X : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) :
    (P * c • X).trace.re = c * (P * X).trace.re := by
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

private lemma monotone_hinge (u : ℝ) : Monotone fun x : ℝ ↦ max (x - u) 0 := fun _ _ hab ↦
  max_le_max_right 0 (sub_le_sub_right hab u)

/-- **Kosem's hinge inequality:** for `A, B ≥ 0`, `t ≥ 0`, `k ≤ d`, and `h_t(x) = max (x - t) 0`,
`∑_{i < k} λ_i↓(h_t(A) + h_t(B)) ≤ ∑_{i < k} h_t(λ_i↓(A + B))`. -/
theorem PosSemidef.vectorPrefix_cfc_hinge_add_le {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ d) :
    vectorPrefix
        (decreasingSort
          ((IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t) 0) (a := A)).isHermitian.add
            (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t) 0)
              (a := B)).isHermitian).eigenvalues)
        k ≤
      vectorPrefix
        (decreasingSort
          (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t) 0)
            (a := A + B)).isHermitian.eigenvalues)
        k := by
  let h (u : ℝ) : ℝ → ℝ := fun x ↦ max (x - u) 0
  have hH (u : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) : (cfc (h u) M).IsHermitian :=
    (IsSelfAdjoint.cfc (f := h u) (a := M)).isHermitian
  have hAB := hA.add hB
  set lam : Fin d → ℝ := decreasingSort hAB.isHermitian.eigenvalues
  have hlam : Antitone lam := antitone_decreasingSort _
  change vectorPrefix (decreasingSort ((hH t A).add (hH t B)).eigenvalues) k ≤
    vectorPrefix (decreasingSort (hH t (A + B)).eigenvalues) k
  have hprefix (u : ℝ) : vectorPrefix (decreasingSort (hH u (A + B)).eigenvalues) k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), h u (lam i) :=
    vectorPrefix_eigenvalues_cfc hAB ((monotone_hinge u).monotoneOn _) _ k
  -- If `h_u` vanishes at `λ_i↓(A + B)` for `i ≥ k`, the trace inequality is the claim.
  have htail (u : ℝ) (hu : 0 ≤ u) (hle : ∀ i : Fin d, k ≤ i.val → lam i ≤ u) :
      vectorPrefix (decreasingSort ((hH u A).add (hH u B)).eigenvalues) k ≤
        vectorPrefix (decreasingSort (hH u (A + B)).eigenvalues) k := by
    have hpsd (M : Matrix (Fin d) (Fin d) ℂ) : (cfc (h u) M).PosSemidef :=
      nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right _ _)
    have hconv : ConvexOn ℝ Set.univ (h u) :=
      ((convexOn_id convex_univ).sub (concaveOn_const u convex_univ)).sup
        (convexOn_const 0 convex_univ)
    calc vectorPrefix (decreasingSort ((hH u A).add (hH u B)).eigenvalues) k
        ≤ ∑ i, decreasingSort ((hH u A).add (hH u B)).eigenvalues i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ ↦ ((hpsd A).add (hpsd B)).eigenvalues_nonneg _
      _ = (cfc (h u) A).trace.re + (cfc (h u) B).trace.re := by
          rw [← Complex.add_re, ← Matrix.trace_add,
            ((hH u A).add (hH u B)).trace_eq_sum_eigenvalues, Complex.re_sum]
          exact Equiv.sum_comp (decreasingPerm _) ((hH u A).add (hH u B)).eigenvalues
      _ ≤ (cfc (h u) (A + B)).trace.re :=
          hA.trace_cfc_add_le_of_convexOn hB hconv (max_eq_right (by linarith))
      _ = ∑ i, h u (lam i) := by
          rw [hAB.isHermitian.re_trace_cfc]
          exact (Equiv.sum_comp (decreasingPerm _)
            fun i ↦ h u (hAB.isHermitian.eigenvalues i)).symm
      _ = vectorPrefix (decreasingSort (hH u (A + B)).eigenvalues) k := by
          rw [hprefix]
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
          exact max_eq_right (sub_nonpos.mpr (hle i (by simpa using hi)))
  by_cases hsmall : ∀ i : Fin d, k ≤ i.val → lam i ≤ t
  · exact htail t ht hsmall
  -- Otherwise `t < s = λ_k↓(A + B)`, and `h_t(x) ≤ (1 - t / s) x + (t / s) h_s(x)` for `x ≥ 0`,
  -- with equality for `x ≥ s`; the claim for `h_t` follows from that for `h_s`.
  push Not at hsmall
  obtain ⟨j, hkj, hj⟩ := hsmall
  set s : ℝ := lam ⟨k, hkj.trans_lt j.isLt⟩
  have hts : t < s := hj.trans_le (hlam (show ⟨k, _⟩ ≤ j from hkj))
  have hs : 0 < s := ht.trans_lt hts
  set β : ℝ := t / s
  have hβ : 0 ≤ β := div_nonneg ht hs.le
  have hβ1 : β ≤ 1 := (div_le_one hs).mpr hts.le
  have hβs : β * s = t := div_mul_cancel₀ t hs.ne'
  have hscalar (x : ℝ) (hx : 0 ≤ x) : h t x ≤ (1 - β) * x + β * h s x :=
    max_le (by nlinarith [mul_le_mul_of_nonneg_left (le_max_left (x - s) 0) hβ])
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hβ1) hx) (mul_nonneg hβ (le_max_right _ _)))
  have hmat (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) :
      cfc (h t) M ≤ (1 - β) • M + β • cfc (h s) M := by
    have hrhs : (1 - β) • M + β • cfc (h s) M = cfc (fun x : ℝ ↦ (1 - β) * x + β * h s x) M := by
      rw [cfc_add M (fun x : ℝ ↦ (1 - β) * x) (fun x : ℝ ↦ β * h s x)
          (M.finite_real_spectrum.continuousOn _) (M.finite_real_spectrum.continuousOn _),
        cfc_const_mul_id (1 - β) M hM.isHermitian.isSelfAdjoint,
        cfc_const_mul β (h s) M (M.finite_real_spectrum.continuousOn _)]
    rw [hrhs]
    exact cfc_mono (hf := M.finite_real_spectrum.continuousOn _)
      (hg := M.finite_real_spectrum.continuousOn _)
      fun x hx ↦ hscalar x (spectrum_nonneg_of_nonneg hM.nonneg hx)
  obtain ⟨P, hP0, hP1, -, hPtr, hPeq⟩ :=
    ((hH t A).add (hH t B)).exists_proj_re_trace_mul_eq_vectorPrefix hk
  have hsum : cfc (h t) A + cfc (h t) B ≤
      (1 - β) • (A + B) + β • (cfc (h s) A + cfc (h s) B) :=
    (add_le_add (hmat A hA) (hmat B hB)).trans_eq (by module)
  calc vectorPrefix (decreasingSort ((hH t A).add (hH t B)).eigenvalues) k
      ≤ (1 - β) * (P * (A + B)).trace.re + β * (P * (cfc (h s) A + cfc (h s) B)).trace.re := by
        rw [← hPeq, ← re_trace_mul_real_smul, ← re_trace_mul_real_smul, ← Complex.add_re,
          ← Matrix.trace_add, ← Matrix.mul_add]
        exact hP0.re_trace_mul_le_re_trace_mul hsum
    _ ≤ (1 - β) * vectorPrefix lam k +
          β * vectorPrefix (decreasingSort (hH s (A + B)).eigenvalues) k :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hAB.isHermitian.re_trace_proj_mul_le_vectorPrefix
            hP0 hP1 hk hPtr) (sub_nonneg.mpr hβ1))
          (mul_le_mul_of_nonneg_left
            ((((hH s A).add (hH s B)).re_trace_proj_mul_le_vectorPrefix hP0 hP1 hk hPtr).trans
              (htail s hs.le fun i hi ↦ hlam (show ⟨k, _⟩ ≤ i from hi))) hβ)
    _ = vectorPrefix (decreasingSort (hH t (A + B)).eigenvalues) k := by
        rw [hprefix, hprefix, vectorPrefix, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hge : s ≤ lam i := hlam (show i ≤ ⟨k, _⟩ from (Finset.mem_filter.mp hi).2.le)
        simp only [h, max_eq_left (sub_nonneg.mpr hge),
          max_eq_left (sub_nonneg.mpr (hts.le.trans hge))]
        linarith

/-! ### Wolf Theorem 8.2(4): Kosem and Bourin--Uchiyama inequalities -/

private lemma re_trace_mul_cfc_eq_sum (P : Matrix (Fin d) (Fin d) ℂ)
    {M : Matrix (Fin d) (Fin d) ℂ} {m : ℕ} (c : Fin m → ℝ) (g : Fin m → ℝ → ℝ) (f : ℝ → ℝ)
    (hfg : ∀ x ∈ spectrum ℝ M, f x = ∑ r : Fin m, c r * g r x) :
    (P * cfc f M).trace.re = ∑ r : Fin m, c r * (P * cfc (g r) M).trace.re := by
  have h : cfc f M = ∑ r : Fin m, c r • cfc (g r) M := by
    rw [cfc_congr hfg, ← Finset.sum_fn,
      cfc_sum_univ (fun r x ↦ c r * g r x) M fun _ ↦ M.finite_real_spectrum.continuousOn _]
    exact Finset.sum_congr rfl fun r _ ↦
      cfc_const_mul (c r) (g r) M (M.finite_real_spectrum.continuousOn _)
  rw [h, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp only [re_trace_mul_real_smul]

private lemma exists_finset_spectrum_subset {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ S : Finset ℝ, (∀ x ∈ S, 0 ≤ x) ∧ spectrum ℝ A ⊆ S ∧ spectrum ℝ B ⊆ S ∧
      spectrum ℝ (A + B) ⊆ S := by
  refine ⟨A.finite_real_spectrum.toFinset ∪ B.finite_real_spectrum.toFinset ∪
    (A + B).finite_real_spectrum.toFinset, fun x hx ↦ ?_, fun x hx ↦ by simp [hx],
    fun x hx ↦ by simp [hx], fun x hx ↦ by simp [hx]⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset] at hx
  rcases hx with (hx | hx) | hx
  exacts [spectrum_nonneg_of_nonneg hA.nonneg hx, spectrum_nonneg_of_nonneg hB.nonneg hx,
    spectrum_nonneg_of_nonneg (hA.add hB).nonneg hx]

private lemma PosSemidef.posSemidef_cfc {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef)
    {f : ℝ → ℝ} (hf : ∀ x ≥ 0, 0 ≤ f x) : (cfc f M).PosSemidef :=
  nonneg_iff_posSemidef.mp
    (cfc_nonneg fun x hx ↦ hf x (spectrum_nonneg_of_nonneg hM.nonneg hx))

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
  have hAB := hA.add hB
  obtain ⟨S, hS, hSA, hSB, hSAB⟩ := exists_finset_spectrum_subset hA hB
  obtain ⟨m, c, t, hc, ht, hf⟩ := hf_conv.exists_hinge_representation hf_nn hf0 S hS
  have hfA := hA.posSemidef_cfc hf_nn
  have hfB := hB.posSemidef_cfc hf_nn
  have hfAB := hAB.posSemidef_cfc hf_nn
  refine hN.le_of_kyFanNorm_le fun k _ hk ↦ ?_
  rw [kyFanNorm, kyFanNorm, (hfA.add hfB).decreasingSort_singularValues_eq_eigenvalues,
    hfAB.decreasingSort_singularValues_eq_eigenvalues]
  obtain ⟨P, hP0, hP1, -, hPtr, hPeq⟩ :=
    (hfA.add hfB).isHermitian.exists_proj_re_trace_mul_eq_vectorPrefix hk
  rw [← hPeq, vectorPrefix_eigenvalues_cfc hAB (hf_conv.monotoneOn_of_nonneg_zero hf_nn hf0),
    Matrix.mul_add, Matrix.trace_add, Complex.add_re,
    re_trace_mul_cfc_eq_sum P c (fun r x ↦ max (x - t r) 0) f fun x hx ↦ hf x (hSA hx),
    re_trace_mul_cfc_eq_sum P c (fun r x ↦ max (x - t r) 0) f fun x hx ↦ hf x (hSB hx),
    ← Finset.sum_add_distrib]
  simp only [fun i ↦ hf _ (hSAB (hAB.isHermitian.eigenvalues_mem_spectrum_real
    (decreasingPerm hAB.isHermitian.eigenvalues i))), decreasingSort, Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [← mul_add, ← Finset.mul_sum, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hc r)
  refine (((IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t r) 0) (a := A)).isHermitian.add
    (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t r) 0) (a := B)).isHermitian
      ).re_trace_proj_mul_le_vectorPrefix hP0 hP1 hk hPtr).trans
        ((hA.vectorPrefix_cfc_hinge_add_le hB (ht r) hk).trans_eq ?_)
  exact vectorPrefix_eigenvalues_cfc hAB ((monotone_hinge (t r)).monotoneOn _) _ k

/-- **Wolf Theorem 8.2(4), concave half (Bourin--Uchiyama inequality, Equation (8.4)):**
for every nonnegative concave function `f` on `[0, ∞)`, positive semidefinite `A, B ∈ M_d(ℂ)`,
and unitarily invariant norm `N`, `N (cfc f (A + B)) ≤ N (cfc f A + cfc f B)`. -/
theorem IsUnitarilyInvariantNorm.cfc_add_le_cfc_add_cfc_of_concaveOn
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) :
    N (cfc f (A + B)) ≤ N (cfc f A + cfc f B) := by
  have hAB := hA.add hB
  obtain ⟨S, hS, hSA, hSB, hSAB⟩ := exists_finset_spectrum_subset hA hB
  obtain ⟨m, c, t, hc, ht, hf⟩ := hf_conc.exists_cap_representation hf_nn S hS
  have hfA := hA.posSemidef_cfc hf_nn
  have hfB := hB.posSemidef_cfc hf_nn
  have hfAB := hAB.posSemidef_cfc hf_nn
  refine hN.le_of_kyFanNorm_le fun k _ hk ↦ ?_
  rw [kyFanNorm, kyFanNorm, (hfA.add hfB).decreasingSort_singularValues_eq_eigenvalues,
    hfAB.decreasingSort_singularValues_eq_eigenvalues]
  obtain ⟨P, hP0, hP1, -, hPtr, hPeq⟩ :=
    hAB.isHermitian.exists_proj_re_trace_mul_eq_vectorPrefix hk
  refine le_trans ?_ ((hfA.add hfB).isHermitian.re_trace_proj_mul_le_vectorPrefix hP0 hP1 hk hPtr)
  -- With `cap_r(x) = min x (t r) = x - max (x - t r) 0`, the caps satisfy the claim one by one.
  have hcap (r : Fin m) : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
      min (decreasingSort hAB.isHermitian.eigenvalues i) (t r) ≤
        (P * cfc (fun x : ℝ ↦ min x (t r)) A).trace.re +
          (P * cfc (fun x : ℝ ↦ min x (t r)) B).trace.re := by
    have hmin (x : ℝ) : min x (t r) = x - max (x - t r) 0 := by
      rcases le_total x (t r) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [min_eq_right h, max_eq_left (by linarith), sub_sub_cancel]
    have hsub (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) :
        cfc (fun x : ℝ ↦ min x (t r)) M = M - cfc (fun x : ℝ ↦ max (x - t r) 0) M := by
      simp only [hmin]
      rw [cfc_sub (fun x : ℝ ↦ x) (fun x : ℝ ↦ max (x - t r) 0) M
        (M.finite_real_spectrum.continuousOn _) (M.finite_real_spectrum.continuousOn _),
        cfc_id' ℝ M hM.isHermitian.isSelfAdjoint]
    have hhinge := (((IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t r) 0)
      (a := A)).isHermitian.add (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (x - t r) 0)
        (a := B)).isHermitian).re_trace_proj_mul_le_vectorPrefix hP0 hP1 hk hPtr).trans
          (hA.vectorPrefix_cfc_hinge_add_le hB (ht r) hk)
    rw [vectorPrefix_eigenvalues_cfc hAB ((monotone_hinge (t r)).monotoneOn _)] at hhinge
    rw [hsub A hA, hsub B hB]
    simp only [hmin, Finset.sum_sub_distrib]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re, vectorPrefix] at hhinge hPeq ⊢
    linarith
  have hf_mat (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) (hSM : spectrum ℝ M ⊆ S) :
      (P * cfc f M).trace.re =
        k * f 0 + ∑ r, c r * (P * cfc (fun x : ℝ ↦ min x (t r)) M).trace.re := by
    rw [← re_trace_mul_cfc_eq_sum P c (fun r x ↦ min x (t r)) (fun x ↦ f x - f 0)
      fun x hx ↦ by rw [hf x (hSM hx)]; ring]
    rw [cfc_sub f (fun _ ↦ f 0) M (M.finite_real_spectrum.continuousOn _)
      (M.finite_real_spectrum.continuousOn _), cfc_const (f 0) M hM.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
      re_trace_mul_real_smul, Matrix.mul_one, hPtr]
    ring
  rw [vectorPrefix_eigenvalues_cfc hAB (hf_conc.monotoneOn_of_nonneg hf_nn), Matrix.mul_add,
    Matrix.trace_add, Complex.add_re, hf_mat A hA hSA, hf_mat B hB hSB]
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        f (decreasingSort hAB.isHermitian.eigenvalues i)
      = k * f 0 + ∑ r, c r * ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
          min (decreasingSort hAB.isHermitian.eigenvalues i) (t r) := by
        have hval (i : Fin d) := hf (decreasingSort hAB.isHermitian.eigenvalues i)
          (hSAB (hAB.isHermitian.eigenvalues_mem_spectrum_real _))
        simp only [hval, Finset.mul_sum]
        rw [Finset.sum_add_distrib, Finset.sum_const, Fin.card_filter_val_lt, min_eq_right hk,
          nsmul_eq_mul, Finset.sum_comm]
    _ ≤ k * f 0 + ∑ r, c r * ((P * cfc (fun x : ℝ ↦ min x (t r)) A).trace.re +
          (P * cfc (fun x : ℝ ↦ min x (t r)) B).trace.re) := by
        gcongr with r
        exacts [hc r, hcap r]
    _ ≤ _ := by
        simp only [mul_add, Finset.sum_add_distrib]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hf_nn 0 le_rfl)]

end Matrix
