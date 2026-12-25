/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.ClusterExpansion.ThermalCovariance
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import QICLean.Analysis.TraceInequality.TraceMulBound

/-!
# The cluster expansion for commuting terms

For pairwise commuting Hermitian matrices `z_k` with `‖z_k‖ ≤ b`, write
`e^{z_k} = e^{-b} + F_k` with `F_k ≥ 0` and expand `∏_k e^{z_k}`. The products of the `F_k` are
positive, so the terms of the expansion form a positive measure on the sets of terms: a term `k` in
the set is *open*, and it contributes `F_k`. Since `F_k ≤ (1 - e^{-2b}) e^{z_k}`, the terms of a
set `C` are all open with weight at most `(1 - e^{-2b})^{|C|} Tr ∏_k e^{z_k}`. If the trace
`Tr(M ∏_{k ∈ D} e^{z_k})` vanishes for all sets `D` without a large cluster, only the sets of open
terms with a large cluster contribute to `Tr(M ∏_k e^{z_k})`, and a union bound over the large
connected sets gives the estimate. No exponential of a sum over clusters occurs.

## Main results

* `ClusterExpansion.norm_trace_mul_exp_sum_le_of_commute`: the bound by the large connected sets.
* `ClusterExpansion.norm_thermalCovarianceNumerator_le_of_commute`: the covariance, by the bound on
  two copies of the system.
-/

@[expose] public section

open scoped Matrix ComplexOrder IsMulCommutative Kronecker MatrixOrder Matrix.Norms.L2Operator
open Finset Matrix

namespace ClusterExpansion

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

section CommRing

variable {R : Type*} [CommRing R] [Algebra ℝ R] (φ : R →ₐ[ℝ] Matrix ι ι ℂ)

private theorem map_mul_nonneg {x y : R} (hx : 0 ≤ φ x) (hy : 0 ≤ φ y) : 0 ≤ φ (x * y) := by
  rw [map_mul]
  exact Commute.mul_nonneg hx hy (by rw [Commute, SemiconjBy, ← map_mul, mul_comm, map_mul])

omit [DecidableEq κ] in
private theorem map_prod_nonneg {f : κ → R} (hf : ∀ k, 0 ≤ φ (f k)) (C : Finset κ) :
    0 ≤ φ (∏ k ∈ C, f k) := by
  classical
  induction C using Finset.induction_on with
  | empty => rw [prod_empty, map_one]; exact zero_le_one
  | insert k C hk ih => rw [prod_insert hk]; exact map_mul_nonneg φ (hf k) ih

omit [DecidableEq κ] in
/-- If `0 ≤ f_k ≤ p g_k`, then `∏_{k ∈ C} f_k ≤ p^{|C|} ∏_{k ∈ C} g_k`. -/
private theorem map_prod_le {f g : κ → R} {p : ℝ} (hp : 0 ≤ p) (hf : ∀ k, 0 ≤ φ (f k))
    (hg : ∀ k, 0 ≤ φ (g k)) (hfg : ∀ k, 0 ≤ φ (p • g k - f k)) (C : Finset κ) :
    0 ≤ φ (p ^ #C • ∏ k ∈ C, g k - ∏ k ∈ C, f k) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert k C hk ih =>
    have h : p ^ #(insert k C) • ∏ j ∈ insert k C, g j - ∏ j ∈ insert k C, f j =
        p ^ #C • ((p • g k - f k) * ∏ j ∈ C, g j) +
          f k * (p ^ #C • ∏ j ∈ C, g j - ∏ j ∈ C, f j) := by
      rw [prod_insert hk, prod_insert hk, card_insert_of_notMem hk]
      simp only [Algebra.smul_def, map_pow]
      ring
    rw [h, map_add, map_smul]
    exact add_nonneg (smul_nonneg (by positivity)
      (map_mul_nonneg φ (hfg k) (map_prod_nonneg φ hg C))) (map_mul_nonneg φ (hf k) ih)

variable [Fintype κ]

private theorem trace_re_nonneg {x : R} (hx : 0 ≤ φ x) : 0 ≤ (φ x).trace.re :=
  (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp hx).trace_nonneg).1

/-- The bound by large connected sets in a commutative ring of matrices. -/
private theorem norm_trace_mul_prod_le (G : SimpleGraph κ) [DecidableRel G.Adj]
    {large : Finset κ → Prop} (hlarge : ∀ C C', C ⊆ C' → large C → large C') {g : κ → R}
    {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) (hg : ∀ k, 0 ≤ φ (g k))
    (hf : ∀ k, 0 ≤ φ (g k - algebraMap ℝ R t))
    (hfg : ∀ k, 0 ≤ φ (p • g k - (g k - algebraMap ℝ R t))) (M : Matrix ι ι ℂ)
    (hvan : ∀ D, NoLargeCluster G large D → (M * φ (∏ k ∈ D, g k)).trace = 0) :
    ‖(M * φ (∏ k, g k)).trace‖ ≤
      ‖M‖ * (∑ C ∈ largeConnected G large, p ^ #C) * (φ (∏ k, g k)).trace.re := by
  classical
  set f : κ → R := fun k ↦ g k - algebraMap ℝ R t with hfdef
  -- The weight of the set `E` of open terms.
  set a : Finset κ → ℝ := fun E ↦ t ^ #Eᶜ * (φ (∏ k ∈ E, f k)).trace.re with ha
  have ha0 : ∀ E, 0 ≤ a E := fun E ↦
    mul_nonneg (by positivity) (trace_re_nonneg φ (map_prod_nonneg φ hf E))
  have hexpand : ∏ k, g k = ∑ E : Finset κ, t ^ #Eᶜ • ∏ k ∈ E, f k := by
    have h := prod_add f (fun _ ↦ algebraMap ℝ R t) univ
    simp only [hfdef, sub_add_cancel, powerset_univ, prod_const] at h
    rw [h]
    refine sum_congr rfl fun E _ ↦ ?_
    rw [Algebra.smul_def, map_pow, mul_comm, compl_eq_univ_sdiff]
  -- Sets of open terms without a large cluster do not contribute.
  have hzero : ∀ E, NoLargeCluster G large E → (M * φ (∏ k ∈ E, f k)).trace = 0 := fun E hE ↦ by
    have h : ∏ k ∈ E, f k = ∑ D ∈ E.powerset, (-t) ^ #(E \ D) • ∏ k ∈ D, g k := by
      simp only [hfdef, sub_eq_add_neg]
      rw [prod_add]
      refine sum_congr rfl fun D _ ↦ ?_
      rw [prod_const, Algebra.smul_def, map_pow, map_neg, mul_comm]
    rw [h, map_sum, Matrix.mul_sum, trace_sum]
    refine sum_eq_zero fun D hD ↦ ?_
    rw [map_smul, Matrix.mul_smul, trace_smul, hvan D (hE.mono G hlarge (mem_powerset.1 hD)),
      smul_zero]
  -- The total weight of the sets of open terms containing `C`.
  have hC : ∀ C : Finset κ, ∑ E with C ⊆ E, a E ≤ p ^ #C * (φ (∏ k, g k)).trace.re := fun C ↦ by
    have h : (∏ k ∈ C, f k) * ∏ k ∈ Cᶜ, g k = ∑ E with C ⊆ E, t ^ #Eᶜ • ∏ k ∈ E, f k := by
      have h1 := prod_add f (fun k ↦ if k ∈ C then 0 else algebraMap ℝ R t) univ
      rw [← prod_mul_prod_compl C] at h1
      rw [prod_congr rfl fun k (hk : k ∈ C) ↦ by rw [ite_eq_left hk, add_zero],
        prod_congr rfl fun k (hk : k ∈ Cᶜ) ↦ by
          rw [ite_eq_right (mem_compl.1 hk), hfdef, sub_add_cancel]] at h1
      rw [h1, powerset_univ, sum_filter]
      refine sum_congr rfl fun E _ ↦ ?_
      split_ifs with hCE
      · rw [prod_congr rfl fun k hk ↦ ite_eq_right fun h ↦ (mem_sdiff.1 hk).2 (hCE h), prod_const,
          Algebra.smul_def, map_pow, mul_comm, compl_eq_univ_sdiff]
      · obtain ⟨k, hkC, hkE⟩ := not_subset.1 hCE
        rw [prod_eq_zero (i := k) (mem_sdiff.2 ⟨mem_univ k, hkE⟩) (by rw [ite_eq_left hkC]),
          mul_zero]
    have h2 : ∑ E with C ⊆ E, a E = (φ ((∏ k ∈ C, f k) * ∏ k ∈ Cᶜ, g k)).trace.re := by
      rw [h, map_sum, trace_sum, Complex.re_sum]
      refine sum_congr rfl fun E _ ↦ ?_
      rw [map_smul, trace_smul, Complex.smul_re, smul_eq_mul]
    have h3 := trace_re_nonneg φ (map_mul_nonneg φ (map_prod_le φ hp hf hg hfg C)
      (map_prod_nonneg φ hg Cᶜ))
    rw [sub_mul, smul_mul_assoc, prod_mul_prod_compl, map_sub, map_smul, trace_sub, trace_smul,
      Complex.sub_re, Complex.smul_re, smul_eq_mul] at h3
    rw [h2]
    linarith
  have hterm : ∀ E, ‖(M * φ (t ^ #Eᶜ • ∏ k ∈ E, f k)).trace‖ ≤
      ‖M‖ * ∑ C ∈ largeConnected G large with C ⊆ E, a E := fun E ↦ by
    by_cases hE : NoLargeCluster G large E
    · rw [map_smul, Matrix.mul_smul, trace_smul, hzero E hE, smul_zero, norm_zero]
      exact mul_nonneg (norm_nonneg _) (sum_nonneg fun _ _ ↦ ha0 E)
    · simp only [NoLargeCluster, not_forall, not_not] at hE
      obtain ⟨C, hCl, hl⟩ := hE
      have h1 : a E ≤ ∑ C ∈ largeConnected G large with C ⊆ E, a E :=
        single_le_sum (f := fun _ ↦ a E) (fun _ _ ↦ ha0 E)
          (mem_filter.2 ⟨(mem_largeConnected G).2 ⟨hCl.2.1, hl⟩, hCl.1⟩)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      have h2 := (Matrix.nonneg_iff_posSemidef.mp (map_prod_nonneg φ hf E)).norm_trace_mul_le M
      rw [map_smul, Matrix.mul_smul, trace_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        trace_mul_comm]
      calc _ ≤ t ^ #Eᶜ * ((φ (∏ k ∈ E, f k)).trace.re * ‖M‖) := by gcongr
        _ = _ := by rw [ha]; ring
  calc _ = ‖∑ E : Finset κ, (M * φ (t ^ #Eᶜ • ∏ k ∈ E, f k)).trace‖ := by
        rw [← trace_sum, ← Matrix.mul_sum, ← map_sum, ← hexpand]
    _ ≤ ∑ E : Finset κ, ‖M‖ * ∑ C ∈ largeConnected G large with C ⊆ E, a E :=
        norm_sum_le_of_le _ fun E _ ↦ hterm E
    _ = ‖M‖ * ∑ C ∈ largeConnected G large, ∑ E with C ⊆ E, a E := by
        rw [← mul_sum]
        simp only [sum_filter]
        rw [sum_comm]
    _ ≤ ‖M‖ * ∑ C ∈ largeConnected G large, p ^ #C * (φ (∏ k, g k)).trace.re := by
        gcongr with C _
        exact hC C
    _ = _ := by rw [← sum_mul, mul_assoc]

end CommRing

variable [Fintype κ]

/-- **The bound by large clusters for commuting terms.** Let `z_k` be pairwise commuting Hermitian
matrices with `‖z_k‖ ≤ b`, and let largeness of a set of terms pass to larger sets. If
`Tr(M e^{∑_{k ∈ D} z_k}) = 0` for every set `D` without a large cluster, then
`|Tr(M e^{∑_k z_k})| ≤ ‖M‖ (∑_C (1 - e^{-2b})^{|C|}) Tr e^{∑_k z_k}`, with `C` over the large
connected sets. -/
theorem norm_trace_mul_exp_sum_le_of_commute (G : SimpleGraph κ) [DecidableRel G.Adj]
    {large : Finset κ → Prop} (hlarge : ∀ C C', C ⊆ C' → large C → large C')
    {z : κ → Matrix ι ι ℂ} (hz : ∀ k, (z k).IsHermitian) (hcomm : ∀ j k, Commute (z j) (z k))
    {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ k, ‖z k‖ ≤ b) (M : Matrix ι ι ℂ)
    (hvan : ∀ D, NoLargeCluster G large D → (M * NormedSpace.exp (∑ k ∈ D, z k)).trace = 0) :
    ‖(M * NormedSpace.exp (∑ k, z k)).trace‖ ≤
      ‖M‖ * (∑ C ∈ largeConnected G large, (1 - Real.exp (-(2 * b))) ^ #C) *
        (NormedSpace.exp (∑ k, z k)).trace.re := by
  let S : Subalgebra ℝ (Matrix ι ι ℂ) := Algebra.adjoin ℝ (Set.range fun k ↦ NormedSpace.exp (z k))
  have hS : (Set.range fun k ↦ NormedSpace.exp (z k)).Pairwise Commute := by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ -
    exact (hcomm j k).exp
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℝ hS
  let g : κ → S := fun k ↦ ⟨NormedSpace.exp (z k), Algebra.subset_adjoin ⟨k, rfl⟩⟩
  have hprod : ∀ D : Finset κ, S.val (∏ k ∈ D, g k) = NormedSpace.exp (∑ k ∈ D, z k) := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => rw [prod_empty, sum_empty, map_one, NormedSpace.exp_zero]
    | insert k D hk ih =>
      rw [prod_insert hk, sum_insert hk, map_mul, ih,
        Matrix.exp_add_of_commute _ _ (Commute.sum_right _ _ _ fun j _ ↦ hcomm k j)]
      rfl
  have hspec : ∀ k, ∀ x ∈ spectrum ℝ (z k), |x| ≤ b := fun k x hx ↦
    (spectrum.norm_le_norm_of_mem hx).trans (hb k)
  have hlow : ∀ k, algebraMap ℝ (Matrix ι ι ℂ) (Real.exp (-b)) ≤ NormedSpace.exp (z k) := fun k ↦ by
    rw [← CFC.real_exp_eq_normedSpace_exp (hz k).isSelfAdjoint]
    exact algebraMap_le_cfc _ _ _ (fun x hx ↦ Real.exp_le_exp.2 (abs_le.1 (hspec k x hx)).1)
      (by fun_prop) (hz k).isSelfAdjoint
  have hup : ∀ k, NormedSpace.exp (z k) ≤ algebraMap ℝ (Matrix ι ι ℂ) (Real.exp b) := fun k ↦ by
    rw [← CFC.real_exp_eq_normedSpace_exp (hz k).isSelfAdjoint]
    exact cfc_le_algebraMap _ _ _ (fun x hx ↦ Real.exp_le_exp.2 (abs_le.1 (hspec k x hx)).2)
      (by fun_prop) (hz k).isSelfAdjoint
  simp only [Algebra.algebraMap_eq_smul_one] at hlow hup
  have hG : ∀ k, 0 ≤ NormedSpace.exp (z k) := fun k ↦
    (smul_nonneg (Real.exp_pos (-b)).le zero_le_one).trans (hlow k)
  simp only [← hprod] at hvan ⊢
  refine norm_trace_mul_prod_le S.val G hlarge (Real.exp_pos (-b)).le
    (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))) hG (fun k ↦ ?_) (fun k ↦ ?_) M hvan
  · change 0 ≤ NormedSpace.exp (z k) - algebraMap ℝ (Matrix ι ι ℂ) (Real.exp (-b))
    rw [Algebra.algebraMap_eq_smul_one]
    exact sub_nonneg.2 (hlow k)
  · change 0 ≤ (1 - Real.exp (-(2 * b))) • NormedSpace.exp (z k) -
      (NormedSpace.exp (z k) - algebraMap ℝ (Matrix ι ι ℂ) (Real.exp (-b)))
    have h := smul_nonneg (Real.exp_pos (-(2 * b))).le (sub_nonneg.2 (hup k))
    rw [smul_sub, smul_smul, ← Real.exp_add, show -(2 * b) + b = -b by ring] at h
    rw [Algebra.algebraMap_eq_smul_one, sub_smul, one_smul]
    convert h using 1
    abel

/-- **Decay of the covariance for commuting terms.** Let `y_k` be pairwise commuting Hermitian
matrices with `‖y_k‖ ≤ c`, and let largeness of a set of terms pass to larger sets. If the
covariance of `A` and `B` vanishes on every set of terms without a large cluster, then on the set
of all terms
`|Tr(A B e^Y) Tr e^Y - Tr(A e^Y) Tr(B e^Y)| ≤ 2 ‖A‖ ‖B‖ (Tr e^Y)² ∑_C (1 - e^{-4c})^{|C|}`, with
`C` over the large connected sets. -/
theorem norm_thermalCovarianceNumerator_le_of_commute (G : SimpleGraph κ) [DecidableRel G.Adj]
    {large : Finset κ → Prop} (hlarge : ∀ C C', C ⊆ C' → large C → large C')
    {y : κ → Matrix ι ι ℂ} (hherm : ∀ k, (y k).IsHermitian)
    (hcomm : ∀ j k, Commute (y j) (y k)) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ k, ‖y k‖ ≤ c)
    (A B : Matrix ι ι ℂ)
    (hvan : ∀ D, NoLargeCluster G large D → thermalCovarianceNumerator y 0 1 A B D = 0) :
    ‖thermalCovarianceNumerator y 0 1 A B univ‖ ≤
      2 * ‖A‖ * ‖B‖ * (NormedSpace.exp (∑ k, y k)).trace.re ^ 2 *
        ∑ C ∈ largeConnected G large, (1 - Real.exp (-(4 * c))) ^ #C := by
  let M := (A ⊗ₖ (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ A) *
    (B ⊗ₖ (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ B)
  have hM : ‖M‖ ≤ 2 * ‖A‖ * (2 * ‖B‖) := (norm_mul_le _ _).trans
    (mul_le_mul (norm_kronecker_one_sub_le A) (norm_kronecker_one_sub_le B) (norm_nonneg _)
      (by positivity))
  have htr : ∀ S : Finset κ, (M * NormedSpace.exp
      (∑ k ∈ S, (y k ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ y k))).trace =
        2 * thermalCovarianceNumerator y 0 1 A B S := fun S ↦ by
    rw [← trace_doubled_eq y (zero_add 1), zero_smul, one_smul, NormedSpace.exp_zero,
      Matrix.mul_one, ← Matrix.mul_assoc]
  have hdc : ∀ j k, Commute (y j ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ y j)
      (y k ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ y k) := fun j k ↦ by
    simp only [Commute, SemiconjBy, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, (hcomm j k).eq]
    abel
  have h := norm_trace_mul_exp_sum_le_of_commute G hlarge
    (z := fun k ↦ y k ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ y k)
    (fun k ↦ isHermitian_doubled (hherm k)) hdc (b := 2 * c) (by positivity)
    (fun k ↦ (norm_doubled_le (y k)).trans (by linarith [hc k])) M
    fun D hD ↦ by rw [htr, hvan D hD, mul_zero]
  rw [htr, trace_re_exp_sum_doubled hherm, norm_mul, Complex.norm_ofNat,
    show 2 * (2 * c) = 4 * c by ring] at h
  have hS : 0 ≤ ∑ C ∈ largeConnected G large, (1 - Real.exp (-(4 * c))) ^ #C :=
    sum_nonneg fun C _ ↦ pow_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))) _
  have h' := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hS) (sq_nonneg _))
  linarith

end ClusterExpansion
