/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Hermitian.OrthogonalProjection
public import Mathlib.LinearAlgebra.Matrix.Rank
import QICLean.Algebra.Combinatorics.FiniteCauchySchwarz
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Order.DensityMatrix
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Analysis.Projection.PosSemidefSupport
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.PosDef
import QICLean.Algebra.Hermitian.EigenvalueTracePower

/-!
# Trace-square and purity equality criteria

This file proves two spectral equality criteria for finite complex matrices. For a
Hermitian matrix, the square of the trace is at most the dimension times the trace
of the square, with equality precisely for scalar matrices. For a positive
semidefinite matrix of Hilbert--Schmidt norm one, the trace is at least one, with
equality precisely for rank-one orthogonal projections.

## Main results

* `Matrix.IsHermitian.trace_re_sq_le_card_mul_trace_sq_re`
* `Matrix.IsHermitian.trace_re_sq_eq_card_mul_trace_sq_re_iff`
* `Matrix.PosSemidef.one_le_trace_re_of_trace_sq_eq_one`
* `Matrix.PosSemidef.trace_re_eq_one_iff_isRankOneOrthogonalProjection`

## References

* Wolf, *Quantum Channels & Operations*, Chapter 2, Proposition "SIC POVMs",
  equations (2.31)--(2.32); `Notes/WolfNoteTexSource/ch02_representations.tex`,
  lines 802--815
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators

variable {D : ℕ}

/-- A rank-one orthogonal projection is a Hermitian idempotent matrix of rank one.

Source: Wolf, *Quantum Channels & Operations*, Chapter 2, Proposition "SIC POVMs";
`Notes/WolfNoteTexSource/ch02_representations.tex`, lines 807--815. -/
def IsRankOneOrthogonalProjection (P : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  IsOrthogonalProjection P ∧ P.rank = 1

namespace Matrix

private theorem IsHermitian.trace_re_eq_sum_eigenvalues
    {Q : Matrix (Fin D) (Fin D) ℂ} (hQ : Q.IsHermitian) :
    Q.trace.re = ∑ i, hQ.eigenvalues i := by
  rw [hQ.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp

private theorem IsHermitian.trace_sq_re_eq_sum_eigenvalues_sq
    {Q : Matrix (Fin D) (Fin D) ℂ} (hQ : Q.IsHermitian) :
    (Q ^ 2).trace.re = ∑ i, (hQ.eigenvalues i) ^ 2 := by
  rw [hQ.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (congrArg Complex.re (Complex.ofReal_pow (hQ.eigenvalues i) 2)).symm

/-- For a Hermitian matrix, the square of its real trace is at most the dimension
times the real trace of its square.

Source: Wolf, *Quantum Channels & Operations*, Chapter 2, Proposition "SIC POVMs",
equations (2.31)--(2.32); `Notes/WolfNoteTexSource/ch02_representations.tex`,
lines 802--815. -/
theorem IsHermitian.trace_re_sq_le_card_mul_trace_sq_re
    {Q : Matrix (Fin D) (Fin D) ℂ} (hQ : Q.IsHermitian) :
    Q.trace.re ^ 2 ≤ D * (Q ^ 2).trace.re := by
  rw [hQ.trace_re_eq_sum_eigenvalues, hQ.trace_sq_re_eq_sum_eigenvalues_sq]
  simpa using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := hQ.eigenvalues))

/-- Equality in the Hermitian trace-square inequality holds precisely for real
scalar multiples of the identity.

Source: Wolf, *Quantum Channels & Operations*, Chapter 2, Proposition "SIC POVMs",
equations (2.31)--(2.32); `Notes/WolfNoteTexSource/ch02_representations.tex`,
lines 802--815. -/
theorem IsHermitian.trace_re_sq_eq_card_mul_trace_sq_re_iff
    {Q : Matrix (Fin D) (Fin D) ℂ} (hQ : Q.IsHermitian) :
    Q.trace.re ^ 2 = D * (Q ^ 2).trace.re ↔
      ∃ r : ℝ, Q = (r : ℂ) • 1 := by
  constructor
  · intro heq
    have heq' : (∑ i, hQ.eigenvalues i) ^ 2 = D * ∑ i, (hQ.eigenvalues i) ^ 2 := by
      rw [← hQ.trace_re_eq_sum_eigenvalues, ← hQ.trace_sq_re_eq_sum_eigenvalues_sq]
      exact heq
    have hconst : ∀ i : Fin D, ∀ j : Fin D, hQ.eigenvalues i = hQ.eigenvalues j := by
      have h := (Finset.sq_sum_eq_card_mul_sum_sq_iff
        (s := Finset.univ) (f := hQ.eigenvalues)).mp (by simpa using heq')
      exact fun i j ↦ h i (Finset.mem_univ i) j (Finset.mem_univ j)
    cases isEmpty_or_nonempty (Fin D) with
    | inl hD =>
        refine ⟨0, Subsingleton.elim _ _⟩
    | inr hD =>
        let i : Fin D := Classical.choice hD
        refine ⟨hQ.eigenvalues i, ?_⟩
        let U := hQ.eigenvectorUnitary
        let Δ : Matrix (Fin D) (Fin D) ℂ :=
          Matrix.diagonal (RCLike.ofReal ∘ hQ.eigenvalues)
        have hspec : Q = (Unitary.conjStarAlgAut ℂ (Matrix (Fin D) (Fin D) ℂ) U) Δ := by
          simpa [Δ, U] using hQ.spectral_theorem
        have hΔ : Δ = (hQ.eigenvalues i : ℂ) • 1 := by
          ext j k
          by_cases hjk : j = k
          · subst k
            simp [Δ, hconst j i]
          · simp [Δ, hjk]
        calc
          Q = (Unitary.conjStarAlgAut ℂ (Matrix (Fin D) (Fin D) ℂ) U) Δ := hspec
          _ = (hQ.eigenvalues i : ℂ) • 1 := by rw [hΔ]; simp
  · rintro ⟨r, rfl⟩
    simp only [Complex.coe_smul, trace_smul, trace_one, Fintype.card_fin,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.natCast_re,
      Complex.ofReal_im, Complex.natCast_im, mul_zero, sub_zero, pow_two,
      Algebra.mul_smul_comm, mul_one, Complex.mul_im, zero_mul, add_zero]
    ring

/-- A positive semidefinite matrix whose squared trace norm is one has trace at
least one.

Source: Wolf, *Quantum Channels & Operations*, Chapter 2, Proposition "SIC POVMs",
equations (2.31)--(2.32); `Notes/WolfNoteTexSource/ch02_representations.tex`,
lines 802--815. -/
theorem PosSemidef.one_le_trace_re_of_trace_sq_eq_one
    {P : Matrix (Fin D) (Fin D) ℂ} (hP : P.PosSemidef)
    (hpurity : (P ^ 2).trace = 1) :
    1 ≤ P.trace.re := by
  let lam : Fin D → ℝ := hP.isHermitian.eigenvalues
  have hsum : P.trace.re = ∑ i, lam i := hP.isHermitian.trace_re_eq_sum_eigenvalues
  have hsq : ∑ i, (lam i) ^ 2 = 1 := by
    have h := hP.isHermitian.trace_sq_re_eq_sum_eigenvalues_sq
    rw [hpurity] at h
    simpa using h.symm
  have hnonneg : ∀ i, 0 ≤ lam i := hP.eigenvalues_nonneg
  have hsum_nonneg : 0 ≤ ∑ i, lam i := Finset.sum_nonneg fun i _ ↦ hnonneg i
  have hsq_le : ∑ i, (lam i) ^ 2 ≤ (∑ i, lam i) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hnonneg i
  rw [hsum]
  nlinarith

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Under unit squared trace norm, a positive semidefinite matrix has trace one
precisely when it is a rank-one orthogonal projection.

Source: Wolf, *Quantum Channels & Operations*, Chapter 2, Proposition "SIC POVMs",
equations (2.31)--(2.32); `Notes/WolfNoteTexSource/ch02_representations.tex`,
lines 802--815. -/
theorem PosSemidef.trace_re_eq_one_iff_isRankOneOrthogonalProjection
    {P : Matrix (Fin D) (Fin D) ℂ} (hP : P.PosSemidef)
    (hpurity : (P ^ 2).trace = 1) :
    P.trace.re = 1 ↔ IsRankOneOrthogonalProjection P := by
  constructor
  · intro htrace_one
    have htr : P.trace = 1 := by
      rw [Complex.eq_re_of_ofReal_le hP.trace_nonneg, htrace_one, Complex.ofReal_one]
    have hle : (1 - P).PosSemidef := by
      refine Matrix.le_iff.1 ((CStarAlgebra.norm_le_one_iff_of_nonneg P hP.nonneg).1 ?_)
      exact hP.l2_opNorm_le_trace_re.trans_eq htrace_one
    have hidem : P * P = P := by
      have h := PosSemidef.mul_eq_zero_of_trace_mul_eq_zero hP hle (by
        rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, htr, ← pow_two, hpurity, sub_self])
      rw [Matrix.mul_sub, Matrix.mul_one] at h
      exact (sub_eq_zero.1 h).symm
    refine ⟨⟨hP.isHermitian, hidem⟩, ?_⟩
    have hrank_re := hP.isHermitian.rank_eq_trace_re_of_idem hidem
    rw [htrace_one] at hrank_re
    exact_mod_cast hrank_re
  · rintro ⟨hproj, hrank⟩
    have hrank_re := hproj.1.rank_eq_trace_re_of_idem hproj.2
    rw [hrank] at hrank_re
    norm_num at hrank_re ⊢
    exact hrank_re.symm

end Matrix
