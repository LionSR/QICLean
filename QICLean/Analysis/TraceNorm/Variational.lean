/-
Copyright (c) 2026 Sirui Lu and TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Matrix.Order
public import QICLean.Analysis.Norm.SchattenNorm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Isometry.PolarUnitaryCorrection
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Variational unitary formula and Hilbert--Schmidt comparison for the trace norm

Wolf characterizes the trace norm variationally as
$\|A\|_1 = \sup\{\lvert\operatorname{tr}[A^\dagger U]\rvert : UU^\dagger = 1\}$,
Eq. (8.11) of Chapter 8.  This file proves both halves of that
characterization for square complex matrices on any finite index set, together
with the trace-norm and Hilbert--Schmidt norm comparisons.

The upper bound follows from rectangular contraction duality
(`Matrix.norm_trace_conjTranspose_mul_le_traceNorm`), while attainment follows
Wolf's proof sketch through the polar decomposition $A = U\sqrt{A^\dagger A}$
with $U$ unitary: then $\operatorname{tr}[A^\dagger U] = \operatorname{tr}\sqrt{A^\dagger A}$.

## Main results

* `Matrix.norm_trace_conjTranspose_mul_unitary_le` — the upper-bound half of
  Eq. (8.11): $\lvert\operatorname{tr}[A^\dagger U]\rvert \le \|A\|_1$.
* `Matrix.exists_mem_unitaryGroup_trace_conjTranspose_mul_eq_trace_sqrt` — attainment for any
  finite index: a unitary $U$ with
  $\operatorname{tr}[A^\dagger U] = \operatorname{tr}\sqrt{A^\dagger A}$.
* `Matrix.re_trace_sqrt_conjTranspose_mul_self_le_of_forall_norm_trace_mul_le` — the duality
  bound for any finite index: if $\lvert\operatorname{tr}(OA)\rvert \le \epsilon$ whenever
  $\|O\| \le 1$, then $\operatorname{Re}\operatorname{tr}\sqrt{A^\dagger A} \le \epsilon$.
* `Matrix.trace_sqrt_conjTranspose_mul_self_eq_traceNorm` — the trace norm as
  $\operatorname{tr}\sqrt{A^\dagger A}$.
* `Matrix.exists_mem_unitaryGroup_trace_conjTranspose_mul_eq` — attainment:
  a unitary $U$ with $\operatorname{tr}[A^\dagger U] = \|A\|_1$.
* `Matrix.isGreatest_norm_trace_conjTranspose_mul_unitary`,
  `Matrix.traceNorm_eq_sSup_norm_trace_conjTranspose_mul_unitary` — Eq. (8.11)
  as an attained supremum.
* `Matrix.frobenius_norm_le_traceNorm`, `Matrix.traceNorm_le_sqrt_dim_mul_frobenius_norm`:
  trace-norm and Hilbert--Schmidt norm comparison.

## References

Michael M. Wolf, *Quantum Channels & Operations: Guided Tour* (July 5, 2012),
Chapter 8, Section 8.1: norm properties
(Notes/WolfNoteTexSource/ch08_distance_measures.tex lines 44–49) and the
variational characterization Eq. (8.11)
(Notes/WolfNoteTexSource/ch08_distance_measures.tex lines 170–202).
-/

@[expose] public section

section Variational

open scoped Matrix ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype m] in
/-- **Upper-bound half of Wolf's Eq. (8.11)**: for every unitary $U$,
$\lvert\operatorname{tr}[A^\dagger U]\rvert \le \|A\|_1$.

Wolf Thm "Variational ways to p-norms";
Notes/WolfNoteTexSource/ch08_distance_measures.tex lines 176–202. -/
theorem norm_trace_conjTranspose_mul_unitary_le (A : Matrix n n ℂ)
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    ‖(Aᴴ * U).trace‖ ≤ traceNorm A :=
  norm_trace_conjTranspose_mul_le_traceNorm A U (l2_opNorm_unitary_le_one hU)

omit [Fintype m] in
/-- **Attainment in Wolf's Eq. (8.11)** for any finite index: some unitary $U$ realizes
$\operatorname{tr}[A^\dagger U] = \operatorname{tr}\sqrt{A^\dagger A}$.

The polar decomposition $A = U\sqrt{A^\dagger A}$ with $U$ unitary
(`Matrix.exists_unitary_polar_correction`) gives
$A^\dagger U = \sqrt{A^\dagger A}\,U^\dagger U = \sqrt{A^\dagger A}$, since the square root is
self-adjoint.

Wolf Thm "Variational ways to p-norms";
Notes/WolfNoteTexSource/ch08_distance_measures.tex lines 176–202, whose proof sketch invokes the
polar decomposition. -/
theorem exists_mem_unitaryGroup_trace_conjTranspose_mul_eq_trace_sqrt (A : Matrix n n ℂ) :
    ∃ U ∈ unitaryGroup n ℂ, (Aᴴ * U).trace = (CFC.sqrt (Aᴴ * A)).trace := by
  obtain ⟨U, hA, -⟩ := exists_unitary_polar_correction A
  refine ⟨U, U.property, ?_⟩
  have hS : (CFC.sqrt (Aᴴ * A))ᴴ = CFC.sqrt (Aᴴ * A) :=
    (CFC.sqrt_nonneg (Aᴴ * A)).isSelfAdjoint.star_eq
  have hUU : (U : Matrix n n ℂ)ᴴ * U = 1 := Unitary.star_mul_self_of_mem U.property
  conv_lhs => rw [hA]
  rw [conjTranspose_mul, hS, Matrix.mul_assoc, hUU, Matrix.mul_one]

omit [Fintype m] in
/-- **Trace-norm duality for any finite index.** If $\lvert\operatorname{tr}(OA)\rvert \le \epsilon$
for every matrix $O$ of operator norm at most one, then
$\operatorname{Re}\operatorname{tr}\sqrt{A^\dagger A} \le \epsilon$. The left side is
the trace norm (`Matrix.traceNorm_eq_re_trace_abs`). The operator $O = U^\dagger$, with $U$ the
unitary factor of the polar decomposition $A = U\sqrt{A^\dagger A}$, attains the bound.

Wolf Thm "Variational ways to p-norms";
Notes/WolfNoteTexSource/ch08_distance_measures.tex lines 176–202. -/
theorem re_trace_sqrt_conjTranspose_mul_self_le_of_forall_norm_trace_mul_le {A : Matrix n n ℂ}
    {ε : ℝ} (h : ∀ O : Matrix n n ℂ, ‖O‖ ≤ 1 → ‖(O * A).trace‖ ≤ ε) :
    (CFC.sqrt (Aᴴ * A)).trace.re ≤ ε := by
  obtain ⟨U, hA, -⟩ := exists_unitary_polar_correction A
  have hUU : star (U : Matrix n n ℂ) * U = 1 := Unitary.star_mul_self_of_mem U.property
  have hO : star (U : Matrix n n ℂ) * A = CFC.sqrt (Aᴴ * A) := by
    conv_lhs => rw [hA]
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  calc (CFC.sqrt (Aᴴ * A)).trace.re ≤ ‖(CFC.sqrt (Aᴴ * A)).trace‖ := Complex.re_le_norm _
    _ = ‖(star (U : Matrix n n ℂ) * A).trace‖ := by rw [hO]
    _ ≤ ε := h _ (l2_opNorm_unitary_le_one (Unitary.star_mem U.property))

/-- The trace of $\sqrt{A^\dagger A}$ is real and equals the trace norm. -/
theorem trace_sqrt_conjTranspose_mul_self_eq_traceNorm (A : Matrix m n ℂ) :
    (CFC.sqrt (Aᴴ * A)).trace = (traceNorm A : ℂ) := by
  have h := (Complex.nonneg_iff.mp
    (PosSemidef.trace_nonneg (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))))).2
  rw [traceNorm_eq_re_trace_sqrt_gram]
  exact Complex.ext (by rfl) (by simp [← h])

omit [Fintype m] in
/-- **Attainment in Wolf's Eq. (8.11)**: some unitary $U$ realizes
$\operatorname{tr}[A^\dagger U] = \|A\|_1$.

Wolf Thm "Variational ways to p-norms";
Notes/WolfNoteTexSource/ch08_distance_measures.tex lines 176–202. -/
theorem exists_mem_unitaryGroup_trace_conjTranspose_mul_eq (A : Matrix n n ℂ) :
    ∃ U ∈ unitaryGroup n ℂ, (Aᴴ * U).trace = (traceNorm A : ℂ) := by
  rw [← trace_sqrt_conjTranspose_mul_self_eq_traceNorm]
  exact exists_mem_unitaryGroup_trace_conjTranspose_mul_eq_trace_sqrt A

omit [Fintype m] in
/-- **Wolf's Eq. (8.11)** as an attained supremum: the trace norm is the
greatest value of $\lvert\operatorname{tr}[A^\dagger U]\rvert$ over unitaries
$U$.

Wolf Thm "Variational ways to p-norms";
Notes/WolfNoteTexSource/ch08_distance_measures.tex lines 176–202. -/
theorem isGreatest_norm_trace_conjTranspose_mul_unitary (A : Matrix n n ℂ) :
    IsGreatest {x : ℝ | ∃ U ∈ unitaryGroup n ℂ, x = ‖(Aᴴ * U).trace‖}
      (traceNorm A) := by
  constructor
  · obtain ⟨U, hU, hEq⟩ := exists_mem_unitaryGroup_trace_conjTranspose_mul_eq A
    exact ⟨U, hU, by rw [hEq, Complex.norm_of_nonneg (traceNorm_nonneg A)]⟩
  · rintro x ⟨U, hU, rfl⟩
    exact norm_trace_conjTranspose_mul_unitary_le A hU

omit [Fintype m] in
/-- **Wolf's Eq. (8.11)**, supremum form:
$\|A\|_1 = \sup\{\lvert\operatorname{tr}[A^\dagger U]\rvert : UU^\dagger = 1\}$.

Wolf Thm "Variational ways to p-norms";
Notes/WolfNoteTexSource/ch08_distance_measures.tex lines 176–202. -/
theorem traceNorm_eq_sSup_norm_trace_conjTranspose_mul_unitary (A : Matrix n n ℂ) :
    traceNorm A = sSup {x : ℝ | ∃ U ∈ unitaryGroup n ℂ, x = ‖(Aᴴ * U).trace‖} :=
  ((isGreatest_norm_trace_conjTranspose_mul_unitary A).csSup_eq).symm

end Matrix

end

end Variational

section Frobenius

/-!
## Trace-norm and Hilbert--Schmidt norm comparison

This file proves Wolf's finite-dimensional comparison between the Schatten one-norm and the
Hilbert--Schmidt norm,
`‖A‖₂ ≤ ‖A‖₁ ≤ √D * ‖A‖₂`.  The first inequality is the `p = 1`, `p' = 2`
case of Equation (8.1), and the second is the corresponding case of Equation (8.7).
They are used in the proof of convergence towards asymptotic states at source lines 1352 and 1358.

### References

Michael M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 8, Equations (8.1) and
(8.7); local source `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 79--82,
149--153, and 1352--1358.
-/

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder MatrixOrder

noncomputable section

namespace Matrix

private lemma frobenius_norm_sq_eq_sum_sqrt_eigenvalues_sq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = ∑ i,
      Real.sqrt ((posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i) ^ 2 := by
  let hH : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  calc
    ‖A‖ ^ 2 = (Aᴴ * A).trace.re :=
      (trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq A).symm
    _ = ∑ i, hH.isHermitian.eigenvalues i := by
      rw [hH.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      simp
    _ = ∑ i, Real.sqrt (hH.isHermitian.eigenvalues i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (Real.sq_sqrt (hH.eigenvalues_nonneg i)).symm

/-- The Hilbert--Schmidt norm is at most the trace norm, for arbitrary finite
rectangular matrices.

This is the `p = 1`, `p' = 2` case of Wolf's Equation (8.1), reused at source line 1358 in
the proof of Equation (8.117). -/
theorem frobenius_norm_le_traceNorm
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ‖A‖ ≤ traceNorm A := by
  let hH : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  let s : n → ℝ := fun i ↦ Real.sqrt (hH.isHermitian.eigenvalues i)
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦ Real.sqrt_nonneg _
  have hsum_sq : ∑ i, s i ^ 2 = ‖A‖ ^ 2 := by
    simpa only [s, hH] using (frobenius_norm_sq_eq_sum_sqrt_eigenvalues_sq A).symm
  have hsq : ∑ i, s i ^ 2 ≤ (∑ i, s i) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hs_nonneg i
  have hsum_nonneg : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ ↦ hs_nonneg i
  rw [traceNorm_eq_sum_sqrt_eigenvalues]
  change ‖A‖ ≤ ∑ i, s i
  apply (sq_le_sq₀ (norm_nonneg A) hsum_nonneg).mp
  rw [← hsum_sq]
  exact hsq

/-- The trace norm is at most `√(Fintype.card n)` times the Hilbert--Schmidt norm,
for arbitrary finite rectangular matrices.

This is the right inequality in Wolf's Equation (8.7), reused at source line 1352 in the proof of
Equation (8.115). -/
theorem traceNorm_le_sqrt_dim_mul_frobenius_norm
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    traceNorm A ≤ Real.sqrt (Fintype.card n) * ‖A‖ := by
  let hH : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  let s : n → ℝ := fun i ↦ Real.sqrt (hH.isHermitian.eigenvalues i)
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦ Real.sqrt_nonneg _
  have hsum_sq : ∑ i, s i ^ 2 = ‖A‖ ^ 2 := by
    simpa only [s, hH] using (frobenius_norm_sq_eq_sum_sqrt_eigenvalues_sq A).symm
  have hcs : (∑ i, s i) ^ 2 ≤ Fintype.card n * ∑ i, s i ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := s))
  have hsum_nonneg : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ ↦ hs_nonneg i
  have hsqrt_sq : Real.sqrt (Fintype.card n : ℝ) ^ 2 = Fintype.card n :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  rw [traceNorm_eq_sum_sqrt_eigenvalues]
  change (∑ i, s i) ≤ Real.sqrt (Fintype.card n : ℝ) * ‖A‖
  rw [hsum_sq] at hcs
  apply (sq_le_sq₀ hsum_nonneg
    (mul_nonneg (Real.sqrt_nonneg (Fintype.card n : ℝ)) (norm_nonneg A))).mp
  rw [mul_pow, hsqrt_sq]
  exact hcs

end Matrix

end

end Frobenius
