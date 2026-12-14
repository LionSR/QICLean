/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.FixedPoint.DirectSum.DirectSumKraus
import QICLean.Channel.FixedPoint.DirectSum.TraceNonincreasingDirectSum

/-!
# Trace adjoints between finite sums of matrix algebras

The trace pairing on a finite sum of full matrix algebras is the sum of the
ordinary matrix trace pairings. This file defines the adjoint of a linear map
between two such sums, proves the defining trace identity, and establishes its
identity, composition, unitality, positivity, and complete-positivity properties.

These statements provide the rectangular direct-sum trace-adjoint argument for
the classification step in arXiv:1606.00608, Appendix C.4, lines 1995--2003,
where trace-preserving completely positive maps run in opposite directions
between two products of simple matrix algebras.

These are supporting trace-adjoint facts, not a formalization of the
classification conclusion in that passage. Schwarz equality, multiplicativity,
and the resulting star-algebra equivalence are established in
`QICLean.Channel.FixedPoint.DirectSum.DirectSumInverseKraus`. The remaining argument,
recorded in `https://sirui-lu.com/TNLean/paper-gaps/cpsv16_vertical_sector_invertibility.pdf`, is the
relabeling and dimension matching of simple summands and their implementation
by unitary conjugations.

## Main results

* `Matrix.directSumTraceAdjointMap_involutive`: taking trace adjoints twice
  recovers the original map.
* `Matrix.directSumTraceAdjointMap_starAlgEquiv_eq_symm`: the trace adjoint of
  a trace-preserving star-algebra equivalence is its inverse.
* `Matrix.directSumTraceAdjointMap_id`: the adjoint of the identity is the
  identity.
* `Matrix.directSumTraceAdjointMap_comp`: adjoints reverse composition.
* `Matrix.IsTracePreservingBetweenDirectSums.directSumTraceAdjointMap_one`:
  the adjoint of a trace-preserving map is unital.
* `Matrix.IsKrausDirectSumMap.directSumTraceAdjointMap`: the adjoint of a
  completely positive direct-sum map is completely positive.
-/

open scoped Matrix MatrixOrder ComplexOrder BigOperators

noncomputable section

namespace Matrix

variable {ι κ τ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype τ] [DecidableEq τ]
variable {n : ι → Type*} {m : κ → Type*} {p : τ → Type*}
variable [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
variable [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
variable [∀ l, Fintype (p l)] [∀ l, DecidableEq (p l)]

omit [DecidableEq ι] [(i : ι) → DecidableEq (n i)] in
private theorem eq_of_sum_trace_mul_eq
    {A B : ∀ i, Matrix (n i) (n i) ℂ}
    (h : ∀ X : ∀ i, Matrix (n i) (n i) ℂ,
      ∑ i, (A i * X i).trace = ∑ i, (B i * X i).trace) :
    A = B := by
  classical
  funext i
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  let Y : ∀ i, Matrix (n i) (n i) ℂ := Function.update 0 i X
  calc
    (A i * X).trace = ∑ k, (A k * Y k).trace := by
      rw [Finset.sum_eq_single i]
      · simp [Y]
      · intro k _ hki
        simp [Y, hki]
      · simp
    _ = ∑ k, (B k * Y k).trace := h Y
    _ = (B i * X).trace := by
      rw [Finset.sum_eq_single i]
      · simp [Y]
      · intro k _ hki
        simp [Y, hki]
      · simp

omit [(i : ι) → DecidableEq (n i)] [(j : κ) → DecidableEq (m j)] in
/-- Taking the direct-sum trace adjoint twice recovers the original map.

This is the involutivity of the trace pairing used in the classification at
CPSV16, arXiv:1606.00608, Appendix C.4, line 1997. -/
theorem directSumTraceAdjointMap_involutive
    {T : (∀ i, Matrix (n i) (n i) ℂ) →ₗ[ℂ]
      (∀ j, Matrix (m j) (m j) ℂ)} :
    directSumTraceAdjointMap (directSumTraceAdjointMap T) = T := by
  apply LinearMap.ext
  intro B
  apply eq_of_sum_trace_mul_eq
  intro X
  calc
    ∑ j, (directSumTraceAdjointMap
          (directSumTraceAdjointMap T) B j * X j).trace =
        ∑ i, (B i * directSumTraceAdjointMap T X i).trace :=
      sum_trace_directSumTraceAdjointMap_mul
        (directSumTraceAdjointMap T) B X
    _ = ∑ i, (directSumTraceAdjointMap T X i * B i).trace := by
      apply Finset.sum_congr rfl
      intro i _
      exact Matrix.trace_mul_comm _ _
    _ = ∑ j, (X j * T B j).trace :=
      sum_trace_directSumTraceAdjointMap_mul T X B
    _ = ∑ j, (T B j * X j).trace := by
      apply Finset.sum_congr rfl
      intro j _
      exact Matrix.trace_mul_comm _ _

omit [DecidableEq ι] [(i : ι) → DecidableEq (n i)] [(j : κ) → DecidableEq (m j)] in
/-- The trace adjoint of a trace-preserving star-algebra equivalence is its
inverse.

This is the trace-pairing passage from the adjoint star-algebra isomorphism to
the original reversible map in CPSV16, arXiv:1606.00608, Appendix C.4,
line 1997. -/
theorem directSumTraceAdjointMap_starAlgEquiv_eq_symm
    (E : (∀ i, Matrix (n i) (n i) ℂ) ≃⋆ₐ[ℂ]
      (∀ j, Matrix (m j) (m j) ℂ))
    (hE : IsTracePreservingBetweenDirectSums
      E.toAlgEquiv.toLinearEquiv.toLinearMap) :
    directSumTraceAdjointMap E.toAlgEquiv.toLinearEquiv.toLinearMap =
      E.symm.toAlgEquiv.toLinearEquiv.toLinearMap := by
  classical
  apply LinearMap.ext
  intro A
  apply eq_of_sum_trace_mul_eq
  intro B
  calc
    ∑ i, (directSumTraceAdjointMap
        E.toAlgEquiv.toLinearEquiv.toLinearMap A i * B i).trace =
        ∑ j, (A j * E B j).trace :=
      sum_trace_directSumTraceAdjointMap_mul
        E.toAlgEquiv.toLinearEquiv.toLinearMap A B
    _ = ∑ j, (E (E.symm A * B) j).trace := by
      simp only [map_mul, E.apply_symm_apply, Pi.mul_apply]
    _ = ∑ i, ((E.symm A * B) i).trace := hE (E.symm A * B)
    _ = ∑ i, (E.symm A i * B i).trace := rfl

omit [(i : ι) → DecidableEq (n i)] in
/-- The trace adjoint of the identity on a finite sum of matrix algebras is
the identity. -/
theorem directSumTraceAdjointMap_id :
    directSumTraceAdjointMap
        (LinearMap.id : (∀ i, Matrix (n i) (n i) ℂ) →ₗ[ℂ]
          (∀ i, Matrix (n i) (n i) ℂ)) =
      LinearMap.id := by
  apply LinearMap.ext
  intro A
  apply eq_of_sum_trace_mul_eq
  intro B
  simpa using sum_trace_directSumTraceAdjointMap_mul
    (LinearMap.id : (∀ i, Matrix (n i) (n i) ℂ) →ₗ[ℂ]
      (∀ i, Matrix (n i) (n i) ℂ)) A B

omit [Fintype ι] [DecidableEq ι] [(i : ι) → Fintype (n i)]
    [(i : ι) → DecidableEq (n i)]
    [(j : κ) → DecidableEq (m j)] [(l : τ) → DecidableEq (p l)] in
/-- Taking trace adjoints reverses the composition of maps between finite
sums of matrix algebras. -/
theorem directSumTraceAdjointMap_comp
    [Finite ι] [∀ i, Finite (n i)]
    (T : (∀ i, Matrix (n i) (n i) ℂ) →ₗ[ℂ]
      (∀ j, Matrix (m j) (m j) ℂ))
    (S : (∀ j, Matrix (m j) (m j) ℂ) →ₗ[ℂ]
      (∀ l, Matrix (p l) (p l) ℂ)) :
    directSumTraceAdjointMap (S.comp T) =
      (directSumTraceAdjointMap T).comp
        (directSumTraceAdjointMap S) := by
  classical
  let := Fintype.ofFinite ι
  let (i : ι) := Fintype.ofFinite (n i)
  apply LinearMap.ext
  intro A
  apply eq_of_sum_trace_mul_eq
  intro B
  calc
    ∑ i, (directSumTraceAdjointMap (S.comp T) A i * B i).trace =
        ∑ l, (A l * S (T B) l).trace :=
      sum_trace_directSumTraceAdjointMap_mul (S.comp T) A B
    _ = ∑ j, (directSumTraceAdjointMap S A j * T B j).trace :=
      (sum_trace_directSumTraceAdjointMap_mul S A (T B)).symm
    _ = ∑ i, (directSumTraceAdjointMap T
          (directSumTraceAdjointMap S A) i * B i).trace :=
      (sum_trace_directSumTraceAdjointMap_mul T _ B).symm
    _ = ∑ i, (((directSumTraceAdjointMap T).comp
          (directSumTraceAdjointMap S)) A i * B i).trace := rfl

omit [DecidableEq ι] in
/-- The trace adjoint of a total-trace-preserving map between finite sums of
matrix algebras is unital.

This is the Schrödinger--Heisenberg duality needed for the classification
argument in arXiv:1606.00608, Appendix C.4, lines 1995--2003. -/
theorem IsTracePreservingBetweenDirectSums.directSumTraceAdjointMap_one
    {T : (∀ i, Matrix (n i) (n i) ℂ) →ₗ[ℂ]
      (∀ j, Matrix (m j) (m j) ℂ)}
    (hT : IsTracePreservingBetweenDirectSums T) :
    directSumTraceAdjointMap T 1 = 1 := by
  classical
  apply eq_of_sum_trace_mul_eq
  intro B
  calc
    ∑ i, (directSumTraceAdjointMap T 1 i * B i).trace =
        ∑ j, ((1 : ∀ j, Matrix (m j) (m j) ℂ) j * T B j).trace :=
      sum_trace_directSumTraceAdjointMap_mul T 1 B
    _ = ∑ j, (T B j).trace := by simp
    _ = ∑ i, (B i).trace := hT B
    _ = ∑ i, ((1 : ∀ i, Matrix (n i) (n i) ℂ) i * B i).trace := by simp

/-- The trace adjoint of a completely positive map between finite sums of
full matrix algebras is completely positive.

At the full-matrix level, a Kraus family \(K_a\) for the original map gives
the Kraus family \(K_a^*\) for its trace adjoint. This is the complete-
positivity passage needed for the classification argument in arXiv:1606.00608,
Appendix C.4, lines 1995--2003. -/
theorem IsKrausDirectSumMap.directSumTraceAdjointMap
    {T : (∀ i, Matrix (n i) (n i) ℂ) →ₗ[ℂ]
      (∀ j, Matrix (m j) (m j) ℂ)}
    (hT : IsKrausDirectSumMap T) :
    IsKrausDirectSumMap (Matrix.directSumTraceAdjointMap T) := by
  rw [IsKrausDirectSumMap]
  change IsKrausCP (directSumExtension (Matrix.directSumTraceAdjointMap T))
  rw [← traceAdjointMap_directSumExtension]
  exact IsKrausCP.traceAdjointMap (S := directSumExtension T) hT

end Matrix
