/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Hermitian.OrthogonalProjection
public import QICLean.Kraus.Word
public import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Tactic.NoncommRing

/-!
# Projection-triangular word traces

For a finite family of square matrices that is block upper triangular with respect to an
orthogonal projection, replacing every matrix by its two diagonal compressions preserves the
trace of every evaluated word.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Kraus

variable {ι : Type*} [Fintype ι] {D : ℕ}

/-- The block-diagonal part of a matrix family with respect to a projection `P`. -/
noncomputable def diagPart
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (P : Matrix (Fin D) (Fin D) ℂ) :
    ι → Matrix (Fin D) (Fin D) ℂ :=
  fun i => P * K i * P + (1 - P) * K i * (1 - P)

omit [Fintype ι] in
/-- If each letter satisfies `(1-P) * K i * P = 0`, then every word evaluation satisfies
`(1-P) * Kraus.evalWord K w * P = 0`.

This is the coordinate-free “upper-triangularity is stable under products” statement. -/
lemma lowerZero_evalWord (K : ι → Matrix (Fin D) (Fin D) ℂ) (P : Matrix (Fin D) (Fin D) ℂ)
    (hP : IsOrthogonalProjection P)
    (hLower : ∀ i : ι, (1 - P) * K i * P = 0) :
    ∀ w : List (ι), (1 - P) * Kraus.evalWord K w * P = 0 := by
  intro w
  induction w with
  | nil => simpa [Kraus.evalWord] using IsIdempotentElem.one_sub_mul_self hP.2
  | cons i w ih =>
    calc (1 - P) * Kraus.evalWord K (i :: w) * P
        = (1 - P) * K i * P * Kraus.evalWord K w * P +
            (1 - P) * K i * ((1 - P) * Kraus.evalWord K w * P) := by
          simp only [Kraus.evalWord]; noncomm_ring
      _ = 0 := by rw [hLower i, ih]; simp

/-- For an idempotent `P`, the compression `X ↦ P X P + (1 - P) X (1 - P)` is multiplicative
on the elements whose lower-left block `(1 - P) X P` vanishes. -/
private lemma diag_compress_mul {R : Type*} [Ring R] {P A B : R} (hP : IsIdempotentElem P)
    (hA : (1 - P) * A * P = 0) (hB : (1 - P) * B * P = 0) :
    (P * A * P + (1 - P) * A * (1 - P)) * (P * B * P + (1 - P) * B * (1 - P)) =
      P * (A * B) * P + (1 - P) * (A * B) * (1 - P) := by
  have hPQ : P * (1 - P) = 0 := hP.mul_one_sub_self
  have hQP : (1 - P) * P = 0 := hP.one_sub_mul_self
  have hQQ : (1 - P) * (1 - P) = 1 - P := hP.one_sub
  have e1 : P * (A * B) * P = P * A * P * B * P := by
    calc P * (A * B) * P = P * A * P * B * P + P * A * ((1 - P) * B * P) := by noncomm_ring
      _ = _ := by rw [hB]; simp
  have e2 : (1 - P) * (A * B) * (1 - P) = (1 - P) * A * (1 - P) * B * (1 - P) := by
    calc (1 - P) * (A * B) * (1 - P)
        = (1 - P) * A * P * B * (1 - P) + (1 - P) * A * (1 - P) * B * (1 - P) := by
          noncomm_ring
      _ = _ := by rw [hA]; simp
  calc _ = P * A * (P * P) * B * P + P * A * (P * (1 - P)) * B * (1 - P) +
        (1 - P) * A * ((1 - P) * P) * B * P +
          (1 - P) * A * ((1 - P) * (1 - P)) * B * (1 - P) := by noncomm_ring
    _ = _ := by rw [hP.eq, hPQ, hQP, hQQ, e1, e2]; noncomm_ring

omit [Fintype ι] in
/-- Word evaluation of `diagPart K P` equals the sum of the two diagonal compressions of
`Kraus.evalWord K w`.

Formally, with `Q = 1 - P`:
`Kraus.evalWord (diagPart K P) w = P * Kraus.evalWord K w * P + Q * Kraus.evalWord K w * Q`.

The proof uses:
* orthogonality relations `P*(1-P)=0` and `(1-P)*P=0` (from idempotence of `P`), and
* stability of the “lower-left block is zero” condition under word evaluation
  (`lowerZero_evalWord`). -/
lemma evalWord_diagPart_eq [Finite ι] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (P : Matrix (Fin D) (Fin D) ℂ)
    (hP : IsOrthogonalProjection P)
    (hLower : ∀ i : ι, (1 - P) * K i * P = 0) :
    ∀ w : List (ι),
      Kraus.evalWord (diagPart (ι := ι) (D := D) K P) w =
        P * Kraus.evalWord K w * P + (1 - P) * Kraus.evalWord K w * (1 - P) := by
  intro w
  induction w with
  | nil =>
    simp [Kraus.evalWord, (IsIdempotentElem.one_sub hP.2).eq, hP.2]
  | cons i w ih =>
    simp only [Kraus.evalWord] at ih ⊢
    rw [ih]
    exact diag_compress_mul hP.2 (hLower i) (lowerZero_evalWord K P hP hLower w)

end Kraus

namespace Matrix

variable {D : ℕ}

/-- Trace decomposition with respect to an idempotent projection `P`.

If `P` is idempotent, then the trace of any matrix `M` equals the sum of the traces of its
“diagonal blocks” with respect to `P` and its complement `1-P`.

This is the coordinate-free analogue of the usual fact that the trace of a block upper-triangular
matrix is the sum of the traces of its diagonal blocks. -/
lemma trace_eq_trace_diag_of_proj (P : Matrix (Fin D) (Fin D) ℂ)
    (hP : IsOrthogonalProjection P) (M : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.trace M = Matrix.trace (P * M * P) + Matrix.trace ((1 - P) * M * (1 - P)) := by
  have hcomp : ∀ Q : Matrix (Fin D) (Fin D) ℂ, Q * Q = Q →
      Matrix.trace (Q * M * Q) = Matrix.trace (Q * M) := fun Q hQ ↦ by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ]
  rw [hcomp P hP.2, hcomp (1 - P) (IsIdempotentElem.one_sub hP.2), ← Matrix.trace_add,
    ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]

end Matrix

namespace Kraus

variable {ι : Type*} [Fintype ι] {D : ℕ}

omit [Fintype ι] in
/-- If a finite matrix family is block upper triangular with respect to an orthogonal projection,
replacing each matrix by its diagonal compressions preserves the trace of every evaluated word. -/
theorem trace_evalWord_diagPart_eq [Finite ι]
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (P : Matrix (Fin D) (Fin D) ℂ)
    (hP : IsOrthogonalProjection P)
    (hLower : ∀ i : ι, (1 - P) * K i * P = 0) (w : List (ι)) :
    Matrix.trace (Kraus.evalWord K w) =
      Matrix.trace (Kraus.evalWord (diagPart (ι := ι) (D := D) K P) w) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hEval : Kraus.evalWord (diagPart (ι := ι) (D := D) K P) w =
      P * Kraus.evalWord K w * P + (1 - P) * Kraus.evalWord K w * (1 - P) :=
    evalWord_diagPart_eq (ι := ι) (D := D) K P hP hLower w
  have hDiag := Matrix.trace_eq_trace_diag_of_proj (D := D) P hP (Kraus.evalWord K w)
  calc
    Matrix.trace (Kraus.evalWord K w)
        = Matrix.trace (P * Kraus.evalWord K w * P) +
            Matrix.trace ((1 - P) * Kraus.evalWord K w * (1 - P)) := by
              simpa using hDiag
    _ = Matrix.trace
          (P * Kraus.evalWord K w * P + (1 - P) * Kraus.evalWord K w * (1 - P)) := by
            simp [Matrix.trace_add]
    _ = Matrix.trace (Kraus.evalWord (diagPart (ι := ι) (D := D) K P) w) := by
          simpa using congrArg Matrix.trace hEval.symm

end Kraus
