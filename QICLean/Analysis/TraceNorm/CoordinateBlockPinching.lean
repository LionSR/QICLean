/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Trace-norm contraction of coordinate block pinching

A coordinate grouping partitions a square matrix into blocks. Keeping only
the diagonal blocks contracts the trace norm, with no Hermiticity required.
The proof separates one group at a time by averaging the identity operation
with a diagonal sign conjugation. This is the successive two-pinching proof
of the pinching inequality (Bhatia, *Matrix Analysis*, Section IV.2).
-/

open scoped Matrix

noncomputable section

namespace Matrix

variable {ι κ : Type*} [DecidableEq κ]

/-- Retain all entries within a group of coordinates and set entries
between different groups to zero. -/
def coordinateBlockPinch (g : ι → κ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j ↦ if g i = g j then A i j else 0

/-- Coordinate block pinching commutes with the adjoint. -/
theorem coordinateBlockPinch_conjTranspose (g : ι → κ) (A : Matrix ι ι ℂ) :
    coordinateBlockPinch g Aᴴ = (coordinateBlockPinch g A)ᴴ := by
  ext i j
  by_cases h : g i = g j <;> simp [coordinateBlockPinch, h, eq_comm (a := g j)]

/-- Coordinate block pinching preserves the trace. -/
@[simp] theorem trace_coordinateBlockPinch [Fintype ι] (g : ι → κ) (A : Matrix ι ι ℂ) :
    (coordinateBlockPinch g A).trace = A.trace := by
  simp [trace, diag, coordinateBlockPinch]

/-- Coordinate block pinching leaves a matrix unchanged when its entries
vanish between distinct groups. -/
theorem coordinateBlockPinch_eq_self (g : ι → κ) {A : Matrix ι ι ℂ}
    (h : ∀ i j, g i ≠ g j → A i j = 0) : coordinateBlockPinch g A = A := by
  ext i j
  by_cases he : g i = g j
  · simp [coordinateBlockPinch, he]
  · simp [coordinateBlockPinch, he, h i j he]

/-- Coordinate block pinching is linear with respect to subtraction. -/
theorem coordinateBlockPinch_sub (g : ι → κ) (A B : Matrix ι ι ℂ) :
    coordinateBlockPinch g (A - B) = coordinateBlockPinch g A - coordinateBlockPinch g B := by
  ext i j
  by_cases h : g i = g j <;> simp [coordinateBlockPinch, h]

private def partialPinch (g : ι → κ) (s : Finset κ) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  fun i j ↦ if g i = g j ∨ (g i ∉ s ∧ g j ∉ s) then A i j else 0

private def groupSign (g : ι → κ) (k : κ) (i : ι) : ℂ :=
  if g i = k then -1 else 1

variable [Fintype ι] [DecidableEq ι]

private theorem groupSign_isometry (g : ι → κ) (k : κ) :
    (diagonal (groupSign g k))ᴴ * diagonal (groupSign g k) = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    by_cases h' : g i = k <;> simp [groupSign, h']
  · simp [h]

private theorem partialPinch_insert (g : ι → κ) (k : κ) (s : Finset κ)
    (A : Matrix ι ι ℂ) :
    partialPinch g (insert k s) A = (2⁻¹ : ℂ) •
      (partialPinch g s A + diagonal (groupSign g k) * partialPinch g s A *
        (diagonal (groupSign g k))ᴴ) := by
  ext i j
  simp only [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, partialPinch, Finset.mem_insert, not_or]
  by_cases hij : g i = g j
  · rw [hij]
    by_cases hj : g j = k <;> simp [groupSign, hij, hj] <;> ring
  · by_cases hi : g i = k <;> by_cases hj : g j = k
    · exact (hij (hi.trans hj.symm)).elim
    · simp only [groupSign, hi, hj, Ne.symm hj, ite_true, ite_false,
        not_true_eq_false, not_false_eq_true, false_and, false_or, Pi.star_apply,
        star_one, mul_one, or_false]
      split_ifs <;> ring
    · simp [groupSign, hi, hj]
    · simp only [hij, groupSign, hi, hj, ite_false, not_false_eq_true,
        true_and, false_or, Pi.star_apply, star_one, mul_one, one_mul]
      split_ifs <;> ring

private theorem rectangularTraceNorm_partialPinch_le (g : ι → κ) (s : Finset κ)
    (A : Matrix ι ι ℂ) :
    rectangularTraceNorm (partialPinch g s A) ≤ rectangularTraceNorm A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : partialPinch g ∅ A = A := by
      ext i j
      simp [partialPinch]
    rw [he]
  | insert k s _ ih =>
    rw [partialPinch_insert, rectangularTraceNorm_smul]
    have h := rectangularTraceNorm_add_le (partialPinch g s A)
      (diagonal (groupSign g k) * partialPinch g s A * (diagonal (groupSign g k))ᴴ)
    rw [rectangularTraceNorm_isometry_sandwich _ _ _ (groupSign_isometry g k)
      (groupSign_isometry g k)] at h
    rw [show ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) by norm_num]
    linarith

/-- Coordinate block pinching contracts the trace norm, even for complex
matrices that are not Hermitian. The grouping need not be surjective. -/
theorem rectangularTraceNorm_coordinateBlockPinch_le (g : ι → κ) (A : Matrix ι ι ℂ) :
    rectangularTraceNorm (coordinateBlockPinch g A) ≤ rectangularTraceNorm A := by
  have he : partialPinch g (Finset.univ.image g) A = coordinateBlockPinch g A := by
    ext i j
    have hi : g i ∈ Finset.univ.image g := Finset.mem_image_of_mem g (Finset.mem_univ i)
    simp [partialPinch, coordinateBlockPinch, hi]
  rw [← he]
  exact rectangularTraceNorm_partialPinch_le g _ A

/-- Taking the Hermitian part contracts the trace norm of arbitrary
complex matrices. -/
theorem rectangularTraceNorm_hermitianPart_le (A : Matrix ι ι ℂ) :
    rectangularTraceNorm ((2⁻¹ : ℂ) • (A + Aᴴ)) ≤ rectangularTraceNorm A := by
  rw [rectangularTraceNorm_smul]
  have h := rectangularTraceNorm_add_le A Aᴴ
  rw [rectangularTraceNorm_conjTranspose] at h
  norm_num
  linarith

/-- Projecting the second matrix to the Hermitian part of its diagonal
blocks cannot increase its distance from a Hermitian block-diagonal target. -/
theorem rectangularTraceNorm_sub_hermitian_coordinateBlockPinch_le
    (g : ι → κ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hblock : coordinateBlockPinch g H = H) (A : Matrix ι ι ℂ) :
    rectangularTraceNorm (H -
      (2⁻¹ : ℂ) • (coordinateBlockPinch g A + (coordinateBlockPinch g A)ᴴ)) ≤
      rectangularTraceNorm (H - A) := by
  calc
    _ = rectangularTraceNorm ((2⁻¹ : ℂ) •
        (coordinateBlockPinch g (H - A) + (coordinateBlockPinch g (H - A))ᴴ)) := by
      congr 1
      rw [coordinateBlockPinch_sub, hblock, conjTranspose_sub, hH.eq]
      module
    _ ≤ rectangularTraceNorm (coordinateBlockPinch g (H - A)) :=
      rectangularTraceNorm_hermitianPart_le _
    _ ≤ rectangularTraceNorm (H - A) := rectangularTraceNorm_coordinateBlockPinch_le g _

end Matrix
