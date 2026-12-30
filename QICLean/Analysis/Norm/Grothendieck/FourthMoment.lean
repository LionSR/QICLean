/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.Grothendieck.Phases
public import QICLean.Analysis.Norm.Grothendieck.RowColumn

/-!
# The matrix fourth moment

Finite phase averaging pairs the two conjugated factors with the two
unconjugated factors. The two pairings count the common diagonal twice.
Its contribution is positive, hence it only improves the upper bound.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate

namespace Matrix.Grothendieck

variable {n m ι Ω : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype ι] [Fintype Ω] {X : ι → Matrix n n ℂ} {Y : ι → Matrix m m ℂ} {c : ℝ}

/-- Phase-randomized sum of a family of matrices. -/
noncomputable def phaseSum (z : Ω → ι → ℂ) (X : ι → Matrix n n ℂ) (ω : Ω) :
    Matrix n n ℂ := ∑ i, z ω i • X i

variable [DecidableEq ι] {z : Ω → ι → ℂ}

omit [DecidableEq n] [DecidableEq m] [Fintype n] [Fintype m] in
/-- Averaging a bilinear form over conjugate phases recovers the diagonal. -/
theorem PhaseMoments.bilinear (hz : PhaseMoments z)
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ →ₗ[ℂ] ℂ) (X : ι → Matrix n n ℂ)
    (Y : ι → Matrix m m ℂ) :
    ∑ ω, T (phaseSum (fun ω i ↦ conj (z ω i)) X ω) (phaseSum z Y ω) =
      (Fintype.card Ω : ℂ) * ∑ i, T (X i) (Y i) := by
  simp only [phaseSum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← mul_assoc]
  simp_rw [mul_comm (z _ _) (conj _)]
  simp_rw [Finset.sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset ι)),
    ← Finset.sum_mul, hz.second]
  simp [ite_mul]

private theorem pairings {M : Type*} [AddCommGroup M] [Module ℂ M]
    (hz : PhaseMoments z) (f : ι → ι → ι → ι → M) :
    (∑ ω, ∑ i, ∑ j, ∑ k, ∑ l, (conj (z ω i) * z ω j * (conj (z ω k) * z ω l)) • f i j k l) +
        (Fintype.card Ω : ℂ) • (∑ i, f i i i i) =
      (Fintype.card Ω : ℂ) • ((∑ i, ∑ k, f i i k k) + ∑ i, ∑ j, f i j j i) := by
  have h (i j k l : ι) :
      (if (i = j ∧ k = l) ∨ (i = l ∧ k = j) then (Fintype.card Ω : ℂ) else 0) =
        (if k = l ∧ i = j then (Fintype.card Ω : ℂ) else 0) +
          (if i = l ∧ k = j then (Fintype.card Ω : ℂ) else 0) -
          (if i = l ∧ i = k ∧ i = j then (Fintype.card Ω : ℂ) else 0) := by
    split_ifs <;> grind
  simp_rw [Finset.sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset ι)),
    ← Finset.sum_smul, hz.fourth]
  simp only [h, sub_smul, add_smul, ite_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [ite_and, Finset.smul_sum, smul_add]

/-- Exact fourth moment with the repeated diagonal moved to the left. -/
theorem PhaseMoments.fourth_mul (hz : PhaseMoments z) (X : ι → Matrix n n ℂ) :
    (∑ ω, ((phaseSum z X ω)ᴴ * phaseSum z X ω) ^ 2) +
        (Fintype.card Ω : ℝ) • (∑ i, ((X i)ᴴ * X i) ^ 2) =
      (Fintype.card Ω : ℝ) • ((∑ i, (X i)ᴴ * X i) ^ 2 +
        ∑ i, (X i)ᴴ * (∑ j, X j * (X j)ᴴ) * X i) := by
  have h (ω : Ω) : (phaseSum z X ω)ᴴ * phaseSum z X ω =
      ∑ i, ∑ j, (conj (z ω i) * z ω j) • ((X i)ᴴ * X j) := by
    simp only [phaseSum, conjTranspose_sum, conjTranspose_smul, starRingEnd_apply,
      Finset.sum_mul_sum, smul_mul_smul_comm]
  simp only [h, sq, Matrix.sum_mul]
  simp only [Matrix.mul_sum, smul_mul_smul_comm, Matrix.sum_mul]
  simpa only [← Complex.ofReal_natCast, Complex.coe_smul, Matrix.mul_assoc] using
    pairings hz (fun i j k l ↦ ((X i)ᴴ * X j) * ((X k)ᴴ * X l))

/-- The fourth moment of the Gram matrix is bounded by twice the
square of the row and column bound, per sample. -/
theorem PhaseMoments.fourth_mul_le (hz : PhaseMoments z) (h : RowColumn X c) :
    (∑ ω, ((phaseSum z X ω)ᴴ * phaseSum z X ω) ^ 2) ≤
      ((Fintype.card Ω : ℝ) * (2 * c ^ 2)) • (1 : Matrix n n ℂ) := by
  have hn : 0 ≤ ∑ i, ((X i)ᴴ * X i) ^ 2 := by
    refine sum_nonneg fun i _ ↦ ?_
    have ha := (posSemidef_conjTranspose_mul_self (X i)).nonneg
    rw [sq]
    exact (Commute.refl _).mul_nonneg ha ha
  have hN : (0 : ℝ) ≤ Fintype.card Ω := Nat.cast_nonneg _
  refine le_trans (le_add_of_nonneg_right (smul_nonneg hN hn)) ?_
  rw [hz.fourth_mul, ← smul_smul]
  exact smul_le_smul_of_nonneg_left h.sq_add_sandwich_le (Nat.cast_nonneg _)

/-- The companion estimate for the opposite order of multiplication. -/
theorem PhaseMoments.fourth_mul_adjoint_le (hz : PhaseMoments z) (h : RowColumn X c) :
    (∑ ω, (phaseSum z X ω * (phaseSum z X ω)ᴴ) ^ 2) ≤
      ((Fintype.card Ω : ℝ) * (2 * c ^ 2)) • (1 : Matrix n n ℂ) := by
  simpa only [phaseSum, conjTranspose_sum, conjTranspose_smul, starRingEnd_apply,
    star_star, conjTranspose_conjTranspose] using hz.star.fourth_mul_le h.adjoint

end Matrix.Grothendieck
