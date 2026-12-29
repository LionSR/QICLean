/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.MatrixTraceInequalities
import Mathlib.Tactic.Ring

/-!
# Rigidity of a saturated three-factor contraction

If square matrices `A, B, C` of order `D` multiply to a scalar `z` times
the identity, the product of their squared Hilbert--Schmidt norms is
at least `D^3 |z|^2`. At equality and nonzero `z`, the middle factor
is proportional to a unitary. Summing over product Kraus branches
will force equality without assuming that the endpoint operations
are unitaries.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix ComplexOrder

namespace Matrix.Relay

variable {D : ℕ} {A B C : Matrix (Fin D) (Fin D) ℂ} {z : ℂ}

/-- Squared Hilbert--Schmidt norm. -/
def mass (A : Matrix (Fin D) (Fin D) ℂ) : ℝ := (Aᴴ * A).trace.re

theorem mass_nonneg (A : Matrix (Fin D) (Fin D) ℂ) : 0 ≤ mass A :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).1

theorem mass_eq (A : Matrix (Fin D) (Fin D) ℂ) :
    mass A = ∑ i, ∑ j, Complex.normSq (A j i) := by
  simp only [mass, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
    Complex.ofReal_re]

/-- The determinant term in arithmetic--geometric mean. -/
def volume (A : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  (D : ℝ) ^ D * Complex.normSq A.det

theorem volume_nonneg (A : Matrix (Fin D) (Fin D) ℂ) : 0 ≤ volume A :=
  mul_nonneg (by positivity) (Complex.normSq_nonneg _)

private theorem volume_eq (A : Matrix (Fin D) (Fin D) ℂ) :
    volume A = (D : ℝ) ^ D * (Aᴴ * A).det.re := by
  rw [volume, det_mul, det_conjTranspose, Complex.star_def, mul_comm _ A.det,
    Complex.mul_conj, Complex.ofReal_re]

theorem volume_le (A : Matrix (Fin D) (Fin D) ℂ) :
    volume A ≤ mass A ^ D := by
  rw [volume_eq]
  exact (posSemidef_conjTranspose_mul_self A).pow_card_mul_det_re_le_trace_re_pow

theorem volume_eq_iff (A : Matrix (Fin D) (Fin D) ℂ) :
    volume A = mass A ^ D ↔ Aᴴ * A = ((mass A / D : ℝ) : ℂ) • 1 := by
  rw [volume_eq]
  exact (posSemidef_conjTranspose_mul_self A).pow_card_mul_det_re_eq_trace_re_pow_iff

theorem volume_product (h : A.det * B.det * C.det = z ^ D) :
    ((D : ℝ) ^ 3 * Complex.normSq z) ^ D = volume A * volume B * volume C := by
  have hd := congrArg Complex.normSq h
  simp only [map_pow, Complex.normSq_mul] at hd
  rw [mul_pow, ← hd, pow_right_comm]
  unfold volume
  ring

/-- A branch producing a perfect maximally entangled vector has this
lower bound on the product of the three local masses. -/
theorem branch_le (hD : 0 < D) (h : A.det * B.det * C.det = z ^ D) :
    (D : ℝ) ^ 3 * Complex.normSq z ≤ mass A * mass B * mass C := by
  apply le_of_pow_le_pow_left₀ hD.ne' (mul_nonneg (mul_nonneg
    (mass_nonneg _) (mass_nonneg _)) (mass_nonneg _))
  rw [volume_product h, mul_pow, mul_pow]
  exact mul_le_mul (mul_le_mul (volume_le A) (volume_le B) (volume_nonneg B)
    (pow_nonneg (mass_nonneg A) _)) (volume_le C) (volume_nonneg C)
      (mul_nonneg (pow_nonneg (mass_nonneg A) _) (pow_nonneg (mass_nonneg B) _))

/-- Retain the determinant of the middle matrix instead of bounding
it by its mean squared singular value. -/
theorem acceptance (hD : 0 < D) (h : A.det * B.det * C.det = z ^ D) (hz : z ≠ 0)
    {p : ℝ} (hp : 0 ≤ p)
    (he : p * (mass A * mass B * mass C) ≤ (D : ℝ) ^ 3 * Complex.normSq z) :
    0 < mass B ∧ (p * mass B) ^ D ≤ volume B := by
  have hm := (mul_pos (pow_pos (Nat.cast_pos.mpr hD) 3)
    (Complex.normSq_pos.mpr hz)).trans_le (branch_le hD h)
  have ha := (mass_nonneg A).lt_of_ne fun he ↦ by
    rw [← he, zero_mul, zero_mul] at hm
    exact lt_irrefl _ hm
  have hb := (mass_nonneg B).lt_of_ne fun he ↦ by
    rw [← he, mul_zero, zero_mul] at hm
    exact lt_irrefl _ hm
  have hc := (mass_nonneg C).lt_of_ne fun he ↦ by
    rw [← he, mul_zero] at hm
    exact lt_irrefl _ hm
  refine ⟨hb, le_of_mul_le_mul_left (le_of_mul_le_mul_right ?_ (pow_pos hc D)) (pow_pos ha D)⟩
  have hg := pow_le_pow_left₀ (mul_nonneg hp hm.le) he D
  rw [volume_product h, show p * (mass A * mass B * mass C) =
    mass A * (p * mass B) * mass C by ring, mul_pow, mul_pow (mass A)] at hg
  exact hg.trans (mul_le_mul (mul_le_mul_of_nonneg_right (volume_le A) (volume_nonneg B))
    (volume_le C) (volume_nonneg C) (mul_nonneg (pow_pos ha D).le (volume_nonneg B)))

/-- If a family succeeds with weight at least `p`, one nonzero
record has a normalized determinant at least `p`. Only determinants
of the two endpoints occur in the exact scalar equations. -/
theorem exists_volume {I : Type} [Fintype I] (hD : 0 < D)
    (A B C : I → Matrix (Fin D) (Fin D) ℂ) (z : I → ℂ)
    (h : ∀ i, (A i).det * (B i).det * (C i).det = z i ^ D)
    (hz : ∑ i, Complex.normSq (z i) ≠ 0) {p : ℝ} (hp : 0 ≤ p)
    (hm : p * ∑ i, mass (A i) * mass (B i) * mass (C i) ≤
      (D : ℝ) ^ 3 * ∑ i, Complex.normSq (z i)) :
    ∃ i, z i ≠ 0 ∧ 0 < mass (B i) ∧ (p * mass (B i)) ^ D ≤ volume (B i) := by
  classical
  rw [Finset.mul_sum, Finset.mul_sum] at hm
  obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero hz
  by_contra! hno
  have hs (i) (hi : z i ≠ 0) :
      (D : ℝ) ^ 3 * Complex.normSq (z i) < p * (mass (A i) * mass (B i) * mass (C i)) := by
    by_contra! hle
    obtain ⟨hb, hv⟩ := acceptance hD (h i) hi hp hle
    exact (hno i hi hb).not_ge hv
  apply hm.not_gt
  apply sum_lt_sum _ ⟨j, hj, hs j (mt Complex.normSq_eq_zero.mpr hj')⟩
  intro i _
  by_cases hi : z i ≠ 0
  · exact (hs i hi).le
  rw [not_ne_iff.mp hi, map_zero, mul_zero]
  exact mul_nonneg hp (mul_nonneg (mul_nonneg (mass_nonneg _) (mass_nonneg _)) (mass_nonneg _))

/-- The normalized determinant is one only at a scaled isometry. -/
theorem rigid (hD : 0 < D) (hm : 0 < mass B) (he : mass B ^ D ≤ volume B) :
    ∃ c : ℂ, c ≠ 0 ∧ Bᴴ * B = c • 1 := by
  have hd : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  exact ⟨_, Complex.ofReal_ne_zero.mpr (div_ne_zero hm.ne' hd),
    (volume_eq_iff B).mp (le_antisymm (volume_le B) he)⟩

/-- Exact saturation supplies at least one scaled isometry. -/
theorem exists_rigid {I : Type} [Fintype I] (hD : 0 < D)
    (A B C : I → Matrix (Fin D) (Fin D) ℂ) (z : I → ℂ)
    (h : ∀ i, (A i).det * (B i).det * (C i).det = z i ^ D)
    (hz : ∑ i, Complex.normSq (z i) ≠ 0)
    (hm : (D : ℝ) ^ 3 * ∑ i, Complex.normSq (z i) =
      ∑ i, mass (A i) * mass (B i) * mass (C i)) :
    ∃ i, z i ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ (B i)ᴴ * B i = c • 1 := by
  obtain ⟨i, hi, hb, hv⟩ := exists_volume hD A B C z h hz zero_le_one
    (by rw [one_mul, hm])
  rw [one_mul] at hv
  exact ⟨i, hi, rigid hD hb hv⟩

end Matrix.Relay
