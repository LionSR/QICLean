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

theorem volume_product (h : A * B * C = z • 1) :
    ((D : ℝ) ^ 3 * Complex.normSq z) ^ D = volume A * volume B * volume C := by
  have hd := congrArg (fun M ↦ Complex.normSq M.det) h
  simp only [det_mul, det_smul, Fintype.card_fin, det_one, mul_one, map_pow,
    Complex.normSq_mul] at hd
  rw [mul_pow, ← hd, pow_right_comm]
  unfold volume
  ring

/-- A branch producing a perfect maximally entangled vector has this
lower bound on the product of the three local masses. -/
theorem branch_le (hD : 0 < D) (h : A * B * C = z • 1) :
    (D : ℝ) ^ 3 * Complex.normSq z ≤ mass A * mass B * mass C := by
  apply le_of_pow_le_pow_left₀ hD.ne' (mul_nonneg (mul_nonneg
    (mass_nonneg _) (mass_nonneg _)) (mass_nonneg _))
  rw [volume_product h, mul_pow, mul_pow]
  exact mul_le_mul (mul_le_mul (volume_le A) (volume_le B) (volume_nonneg B)
    (pow_nonneg (mass_nonneg A) _)) (volume_le C) (volume_nonneg C)
      (mul_nonneg (pow_nonneg (mass_nonneg A) _) (pow_nonneg (mass_nonneg B) _))

/-- Equality forces the middle matrix to be a nonzero scalar multiple
of a unitary. The statement does not fix the endpoint matrices. -/
theorem rigid (hD : 0 < D) (h : A * B * C = z • 1) (hz : z ≠ 0)
    (he : (D : ℝ) ^ 3 * Complex.normSq z = mass A * mass B * mass C) :
    ∃ c : ℂ, c ≠ 0 ∧ Bᴴ * B = c • 1 := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hz' := Complex.normSq_pos.mpr hz
  have hp : 0 < volume A * volume B * volume C := by rw [← volume_product h]; positivity
  have ha := volume_nonneg A
  have hb := volume_nonneg B
  have hc := volume_nonneg C
  have hpa : 0 < volume A := ha.lt_of_ne fun e ↦ by
    rw [← e, zero_mul, zero_mul] at hp
    exact lt_irrefl _ hp
  have hpb : 0 < volume B := hb.lt_of_ne fun e ↦ by
    rw [← e, mul_zero, zero_mul] at hp
    exact lt_irrefl _ hp
  have hpc : 0 < volume C := hc.lt_of_ne fun e ↦ by
    rw [← e, mul_zero] at hp
    exact lt_irrefl _ hp
  have heq : volume B = mass B ^ D := by
    refine (volume_le B).eq_of_not_lt fun hlt ↦ ?_
    have hlt' : volume A * volume B * volume C < (mass A * mass B * mass C) ^ D := by
      rw [mul_pow, mul_pow]
      calc
        _ < volume A * mass B ^ D * volume C :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hpa) hpc
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (volume_le A)
          (pow_nonneg (mass_nonneg B) _)) (volume_le C) hc
          (mul_nonneg (pow_nonneg (mass_nonneg A) _) (pow_nonneg (mass_nonneg B) _))
    rw [← he, volume_product h] at hlt'
    exact lt_irrefl _ hlt'
  have hmb : mass B ≠ 0 := by
    intro hzero
    rw [heq, hzero, zero_pow hD.ne'] at hpb
    exact lt_irrefl _ hpb
  exact ⟨_, Complex.ofReal_ne_zero.mpr (div_ne_zero hmb hd.ne'), (volume_eq_iff B).mp heq⟩

/-- The summed branch bound is tight only if each individual bound is.
One nonzero branch thus supplies a scaled unitary in the middle. -/
theorem exists_rigid {I : Type} [Fintype I] (hD : 0 < D)
    (A B C : I → Matrix (Fin D) (Fin D) ℂ) (z : I → ℂ)
    (h : ∀ i, A i * B i * C i = z i • 1)
    (hz : ∑ i, Complex.normSq (z i) = (D : ℝ))
    (hm : ∑ i, mass (A i) * mass (B i) * mass (C i) = (D : ℝ) ^ 4) :
    ∃ i, ∃ c : ℂ, c ≠ 0 ∧ (B i)ᴴ * B i = c • 1 := by
  have hs : ∑ i, (D : ℝ) ^ 3 * Complex.normSq (z i) =
      ∑ i, mass (A i) * mass (B i) * mass (C i) := by
    rw [← Finset.mul_sum, hz, hm]
    ring
  obtain ⟨i, hi, hzi⟩ := exists_ne_zero_of_sum_ne_zero
    (hz.trans_ne (by exact_mod_cast hD.ne'))
  exact ⟨i, rigid hD (h i) (mt Complex.normSq_eq_zero.mpr hzi)
    ((sum_eq_sum_iff_of_le (fun j _ ↦ branch_le hD (h j))).mp hs i hi)⟩

end Matrix.Relay
