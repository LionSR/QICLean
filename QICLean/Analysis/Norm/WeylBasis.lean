/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixAux
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Shift-and-clock unitary basis

The `d²` Weyl unitaries are orthogonal for the trace pairing.
The geometric sum works for every positive dimension.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-- Phase convention for the Weyl operators. -/
noncomputable def weylPhase (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

private theorem star_weylPhase_mul_self (d : ℕ) : star (weylPhase d) * weylPhase d = 1 := by
  have hnorm : ‖weylPhase d‖ = 1 := by
    rw [weylPhase, show (2 * Real.pi * Complex.I / d : ℂ) =
      ((2 * Real.pi / d : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [RCLike.star_def, Complex.conj_mul', hnorm]; simp

private theorem sum_star_weylPhase_mul (d : ℕ) [NeZero d] (b b' : Fin d) :
    ∑ k : Fin d, star (weylPhase d ^ (b.val * k.val)) * weylPhase d ^ (b'.val * k.val) =
      if b = b' then (d : ℂ) else 0 := by
  have hpow (k : ℕ) : weylPhase d ^ k = Complex.exp (2 * Real.pi * Complex.I * k / d) := by
    rw [weylPhase, ← Complex.exp_natCast_mul]; congr 1; ring
  let r : ℂ := star (weylPhase d) ^ b.val * weylPhase d ^ b'.val
  simp_rw [show ∀ k : Fin d, star (weylPhase d ^ (b.val * k.val)) *
      weylPhase d ^ (b'.val * k.val) = r ^ k.val from fun k ↦ by
    rw [star_pow, pow_mul, pow_mul, ← mul_pow]]
  by_cases hbb' : b = b'
  · subst hbb'
    simp [show r = 1 by simp only [r, ← mul_pow, star_weylPhase_mul_self, one_pow]]
  · rw [ite_eq_right hbb']
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hself : weylPhase d ^ d = 1 := by
      rw [hpow, mul_div_cancel_right₀ _ hd, Complex.exp_two_pi_mul_I]
    have hrd : r ^ d = 1 := by
      simp only [r, mul_pow, ← pow_mul, mul_comm _ d]
      rw [pow_mul, pow_mul, ← star_pow, hself, star_one, one_pow, one_pow, mul_one]
    have hr1 : r ≠ 1 := fun hr1 ↦ by
      have heq : weylPhase d ^ b'.val = weylPhase d ^ b.val := by
        calc weylPhase d ^ b'.val
            = (weylPhase d ^ b.val * star (weylPhase d) ^ b.val) * weylPhase d ^ b'.val := by
              rw [← mul_pow, mul_comm (weylPhase d), star_weylPhase_mul_self, one_pow, one_mul]
          _ = weylPhase d ^ b.val * r := by simp [r, mul_assoc]
          _ = weylPhase d ^ b.val := by rw [hr1, mul_one]
      rw [hpow, hpow, Complex.exp_eq_exp_iff_exists_int] at heq
      obtain ⟨m, hm⟩ := heq
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : ((b'.val : ℂ) - b.val) = (m : ℂ) * d := (div_eq_iff hd).mp <|
        mul_left_cancel₀ hpi (by have h' := sub_eq_of_eq_add' hm; linear_combination h')
      have h3 : (b'.val : ℤ) - (b.val : ℤ) = m * (d : ℤ) := by exact_mod_cast h2
      have hne : (b'.val : ℤ) ≠ (b.val : ℤ) := by exact_mod_cast Ne.symm (Fin.val_ne_of_ne hbb')
      have hm0 : m ≠ 0 := fun hm0 ↦ hne (by rw [hm0, zero_mul] at h3; omega)
      rcases lt_or_gt_of_ne hm0 with hml | hmg
      · have : m * (d : ℤ) ≤ -(d : ℤ) := by nlinarith only [hml]
        omega
      · have : (d : ℤ) ≤ m * (d : ℤ) := by nlinarith only [hmg]
        omega
    have hgeom : (∑ k : Fin d, r ^ k.val) * (r - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ r ^ k), geom_sum_mul, hrd, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr1)

/-- Shift-and-clock matrix with translation `a` and frequency `b`. -/
noncomputable def weylUnitary (d : ℕ) (a b : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ if i + a = j then weylPhase d ^ (b.val * i.val) else 0

theorem weylUnitary_mem_unitaryGroup (d : ℕ) [NeZero d] (a b : Fin d) :
    weylUnitary d a b ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ k : Fin d, star (weylUnitary d a b k i) * weylUnitary d a b k j = if i = j then 1 else 0
  rw [Finset.sum_eq_single (i - a)
    (fun k _ hk ↦ by simp [weylUnitary, show k + a ≠ i from fun h ↦ hk (eq_sub_of_add_eq h)])
    (by simp)]
  simp only [weylUnitary, Matrix.of_apply, sub_add_cancel, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, star_pow, ← mul_pow, star_weylPhase_mul_self, one_pow]
  · simp [hij]

/-- Orthogonality in the normalized Hilbert--Schmidt inner product. -/
theorem trace_conjTranspose_weylUnitary_mul (d : ℕ) [NeZero d] (a b a' b' : Fin d) :
    ((weylUnitary d a b)ᴴ * weylUnitary d a' b').trace =
      if (a, b) = (a', b') then (d : ℂ) else 0 := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  have hinner (k : Fin d) : ∑ i : Fin d, star (weylUnitary d a b k i) * weylUnitary d a' b' k i =
      if a = a' then star (weylPhase d ^ (b.val * k.val)) * weylPhase d ^ (b'.val * k.val)
      else 0 := by
    rw [Finset.sum_eq_single (k + a) (fun _ _ hi ↦ by simp [weylUnitary, Ne.symm hi]) (by simp)]
    by_cases ha : a = a'
    · subst ha; simp [weylUnitary]
    · simp [weylUnitary, ha, show k + a' ≠ k + a from fun h ↦ ha (add_left_cancel h).symm]
  simp_rw [hinner]
  by_cases ha : a = a'
  · subst ha; simp only [↓reduceIte, sum_star_weylPhase_mul, Prod.mk.injEq, true_and]
  · simp [ha]

end Matrix
