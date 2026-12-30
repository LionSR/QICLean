/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.RelayRigidity
public import QICLean.Analysis.TraceNorm.Variational
import QICLean.Analysis.Majorization.KyFanDominance
import QICLean.Analysis.Isometry.PolarUnitaryCorrection
import Mathlib.Tactic.Ring

/-!
# An interior trace-norm bound on a three-matrix overlap

For arbitrary square matrices this file proves
`|Tr(A B C)|^6 ≤ ‖A‖₂² ‖B‖₁² ‖C‖₂² ‖A B C‖₂⁴`.
It suffices to factor the interior matrix into two matrices of equal
Hilbert--Schmidt norm, diagonalize the first half of the resulting
product, and apply scalar inequalities to the diagonal entries.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix MatrixOrder ComplexOrder

namespace Matrix.Relay

/-- Polynomial Hölder inequality for combining unnormalized overlaps.
It uses Cauchy--Schwarz twice and allows zero weights. -/
theorem sum_cube {J : Type} [Fintype J] {x a b : J → ℝ}
    (hx : ∀ i, 0 ≤ x i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, x i ^ 3 ≤ a i * b i ^ 2) :
    (∑ i, x i) ^ 3 ≤ (∑ i, a i) * (∑ i, b i) ^ 2 := by
  have hs : 0 ≤ ∑ i, x i := sum_nonneg fun i _ ↦ hx i
  rcases hs.eq_or_lt with h0 | hp
  · rw [← h0, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sum_nonneg fun i _ ↦ ha i) (sq_nonneg _)
  let y := fun i ↦ Real.sqrt (a i * x i)
  have hy (i : J) : y i ^ 2 = a i * x i :=
    Real.sq_sqrt (mul_nonneg (ha i) (hx i))
  have hxy : (∑ i, x i) ^ 2 ≤ (∑ i, y i) * (∑ i, b i) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun i _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ hb i)
    intro i _
    apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide)
      (mul_nonneg (Real.sqrt_nonneg _) (hb i))
    rw [mul_pow, hy]
    calc
      _ = x i ^ 3 * x i := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (h i) (hx i)).trans_eq (by ring)
  have hy' : (∑ i, y i) ^ 2 ≤ (∑ i, a i) * ∑ i, x i :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ ↦ ha i) (fun i _ ↦ hx i)
      (fun i _ ↦ (hy i).le)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ((∑ i, x i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i, y i) * ∑ i, b i) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hxy _
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hy' (sq_nonneg _)).trans_eq (by ring)

variable {D : ℕ} {U : Matrix (Fin D) (Fin D) ℂ}

theorem mass_unitary_left (hu : U ∈ unitaryGroup (Fin D) ℂ) (M : Matrix (Fin D) (Fin D) ℂ) :
    mass (U * M) = mass M := by
  have h : Uᴴ * U = 1 := hu.1
  rw [mass, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,
    h, Matrix.one_mul, mass]

theorem mass_unitary_right (hu : U ∈ unitaryGroup (Fin D) ℂ) (M : Matrix (Fin D) (Fin D) ℂ) :
    mass (M * U) = mass M := by
  have h : U * Uᴴ = 1 := hu.2
  rw [mass, conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm Uᴴ,
    Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one, mass]

/-- Split the middle factor evenly in Hilbert--Schmidt norm. -/
theorem split (B : Matrix (Fin D) (Fin D) ℂ) :
    ∃ S T, S * T = B ∧ mass S = traceNorm B ∧ mass T = traceNorm B := by
  let H := CFC.sqrt (Bᴴ * B)
  let T := CFC.sqrt H
  have hH : H.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have ht : T.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have he : T * T = H := CFC.sqrt_mul_sqrt_self _ hH.nonneg
  have hm : mass T = traceNorm B := by
    rw [mass, ht.isHermitian.eq, he, show H.trace = _ from
      trace_sqrt_conjTranspose_mul_self_eq_traceNorm B, Complex.ofReal_re]
  obtain ⟨W, hw, -⟩ := exists_unitary_polar_correction B
  refine ⟨(W : Matrix (Fin D) (Fin D) ℂ) * T, T, ?_, (mass_unitary_left W.property T).trans hm, hm⟩
  rw [Matrix.mul_assoc, he]
  exact hw.symm


private theorem diagonal_mass (M : Matrix (Fin D) (Fin D) ℂ) :
    ∑ i, ‖M i i‖ ^ 2 ≤ mass M := by
  rw [mass_eq]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq]
  exact single_le_sum (f := fun j ↦ Complex.normSq (M j i))
    (fun _ _ ↦ Complex.normSq_nonneg _) (mem_univ i)

private theorem diagonal_product (P Q : Matrix (Fin D) (Fin D) ℂ) :
    (∑ i, ‖(P * Q) i i‖) ^ 2 ≤ mass P * mass Q := by
  calc
    _ ≤ (∑ z : Fin D × Fin D, ‖P z.1 z.2‖ * ‖Q z.2 z.1‖) ^ 2 := by
      apply pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ norm_nonneg _)
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro i _
      rw [Matrix.mul_apply]
      simpa only [norm_mul] using norm_sum_le univ (fun j ↦ P i j * Q j i)
    _ ≤ _ := by
      refine (sum_mul_sq_le_sq_mul_sq univ (fun z : Fin D × Fin D ↦ ‖P z.1 z.2‖)
        (fun z ↦ ‖Q z.2 z.1‖)).trans_eq ?_
      simp only [Fintype.sum_prod_type, ← Complex.normSq_eq_norm_sq, mass_eq]
      exact congrArg (· * _) sum_comm

private theorem diagonal_cube (M : Matrix (Fin D) (Fin D) ℂ) :
    ‖M.trace‖ ^ 3 ≤ mass M * (∑ i, Real.sqrt ‖M i i‖) ^ 2 := by
  calc
    _ ≤ (∑ i, ‖M i i‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le _ (fun i ↦ M i i)) _
    _ ≤ (∑ i, ‖M i i‖ ^ 2) * (∑ i, Real.sqrt ‖M i i‖) ^ 2 := by
      exact sum_cube (fun _ ↦ norm_nonneg _) (fun _ ↦ sq_nonneg _)
        (fun _ ↦ Real.sqrt_nonneg _) (fun i ↦ by rw [Real.sq_sqrt (norm_nonneg _), pow_succ])
    _ ≤ _ := mul_le_mul_of_nonneg_right (diagonal_mass _) (sq_nonneg _)

private theorem diagonal_six (A S T C : Matrix (Fin D) (Fin D) ℂ)
    (hd : ∀ i j, i ≠ j → (A * S) i j = 0) :
    ‖(A * S * (T * C)).trace‖ ^ 6 ≤
      mass A * mass S * (mass T * mass C) * mass (A * S * (T * C)) ^ 2 := by
  let M := A * S * (T * C)
  have he (i : Fin D) : M i i = (A * S) i i * (T * C) i i := by
    unfold M
    rw [Matrix.mul_apply]
    exact sum_eq_single_of_mem (f := fun j ↦ (A * S) i j * (T * C) j i) i
      (mem_univ _) fun j _ hji ↦ by rw [hd i j hji.symm, zero_mul]
  have h : (∑ i, Real.sqrt ‖M i i‖) ^ 2 ≤
      (∑ i, ‖(A * S) i i‖) * (∑ i, ‖(T * C) i i‖) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    intro i _
    rw [Real.sq_sqrt (norm_nonneg _), he, norm_mul]
  calc
    _ = (‖M.trace‖ ^ 3) ^ 2 := by rw [← pow_mul]
    _ ≤ (mass M * (∑ i, Real.sqrt ‖M i i‖) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (diagonal_cube M) _
    _ ≤ (mass M * ((∑ i, ‖(A * S) i i‖) * (∑ i, ‖(T * C) i i‖))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mass_nonneg _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left h (mass_nonneg M)) _
    _ ≤ _ := by
      rw [mul_pow, mul_comm, mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (diagonal_product A S)
        (diagonal_product T C) (sq_nonneg _)
        (mul_nonneg (mass_nonneg _) (mass_nonneg _))) (sq_nonneg _)


/-- **Interior overlap inequality.** The middle factor contributes
its trace norm. No inverses or lower singular-value estimates enter. -/
theorem overlap (A B C : Matrix (Fin D) (Fin D) ℂ) :
    Complex.normSq (A * B * C).trace ^ 3 ≤
      mass A * traceNorm B ^ 2 * mass C * mass (A * B * C) ^ 2 := by
  obtain ⟨S, T, hst, hs, ht⟩ := split B
  obtain ⟨U, hu, V, hv, h⟩ := exists_unitary_mul_diagonal_singularValues_mul (A * S)
  have huu : Uᴴ * U = 1 := hu.1
  have hu' : U * Uᴴ = 1 := hu.2
  have hvv : Vᴴ * V = 1 := hv.1
  have hv' : V * Vᴴ = 1 := hv.2
  have hd : ∀ i j, i ≠ j → (Uᴴ * A * (S * Vᴴ)) i j = 0 := by
    intro i j hij
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, h, Matrix.mul_assoc _ V,
      hv', Matrix.mul_one, ← Matrix.mul_assoc, huu, Matrix.one_mul]
    exact diagonal_apply_ne _ hij
  have hprod : Uᴴ * A * (S * Vᴴ) * (V * T * (C * U)) = Uᴴ * (A * B * C) * U := by
    simp only [← hst, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hvv, Matrix.one_mul]
  have tr : (Uᴴ * (A * B * C) * U).trace = (A * B * C).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hu', Matrix.one_mul]
  have hu₁ : Uᴴ ∈ unitaryGroup (Fin D) ℂ := Unitary.star_mem hu
  have hv₁ : Vᴴ ∈ unitaryGroup (Fin D) ℂ := Unitary.star_mem hv
  have ho := diagonal_six _ _ (V * T) (C * U) hd
  rw [hprod, tr, mass_unitary_left hu₁, mass_unitary_right hv₁, mass_unitary_left hv,
    mass_unitary_right hu, mass_unitary_right hu, mass_unitary_left hu₁, hs, ht] at ho
  rw [Complex.normSq_eq_norm_sq, ← pow_mul]
  exact ho.trans_eq (by ring)

end Matrix.Relay
