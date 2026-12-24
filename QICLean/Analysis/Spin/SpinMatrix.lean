/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spin matrices

The spin-`S` matrices with `S = n / 2`, in the basis `Fin (n + 1)` of eigenvectors of the third
one: `S³ = diag(n/2, n/2 - 1, …, -n/2)`, and `S¹ = (S⁺ + S⁻)/2`, `S² = (S⁺ - S⁻)/(2i)` with
the raising matrix `S⁺` and its transpose `S⁻`. For `n = 1` they are half the Pauli matrices.

## Main definitions

* `Matrix.spinRaising`: the matrix `S⁺`.
* `Matrix.spinMatrix`: the matrices `S¹, S², S³`, indexed by `0, 1, 2 : Fin 3`.

## Main results

* `Matrix.spinMatrix_comm_zero_one` and its cyclic versions: `[S¹, S²] = i S³`.
* `Matrix.spinMatrix_casimir`: `(S¹)² + (S²)² + (S³)² = S(S+1)`.
* `Matrix.exp_conj_eq_cos_add_sin`: if `[A, B] = i C` and `[A, C] = -i B`, then
  `e^{-iθA} B e^{iθA} = cos θ B + sin θ C`.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, equation `spin relations`, Lemma `lem spin rotations` and the
  proof of Lemma `lem corr ineq`.
-/

@[expose] public section

namespace Matrix

/-- The weight `√((i+1)(n-i))` of the transition between the basis vectors `i` and `i + 1`. -/
noncomputable def spinWeight (n i : ℕ) : ℝ :=
  √(((i : ℝ) + 1) * ((n : ℝ) - i))

/-- The raising matrix `S⁺` of spin `n / 2`: it maps the basis vector `i + 1` to
`√((i+1)(n-i))` times the basis vector `i`. -/
noncomputable def spinRaising (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦ if (j : ℕ) = i + 1 then (spinWeight n i : ℂ) else 0

/-- The spin matrices `S¹, S², S³` of spin `S = n / 2`, indexed by `0, 1, 2`. -/
noncomputable def spinMatrix (n : ℕ) : Fin 3 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ![(1 / 2 : ℂ) • (spinRaising n + (spinRaising n)ᵀ),
    (-Complex.I / 2) • (spinRaising n - (spinRaising n)ᵀ),
    diagonal fun i : Fin (n + 1) ↦ ((n : ℂ) / 2 - (i : ℕ))]

theorem spinMatrix_zero (n : ℕ) :
    spinMatrix n 0 = (1 / 2 : ℂ) • (spinRaising n + (spinRaising n)ᵀ) := rfl

theorem spinMatrix_one (n : ℕ) :
    spinMatrix n 1 = (-Complex.I / 2) • (spinRaising n - (spinRaising n)ᵀ) := rfl

theorem spinMatrix_two (n : ℕ) :
    spinMatrix n 2 = diagonal fun i : Fin (n + 1) ↦ ((n : ℂ) / 2 - (i : ℕ)) := rfl

private theorem spinWeight_mul_self {n : ℕ} (i : Fin (n + 1)) :
    (spinWeight n i : ℂ) * (spinWeight n i : ℂ) = ((i : ℕ) + 1) * ((n : ℂ) - (i : ℕ)) := by
  have hi : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  rw [spinWeight, ← Complex.ofReal_mul, Real.mul_self_sqrt
    (mul_nonneg (by positivity) (sub_nonneg.mpr hi))]
  push_cast
  ring

/-- `S⁺ S⁻` is diagonal. -/
theorem spinRaising_mul_transpose (n : ℕ) :
    spinRaising n * (spinRaising n)ᵀ =
      diagonal fun i : Fin (n + 1) ↦ (((i : ℕ) : ℂ) + 1) * ((n : ℂ) - (i : ℕ)) := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [spinRaising, transpose_apply, of_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    by_cases hi : (i : ℕ) < n
    · rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin (n + 1))]
      · simp [spinWeight_mul_self]
      · intro k _ hk
        rw [ite_eq_right fun h ↦ hk (Fin.ext h), zero_mul]
      · simp
    · have hin : (i : ℕ) = n := by omega
      rw [Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right (by omega), zero_mul]]
      simp [hin]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : (k : ℕ) = i + 1
    · rw [ite_eq_right (c := (k : ℕ) = j + 1) fun h2 ↦ hij (Fin.ext (by omega)), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- `S⁻ S⁺` is diagonal. -/
theorem transpose_mul_spinRaising (n : ℕ) :
    (spinRaising n)ᵀ * spinRaising n =
      diagonal fun i : Fin (n + 1) ↦ ((i : ℕ) : ℂ) * ((n : ℂ) + 1 - (i : ℕ)) := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [spinRaising, transpose_apply, of_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    by_cases hi : (i : ℕ) = 0
    · rw [Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right (by omega), zero_mul]]
      simp [hi]
    · rw [Finset.sum_eq_single (⟨i - 1, by omega⟩ : Fin (n + 1))]
      · have h : (i : ℕ) = i - 1 + 1 := by omega
        rw [ite_eq_left h, spinWeight_mul_self]
        have h' : (((i : ℕ) - 1 : ℕ) : ℂ) = (i : ℕ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi), Nat.cast_one]
        simp only [h']
        ring
      · intro k _ hk
        rw [ite_eq_right fun h ↦ hk (Fin.ext (by simp only; omega)), zero_mul]
      · simp
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : (i : ℕ) = k + 1
    · rw [ite_eq_right (c := (j : ℕ) = k + 1) fun h2 ↦ hij (Fin.ext (by omega)), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private theorem spinMatrix_two_mul_spinRaising (n : ℕ) :
    spinMatrix n 2 * spinRaising n - spinRaising n * spinMatrix n 2 = spinRaising n := by
  ext i j
  rw [spinMatrix_two, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  simp only [spinRaising, of_apply]
  split_ifs with h
  · rw [h]; push_cast; ring
  · simp

private theorem spinMatrix_two_mul_transpose (n : ℕ) :
    spinMatrix n 2 * (spinRaising n)ᵀ - (spinRaising n)ᵀ * spinMatrix n 2 =
      -(spinRaising n)ᵀ := by
  ext i j
  rw [spinMatrix_two, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  simp only [spinRaising, transpose_apply, Matrix.neg_apply, of_apply]
  split_ifs with h
  · rw [h]; push_cast; ring
  · simp

/-- `[S¹, S²] = i S³`. -/
theorem spinMatrix_comm_zero_one (n : ℕ) :
    spinMatrix n 0 * spinMatrix n 1 - spinMatrix n 1 * spinMatrix n 0 =
      Complex.I • spinMatrix n 2 := by
  have h : spinRaising n * (spinRaising n)ᵀ - (spinRaising n)ᵀ * spinRaising n =
      (2 : ℂ) • spinMatrix n 2 := by
    rw [spinRaising_mul_transpose, transpose_mul_spinRaising, spinMatrix_two, diagonal_sub,
      ← diagonal_smul]
    congr 1; funext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : Complex.I • spinMatrix n 2 = (Complex.I / 2) • ((2 : ℂ) • spinMatrix n 2) := by
    rw [smul_smul]; congr 1; ring
  rw [h2, ← h, spinMatrix_zero, spinMatrix_one]
  simp only [smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
  module

/-- `[S³, S¹] = i S²`. -/
theorem spinMatrix_comm_two_zero (n : ℕ) :
    spinMatrix n 2 * spinMatrix n 0 - spinMatrix n 0 * spinMatrix n 2 =
      Complex.I • spinMatrix n 1 := by
  have h1 := spinMatrix_two_mul_spinRaising n
  have h2 := spinMatrix_two_mul_transpose n
  rw [spinMatrix_zero, spinMatrix_one, smul_smul]
  have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
  have h : spinRaising n - (spinRaising n)ᵀ =
      (spinMatrix n 2 * spinRaising n - spinRaising n * spinMatrix n 2) +
        (spinMatrix n 2 * (spinRaising n)ᵀ - (spinRaising n)ᵀ * spinMatrix n 2) := by
    rw [h1, h2, sub_eq_add_neg]
  rw [hI, h]
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  module

/-- `[S², S³] = i S¹`. -/
theorem spinMatrix_comm_one_two (n : ℕ) :
    spinMatrix n 1 * spinMatrix n 2 - spinMatrix n 2 * spinMatrix n 1 =
      Complex.I • spinMatrix n 0 := by
  have h1 := spinMatrix_two_mul_spinRaising n
  have h2 := spinMatrix_two_mul_transpose n
  have h : spinRaising n + (spinRaising n)ᵀ =
      (spinMatrix n 2 * spinRaising n - spinRaising n * spinMatrix n 2) -
        (spinMatrix n 2 * (spinRaising n)ᵀ - (spinRaising n)ᵀ * spinMatrix n 2) := by
    rw [h1, h2, sub_neg_eq_add]
  rw [spinMatrix_zero, h, spinMatrix_one]
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  module

/-- `(S¹)² + (S²)² + (S³)² = S(S+1)` with `S = n / 2`. -/
theorem spinMatrix_casimir (n : ℕ) :
    ∑ i, spinMatrix n i * spinMatrix n i = ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) • 1 := by
  have h : spinMatrix n 0 * spinMatrix n 0 + spinMatrix n 1 * spinMatrix n 1 =
      (1 / 2 : ℂ) • (spinRaising n * (spinRaising n)ᵀ + (spinRaising n)ᵀ * spinRaising n) := by
    have hI : -Complex.I / 2 * (-Complex.I / 2) = -1 / 4 := by
      linear_combination (1 / 4 : ℂ) * Complex.I_mul_I
    rw [spinMatrix_zero, spinMatrix_one, smul_mul_smul_comm, smul_mul_smul_comm, hI]
    simp only [add_mul, mul_add, sub_mul, mul_sub]
    module
  rw [Fin.sum_univ_three, h, spinRaising_mul_transpose, transpose_mul_spinRaising,
    spinMatrix_two, diagonal_mul_diagonal, diagonal_add, ← diagonal_smul, diagonal_add,
    smul_one_eq_diagonal]
  congr 1; funext i; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-! ### Entries -/

/-- Entries of `S¹` are nonnegative real numbers. -/
theorem spinMatrix_zero_apply (n : ℕ) (i j : Fin (n + 1)) :
    spinMatrix n 0 i j = (((if (j : ℕ) = i + 1 then spinWeight n i else 0) +
      (if (i : ℕ) = j + 1 then spinWeight n j else 0)) / 2 : ℝ) := by
  rw [spinMatrix_zero, Matrix.smul_apply, Matrix.add_apply]
  simp only [spinRaising, transpose_apply, of_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- Entries of `S²` are `-i` times the entries of `(S⁺ - S⁻)/2`. -/
theorem spinMatrix_one_apply (n : ℕ) (i j : Fin (n + 1)) :
    spinMatrix n 1 i j = -Complex.I * (((if (j : ℕ) = i + 1 then spinWeight n i else 0) -
      (if (i : ℕ) = j + 1 then spinWeight n j else 0)) / 2 : ℝ) := by
  rw [spinMatrix_one, Matrix.smul_apply, Matrix.sub_apply]
  simp only [spinRaising, transpose_apply, of_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- The spin matrices are Hermitian. -/
theorem isHermitian_spinMatrix (n : ℕ) (i : Fin 3) : (spinMatrix n i).IsHermitian := by
  ext a b
  rw [conjTranspose_apply]
  fin_cases i
  · simp only [Fin.zero_eta, spinMatrix_zero_apply, Complex.star_def, Complex.conj_ofReal]
    rw [add_comm]
  · simp only [Fin.mk_one, spinMatrix_one_apply, Complex.star_def, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  · change star (spinMatrix n 2 b a) = spinMatrix n 2 a b
    rw [spinMatrix_two, diagonal_apply, diagonal_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

/-! ### Rotations -/

private theorem conj_derivative_eq_zero {R : Type*} [Ring R] {K D D' : R}
    (h : K * D - D * K + D' = 0) (P Q : R) :
    (P * K * D + P * D') * Q + P * D * (-K * Q) = 0 := by
  have h' : (P * K * D + P * D') * Q + P * D * (-K * Q) = P * (K * D - D * K + D') * Q := by
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, neg_mul, mul_neg]
    abel
  rw [h', h, mul_zero, zero_mul]

open scoped Matrix.Norms.Operator in
/-- **Rotations.** If `[A, B] = i C` and `[A, C] = -i B`, then
`e^{-iθA} B e^{iθA} = cos θ B + sin θ C`. For the spin matrices this is the rotation by the angle
`θ` about one of the coordinate axes (arXiv:2204.12896, Lemma `lem spin rotations`). -/
theorem exp_conj_eq_cos_add_sin {m : Type*} [Fintype m] [DecidableEq m] {A B C : Matrix m m ℂ}
    (hB : A * B - B * A = Complex.I • C) (hC : A * C - C * A = -Complex.I • B) (θ : ℝ) :
    NormedSpace.exp (θ • (-Complex.I • A)) * B * NormedSpace.exp (θ • (Complex.I • A)) =
      Real.cos θ • B + Real.sin θ • C := by
  set K := Complex.I • A with hK
  have hKneg : -Complex.I • A = -K := by rw [hK, neg_smul]
  have hKB : K * B - B * K = -C := by
    rw [hK, smul_mul_assoc, mul_smul_comm, ← smul_sub, hB, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hKC : K * C - C * K = B := by
    rw [hK, smul_mul_assoc, mul_smul_comm, ← smul_sub, hC, smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul]
  let D : ℝ → Matrix m m ℂ := fun t ↦ Real.cos t • B + Real.sin t • C
  let G : ℝ → Matrix m m ℂ := fun t ↦ NormedSpace.exp (t • K) * D t * NormedSpace.exp (t • -K)
  have hG : ∀ t, HasDerivAt G 0 t := fun t ↦ by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) K t
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-K) t
    have hD : HasDerivAt D (-Real.sin t • B + Real.cos t • C) t :=
      ((Real.hasDerivAt_cos t).smul_const B).add ((Real.hasDerivAt_sin t).smul_const C)
    refine ((h1.mul hD).mul h2).congr_deriv ?_
    have hkey : K * D t - D t * K + (-Real.sin t • B + Real.cos t • C) = 0 := by
      have : K * D t - D t * K = Real.cos t • (K * B - B * K) + Real.sin t • (K * C - C * K) := by
        simp only [D, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
        abel
      rw [this, hKB, hKC, smul_neg, neg_smul]
      abel
    exact conj_derivative_eq_zero hkey _ _
  have hconst : G θ = G 0 := is_const_of_deriv_eq_zero (fun t ↦ (hG t).differentiableAt)
    (fun t ↦ (hG t).deriv) θ 0
  have h0 : G 0 = B := by simp [G, D]
  have hinv : NormedSpace.exp (θ • -K) * NormedSpace.exp (θ • K) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (by simp only [smul_neg]; exact (Commute.refl _).neg_left)]
    simp
  have hinv' : NormedSpace.exp (θ • K) * NormedSpace.exp (θ • -K) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (by simp only [smul_neg]; exact (Commute.refl _).neg_right)]
    simp
  rw [hKneg]
  nth_rewrite 1 [← h0]
  rw [← hconst]
  calc _ = NormedSpace.exp (θ • -K) * NormedSpace.exp (θ • K) * D θ *
        (NormedSpace.exp (θ • -K) * NormedSpace.exp (θ • K)) := by simp only [G, mul_assoc]
    _ = _ := by rw [hinv, one_mul, mul_one]

end Matrix
