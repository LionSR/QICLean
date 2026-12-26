/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors, QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import QICLean.Init.EmptyIndex

/-!
# Traces of powers of a Hermitian matrix

`Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow`: the trace of a power of a Hermitian matrix
is the corresponding power sum of its eigenvalues.
`Matrix.IsHermitian.sum_eigenvalues_eq_one`: the eigenvalues of a Hermitian matrix of trace one sum
to one.
-/

@[expose] public section

/-- For a Hermitian matrix, the trace of every natural power is the power sum
of its Hermitian eigenvalues. -/
theorem Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    Matrix.trace (A ^ k) = ∑ i, (RCLike.ofReal (hA.eigenvalues i) : 𝕜) ^ k := by
  let U := hA.eigenvectorUnitary
  let D : Matrix ι ι 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hspec : A = (Unitary.conjStarAlgAut 𝕜 (Matrix ι ι 𝕜) U) D := by
    simpa [D, U] using hA.spectral_theorem
  calc
    Matrix.trace (A ^ k) =
        Matrix.trace (((Unitary.conjStarAlgAut 𝕜 (Matrix ι ι 𝕜) U) D) ^ k) := by
      rw [hspec]
    _ = Matrix.trace ((Unitary.conjStarAlgAut 𝕜 (Matrix ι ι 𝕜) U) (D ^ k)) := by
      rw [map_pow]
    _ = Matrix.trace (D ^ k) := by
      simp [Unitary.conjStarAlgAut_apply, D, Matrix.trace_mul_cycle]
    _ = ∑ i, (RCLike.ofReal (hA.eigenvalues i) : 𝕜) ^ k := by
      simp [D, Matrix.diagonal_pow]

/-- The eigenvalues of a Hermitian matrix of trace one sum to one. -/
theorem Matrix.IsHermitian.sum_eigenvalues_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (htr : A.trace = 1) : ∑ i, hA.eigenvalues i = 1 := by
  have h : ∑ i, (hA.eigenvalues i : ℂ) = 1 := hA.trace_eq_sum_eigenvalues.symm.trans htr
  exact_mod_cast h
