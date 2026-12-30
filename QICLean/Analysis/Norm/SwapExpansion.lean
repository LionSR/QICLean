/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.WeylBasis
public import QICLean.Algebra.Kronecker.MaximallyEntangled
import QICLean.Analysis.Norm.TraceOrthogonal

/-!
# The swap from a trace-orthogonal basis

For every trace-orthogonal basis normalized like unitaries on dimension
`d` the sum `∑ P_i ⊗ P_iᴴ` equals `d` times the swap. With the Weyl
basis this gives products of unitaries of total coefficient cost `d`.
-/

@[expose] public section

open Finset
open scoped Matrix Kronecker

namespace Matrix

variable {n ι : Type*} [Fintype n] [Nonempty n]
    [Fintype ι] [DecidableEq ι] {P : ι → Matrix n n ℂ}

/-- Reconstruction with the canonical trace coefficients. -/
theorem sum_trace_smul_of_orthogonal
    (ho : ∀ i j, ((P i)ᴴ * P j).trace = if i = j then (Fintype.card n : ℂ) else 0)
    (hc : Fintype.card ι = Fintype.card n * Fintype.card n) (M : Matrix n n ℂ) :
    ∑ i, ((P i)ᴴ * M).trace • P i = (Fintype.card n : ℂ) • M := by
  classical
  obtain ⟨c, he, _⟩ := exists_expansion_of_trace_orthogonal ho hc M
  rw [he, Finset.smul_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [trace_mul_sum_of_trace_orthogonal ho, mul_comm, mul_smul]

variable {d : ℕ} [NeZero d]

/-- Completeness for a matrix basis is the swap identity. -/
theorem sum_kronecker_conjTranspose_eq_smul_swapMatrix {A : ι → Matrix (Fin d) (Fin d) ℂ}
    (ho : ∀ i j, ((A i)ᴴ * A j).trace = if i = j then (d : ℂ) else 0)
    (hc : Fintype.card ι = d * d) :
    ∑ i, A i ⊗ₖ (A i)ᴴ = (d : ℂ) • swapMatrix d := by
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  have h := sum_trace_smul_of_orthogonal (P := A) (by simpa using ho) (by simpa using hc)
    (single l j 1)
  have he := congrArg (fun M ↦ M i k) h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, trace_mul_single,
    MulOpposite.op_one, one_smul, single_apply] at he
  simp only [Matrix.sum_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul, swapMatrix_apply]
  simpa only [mul_comm, eq_comm (a := l) (b := i)] using he

/-- The Weyl expansion of the swap has `d²` products, each with coefficient `1/d`. -/
theorem swapMatrix_eq_sum_weyl (d : ℕ) [NeZero d] :
    swapMatrix d = ∑ p : Fin d × Fin d,
      (d : ℂ)⁻¹ • (weylUnitary d p.1 p.2 ⊗ₖ (weylUnitary d p.1 p.2)ᴴ) := by
  have h := sum_kronecker_conjTranspose_eq_smul_swapMatrix
    (A := fun p : Fin d × Fin d ↦ weylUnitary d p.1 p.2)
    (fun _ _ ↦ trace_conjTranspose_weylUnitary_mul _ _ _ _ _) (by simp)
  rw [← Finset.smul_sum, h, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))]

end Matrix
