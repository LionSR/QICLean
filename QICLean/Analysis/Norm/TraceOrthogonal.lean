/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixAux

/-!
# Coefficient costs of trace-orthogonal expansions

For a trace-orthogonal system normalized like unitaries on dimension
`d`, Parseval gives `∑ i, ‖c i‖² ≤ ‖M‖²` in operator norm. The ℓ¹ cost
of a full expansion is at most `d ‖M‖`. Both statements hold without
unitarity of the expansion elements.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open Finset

namespace Matrix

variable {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq ι]
    {P : ι → Matrix n n ℂ}
    (ho : ∀ i j, ((P i)ᴴ * P j).trace = if i = j then (Fintype.card n : ℂ) else 0)

include ho

/-- Recover a single coefficient by a normalized trace pairing. -/
theorem trace_mul_sum_of_trace_orthogonal (c : ι → ℂ) (i : ι) :
    ((P i)ᴴ * ∑ j, c j • P j).trace = c i * (Fintype.card n : ℂ) := by
  simp only [Finset.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, ho]
  rw [sum_eq_single i (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
  simp

/-- Parseval in the normalized Hilbert--Schmidt inner product. -/
theorem trace_conjTranspose_mul_of_trace_orthogonal (c : ι → ℂ)
    {M : Matrix n n ℂ} (hM : M = ∑ i, c i • P i) :
    (Mᴴ * M).trace = (Fintype.card n : ℂ) * ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
  rw [hM, conjTranspose_sum, Finset.sum_mul, trace_sum, Complex.ofReal_sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, trace_mul_sum_of_trace_orthogonal ho,
    smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow, mul_comm]

variable [Nonempty n] [DecidableEq n]

/-- The ℓ² coefficient norm is bounded by the operator norm. -/
theorem sum_norm_sq_le_of_trace_orthogonal (c : ι → ℂ)
    {M : Matrix n n ℂ} (hM : M = ∑ i, c i • P i) :
    ∑ i, ‖c i‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have h := Matrix.norm_trace_le_card_mul_norm (Mᴴ * M)
  rw [trace_conjTranspose_mul_of_trace_orthogonal ho c hM, norm_mul, Complex.norm_natCast,
    Complex.norm_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← star_eq_conjTranspose, CStarRing.norm_star_mul_self, ← sq] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr Fintype.card_pos)

/-- **Linear dimension cost.** Every trace-orthogonal basis with unitary
normalization gives a decomposition of cost at most `card n * ‖M‖`. -/
theorem exists_expansion_of_trace_orthogonal
    (hc : Fintype.card ι = Fintype.card n * Fintype.card n)
    (M : Matrix n n ℂ) :
    ∃ c : ι → ℂ, M = ∑ i, c i • P i ∧ ∑ i, ‖c i‖ ≤ (Fintype.card n : ℝ) * ‖M‖ := by
  have hlin : LinearIndependent ℂ P := Fintype.linearIndependent_iff.mpr fun f hf i ↦ by
    have h := trace_mul_sum_of_trace_orthogonal ho f i
    rw [hf, Matrix.mul_zero, trace_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hdim : Fintype.card ι = Module.finrank ℂ (Matrix n n ℂ) := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, hc]
  have : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hc]; positivity)
  let B := Module.Basis.mk hlin (le_of_eq (hlin.span_eq_top_of_card_eq_finrank hdim).symm)
  let c (i : ι) : ℂ := B.repr M i
  have he : M = ∑ i, c i • P i := by simpa [B, c] using (B.sum_repr M).symm
  refine ⟨c, he, le_of_sq_le_sq ?_ (by positivity)⟩
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ ‖c i‖)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, hc, Nat.cast_mul] at h
  rw [mul_pow, sq (Fintype.card n : ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_left (sum_norm_sq_le_of_trace_orthogonal ho c he)
    (by positivity))

end Matrix
