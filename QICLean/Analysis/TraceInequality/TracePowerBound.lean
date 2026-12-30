/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.SchattenVariational
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Trace Hölder for general products and power traces

Polar decomposition extends the positive-operator inequality to
arbitrary finite lists of square matrices, allowing operator norms
at any subset of positions. Identical factors give an upper bound
on even power traces by moments of the Gram matrix.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Multi-factor Hölder for arbitrary, possibly singular or nonnormal,
matrices. A zero weight contributes the operator norm. -/
theorem norm_trace_prod_le_schattenWeight {m : ℕ} (A : Fin m → Matrix n n ℂ)
    (θ : Fin m → ℝ) (hθ : ∀ j, 0 ≤ θ j) (hsum : ∑ j, θ j = 1) :
    ‖(List.ofFn A).prod.trace‖ ≤ ∏ j, schattenWeight (CFC.abs (A j)) (θ j) := by
  choose U hu he using fun i ↦ exists_unitary_mul_abs (A i)
  have h := norm_trace_list_prod_mul_le_of_posSemidef U (fun j ↦ CFC.abs (A j))
    (fun j ↦ abs_posSemidef _) θ hθ hsum
  rw [show (fun j ↦ U j * CFC.abs (A j)) = A from funext fun j ↦ (he j).symm] at h
  have h1 : ∏ i, ‖U i‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ l2_opNorm_unitary_le_one (hu i)
  exact h.trans (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦
    schattenWeight_nonneg (abs_posSemidef _) _) h1)

/-- The reciprocal-exponent form for arbitrary positive Hölder exponents. -/
theorem norm_trace_prod_le_schattenNorm {m : ℕ} (A : Fin m → Matrix n n ℂ)
    (p : Fin m → ℝ) (hp : ∀ j, 0 < p j) (hsum : ∑ j, (p j)⁻¹ = 1) :
    ‖(List.ofFn A).prod.trace‖ ≤ ∏ j, schattenNorm (A j) (p j) := by
  refine (norm_trace_prod_le_schattenWeight A _ (fun i ↦ (inv_pos.mpr (hp i)).le) hsum).trans_eq ?_
  exact Finset.prod_congr rfl fun i _ ↦ (schattenNorm_eq_schattenWeight _ (hp i).ne').symm

/-- The absolute trace of `M^k` is at most the `k`th moment of its singular values. -/
theorem norm_trace_pow_le_re_trace_abs_pow (M : Matrix n n ℂ) (k : ℕ) :
    ‖(M ^ k).trace‖ ≤ ((CFC.abs M) ^ k).trace.re := by
  by_cases hk : k = 0
  · simp [hk]
  have hp := abs_posSemidef M
  have he : ∑ _i : Fin k, (k : ℝ)⁻¹ = 1 := by
    simp [nsmul_eq_mul, hk]
  have h := norm_trace_prod_le_schattenWeight (fun _ : Fin k ↦ M) (fun _ ↦ (k : ℝ)⁻¹)
    (fun _ ↦ by positivity) he
  have hpow : cfc (fun x : ℝ ↦ x ^ (1 / (k : ℝ)⁻¹)) (CFC.abs M) = CFC.abs M ^ k := by
    simp only [one_div, inv_inv, Real.rpow_natCast]
    exact cfc_pow_id _ _ hp.isHermitian.isSelfAdjoint
  have hn : 0 ≤ (CFC.abs M ^ k).trace.re :=
    (Complex.nonneg_iff.mp (hp.pow k).trace_nonneg).1
  simpa only [List.ofFn_const, List.prod_replicate, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, schattenWeight_of_ne_zero _ (show (k : ℝ)⁻¹ ≠ 0 by positivity), hpow,
    Real.rpow_inv_natCast_pow hn hk] using h

/-- Even powers require no square root on the right-hand side. -/
theorem norm_trace_even_pow_le_re_trace_gram_pow (M : Matrix n n ℂ) (k : ℕ) :
    ‖(M ^ (2 * k)).trace‖ ≤ ((Mᴴ * M) ^ k).trace.re := by
  refine (norm_trace_pow_le_re_trace_abs_pow M (2 * k)).trans_eq ?_
  rw [pow_mul, CFC.abs_sq, star_eq_conjTranspose]

end Matrix
