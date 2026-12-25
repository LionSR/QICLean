/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerEntropy.FourthMoment

/-!
# The fourth moment of a compressed unitary

Let `V` be an isometry from `ℂ^D` to a larger space, `P` a unitary matrix, and `A = Vᴴ P V` its
compression to the range of `V`. The fourth-moment trace of `A` is bounded by
`(D² + 6 D + 8) |tr A|² + (2 D + 6) ‖A‖² + |tr (Vᴴ P² V)|²`, with a remainder
`|tr A|² (D² - |tr A|²)` that vanishes only if `|tr A| ∈ {0, D}`.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators ComplexOrder

namespace StabilizerEntropy

/-- Cauchy–Schwarz for the Hilbert–Schmidt inner product. -/
theorem norm_trace_conjTranspose_mul_sq_le {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℂ) :
    ‖(Xᴴ * Y).trace‖ ^ 2 ≤ (Xᴴ * X).trace.re * (Yᴴ * Y).trace.re := by
  have h1 (Z : Matrix m n ℂ) : (Zᴴ * Z).trace.re = ∑ p : n × m, ‖Z p.2 p.1‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h2 : ‖(Xᴴ * Y).trace‖ ≤ ∑ p : n × m, ‖X p.2 p.1‖ * ‖Y p.2 p.1‖ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [← Fintype.sum_prod_type' fun (i : n) (j : m) ↦ star (X j i) * Y j i]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun p _ ↦ by rw [norm_mul, norm_star]
  calc ‖(Xᴴ * Y).trace‖ ^ 2 ≤ (∑ p : n × m, ‖X p.2 p.1‖ * ‖Y p.2 p.1‖) ^ 2 := by gcongr
    _ ≤ _ := by rw [h1, h1]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem trace_conjTranspose_mul_self_re_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℂ) : 0 ≤ (Xᴴ * X).trace.re :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).1

/-- The scalar inequality behind the compression bound. -/
private theorem scalar_bound {D τ S q f g c : ℝ} (hS : S ≤ D)
    (hf : f ≤ S) (hg : g ≤ S) (hc : c ^ 2 ≤ τ ^ 2 * ((D - S) * (S - g)))
    (hq : q ≤ τ ^ 2 * S) :
    τ ^ 4 + 4 * (τ ^ 2 * S) + 2 * q + 2 * S ^ 2 + 8 * (τ ^ 2 + c) + 2 * f + 4 * g +
        τ ^ 2 * (D ^ 2 - τ ^ 2) + 2 * S * (D - S) ≤
      (D ^ 2 + 6 * D + 8) * τ ^ 2 + (2 * D + 6) * S := by
  have h1 : 8 * c ≤ 6 * τ ^ 2 * (D - S) + 4 * (S - g) := by
    have h0 : 0 ≤ 6 * τ ^ 2 * (D - S) + 4 * (S - g) := by
      have := mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr hS)
      linarith
    refine abs_le_of_sq_le_sq' ?_ h0 |>.2
    nlinarith [sq_nonneg (6 * τ ^ 2 * (D - S) - 4 * (S - g)),
      mul_nonneg (mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr hS)) (sub_nonneg.mpr hg)]
  nlinarith

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [Fintype Ω] [DecidableEq Ω]

/-- **Compression bound.** -/
theorem fourthMomentTrace_compression_le {V : Matrix X Ω ℂ} (hV : Vᴴ * V = 1) {P : Matrix X X ℂ}
    (hP : Pᴴ * P = 1) :
    fourthMomentTrace (Vᴴ * P * V) + ‖(Vᴴ * P * V).trace‖ ^ 2 *
        ((Fintype.card Ω : ℝ) ^ 2 - ‖(Vᴴ * P * V).trace‖ ^ 2) ≤
      ((Fintype.card Ω : ℝ) ^ 2 + 6 * Fintype.card Ω + 8) * ‖(Vᴴ * P * V).trace‖ ^ 2 +
        (2 * Fintype.card Ω + 6) * (Vᴴ * P * V * (Vᴴ * P * V)ᴴ).trace.re +
        ‖(Vᴴ * (P * P) * V).trace‖ ^ 2 := by
  have hP' : P * Pᴴ = 1 := mul_eq_one_comm.mp hP
  set A := Vᴴ * P * V with hA
  have hAH : Aᴴ = Vᴴ * Pᴴ * V := by
    simp only [hA, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  -- the parts of `P V` and `Pᴴ V` outside the range of `V`
  let N : Matrix X Ω ℂ := P * V - V * A
  let M : Matrix X Ω ℂ := Pᴴ * V - V * Aᴴ
  have hN : Nᴴ * N = 1 - Aᴴ * A := by
    have e1 : (P * V)ᴴ * (P * V) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP, Matrix.one_mul, hV]
    have e2 : (P * V)ᴴ * (V * A) = Aᴴ * A := by
      rw [conjTranspose_mul, ← Matrix.mul_assoc, ← hAH]
    have e3 : (V * A)ᴴ * (P * V) = Aᴴ * A := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, ← hA]
    have e4 : (V * A)ᴴ * (V * A) = Aᴴ * A := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
    simp only [N, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, e1, e2, e3, e4]
    abel
  have hM : Mᴴ * M = 1 - A * Aᴴ := by
    have e1 : (Pᴴ * V)ᴴ * (Pᴴ * V) = 1 := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc P, hP', Matrix.one_mul, hV]
    have e2 : (Pᴴ * V)ᴴ * (V * Aᴴ) = A * Aᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← hA]
    have e3 : (V * Aᴴ)ᴴ * (Pᴴ * V) = A * Aᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
        ← hAH]
    have e4 : (V * Aᴴ)ᴴ * (V * Aᴴ) = A * Aᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
        hV, Matrix.one_mul]
    simp only [M, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, e1, e2, e3, e4]
    abel
  have hMN : Mᴴ * N = Vᴴ * (P * P) * V - A * A := by
    have e1 : (Pᴴ * V)ᴴ * (P * V) = Vᴴ * (P * P) * V := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have e2 : (Pᴴ * V)ᴴ * (V * A) = A * A := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← hA]
    have e3 : (V * Aᴴ)ᴴ * (P * V) = A * A := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
        ← hA]
    have e4 : (V * Aᴴ)ᴴ * (V * A) = A * A := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
        hV, Matrix.one_mul]
    simp only [M, N, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, e1, e2, e3, e4]
    abel
  set D : ℝ := (Fintype.card Ω : ℝ) with hD
  set S : ℝ := (A * Aᴴ).trace.re with hS
  have hS' : (Aᴴ * A).trace.re = S := by rw [Matrix.trace_mul_comm]
  have hS0 : 0 ≤ S := by rw [← hS']; exact trace_conjTranspose_mul_self_re_nonneg A
  have tM : (Mᴴ * M).trace.re = D - S := by
    rw [hM, trace_sub, trace_one, Complex.sub_re, Complex.natCast_re]
  have tN : (Nᴴ * N).trace.re = D - S := by
    rw [hN, trace_sub, trace_one, Complex.sub_re, Complex.natCast_re, hS']
  have hSD : S ≤ D := by
    have := trace_conjTranspose_mul_self_re_nonneg M
    linarith
  -- the trace of `A²`
  have hQS : ‖(A * A).trace‖ ≤ S := by
    have h := norm_trace_conjTranspose_mul_sq_le Aᴴ A
    rw [conjTranspose_conjTranspose, hS'] at h
    exact abs_le_of_sq_le_sq' (by rw [sq S]; exact h) hS0 |>.2
  have hQ : ‖(A * A).trace‖ ≤ ‖(Vᴴ * (P * P) * V).trace‖ + (D - S) := by
    have h := norm_trace_conjTranspose_mul_sq_le M N
    rw [tM, tN, ← sq] at h
    have h1 := abs_le_of_sq_le_sq' h (by linarith) |>.2
    rw [hMN, trace_sub] at h1
    have h2 := norm_sub_norm_le (A * A).trace (Vᴴ * (P * P) * V).trace
    rw [norm_sub_rev] at h2
    linarith
  have hQ2 : ‖(A * A).trace‖ ^ 2 ≤ ‖(Vᴴ * (P * P) * V).trace‖ ^ 2 + 2 * S * (D - S) := by
    have hu := norm_nonneg (Vᴴ * (P * P) * V).trace
    have hq := norm_nonneg (A * A).trace
    rcases le_total ‖(A * A).trace‖ ‖(Vᴴ * (P * P) * V).trace‖ with h | h
    · have h1 := pow_le_pow_left₀ hq h 2
      have h2 := mul_nonneg (mul_nonneg zero_le_two hS0) (sub_nonneg.mpr hSD)
      linarith
    · have h1 := mul_le_mul (by linarith : ‖(A * A).trace‖ - ‖(Vᴴ * (P * P) * V).trace‖ ≤ D - S)
        (by linarith : ‖(A * A).trace‖ + ‖(Vᴴ * (P * P) * V).trace‖ ≤ 2 * S) (by linarith)
        (by linarith)
      linarith
  -- the words of length four
  have hf : (A * Aᴴ * (A * Aᴴ)).trace.re ≤ S := by
    have h := trace_conjTranspose_mul_self_re_nonneg (M * A)
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, trace_sub, Complex.sub_re, hS'] at h
    have e : (Aᴴ * (A * Aᴴ * A)).trace = (A * Aᴴ * (A * Aᴴ)).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e] at h
    linarith
  have hg0 : ((M * Aᴴ)ᴴ * (M * Aᴴ)).trace.re = S - (A * A * Aᴴ * Aᴴ).trace.re := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ,
      hM, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
    simp only [Matrix.mul_assoc]
    rfl
  have hg : (A * A * Aᴴ * Aᴴ).trace.re ≤ S := by
    have h := trace_conjTranspose_mul_self_re_nonneg (M * Aᴴ)
    linarith
  -- the words of length three
  have hc3 : ‖A.trace‖ ^ 2 - (A.trace * (A * Aᴴ * Aᴴ).trace).re =
      (A.trace * (Mᴴ * (M * Aᴴ)).trace).re := by
    rw [← Matrix.mul_assoc, hM, Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_conjTranspose,
      mul_sub, Complex.sub_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hc : (-(A.trace * (Mᴴ * (M * Aᴴ)).trace).re) ^ 2 ≤
      ‖A.trace‖ ^ 2 * ((D - S) * (S - (A * A * Aᴴ * Aᴴ).trace.re)) := by
    have h := norm_trace_conjTranspose_mul_sq_le M (M * Aᴴ)
    rw [tM, hg0] at h
    calc (-(A.trace * (Mᴴ * (M * Aᴴ)).trace).re) ^ 2
        ≤ ‖A.trace * (Mᴴ * (M * Aᴴ)).trace‖ ^ 2 := by
          rw [neg_sq]
          exact sq_le_sq' (neg_le_of_abs_le (Complex.abs_re_le_norm _)) (Complex.re_le_norm _)
      _ = ‖A.trace‖ ^ 2 * ‖(Mᴴ * (M * Aᴴ)).trace‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ ≤ _ := by gcongr
  have hq : ((A * A).trace * star A.trace ^ 2).re ≤ ‖A.trace‖ ^ 2 * S := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_pow, norm_star, mul_comm]
    gcongr
  have h := scalar_bound hSD hf hg hc hq
  rw [fourthMomentTrace]
  linarith

end StabilizerEntropy
