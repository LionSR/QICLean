/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Matrix.Order
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.Variational
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# The Powers–Størmer inequality and nearby purifications

For positive semidefinite matrices `A` and `B` there is a contraction `Z` such that
`tr (A - B)² ≤ Re tr (Z (A² - B²))`, which is the inequality of Powers and Størmer
`‖A - B‖₂² ≤ ‖A² - B²‖₁` in dual form.

Two purifications of nearby states are related by a unitary of the purifying system up to a small
error. If `M` and `N` are the coefficient matrices of two vectors of `A ⊗ E`, and the expectations
of every operator `Z` of `A` in the reduced states `M Mᴴ` and `N Nᴴ` differ by at most `ε ‖Z‖`, then
`tr ((M V - N)ᴴ (M V - N)) ≤ ε` for a unitary `V` of `E`. No condition on the dimensions is needed,
since the purifying systems are equal.

## Main results

* `Matrix.PosSemidef.exists_trace_sub_sq_le`: the Powers–Størmer inequality in dual form.
* `Matrix.exists_mem_unitaryGroup_trace_mul_sub_le`: nearby purifications.

## References

* R. T. Powers and E. Størmer, *Free states of the canonical anticommutation relations*,
  Commun. Math. Phys. 16 (1970), Lemma 4.1.
* A. Uhlmann, *The "transition probability" in the state space of a ∗-algebra*,
  Rep. Math. Phys. 9 (1976).
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A Hermitian matrix `S` is the difference `S₁ - S₂` of two positive semidefinite matrices, and
`Z S = S Z = S₁ + S₂` for a contraction `Z`, with `S₁ S = S₁²` and `S₂ S = - S₂²`. -/
private theorem IsHermitian.exists_sign {S : Matrix n n ℂ} (hS : S.IsHermitian) :
    ∃ Z S₁ S₂ : Matrix n n ℂ, ‖Z‖ ≤ 1 ∧ S₁.PosSemidef ∧ S₂.PosSemidef ∧ S = S₁ - S₂ ∧
      Z * S = S₁ + S₂ ∧ S * Z = S₁ + S₂ := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ S) :=
    (Matrix.finite_real_spectrum (A := S)).continuousOn f
  have hsa : IsSelfAdjoint S := hS
  refine ⟨cfc (fun x : ℝ ↦ if 0 ≤ x then (1 : ℝ) else -1) S, cfc (fun x : ℝ ↦ max x 0) S,
    cfc (fun x : ℝ ↦ max (-x) 0) S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine norm_cfc_le zero_le_one fun x _ ↦ ?_
    split_ifs <;> simp
  · exact nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right _ _)
  · exact nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right _ _)
  · rw [← cfc_sub _ _ S (hc _) (hc _)]
    conv_lhs => rw [← cfc_id ℝ S]
    refine cfc_congr fun x _ ↦ ?_
    rcases le_total 0 x with h | h <;> simp [h]
  · nth_rw 2 [← cfc_id ℝ S]
    rw [← cfc_mul _ _ S (hc _) (hc _), ← cfc_add (a := S) _ _ (hc _) (hc _)]
    refine cfc_congr fun x _ ↦ ?_
    rcases lt_or_ge x 0 with h | h
    · simp [h.not_ge, h.le]
    · simp [h]
  · nth_rw 1 [← cfc_id ℝ S]
    rw [← cfc_mul _ _ S (hc _) (hc _), ← cfc_add (a := S) _ _ (hc _) (hc _)]
    refine cfc_congr fun x _ ↦ ?_
    rcases lt_or_ge x 0 with h | h
    · simp [h.not_ge, h.le]
    · simp [h]

/-- **The Powers–Størmer inequality in dual form.** For positive semidefinite `A` and `B` there is
a contraction `Z` with `tr (A - B)² ≤ Re tr (Z (A² - B²))`. Powers and Størmer, Lemma 4.1. -/
theorem PosSemidef.exists_trace_sub_sq_le {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    ∃ Z : Matrix n n ℂ, ‖Z‖ ≤ 1 ∧
      ((A - B) * (A - B)).trace.re ≤ (Z * (A * A - B * B)).trace.re := by
  obtain ⟨Z, S₁, S₂, hZ, h₁, h₂, hS, hZS, hSZ⟩ := (hA.isHermitian.sub hB.isHermitian).exists_sign
  refine ⟨Z, hZ, ?_⟩
  have e1 : (Z * (A * A - B * B)).trace = ((S₁ + S₂) * (A + B)).trace := by
    have h : (2 : ℂ) * (Z * (A * A - B * B)).trace = 2 * ((S₁ + S₂) * (A + B)).trace := by
      calc _ = (Z * ((A - B) * (A + B)) + Z * ((A + B) * (A - B))).trace := by
            rw [← Matrix.mul_add, two_mul, ← trace_add, ← Matrix.mul_add]
            congr 2
            noncomm_ring
        _ = ((S₁ + S₂) * (A + B)).trace + ((A + B) * (S₁ + S₂)).trace := by
            rw [trace_add, ← Matrix.mul_assoc, hZS, ← hSZ, trace_mul_comm Z, Matrix.mul_assoc,
              Matrix.mul_assoc]
        _ = _ := by rw [trace_mul_comm (A + B), two_mul]
    exact mul_left_cancel₀ two_ne_zero h
  have e2 : ((S₁ + S₂) * (A + B)).trace - ((A - B) * (A - B)).trace =
      2 * (S₁ * B).trace + 2 * (S₂ * A).trace := by
    have h3 : (A - B) * (A - B) = S₁ * (A - B) - S₂ * (A - B) := by
      conv_lhs => rw [hS]
      rw [Matrix.sub_mul, ← hS]
    rw [h3, ← trace_sub, two_mul, two_mul, ← trace_add, ← trace_add, ← trace_add]
    congr 1
    noncomm_ring
  have h4 : 0 ≤ (S₁ * B).trace := h₁.trace_mul_nonneg hB
  have h5 : 0 ≤ (S₂ * A).trace := h₂.trace_mul_nonneg hA
  have h6 := congrArg Complex.re e2
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] at h6
  rw [e1]
  linarith [(Complex.nonneg_iff.mp h4).1, (Complex.nonneg_iff.mp h5).1]

omit [DecidableEq m] in
/-- The trace norm depends only on the Gram matrix. -/
private theorem traceNorm_congr_gram {l : Type*} [Fintype l] {A : Matrix m n ℂ} {B : Matrix l n ℂ}
    (h : Aᴴ * A = Bᴴ * B) : traceNorm A = traceNorm B := by
  rw [traceNorm_eq_re_trace_sqrt_gram, traceNorm_eq_re_trace_sqrt_gram, h]

/-- The trace norm of `√(M Mᴴ) √(N Nᴴ)` is the trace norm of `Mᴴ N`. -/
theorem traceNorm_sqrt_mul_sqrt_eq (M N : Matrix m n ℂ) :
    traceNorm (CFC.sqrt (M * Mᴴ) * CFC.sqrt (N * Nᴴ)) = traceNorm (Mᴴ * N) := by
  set A := CFC.sqrt (M * Mᴴ)
  set B := CFC.sqrt (N * Nᴴ)
  have hA : Aᴴ = A := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hB : Bᴴ = B := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hAA : A * A = M * Mᴴ :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose M).nonneg
  have hBB : B * B = N * Nᴴ :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose N).nonneg
  calc traceNorm (A * B) = traceNorm (Mᴴ * B) := traceNorm_congr_gram (by
        simp only [conjTranspose_mul, hA, hB, conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc A A, hAA, Matrix.mul_assoc])
    _ = traceNorm ((Mᴴ * B)ᴴ) := (traceNorm_conjTranspose _).symm
    _ = traceNorm ((Mᴴ * N)ᴴ) := traceNorm_congr_gram (by
        simp only [conjTranspose_mul, hB, conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc B B, hBB, Matrix.mul_assoc])
    _ = traceNorm (Mᴴ * N) := traceNorm_conjTranspose _

/-- **Purifications of nearby states are related by a unitary up to a small error.** Let `M` and
`N` be the coefficient matrices of two vectors of a product of two systems. If the expectations of
every operator `Z` of the first system in the reduced states `M Mᴴ` and `N Nᴴ` differ by at most
`ε ‖Z‖`, then a unitary `V` of the second system satisfies `tr ((M V - N)ᴴ (M V - N)) ≤ ε`. -/
theorem exists_mem_unitaryGroup_trace_mul_sub_le (M N : Matrix m n ℂ) {ε : ℝ}
    (h : ∀ Z : Matrix m m ℂ, ‖Z‖ ≤ 1 → ‖(Z * (M * Mᴴ)).trace - (Z * (N * Nᴴ)).trace‖ ≤ ε) :
    ∃ V ∈ unitaryGroup n ℂ, ((M * V - N)ᴴ * (M * V - N)).trace.re ≤ ε := by
  set A := CFC.sqrt (M * Mᴴ) with hAdef
  set B := CFC.sqrt (N * Nᴴ) with hBdef
  have hA : A.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hB : B.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hAA : A * A = M * Mᴴ :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose M).nonneg
  have hBB : B * B = N * Nᴴ :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose N).nonneg
  obtain ⟨V, hV, hVtr⟩ := exists_mem_unitaryGroup_trace_conjTranspose_mul_eq (Mᴴ * N)
  have hVV : V * Vᴴ = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 hV
  refine ⟨V, hV, ?_⟩
  obtain ⟨Z, hZ, hPS⟩ := hA.exists_trace_sub_sq_le hB
  have h1 : (Z * (A * A - B * B)).trace.re ≤ ε := by
    rw [hAA, hBB, Matrix.mul_sub, trace_sub]
    exact (Complex.re_le_norm _).trans (h Z hZ)
  refine le_trans ?_ (hPS.trans h1)
  -- the overlap of the two square roots is at most the trace norm of `Mᴴ N`
  have h2 : (A * B).trace.re ≤ traceNorm (Mᴴ * N) := by
    rw [← traceNorm_sqrt_mul_sqrt_eq]
    refine (Complex.re_le_norm _).trans ?_
    have h3 := norm_trace_conjTranspose_mul_unitary_le (A * B) (one_mem (unitaryGroup m ℂ))
    rwa [Matrix.mul_one, trace_conjTranspose, norm_star] at h3
  have h4 : ((M * V)ᴴ * N).trace.re = traceNorm (Mᴴ * N) := by
    have h5 : ((M * V)ᴴ * N).trace = star ((Mᴴ * N)ᴴ * V).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [h5, hVtr]
    simp
  have h6 : (Nᴴ * (M * V)).trace.re = traceNorm (Mᴴ * N) := by
    rw [← h4, ← Complex.conj_re, ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have h7 : ((M * V)ᴴ * (M * V)).trace = (A * A).trace := by
    rw [hAA, trace_mul_comm, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hVV,
      Matrix.one_mul]
  have h8 : (Nᴴ * N).trace = (B * B).trace := by rw [hBB, trace_mul_comm]
  have e1 : ((M * V - N)ᴴ * (M * V - N)).trace.re =
      (A * A).trace.re + (B * B).trace.re - 2 * traceNorm (Mᴴ * N) := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
      trace_sub, h7, h8]
    simp only [Complex.sub_re, h4, h6]
    ring
  have e2 : ((A - B) * (A - B)).trace.re =
      (A * A).trace.re + (B * B).trace.re - 2 * (A * B).trace.re := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      trace_mul_comm B A]
    simp only [Complex.sub_re]
    ring
  rw [e1, e2]
  linarith

end Matrix
