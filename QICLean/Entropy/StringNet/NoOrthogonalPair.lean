/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.StringNet.FrameAverage
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# No two orthogonal states of the doubled Fibonacci model have quantized mutual information

arXiv:2605.22424 asks whether the four-dimensional space of ground states of the doubled Fibonacci
string-net model on the torus has an orthogonal basis of states with quantized mutual information,
and conjectures that it has none (end of the section "Implications for the Fibonacci string-net
model"). We prove more: no two orthogonal unit vectors both have quantized mutual information.

A quantized vector is a multiple of the vector `(1, 0, 0, 1)`, or some product of modular matrices
takes it to `(x, 0, 0, y)` with `|x| = |y|` and `|x + y|² = 3 / 4`. The number `|ψ₀ + ψ₃|²` does not
change under the modular matrices, so it is `2` or `3 / 4`. For an orthogonal pair with both values
`3 / 4`, the second vector has the weights `3 / 10, *, *, 3 / 10` in the frame where the first is
`(x, 0, 0, y)`, and no such weights have integer entropy.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators

namespace StringNet

/-- The frames of a vector whose four coefficients have modulus `1 / 2`, up to a common phase. -/
theorem exists_frame_of_angles {δ μ ν : ℝ} {χ : Fin 4 → ℂ}
    (hχ : χ = ![Complex.exp (δ * Complex.I) / 2, Complex.exp ((μ + ν : ℝ) * Complex.I) / 2,
      Complex.exp ((μ - ν : ℝ) * Complex.I) / 2, Complex.exp ((-δ : ℝ) * Complex.I) / 2])
    (hq : HasQuantizedMutualInformation χ) :
    ∃ M ∈ modularProducts, (M *ᵥ χ) 1 = 0 ∧ (M *ᵥ χ) 2 = 0 ∧ ‖(M *ᵥ χ) 0‖ ^ 2 = 1 / 2 ∧
      ‖(M *ᵥ χ) 3‖ ^ 2 = 1 / 2 ∧ ‖(M *ᵥ χ) 0 + (M *ᵥ χ) 3‖ ^ 2 = 3 / 4 := by
  set C := Real.cos δ
  set D := Real.sin δ
  set m := Real.cos μ
  set t := Real.sin μ
  have hCD : C ^ 2 + D ^ 2 = 1 := Real.cos_sq_add_sin_sq δ
  have hmt : m ^ 2 + t ^ 2 = 1 := Real.cos_sq_add_sin_sq μ
  have hE (x : ℝ) : Complex.exp (x * Complex.I) = ⟨Real.cos x, Real.sin x⟩ :=
    Complex.ext (Complex.exp_ofReal_mul_I_re x) (Complex.exp_ofReal_mul_I_im x)
  have hunit : ∑ a, ‖χ a‖ ^ 2 = 1 := by
    rw [hχ, Fin.sum_univ_four]
    simp only [Matrix.cons_val, norm_div, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hout : χ 0 + χ 3 = ⟨C, 0⟩ := by
    rw [hχ]
    simp only [Matrix.cons_val, hE, Real.cos_neg, Real.sin_neg]
    apply Complex.ext <;> simp <;> ring
  have hdiff : χ 3 - χ 0 = ⟨0, -D⟩ := by
    rw [hχ]
    simp only [Matrix.cons_val, hE, Real.cos_neg, Real.sin_neg]
    apply Complex.ext
    · simp
    · simp; ring
  -- the frame `S T^j`
  have hframe (j : ℕ) : (modularS * modularT ^ j) *ᵥ χ = frameVec ⟨C, 0⟩ ⟨0, -D⟩
      ⟨Real.cos (ν + j * pentagonAngle) * m, Real.cos (ν + j * pentagonAngle) * t⟩
      ⟨-(Real.sin (ν + j * pentagonAngle) * t), Real.sin (ν + j * pentagonAngle) * m⟩ := by
    have e1 : Complex.exp ((j * pentagonAngle : ℝ) * Complex.I) * χ 1 =
        Complex.exp ((μ + (ν + j * pentagonAngle) : ℝ) * Complex.I) / 2 := by
      rw [hχ]
      simp only [Matrix.cons_val]
      rw [← mul_div_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have e2 : Complex.exp (-((j * pentagonAngle : ℝ) * Complex.I)) * χ 2 =
        Complex.exp ((μ - (ν + j * pentagonAngle) : ℝ) * Complex.I) / 2 := by
      rw [hχ]
      simp only [Matrix.cons_val]
      rw [← mul_div_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [frame_mulVec, hout, hdiff, e1, e2, hE, hE]
    generalize ν + j * pentagonAngle = v
    rw [Real.cos_add μ v, Real.sin_add μ v, Real.cos_sub μ v, Real.sin_sub μ v]
    congr 1 <;> apply Complex.ext <;> simp [m, t] <;> ring
  -- the weights of the frames
  have hsum0 (j : ℕ) : ‖((modularS * modularT ^ j) *ᵥ χ) 0‖ ^ 2 +
      ‖((modularS * modularT ^ j) *ᵥ χ) 3‖ ^ 2 =
      1 / 2 - 2 / 5 * defect D t (Real.cos (ν + j * pentagonAngle)) := by
    rw [hframe, frameVec_outer_add, defect]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    linear_combination 1 / 2 * hCD + 2 / 5 * Real.cos (ν + j * pentagonAngle) ^ 2 * hmt
  have hsum1 (j : ℕ) : ‖((modularS * modularT ^ j) *ᵥ χ) 1‖ ^ 2 +
      ‖((modularS * modularT ^ j) *ᵥ χ) 2‖ ^ 2 =
      1 / 2 + 2 / 5 * defect D t (Real.cos (ν + j * pentagonAngle)) := by
    have h1 := sum_norm_sq_mulVec (frame_mem j) χ
    rw [hunit, Fin.sum_univ_four] at h1
    linarith [hsum0 j]
  have hsub0 (j : ℕ) : ‖((modularS * modularT ^ j) *ᵥ χ) 0‖ ^ 2 -
      ‖((modularS * modularT ^ j) *ᵥ χ) 3‖ ^ 2 =
      √5 / 5 * (2 * (C * m * Real.cos (ν + j * pentagonAngle))) := by
    rw [hframe, frameVec_outer_sub]
    ring
  have hsub1 (j : ℕ) : ‖((modularS * modularT ^ j) *ᵥ χ) 1‖ ^ 2 -
      ‖((modularS * modularT ^ j) *ᵥ χ) 2‖ ^ 2 =
      -(√5 / 5) * (2 * (D * m * Real.sin (ν + j * pentagonAngle))) := by
    rw [hframe, frameVec_inner_sub]
    ring
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : √5 / 5 ≠ 0 := by positivity
  have hexc (j : ℕ) : 2 * ∑ a, (‖((modularS * modularT ^ j) *ᵥ χ) a‖ ^ 2) ^ 2 - 1 =
      excess D t (Real.cos (ν + j * pentagonAngle)) := by
    have h0 := hsum0 j
    have h1 := hsum1 j
    have h2 := hsub0 j
    have h3 := hsub1 j
    rw [Fin.sum_univ_four, excess]
    set p := ‖((modularS * modularT ^ j) *ᵥ χ) 0‖ ^ 2
    set p₁ := ‖((modularS * modularT ^ j) *ᵥ χ) 1‖ ^ 2
    set p₂ := ‖((modularS * modularT ^ j) *ᵥ χ) 2‖ ^ 2
    set p₃ := ‖((modularS * modularT ^ j) *ᵥ χ) 3‖ ^ 2
    have hs := Real.sin_sq_add_cos_sq (ν + j * pentagonAngle)
    set c := Real.cos (ν + j * pentagonAngle)
    set s := Real.sin (ν + j * pentagonAngle)
    set E := defect D t c
    have e : 2 * (p ^ 2 + p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) =
        (p + p₃) ^ 2 + (p₁ + p₂) ^ 2 + (p - p₃) ^ 2 + (p₁ - p₂) ^ 2 := by ring
    have hm2 : m ^ 2 = 1 - t ^ 2 := by linarith
    have hC2 : C ^ 2 = 1 - D ^ 2 := by linarith
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
    rw [e, h0, h1, h2, h3, ← hm2, ← hC2, ← hs2]
    linear_combination 4 / 25 * m ^ 2 * (C ^ 2 * c ^ 2 + D ^ 2 * s ^ 2) * h5
  obtain ⟨hm, hD, j, hj⟩ := vertices_analysis ν hCD hmt fun j ↦ by
    rcases hq.uniform_or hunit (frame_mem j) with h | h
    · right
      have h0 := hsum0 j
      have h2 := hsub0 j
      have h3 := hsub1 j
      rw [h 0, h 3] at h0 h2
      rw [h 1, h 2, sub_self] at h3
      rw [sub_self] at h2
      refine ⟨by linarith, ?_, ?_⟩
      · have := (mul_eq_zero.mp h2.symm).resolve_left h50
        linarith
      · have := (mul_eq_zero.mp h3.symm).resolve_left (neg_ne_zero.mpr h50)
        linarith
    · left
      rw [← hexc]
      linarith
  have h0 := hsum0 j
  have h1 := hsum1 j
  have h2 := hsub0 j
  rw [hj] at h0 h1
  rw [hm] at h2
  have n1 := sq_nonneg ‖((modularS * modularT ^ j) *ᵥ χ) 1‖
  have n2 := sq_nonneg ‖((modularS * modularT ^ j) *ᵥ χ) 2‖
  refine ⟨_, frame_mem j, ?_, ?_, by linarith, by linarith, ?_⟩
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
  · rw [outer_sum_mulVec (frame_mem j), hout, Complex.sq_norm, Complex.normSq_apply]
    linear_combination hCD - hD

/-- A vector with four coefficients of modulus `1 / 2` and quantized mutual information has a frame
in which only the outer coefficients are nonzero. -/
theorem exists_frame_of_uniform {ψ : Fin 4 → ℂ} (hψ : ∀ a, ‖ψ a‖ ^ 2 = 1 / 4)
    (hq : HasQuantizedMutualInformation ψ) :
    ∃ M ∈ modularProducts, (M *ᵥ ψ) 1 = 0 ∧ (M *ᵥ ψ) 2 = 0 ∧ ‖(M *ᵥ ψ) 0‖ ^ 2 = 1 / 2 ∧
      ‖(M *ᵥ ψ) 3‖ ^ 2 = 1 / 2 ∧ ‖(M *ᵥ ψ) 0 + (M *ᵥ ψ) 3‖ ^ 2 = 3 / 4 := by
  have hn (a : Fin 4) : ψ a = Complex.exp ((Complex.arg (ψ a) : ℝ) * Complex.I) / 2 := by
    have h1 : ‖ψ a‖ = 1 / 2 := by
      rw [← Real.sqrt_sq (norm_nonneg (ψ a)), hψ a, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (ψ a), h1]
    push_cast
    ring
  set α := fun a ↦ Complex.arg (ψ a)
  set g := (α 0 + α 3) / 2 with hg
  set u := Complex.exp ((-g : ℝ) * Complex.I) with hu
  have hu1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hphase (a : Fin 4) : u * ψ a = Complex.exp ((α a - g : ℝ) * Complex.I) / 2 := by
    rw [hn a, hu, ← mul_div_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  obtain ⟨M, hM, h1, h2, h3, h4, h5⟩ := exists_frame_of_angles (δ := (α 0 - α 3) / 2)
    (μ := (α 1 + α 2) / 2 - g) (ν := (α 1 - α 2) / 2) (χ := u • ψ) (by
      funext a
      rw [Pi.smul_apply, smul_eq_mul, hphase]
      fin_cases a <;> simp only [Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        congr 4 <;> rw [hg] <;> ring) (hq.smul hu1)
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_add, norm_mul, hu1, one_mul,
    mul_eq_zero, hu0, false_or] at h1 h2 h3 h4 h5
  exact ⟨M, hM, h1, h2, h3, h4, h5⟩

/-- **The states with quantized mutual information.** A unit vector with quantized mutual
information is a multiple of the vector `(1, 0, 0, 1)` fixed by `S` and `T`, or some product of
modular matrices sends it to `(x, 0, 0, y)` with `|x|² = |y|² = 1 / 2` and `|x + y|² = 3 / 4`. -/
theorem HasQuantizedMutualInformation.classification {ψ : Fin 4 → ℂ}
    (hq : HasQuantizedMutualInformation ψ) (h1 : ∑ a, ‖ψ a‖ ^ 2 = 1) :
    (ψ 1 = 0 ∧ ψ 2 = 0 ∧ ψ 3 = ψ 0) ∨
      ∃ M ∈ modularProducts, (M *ᵥ ψ) 1 = 0 ∧ (M *ᵥ ψ) 2 = 0 ∧ ‖(M *ᵥ ψ) 0‖ ^ 2 = 1 / 2 ∧
        ‖(M *ᵥ ψ) 3‖ ^ 2 = 1 / 2 ∧ ‖(M *ᵥ ψ) 0 + (M *ᵥ ψ) 3‖ ^ 2 = 3 / 4 := by
  by_cases h : ∃ M ∈ modularProducts, ∀ a, ‖(M *ᵥ ψ) a‖ ^ 2 = 1 / 4
  · right
    obtain ⟨M, hM, hu⟩ := h
    obtain ⟨N, hN, h2⟩ := exists_frame_of_uniform hu (hq.mulVec hM)
    rw [mulVec_mulVec] at h2
    exact ⟨N * M, mul_mem hN hM, h2⟩
  · left
    push Not at h
    have h2 {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M ∈ modularProducts) :
        1 / 2 ≤ ∑ a, (‖(M *ᵥ ψ) a‖ ^ 2) ^ 2 :=
      (hq.uniform_or h1 hM).resolve_left fun h3 ↦ by
        obtain ⟨a, ha⟩ := h M hM
        exact ha (h3 a)
    refine outer_eq_of_half_le h1 ?_ fun j ↦ h2 (frame_mem j)
    simpa using h2 (one_mem _)

/-- The overlap with the fixed vector takes two values. -/
theorem HasQuantizedMutualInformation.norm_outer_sum {ψ : Fin 4 → ℂ}
    (hq : HasQuantizedMutualInformation ψ) (h1 : ∑ a, ‖ψ a‖ ^ 2 = 1) :
    ‖ψ 0 + ψ 3‖ ^ 2 = 2 ∨ ‖ψ 0 + ψ 3‖ ^ 2 = 3 / 4 := by
  rcases hq.classification h1 with ⟨h2, h3, h4⟩ | ⟨M, hM, -, -, -, -, h2⟩
  · left
    rw [Fin.sum_univ_four, h2, h3, h4] at h1
    rw [h4, ← two_mul, norm_mul, mul_pow]
    simp only [norm_zero, Complex.norm_ofNat] at h1 ⊢
    linarith
  · right
    rwa [outer_sum_mulVec hM] at h2

/-- **No two orthogonal states of the doubled Fibonacci model have quantized mutual information.**
This is stronger than the conjecture of arXiv:2605.22424. -/
theorem not_orthogonal {ψ φ : Fin 4 → ℂ} (hψ : HasQuantizedMutualInformation ψ)
    (hφ : HasQuantizedMutualInformation φ) (hψ1 : ∑ a, ‖ψ a‖ ^ 2 = 1)
    (hφ1 : ∑ a, ‖φ a‖ ^ 2 = 1) : star ψ ⬝ᵥ φ ≠ 0 := by
  intro h
  rcases hψ.classification hψ1 with ⟨h1, h2, h3⟩ | ⟨M, hM, h1, h2, h3, h4, h5⟩
  · have hz : star (ψ 0) * (φ 0 + φ 3) = 0 := by
      rw [← h, dotProduct, Fin.sum_univ_four]
      simp [h1, h2, h3, mul_add]
    rcases mul_eq_zero.mp hz with h4 | h4
    · rw [star_eq_zero] at h4
      simp [Fin.sum_univ_four, h1, h2, h3, h4] at hψ1
    · have := hφ.norm_outer_sum hφ1
      rw [h4] at this
      norm_num at this
  · rw [← star_mulVec_dotProduct hM] at h
    have hφ' := hφ.uniform_or hφ1 hM
    have hφ1' := (sum_norm_sq_mulVec hM φ).trans hφ1
    have hs := hφ.norm_outer_sum hφ1
    rw [← outer_sum_mulVec hM φ] at hs
    set x := M *ᵥ ψ
    set y := M *ᵥ φ
    have hz : star (x 0) * y 0 + star (x 3) * y 3 = 0 := by
      rw [← h, dotProduct, Fin.sum_univ_four]
      simp [h1, h2]
    have n1 := congrArg (‖·‖ ^ 2) (eq_neg_of_add_eq_zero_left hz)
    simp only [norm_neg, norm_mul, norm_star, mul_pow, h3, h4] at n1
    have hz2 : star (x 0) * (y 0 + y 3) = (star (x 0) - star (x 3)) * y 3 := by
      linear_combination hz
    have n2 := congrArg (‖·‖ ^ 2) hz2
    simp only [norm_mul, norm_star, mul_pow, h3, ← star_sub] at n2
    have n3 : ‖x 0 - x 3‖ ^ 2 = 5 / 4 := by
      have := parallelogram_law_with_norm ℝ (x 0) (x 3)
      linarith
    rw [n3] at n2
    rw [Fin.sum_univ_four] at hφ1'
    have p1 := sq_nonneg ‖y 1‖
    have p2 := sq_nonneg ‖y 2‖
    rcases hs with hs | hs
    · rw [hs] at n2
      linarith
    · rw [hs] at n2
      have q3 : ‖y 3‖ ^ 2 = 3 / 10 := by linarith
      have q0 : ‖y 0‖ ^ 2 = 3 / 10 := by linarith
      rcases hφ' with h6 | h6
      · linarith [h6 0]
      · rw [Fin.sum_univ_four, q0, q3] at h6
        nlinarith [mul_nonneg p1 p2]

/-- **The conjecture.** The space of ground states of the doubled Fibonacci model on the torus has
no orthonormal basis of states with quantized mutual information (conjectured in arXiv:2605.22424,
end of the section "Implications for the Fibonacci string-net model"). -/
theorem not_exists_orthonormalBasis :
    ¬∃ b : OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 4)),
      ∀ i, HasQuantizedMutualInformation (b i).ofLp := by
  rintro ⟨b, hb⟩
  have hn (i : Fin 4) : ∑ a, ‖(b i).ofLp a‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, b.norm_eq_one, one_pow]
  refine not_orthogonal (hb 0) (hb 1) (hn 0) (hn 1) ?_
  have h := b.inner_eq_zero (show (0 : Fin 4) ≠ 1 by decide)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [dotProduct_comm]
  exact h

end StringNet
