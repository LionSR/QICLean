/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import QICLean.Init.EmptyIndex

/-!
# Gram blocks of pairs of vectors

For matrices with two columns, the products `Xᴴ Y` are `2 × 2` matrices, on which the determinant is
a quadratic form with polar form `detPolar X Y = ½ (tr X tr Y - tr (X Y))`. This module collects the
elementary inequalities between traces and determinants of such blocks that enter the least
expectation of a tensor power on vectors of Schmidt rank two.

## Main results

* `Matrix.two_mul_sqrt_det_mul_det_le_trace_mul`: `2 √(det G det H) ≤ tr (G H)` for Gram matrices.
* `Matrix.detPolar_gram_add_nonneg`: the symmetric part of the wedge of two pairs of vectors has
  nonnegative squared norm.
* `Matrix.re_trace_mul_conjTranspose_add_le`: the bound for two blocks with opposite traces.
-/

@[expose] public section

open scoped BigOperators ComplexOrder

namespace Matrix

/-- The polar form of the determinant of `2 × 2` matrices. -/
noncomputable def detPolar (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (X.trace * Y.trace - (X * Y).trace) / 2

theorem detPolar_self (X : Matrix (Fin 2) (Fin 2) ℂ) : detPolar X X = X.det := by
  simp only [detPolar, trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem detPolar_comm (X Y : Matrix (Fin 2) (Fin 2) ℂ) : detPolar X Y = detPolar Y X := by
  rw [detPolar, detPolar, trace_mul_comm X Y, mul_comm X.trace]

theorem det_add_eq_detPolar (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (X + Y).det = X.det + Y.det + 2 * detPolar X Y := by
  simp only [detPolar, trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.add_apply]
  ring

theorem detPolar_sum {ι : Type*} (s t : Finset ι) (X Y : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    detPolar (∑ i ∈ s, X i) (∑ j ∈ t, Y j) = ∑ i ∈ s, ∑ j ∈ t, detPolar (X i) (Y j) := by
  simp only [detPolar, trace_sum, Finset.sum_mul_sum, ← Finset.sum_div, ← Finset.sum_sub_distrib]

section Gram

variable {α β : Type*} [Fintype α] [Fintype β]

private theorem two_mul_sqrt_le_aux {a b c e x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (h1 : 0 ≤ a * b - (x ^ 2 + y ^ 2)) (h2 : 0 ≤ c * e - (u ^ 2 + v ^ 2)) :
    2 * √((a * b - (x ^ 2 + y ^ 2)) * (c * e - (u ^ 2 + v ^ 2))) ≤
      a * c + b * e + 2 * (x * u + y * v) := by
  set A := √(a * b)
  set B := √(c * e)
  set p := √(x ^ 2 + y ^ 2)
  set q := √(u ^ 2 + v ^ 2)
  have hA : A ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have hB : B ^ 2 = c * e := Real.sq_sqrt (by positivity)
  have hp : p ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hq : q ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hpA : p ≤ A := Real.sqrt_le_sqrt (by linarith)
  have hqB : q ≤ B := Real.sqrt_le_sqrt (by linarith)
  have hAB : 2 * (A * B) ≤ a * c + b * e := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (2 * (A * B)) ^ 2 = 4 * (A ^ 2 * B ^ 2) := by ring
      _ ≤ (a * c + b * e) ^ 2 := by rw [hA, hB]; nlinarith [sq_nonneg (a * c - b * e)]
  have hpq : -(p * q) ≤ x * u + y * v := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.1
    calc (x * u + y * v) ^ 2 ≤ p ^ 2 * q ^ 2 := by
          rw [hp, hq]; nlinarith [sq_nonneg (x * v - y * u)]
      _ = (p * q) ^ 2 := by ring
  have hs : √((a * b - (x ^ 2 + y ^ 2)) * (c * e - (u ^ 2 + v ^ 2))) ≤ A * B - p * q := by
    refine Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr (mul_le_mul hpA hqB hq0 hA0), ?_⟩
    rw [← hA, ← hB, ← hp, ← hq]
    nlinarith [sq_nonneg (A * q - B * p)]
  linarith

/-- For Gram matrices `G`, `H` of two vectors, `2 √(det G det H) ≤ tr (G H)`. -/
theorem two_mul_sqrt_det_mul_det_le_trace_mul {G H : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) :
    2 * √(G.det.re * H.det.re) ≤ (G * H).trace.re := by
  have g0 := (Complex.nonneg_iff.mp (hG.diag_nonneg (i := 0)))
  have g1 := (Complex.nonneg_iff.mp (hG.diag_nonneg (i := 1)))
  have h0 := (Complex.nonneg_iff.mp (hH.diag_nonneg (i := 0)))
  have h1 := (Complex.nonneg_iff.mp (hH.diag_nonneg (i := 1)))
  have dG := (Complex.nonneg_iff.mp hG.det_nonneg).1
  have dH := (Complex.nonneg_iff.mp hH.det_nonneg).1
  have eG : G 1 0 = star (G 0 1) := (hG.isHermitian.apply 1 0).symm
  have eH : H 1 0 = star (H 0 1) := (hH.isHermitian.apply 1 0).symm
  have hdG : G.det.re = (G 0 0).re * (G 1 1).re - ((G 0 1).re ^ 2 + (G 0 1).im ^ 2) := by
    rw [det_fin_two, eG]
    simp [← g0.2]
    ring
  have hdH : H.det.re = (H 0 0).re * (H 1 1).re - ((H 0 1).re ^ 2 + (H 0 1).im ^ 2) := by
    rw [det_fin_two, eH]
    simp [← h0.2]
    ring
  have ht : (G * H).trace.re = (G 0 0).re * (H 0 0).re + (G 1 1).re * (H 1 1).re +
      2 * ((G 0 1).re * (H 0 1).re + (G 0 1).im * (H 0 1).im) := by
    rw [trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, eG, eH]
    simp [← g0.2, ← g1.2]
    ring
  rw [hdG] at dG ⊢
  rw [hdH] at dH ⊢
  rw [ht]
  exact two_mul_sqrt_le_aux g0.1 g1.1 h0.1 h1.1 dG dH

/-- The squared norm of `p ∧ q + r ∧ s` in terms of inner products. -/
private theorem sum_norm_wedge_add (p q r s : α → ℂ) :
    ∑ a, ∑ b, star (p a * q b - p b * q a + r a * s b - r b * s a) *
        (p a * q b - p b * q a + r a * s b - r b * s a) =
      2 * ((∑ a, star (p a) * p a) * (∑ b, star (q b) * q b) -
        (∑ a, star (p a) * q a) * (∑ b, star (q b) * p b) +
        (∑ a, star (p a) * r a) * (∑ b, star (q b) * s b) -
        (∑ a, star (p a) * s a) * (∑ b, star (q b) * r b) +
        (∑ a, star (r a) * p a) * (∑ b, star (s b) * q b) -
        (∑ a, star (r a) * q a) * (∑ b, star (s b) * p b) +
        (∑ a, star (r a) * r a) * (∑ b, star (s b) * s b) -
        (∑ a, star (r a) * s a) * (∑ b, star (s b) * r b)) := by
  have h : ∀ f : α → α → ℂ, (∑ a, ∑ b, (f a b + f b a)) = 2 * ∑ a, ∑ b, f a b := fun f ↦ by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b ↦ f b a), two_mul]
  simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [← h]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [star_add, star_sub, star_mul']
  ring

/-- For the pairs of columns of `X` and of `Y`, the squared norm of `x₀ ∧ y₁ + y₀ ∧ x₁` is
nonnegative. -/
theorem detPolar_gram_add_nonneg (X Y : Matrix α (Fin 2) ℂ) :
    0 ≤ (detPolar (Xᴴ * X) (Yᴴ * Y) + detPolar (Xᴴ * Y) (Yᴴ * X)).re := by
  have h := sum_norm_wedge_add (fun a ↦ X a 0) (fun a ↦ Y a 1) (fun a ↦ Y a 0) fun a ↦ X a 1
  have h' : detPolar (Xᴴ * X) (Yᴴ * Y) + detPolar (Xᴴ * Y) (Yᴴ * X) =
      ((1 / 4 : ℝ) : ℂ) * ∑ a, ∑ b,
        star (X a 0 * Y b 1 - X b 0 * Y a 1 + Y a 0 * X b 1 - Y b 0 * X a 1) *
        (X a 0 * Y b 1 - X b 0 * Y a 1 + Y a 0 * X b 1 - Y b 0 * X a 1) := by
    rw [h]
    simp only [detPolar, trace_fin_two, Matrix.mul_apply (M := (_ : Matrix (Fin 2) (Fin 2) ℂ)),
      Fin.sum_univ_two]
    simp only [Matrix.mul_apply, conjTranspose_apply]
    push_cast
    ring
  rw [h', Complex.re_ofReal_mul]
  refine mul_nonneg (by norm_num) ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun b _ ↦ (Complex.nonneg_iff.mp (star_mul_self_nonneg _)).1

/-- If two `2 × 2` matrices have opposite traces, then
`Re tr (X Yᴴ) + detPolar X Xᴴ + detPolar Y Yᴴ ≤ 0`. -/
theorem re_trace_mul_conjTranspose_add_le {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (h : X.trace + Y.trace = 0) :
    (X * Yᴴ).trace.re + (detPolar X Xᴴ).re + (detPolar Y Yᴴ).re ≤ 0 := by
  have hY : Y 1 1 = -X 0 0 - X 1 1 - Y 0 0 := by
    rw [trace_fin_two, trace_fin_two] at h
    linear_combination h
  simp only [detPolar, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, hY,
    Complex.star_def, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.add_im, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, map_sub, map_neg]
  nlinarith [sq_nonneg ((X 0 1).re - (Y 0 1).re), sq_nonneg ((X 0 1).im - (Y 0 1).im),
    sq_nonneg ((X 1 0).re - (Y 1 0).re), sq_nonneg ((X 1 0).im - (Y 1 0).im),
    sq_nonneg ((X 1 1).re + (Y 0 0).re), sq_nonneg ((X 1 1).im + (Y 0 0).im),
    sq_nonneg ((X 0 0).re - (Y 0 0).re), sq_nonneg ((X 0 0).im - (Y 0 0).im)]

end Gram

/-! ### Averages over four phases -/

/-- The four fourth roots of unity. -/
noncomputable def fourPhase : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

theorem fourPhase_mul_star (k : Fin 4) : fourPhase k * star (fourPhase k) = 1 := by
  fin_cases k <;> simp [fourPhase]

theorem sum_fourPhase_det (P Q R : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ k, (P + star (fourPhase k) • Q + fourPhase k • R).det = 4 * (P.det + 2 * detPolar Q R) := by
  simp only [Fin.sum_univ_four, fourPhase, detPolar, det_fin_two, trace_fin_two,
    Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val,
    Complex.star_def, Complex.conj_I, map_neg, map_one]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem sum_fourPhase_trace (P Q R P' Q' R' : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ k, ((P + star (fourPhase k) • Q + fourPhase k • R) *
      (P' - star (fourPhase k) • Q' - fourPhase k • R')).trace =
      4 * ((P * P').trace - (Q * R').trace - (R * Q').trace) := by
  simp only [Fin.sum_univ_four, fourPhase, trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.cons_val,
    Complex.star_def, Complex.conj_I, map_neg, map_one]
  ring_nf
  simp only [Complex.I_sq]
  ring

end Matrix
