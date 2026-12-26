/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.StringNet.IntegerEntropy
public import QICLean.Entropy.StringNet.PentagonSums
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Quantized mutual information in the doubled Fibonacci model

A ground state of the doubled Fibonacci string-net model on the torus is a unit vector `ψ` in `ℂ⁴`,
the vector of its coefficients in the basis `I, τ, τ̄, τ τ̄` of states with definite anyon flux
through a non-contractible loop. The mutual information in bits between two separated annular
regions around such a loop is the Shannon entropy of the weights `|ψ_a|²`; for another loop, `ψ`
is replaced by `M ψ` with `M` a product of the matrices `S` and `T` (arXiv:2605.22424, the theorem
`thrm:classification_string_nets` and the section on the Fibonacci string-net model). This file
defines the vectors for which all these entropies are integers and computes the weights for the
products `S T^j`.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators

namespace StringNet

/-- The modular matrix `S` of the doubled Fibonacci model, in the basis `I, τ, τ̄, τ τ̄`
(arXiv:2605.22424, Section "Implications for the Fibonacci string-net model"). -/
noncomputable def modularS : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / (1 + Real.goldenRatio ^ 2) : ℝ) : ℂ) •
    (!![1, Real.goldenRatio, Real.goldenRatio, Real.goldenRatio ^ 2;
        Real.goldenRatio, -1, Real.goldenRatio ^ 2, -Real.goldenRatio;
        Real.goldenRatio, Real.goldenRatio ^ 2, -1, -Real.goldenRatio;
        Real.goldenRatio ^ 2, -Real.goldenRatio, -Real.goldenRatio, 1] :
      Matrix (Fin 4) (Fin 4) ℝ).map Complex.ofReal

/-- The modular matrix `T` of the doubled Fibonacci model (arXiv:2605.22424, same section as
`modularS`). -/
noncomputable def modularT : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal ![1, Complex.exp (4 * Real.pi * Complex.I / 5),
    Complex.exp (-(4 * Real.pi * Complex.I / 5)), 1]

/-- The products of the matrices `S` and `T`. -/
noncomputable def modularProducts : Submonoid (Matrix (Fin 4) (Fin 4) ℂ) :=
  Submonoid.closure {modularS, modularT}

/-- The state with coefficients `ψ` has quantized mutual information: for every product `M` of the
modular matrices the Shannon entropy in bits of the weights `|(M ψ)_a|²` is an integer
(arXiv:2605.22424, Theorem `thrm:classification_string_nets`). -/
def HasQuantizedMutualInformation (ψ : Fin 4 → ℂ) : Prop :=
  ∀ M ∈ modularProducts, ∃ k : ℕ, entropyBits (fun a ↦ ‖(M *ᵥ ψ) a‖ ^ 2) = k

/-- The entries of `S` in terms of `√5`. -/
theorem modularS_eq : modularS =
    (!![(5 - √5) / 10, √5 / 5, √5 / 5, (5 + √5) / 10;
        √5 / 5, -((5 - √5) / 10), (5 + √5) / 10, -(√5 / 5);
        √5 / 5, (5 + √5) / 10, -((5 - √5) / 10), -(√5 / 5);
        (5 + √5) / 10, -(√5 / 5), -(√5 / 5), (5 - √5) / 10] :
      Matrix (Fin 4) (Fin 4) ℝ).map Complex.ofReal := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 1 + Real.goldenRatio ^ 2 := by positivity
  have h1 : 1 / (1 + Real.goldenRatio ^ 2) = (5 - √5) / 10 := by
    rw [div_eq_iff hpos.ne', Real.goldenRatio]
    linear_combination (-(3 / 40) + √5 / 40) * h5
  have h2 : 1 / (1 + Real.goldenRatio ^ 2) * Real.goldenRatio = √5 / 5 := by
    rw [h1, Real.goldenRatio]
    linear_combination (-(1 / 20)) * h5
  have h3 : 1 / (1 + Real.goldenRatio ^ 2) * Real.goldenRatio ^ 2 = (5 + √5) / 10 := by
    rw [h1, Real.goldenRatio]
    linear_combination (3 / 40 - √5 / 40) * h5
  rw [modularS]
  set g := 1 / (1 + Real.goldenRatio ^ 2)
  ext i j
  rw [Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, smul_eq_mul, ← Complex.ofReal_mul]
  congr 1
  fin_cases i <;> fin_cases j <;> simp [← h1, ← h2, ← h3]

/-- The matrix `S` is real, symmetric and an involution. -/
theorem modularS_mem_unitaryGroup : modularS ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Matrix.mem_unitaryGroup_iff, modularS_eq, star_eq_conjTranspose]
  rw [← Matrix.conjTranspose_map (Complex.ofReal) (fun x ↦ (Complex.conj_ofReal x).symm)]
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [show (1 : Matrix (Fin 4) (Fin 4) ℂ) i j = (((1 : Matrix (Fin 4) (Fin 4) ℝ) i j : ℝ) : ℂ) by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp]
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four] <;> ring_nf <;>
    simp only [h5] <;> norm_num

theorem modularT_mem_unitaryGroup : modularT ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, modularT, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  have h (z : ℂ) (hz : star z = -z) : Complex.exp z * star (Complex.exp z) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.star_def, hz, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero]
  fin_cases i
  · simp
  · exact h _ (by simp [neg_div])
  · exact h _ (by simp [neg_div])
  · simp

/-- Every product of modular matrices is unitary. -/
theorem modularProducts_le : modularProducts ≤ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [modularProducts, Submonoid.closure_le]
  rintro M (rfl | rfl)
  · exact modularS_mem_unitaryGroup
  · exact modularT_mem_unitaryGroup

/-- The angle `θ` in the powers of `T`. -/
theorem modularT_pow (j : ℕ) : modularT ^ j =
    diagonal ![1, Complex.exp ((j * pentagonAngle : ℝ) * Complex.I),
      Complex.exp (-((j * pentagonAngle : ℝ) * Complex.I)), 1] := by
  rw [modularT, diagonal_pow]
  congr 1
  funext i
  fin_cases i
  · simp
  · simp only [Pi.pow_apply, Fin.mk_one, cons_val_one, cons_val_zero]
    rw [← Complex.exp_natCast_mul, pentagonAngle]
    congr 1; push_cast; ring
  · simp only [Pi.pow_apply, Fin.reduceFinMk, Matrix.cons_val]
    rw [← Complex.exp_natCast_mul, pentagonAngle]
    congr 1; push_cast; ring
  · simp

/-- The coefficients of `S T^j ψ` in terms of the sum `σ` and the difference `e` of the outer
coefficients of `ψ` and the two combinations `w`, `w'` of its inner coefficients. -/
noncomputable def frameVec (σ e w w' : ℂ) : Fin 4 → ℂ :=
  ![σ / 2 + (√5 : ℝ) / 10 * (e + 2 * w), (√5 : ℝ) / 10 * (w - 2 * e) - w' / 2,
    (√5 : ℝ) / 10 * (w - 2 * e) + w' / 2, σ / 2 - (√5 : ℝ) / 10 * (e + 2 * w)]

theorem frame_mulVec (ψ : Fin 4 → ℂ) (j : ℕ) :
    (modularS * modularT ^ j) *ᵥ ψ = frameVec (ψ 0 + ψ 3) (ψ 3 - ψ 0)
      (Complex.exp ((j * pentagonAngle : ℝ) * Complex.I) * ψ 1 +
        Complex.exp (-((j * pentagonAngle : ℝ) * Complex.I)) * ψ 2)
      (Complex.exp ((j * pentagonAngle : ℝ) * Complex.I) * ψ 1 -
        Complex.exp (-((j * pentagonAngle : ℝ) * Complex.I)) * ψ 2) := by
  rw [← mulVec_mulVec, modularT_pow, modularS_eq]
  generalize Complex.exp ((j * pentagonAngle : ℝ) * Complex.I) = z
  generalize Complex.exp (-((j * pentagonAngle : ℝ) * Complex.I)) = z'
  funext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_four, frameVec, diagonal_apply] <;> ring

section FrameVec

variable (σ e w w' : ℂ)

theorem frameVec_outer_add : ‖frameVec σ e w w' 0‖ ^ 2 + ‖frameVec σ e w w' 3‖ ^ 2 =
    ‖σ‖ ^ 2 / 2 + ‖e + 2 * w‖ ^ 2 / 10 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h (a b : ℂ) : ‖a / 2 + (√5 : ℝ) / 10 * b‖ ^ 2 + ‖a / 2 - (√5 : ℝ) / 10 * b‖ ^ 2 =
      ‖a‖ ^ 2 / 2 + ‖b‖ ^ 2 / 10 := by
    have e1 : ((√5 : ℝ) : ℂ) / 10 = ((√5 / 10 : ℝ) : ℂ) := by push_cast; rfl
    simp only [e1, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    linear_combination (b.re ^ 2 + b.im ^ 2) / 50 * h5
  exact h σ (e + 2 * w)

theorem frameVec_inner_add : ‖frameVec σ e w w' 1‖ ^ 2 + ‖frameVec σ e w w' 2‖ ^ 2 =
    ‖w - 2 * e‖ ^ 2 / 10 + ‖w'‖ ^ 2 / 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h (a b : ℂ) : ‖(√5 : ℝ) / 10 * b - a / 2‖ ^ 2 + ‖(√5 : ℝ) / 10 * b + a / 2‖ ^ 2 =
      ‖b‖ ^ 2 / 10 + ‖a‖ ^ 2 / 2 := by
    have e1 : ((√5 : ℝ) : ℂ) / 10 = ((√5 / 10 : ℝ) : ℂ) := by push_cast; rfl
    simp only [e1, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    linear_combination (b.re ^ 2 + b.im ^ 2) / 50 * h5
  exact h w' (w - 2 * e)

theorem frameVec_outer_sub : ‖frameVec σ e w w' 0‖ ^ 2 - ‖frameVec σ e w w' 3‖ ^ 2 =
    √5 / 5 * (σ.re * (e.re + 2 * w.re) + σ.im * (e.im + 2 * w.im)) := by
  have h (a b : ℂ) : ‖a / 2 + (√5 : ℝ) / 10 * b‖ ^ 2 - ‖a / 2 - (√5 : ℝ) / 10 * b‖ ^ 2 =
      √5 / 5 * (a.re * b.re + a.im * b.im) := by
    have e1 : ((√5 : ℝ) : ℂ) / 10 = ((√5 / 10 : ℝ) : ℂ) := by push_cast; rfl
    simp only [e1, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  have h1 := h σ (e + 2 * w)
  simpa [frameVec] using h1

theorem frameVec_inner_sub : ‖frameVec σ e w w' 1‖ ^ 2 - ‖frameVec σ e w w' 2‖ ^ 2 =
    -(√5 / 5) * (w'.re * (w.re - 2 * e.re) + w'.im * (w.im - 2 * e.im)) := by
  have h (a b : ℂ) : ‖(√5 : ℝ) / 10 * b - a / 2‖ ^ 2 - ‖(√5 : ℝ) / 10 * b + a / 2‖ ^ 2 =
      -(√5 / 5) * (a.re * b.re + a.im * b.im) := by
    have e1 : ((√5 : ℝ) : ℂ) / 10 = ((√5 / 10 : ℝ) : ℂ) := by push_cast; rfl
    simp only [e1, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  have h1 := h w' (w - 2 * e)
  simpa [frameVec] using h1

/-- The sum of the squares of the four weights of a frame. -/
theorem two_mul_sum_sq_frameVec : 2 * ∑ a, (‖frameVec σ e w w' a‖ ^ 2) ^ 2 =
    (‖σ‖ ^ 2 / 2 + ‖e + 2 * w‖ ^ 2 / 10) ^ 2 + (‖w - 2 * e‖ ^ 2 / 10 + ‖w'‖ ^ 2 / 2) ^ 2 +
      (σ.re * (e.re + 2 * w.re) + σ.im * (e.im + 2 * w.im)) ^ 2 / 5 +
      (w'.re * (w.re - 2 * e.re) + w'.im * (w.im - 2 * e.im)) ^ 2 / 5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 := frameVec_outer_add σ e w w'
  have h2 := frameVec_inner_add σ e w w'
  have h3 := frameVec_outer_sub σ e w w'
  have h4 := frameVec_inner_sub σ e w w'
  rw [Fin.sum_univ_four, ← h1, ← h2]
  set A := σ.re * (e.re + 2 * w.re) + σ.im * (e.im + 2 * w.im)
  set B := w'.re * (w.re - 2 * e.re) + w'.im * (w.im - 2 * e.im)
  have h3' := congrArg (· ^ 2) h3
  have h4' := congrArg (· ^ 2) h4
  simp only [mul_pow, neg_mul, neg_sq, div_pow, h5] at h3' h4'
  linear_combination h3' + h4'

end FrameVec

/-- Multiplying a product of modular matrices by `S T^j` gives a product of modular matrices. -/
theorem frame_mem (j : ℕ) : modularS * modularT ^ j ∈ modularProducts :=
  mul_mem (Submonoid.subset_closure (by simp))
    (pow_mem (Submonoid.subset_closure (by simp)) j)

theorem HasQuantizedMutualInformation.mulVec {ψ : Fin 4 → ℂ}
    (h : HasQuantizedMutualInformation ψ) {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : M ∈ modularProducts) : HasQuantizedMutualInformation (M *ᵥ ψ) := by
  intro N hN
  rw [mulVec_mulVec]
  exact h _ (mul_mem hN hM)

theorem HasQuantizedMutualInformation.smul {ψ : Fin 4 → ℂ}
    (h : HasQuantizedMutualInformation ψ) {u : ℂ} (hu : ‖u‖ = 1) :
    HasQuantizedMutualInformation (u • ψ) := by
  intro N hN
  simpa [mulVec_smul, hu] using h N hN

/-- Products of modular matrices preserve inner products. -/
theorem star_mulVec_dotProduct {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M ∈ modularProducts)
    (ψ φ : Fin 4 → ℂ) : star (M *ᵥ ψ) ⬝ᵥ (M *ᵥ φ) = star ψ ⬝ᵥ φ := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (modularProducts_le hM)
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, h, vecMul_one]

theorem sum_norm_sq_eq_re (ψ : Fin 4 → ℂ) : (star ψ ⬝ᵥ ψ) = ((∑ a, ‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

theorem sum_norm_sq_mulVec {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M ∈ modularProducts)
    (ψ : Fin 4 → ℂ) : ∑ a, ‖(M *ᵥ ψ) a‖ ^ 2 = ∑ a, ‖ψ a‖ ^ 2 := by
  have h := star_mulVec_dotProduct hM ψ ψ
  rw [sum_norm_sq_eq_re, sum_norm_sq_eq_re] at h
  exact_mod_cast h

/-- The sum of the outer coefficients, the overlap with the state fixed by `S` and `T`, does not
change under products of modular matrices. -/
theorem outer_sum_mulVec {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M ∈ modularProducts)
    (ψ : Fin 4 → ℂ) : (M *ᵥ ψ) 0 + (M *ᵥ ψ) 3 = ψ 0 + ψ 3 := by
  induction hM using Submonoid.closure_induction generalizing ψ with
  | mem M h =>
    rcases h with rfl | rfl
    · rw [modularS_eq]
      simp [mulVec, dotProduct, Fin.sum_univ_four]
      ring
    · simp [modularT, mulVec_diagonal]
  | one => simp
  | mul M N _ _ h1 h2 => rw [← mulVec_mulVec, h1, h2]

/-- In every frame the weights of a unit vector with quantized mutual information are uniform, or
the sum of their squares is at least `1 / 2`. -/
theorem HasQuantizedMutualInformation.uniform_or {ψ : Fin 4 → ℂ}
    (h : HasQuantizedMutualInformation ψ) (h1 : ∑ a, ‖ψ a‖ ^ 2 = 1)
    {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M ∈ modularProducts) :
    (∀ a, ‖(M *ᵥ ψ) a‖ ^ 2 = 1 / 4) ∨ 1 / 2 ≤ ∑ a, (‖(M *ᵥ ψ) a‖ ^ 2) ^ 2 := by
  obtain ⟨k, hk⟩ := h M hM
  exact uniform_or_half_le_sum_sq (fun a ↦ sq_nonneg _)
    ((sum_norm_sq_mulVec hM ψ).trans h1) hk

/-- The vector `(1, 0, 0, 1) / √2`, fixed by `S` and `T`, has quantized mutual information
(arXiv:2605.22424, the state `v₁`). -/
theorem hasQuantizedMutualInformation_fixed :
    HasQuantizedMutualInformation ![((√(1 / 2) : ℝ) : ℂ), 0, 0, ((√(1 / 2) : ℝ) : ℂ)] := by
  intro M hM
  have hfix : M *ᵥ ![((√(1 / 2) : ℝ) : ℂ), 0, 0, ((√(1 / 2) : ℝ) : ℂ)] =
      ![((√(1 / 2) : ℝ) : ℂ), 0, 0, ((√(1 / 2) : ℝ) : ℂ)] := by
    induction hM using Submonoid.closure_induction with
    | mem M h =>
      rcases h with rfl | rfl
      · rw [modularS_eq]
        funext i
        fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four] <;> ring
      · funext i
        fin_cases i <;> simp [modularT, mulVec_diagonal]
    | one => simp
    | mul M N _ _ h1 h2 => rw [← mulVec_mulVec, h2, h1]
  refine ⟨1, ?_⟩
  have h2 : ‖((√(1 / 2) : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  have h3 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [hfix, entropyBits, Fin.sum_univ_four]
  simp only [Matrix.cons_val, h2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Real.negMulLog_zero]
  rw [Real.negMulLog, one_div, Real.log_inv]
  field_simp
  norm_num
  ring

end StringNet
