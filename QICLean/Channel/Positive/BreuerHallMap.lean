/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import QICLean.Channel.Positive.Examples
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Order.InverseCompressionLowerPin
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Positivity of the Breuer-Hall map

This file records the **Breuer-Hall map**, one of the concrete positive maps of
Wolf Chapter 3, Example 3.1, equation (3.19).  For a fixed antisymmetric
contraction `U` on `M_D(ℂ)` it is the map
`T_BH(X) = (tr X) I - X - U Xᵀ Uᴴ`.

The main result `Matrix.breuerHallMap_isPositiveMap` shows that `T_BH` is a
positive map: it sends positive semidefinite matrices to positive semidefinite
matrices.

The proof reduces positivity to the rank-one case: a positive semidefinite
matrix is a sum of rank-one outer products `v vᴴ`, and on such a matrix
`T_BH(v vᴴ) = ‖v‖² I - v vᴴ - w wᴴ`, where `w = U *ᵥ star v` applies `U` to the
entrywise conjugate of `v`.  The two vectors `v` and `w` are orthogonal (by
antisymmetry of `U`) and `‖w‖ ≤ ‖v‖` (by the contraction property), so the matrix `T`
with columns `v` and `w` satisfies `Tᴴ T ≤ ‖v‖² I`, hence `v vᴴ + w wᴴ = T Tᴴ ≤ ‖v‖² I`.

The `n`-positivity threshold is not treated here; only positivity is
established. Indecomposability of `T_BH` for antisymmetric unitary `U` in
dimension `d > 2` is `Matrix.breuerHallMap_isIndecomposablePositiveMap`.

## Main declarations

* `Matrix.breuerHallMap` -- the Breuer-Hall map `T_BH`.
* `Matrix.breuerHallMap_zero` -- at `U = 0`, `T_BH` is the reduction map `T₁`.
* `Matrix.breuerHallMap_isPositiveMap` -- `T_BH` is a positive map.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 3,
  Example 3.1, equation (3.19)][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace
open Matrix

/-! ## A two-vector orthogonal Bessel inequality -/

section InnerProductAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For orthogonal vectors `x ⟂ y` with `‖y‖ ≤ ‖x‖`, the squared overlaps of any
`w` with `x` and `y` add up to at most `‖x‖² ‖w‖²`.  This is the two-vector form
of Bessel's inequality used to control the quadratic form of the Breuer-Hall
map. -/
theorem orthogonal_two_inner_normSq_le {x y : E} (hxy : ⟪x, y⟫_ℂ = 0)
    (hyx : ‖y‖ ≤ ‖x‖) (w : E) :
    ‖⟪x, w⟫_ℂ‖ ^ 2 + ‖⟪y, w⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖w‖ ^ 2 := by
  set s : ℝ := ‖x‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  set g : E := (s : ℂ) • w - ⟪x, w⟫_ℂ • x with hg
  have hyx' : ⟪y, x⟫_ℂ = 0 := inner_eq_zero_symm.mp hxy
  have hyg : ⟪y, g⟫_ℂ = (s : ℂ) * ⟪y, w⟫_ℂ := by
    rw [hg, inner_sub_right, inner_smul_right, inner_smul_right, hyx', mul_zero, sub_zero]
  have hcross : ⟪(s : ℂ) • w, ⟪x, w⟫_ℂ • x⟫_ℂ = ((s * ‖⟪x, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_smul_right, ← inner_conj_symm w x, Complex.conj_ofReal,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hcrossre : RCLike.re (⟪(s : ℂ) • w, ⟪x, w⟫_ℂ • x⟫_ℂ) = s * ‖⟪x, w⟫_ℂ‖ ^ 2 := by
    rw [hcross]; exact Complex.ofReal_re _
  have hgnorm : ‖g‖ ^ 2 = s ^ 2 * ‖w‖ ^ 2 - s * ‖⟪x, w⟫_ℂ‖ ^ 2 := by
    have hxs : ‖x‖ ^ 2 = s := hs.symm
    rw [hg, norm_sub_sq (𝕜 := ℂ), hcrossre, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hs0]
    linear_combination ‖⟪x, w⟫_ℂ‖ ^ 2 * hxs
  have hCSx : ‖⟪x, w⟫_ℂ‖ ^ 2 ≤ s * ‖w‖ ^ 2 := by
    have hCS := norm_inner_le_norm (𝕜 := ℂ) x w
    have hsq : ‖⟪x, w⟫_ℂ‖ ^ 2 ≤ (‖x‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hCS 2
    calc ‖⟪x, w⟫_ℂ‖ ^ 2 ≤ (‖x‖ * ‖w‖) ^ 2 := hsq
      _ = s * ‖w‖ ^ 2 := by rw [hs]; ring
  have hCSy : s ^ 2 * ‖⟪y, w⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 * ‖g‖ ^ 2 := by
    have hCS := norm_inner_le_norm (𝕜 := ℂ) y g
    have hnorm : ‖⟪y, g⟫_ℂ‖ = s * ‖⟪y, w⟫_ℂ‖ := by
      rw [hyg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    rw [hnorm] at hCS
    have hsq : (s * ‖⟪y, w⟫_ℂ‖) ^ 2 ≤ (‖y‖ * ‖g‖) ^ 2 := pow_le_pow_left₀ (by positivity) hCS 2
    linarith [hsq]
  rcases eq_or_lt_of_le hs0 with hs00 | hspos
  · have hxnorm : ‖x‖ = 0 := by
      have hx2 : ‖x‖ ^ 2 = 0 := by rw [← hs, ← hs00]
      nlinarith only [hs00]
    have hx0 : x = 0 := norm_eq_zero.mp hxnorm
    have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm (by rw [hxnorm] at hyx; exact hyx)
      (norm_nonneg _))
    rw [hx0, hy0]
    simp [← hs00]
  · have hgnonneg : 0 ≤ ‖g‖ ^ 2 := by positivity
    have hyg2 : s ^ 2 * ‖⟪y, w⟫_ℂ‖ ^ 2 ≤ s * ‖g‖ ^ 2 := by
      have hys : ‖y‖ ^ 2 ≤ s := by rw [hs]; exact pow_le_pow_left₀ (norm_nonneg _) hyx 2
      calc s ^ 2 * ‖⟪y, w⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 * ‖g‖ ^ 2 := hCSy
        _ ≤ s * ‖g‖ ^ 2 := by nlinarith only [hys]
    rw [hgnorm] at hyg2
    have hkey : s ^ 2 * ‖⟪y, w⟫_ℂ‖ ^ 2 ≤ s ^ 2 * (s * ‖w‖ ^ 2 - ‖⟪x, w⟫_ℂ‖ ^ 2) := by
      linarith [hyg2]
    have hb : ‖⟪y, w⟫_ℂ‖ ^ 2 ≤ s * ‖w‖ ^ 2 - ‖⟪x, w⟫_ℂ‖ ^ 2 :=
      le_of_mul_le_mul_left hkey (by positivity)
    linarith

end InnerProductAux

namespace Matrix

variable {d : ℕ}

/-! ## The Breuer-Hall map -/

/-- **Wolf Chapter 3, Example 3.1, equation (3.19).** The Breuer-Hall map
`T_BH(X) = (tr X) I - X - U Xᵀ Uᴴ` on `M_D(ℂ)`, parametrised by a matrix `U`. -/
noncomputable def breuerHallMap (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := Matrix.trace X • (1 : Matrix (Fin d) (Fin d) ℂ) - X - U * Xᵀ * Uᴴ
  map_add' X Y := by
    simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, add_smul]
    abel
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_sub, smul_smul, smul_eq_mul]

@[simp]
theorem breuerHallMap_apply (U : Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    breuerHallMap U X =
      Matrix.trace X • (1 : Matrix (Fin d) (Fin d) ℂ) - X - U * Xᵀ * Uᴴ :=
  rfl

/-- At the zero contraction, the Breuer-Hall map is exactly the reduction map
\(T_1(X)=\operatorname{tr}(X)I-X\). -/
@[simp]
theorem breuerHallMap_zero (d : ℕ) :
    breuerHallMap (0 : Matrix (Fin d) (Fin d) ℂ) = reductionMap d 1 := by
  ext X i j
  simp [breuerHallMap_apply, reductionMap_apply]

/-! ## Positivity on rank-one outer products -/

/-- On a rank-one outer product `v vᴴ`, the Breuer-Hall map is positive
semidefinite.  This is the key step in the positivity proof: with
`w = U *ᵥ star v` the image under `U` of the entrywise conjugate of `v`, the
image is `‖v‖² I - v vᴴ - w wᴴ = ‖v‖² I - T Tᴴ`, where the columns of `T` are the
orthogonal vectors `v` and `w` with `‖w‖ ≤ ‖v‖`, so that `Tᴴ T ≤ ‖v‖² I`. -/
theorem breuerHallMap_vecMulVec_posSemidef (U : Matrix (Fin d) (Fin d) ℂ)
    (hUanti : Uᵀ = -U) (hUcontr : Uᴴ * U ≤ 1) (v : Fin d → ℂ) :
    (breuerHallMap U (Matrix.vecMulVec v (star v))).PosSemidef := by
  set w := U *ᵥ star v with hw
  have hvw : star v ⬝ᵥ w = 0 := by
    have h : star v ⬝ᵥ w = -(star v ⬝ᵥ w) := by
      conv_lhs => rw [hw, dotProduct_mulVec, ← mulVec_transpose, hUanti, neg_mulVec,
        neg_dotProduct, dotProduct_comm]
    exact self_eq_neg.1 h
  have hle : star w ⬝ᵥ w ≤ star v ⬝ᵥ v := by
    have h := (Matrix.le_iff.1 hUcontr).dotProduct_mulVec_nonneg (star v)
    rw [sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg, star_star, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_conjTranspose] at h
    rwa [dotProduct_comm v] at h
  -- The matrix with columns `v` and `w` has Gram matrix `diag(‖v‖², ‖w‖²) ≤ ‖v‖²`.
  set c : ℝ := (star v ⬝ᵥ v).re
  have hc : ((c : ℝ) : ℂ) = star v ⬝ᵥ v :=
    (Complex.eq_re_of_ofReal_le (dotProduct_star_self_nonneg v)).symm
  let T : Matrix (Fin d) (Fin 2) ℂ := of fun a i ↦ ![v a, w a] i
  have hT : Tᴴ * T = diagonal ![star v ⬝ᵥ v, star w ⬝ᵥ w] := by
    have hwv : star w ⬝ᵥ v = 0 := by
      rw [star_dotProduct, hvw, star_zero]
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hvw
    · exact hwv
    · rfl
  have h := mul_conjTranspose_le_smul_one_of_conjTranspose_mul_le T (c := c)
    (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg v)).1 (by
    rw [hT, Matrix.le_iff, ← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    simpa [Fin.forall_fin_two, hc] using hle)
  rw [Matrix.le_iff] at h
  convert h using 1
  have hTT : T * Tᴴ = vecMulVec v (star v) + vecMulVec w (star w) := by
    ext a b
    simp [T, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply]
  rw [hTT, breuerHallMap_apply, transpose_vecMulVec, mul_vecMulVec, vecMulVec_mul,
    vecMul_conjTranspose, trace_vecMulVec, dotProduct_comm v, ← hc, sub_sub]
  rfl

/-! ## Positivity of the Breuer-Hall map -/

/-- **Wolf Chapter 3, Example 3.1, equation (3.19).** The Breuer-Hall map
`T_BH(X) = (tr X) I - X - U Xᵀ Uᴴ` of an antisymmetric contraction `U`
(`Uᵀ = -U` and `Uᴴ U ≤ 1`) is a positive map. -/
theorem breuerHallMap_isPositiveMap (U : Matrix (Fin d) (Fin d) ℂ)
    (hUanti : Uᵀ = -U) (hUcontr : Uᴴ * U ≤ 1) :
    IsPositiveMap (breuerHallMap U) := by
  classical
  intro X hX
  rw [hX.eq_sum_vecMulVec_nonzero_eigs, map_sum]
  refine Matrix.posSemidef_sum _ (fun i _ => ?_)
  exact breuerHallMap_vecMulVec_posSemidef U hUanti hUcontr _

end Matrix
