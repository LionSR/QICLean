/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Algebra.QuadraticDiscriminant
import QICLean.Channel.Distance.InducedTraceNorm
import QICLean.Channel.Schmidt.NumericalRadiusTraceFunctional

/-!
# Positive trace-preserving maps have induced trace norm one

A positive trace-preserving map `T`, not assumed completely positive, satisfies
$\lVert T(X)\rVert_1\le\lVert X\rVert_1$ for every matrix `X`, Hermitian or not. This is the
Russo–Dye bound for the unital positive adjoint map, proved here without the adjoint: write
$\lVert T(|\psi\rangle\langle\phi|)\rVert_1=\lvert\operatorname{tr}(VT(|\psi\rangle\langle\phi|))
\rvert$ for a unitary $V=\sum_ke^{i\theta_k}|u_k\rangle\langle u_k|$, and bound each
$\lvert\langle u_k|T(|\psi\rangle\langle\phi|)|u_k\rangle\rvert$ by the Cauchy–Schwarz
inequality of the positive sesquilinear form $(x,y)\mapsto\langle u_k|T(|x\rangle\langle y|)
|u_k\rangle$.

## Main results

* `IsPositiveMap.map_conjTranspose` — positive maps commute with the adjoint.
* `IsPositiveMap.norm_sq_dotProduct_map_vecMulVec_le` — the Cauchy–Schwarz inequality of a
  positive map.
* `Matrix.rectangularTraceNorm_map_le_of_isPositiveMap` — positive trace-preserving maps
  contract the trace norm of every matrix.
* `Matrix.superopTraceNorm_le_one_of_isPositiveMap`,
  `Matrix.superopTraceNorm_eq_one_of_isPositiveMap` — the Remark before the Properties of the
  induced trace norm: $\lVert S\rVert_{1\to1}=1$ for positive trace-preserving maps.

## References

* R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
  Preliminaries: Quantum Information, Section 2.2, Eq. (2.4) and the Remark containing it.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Lemma 2.3 and Corollary 2.9.
-/

open scoped Matrix ComplexOrder MatrixOrder
open Finset

noncomputable section

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

set_option linter.unusedFintypeInType false in
omit [DecidableEq m] [DecidableEq n] in
/-- **Positive maps commute with the adjoint**, $T(X^\dagger)=T(X)^\dagger$: split `X` into
Hermitian real and imaginary parts, which positive maps send to Hermitian matrices. -/
theorem IsPositiveMap.map_conjTranspose {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : IsPositiveMap T) (X : Matrix m m ℂ) : T Xᴴ = (T X)ᴴ := by
  set H := Matrix.matrixHermitianPart X
  set K := Matrix.matrixHermitianPart (-Complex.I • X)
  have hH : H.IsHermitian := Matrix.matrixHermitianPart_isHermitian X
  have hK : K.IsHermitian := Matrix.matrixHermitianPart_isHermitian _
  have hX : X = H + Complex.I • K := Matrix.eq_matrixHermitianPart_add_I_smul X
  have hXH : Xᴴ = H - Complex.I • K := by
    rw [hX, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq, hK.eq,
      Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg]
  rw [hXH, hX, map_sub, map_add, map_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, (hT.map_isHermitian hH).eq, (hT.map_isHermitian hK).eq,
    Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg]

set_option linter.unusedFintypeInType false in
omit [DecidableEq m] [DecidableEq n] in
/-- **Cauchy–Schwarz inequality of a positive map**: for a positive map `T` and vectors
`w, x, y`,
$\lvert\langle w|T(|x\rangle\langle y|)|w\rangle\rvert^2\le
\langle w|T(|x\rangle\langle x|)|w\rangle\,\langle w|T(|y\rangle\langle y|)|w\rangle$.
The form $(x,y)\mapsto\langle w|T(|x\rangle\langle y|)|w\rangle$ is positive semidefinite,
and the quadratic $s\mapsto\langle w|T(|x-sc\,y\rangle\langle x-sc\,y|)|w\rangle\ge0$ has
nonpositive discriminant.

Source: Paulsen, *Completely Bounded Maps and Operator Algebras*, proof of Lemma 2.3; used in
Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, derivation of Eq. (2.4). -/
theorem IsPositiveMap.norm_sq_dotProduct_map_vecMulVec_le
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T) (w : n → ℂ) (x y : m → ℂ) :
    ‖star w ⬝ᵥ (T (Matrix.vecMulVec x (star y)) *ᵥ w)‖ ^ 2 ≤
      (star w ⬝ᵥ (T (Matrix.vecMulVec x (star x)) *ᵥ w)).re *
        (star w ⬝ᵥ (T (Matrix.vecMulVec y (star y)) *ᵥ w)).re := by
  set φ : Matrix m m ℂ → ℂ := fun Z ↦ star w ⬝ᵥ (T Z *ᵥ w)
  have hφadd (Z Z' : Matrix m m ℂ) : φ (Z + Z') = φ Z + φ Z' := by
    simp only [φ, map_add, Matrix.add_mulVec, dotProduct_add]
  have hφsmul (c : ℂ) (Z : Matrix m m ℂ) : φ (c • Z) = c * φ Z := by
    simp only [φ, map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hφnn (z : m → ℂ) : 0 ≤ φ (Matrix.vecMulVec z (star z)) :=
    (hT _ (Matrix.posSemidef_vecMulVec_self_star z)).dotProduct_mulVec_nonneg w
  have hφstar (Z : Matrix m m ℂ) : φ Zᴴ = star (φ Z) := by
    simp only [φ, hT.map_conjTranspose, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  set a := φ (Matrix.vecMulVec x (star x))
  set b := φ (Matrix.vecMulVec y (star y))
  set c := φ (Matrix.vecMulVec x (star y))
  have hd : φ (Matrix.vecMulVec y (star x)) = star c := by
    rw [← hφstar, Matrix.conjTranspose_vecMulVec, star_star]
  have ha : 0 ≤ a.re := (Complex.nonneg_iff.mp (hφnn x)).1
  have hb : 0 ≤ b.re := (Complex.nonneg_iff.mp (hφnn y)).1
  -- Expand the form on `x + t y`.
  have hexp (t : ℂ) : φ (Matrix.vecMulVec (x + t • y) (star (x + t • y))) =
      a + star t * c + t * star c + (t * star t) * b := by
    have hv : Matrix.vecMulVec (x + t • y) (star (x + t • y)) =
        Matrix.vecMulVec x (star x) + star t • Matrix.vecMulVec x (star y) +
          t • Matrix.vecMulVec y (star x) + (t * star t) • Matrix.vecMulVec y (star y) := by
      ext i j
      simp only [Matrix.vecMulVec_apply, Pi.add_apply, Pi.star_apply, Pi.smul_apply,
        smul_eq_mul, star_add, star_mul', Matrix.add_apply, Matrix.smul_apply]
      ring
    rw [hv, hφadd, hφadd, hφadd, hφsmul, hφsmul, hφsmul, hd]
  -- The real quadratic in `s` obtained from `t = -s c`.
  have hquad (s : ℝ) : 0 ≤ (‖c‖ ^ 2 * b.re) * (s * s) + (-2 * ‖c‖ ^ 2) * s + a.re := by
    have h := (Complex.nonneg_iff.mp (hexp (-(s : ℂ) * c) ▸ hφnn _)).1
    have hcc : star c * c = (‖c‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    have hval : a + star (-(s : ℂ) * c) * c + -(s : ℂ) * c * star c +
        (-(s : ℂ) * c * star (-(s : ℂ) * c)) * b =
          a + (((-2 * s * ‖c‖ ^ 2 : ℝ)) : ℂ) + (((s * s * ‖c‖ ^ 2 : ℝ)) : ℂ) * b := by
      have hcc' : c * star c = (‖c‖ : ℂ) ^ 2 := by rw [mul_comm, hcc]
      simp only [star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def]
      push_cast
      linear_combination (-(s : ℂ)) * hcc + (-(s : ℂ)) * hcc' + ((s : ℂ) ^ 2 * b) * hcc'
    rw [hval, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h
    nlinarith [h]
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  have hc2 : 0 ≤ ‖c‖ ^ 2 := sq_nonneg _
  rcases eq_or_lt_of_le hc2 with h0 | hpos
  · rw [← h0]; exact mul_nonneg ha hb
  · nlinarith [hdisc]

namespace Matrix

/-- **Positive trace-preserving maps contract the trace norm** of every matrix,
$\lVert T(X)\rVert_1\le\lVert X\rVert_1$, Hermitian or not; complete positivity is not
assumed. On a rank-one input $|\psi\rangle\langle\phi|$ with unit vectors, test the output
against a unitary $V=\sum_kz_k|u_k\rangle\langle u_k|$ attaining its trace norm; then
$\lvert\operatorname{tr}(VT(|\psi\rangle\langle\phi|))\rvert\le\sum_k\sqrt{a_kb_k}\le
\sqrt{\sum_ka_k}\sqrt{\sum_kb_k}=1$ with $a_k=\langle u_k|T(|\psi\rangle\langle\psi|)|u_k
\rangle$ and $b_k=\langle u_k|T(|\phi\rangle\langle\phi|)|u_k\rangle$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Eq. (2.4) and the Remark
containing it (for trace-preserving and positivity-preserving super-operators,
$\lVert S\rVert_{1\to1}=1$). -/
theorem rectangularTraceNorm_map_le_of_isPositiveMap {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : IsPositiveMap T) (htp : ∀ X, (T X).trace = X.trace) (X : Matrix m m ℂ) :
    rectangularTraceNorm (T X) ≤ rectangularTraceNorm X := by
  have key : ∀ u v : EuclideanSpace ℂ m, ‖u‖ = 1 → ‖v‖ = 1 →
      rectangularTraceNorm (T (euclideanOuterProduct u v)) ≤ 1 := by
    intro u v hu hv
    have hunit {z : EuclideanSpace ℂ m} (hz : ‖z‖ = 1) : z.ofLp ⬝ᵥ star z.ofLp = 1 := by
      rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hz]
      simp
    set Y := T (euclideanOuterProduct u v)
    obtain ⟨V, hV, hVY⟩ := exists_unitary_norm_trace_mul_eq_rectangularTraceNorm Y
    obtain ⟨W, z, hW, hW', hVd, hz⟩ := exists_unitary_diagonal_phases hV
    set col : n → n → ℂ := fun i k ↦ W k i
    have hentry (A : Matrix n n ℂ) (i : n) : (Wᴴ * A * W) i i = star (col i) ⬝ᵥ (A *ᵥ col i) := by
      simp only [col, mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum (A : Matrix n n ℂ) : ∑ i, (Wᴴ * A * W) i i = A.trace := by
      change (Wᴴ * A * W).trace = _
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hW', Matrix.mul_one]
    have htrV : (V * Y).trace = ∑ i, z i * (Wᴴ * Y * W) i i := by
      rw [hVd, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
        trace_mul_comm]
      simp [trace, mul_diagonal, mul_comm]
    set a : n → ℝ := fun i ↦ (star (col i) ⬝ᵥ (T (vecMulVec u.ofLp (star u.ofLp)) *ᵥ col i)).re
    set b : n → ℝ := fun i ↦ (star (col i) ⬝ᵥ (T (vecMulVec v.ofLp (star v.ofLp)) *ᵥ col i)).re
    have ha0 (i : n) : 0 ≤ a i := (Complex.nonneg_iff.mp
      ((hT _ (posSemidef_vecMulVec_self_star u.ofLp)).dotProduct_mulVec_nonneg (col i))).1
    have hb0 (i : n) : 0 ≤ b i := (Complex.nonneg_iff.mp
      ((hT _ (posSemidef_vecMulVec_self_star v.ofLp)).dotProduct_mulVec_nonneg (col i))).1
    have hsumre {x : EuclideanSpace ℂ m} (hx : ‖x‖ = 1) :
        ∑ i, (star (col i) ⬝ᵥ (T (vecMulVec x.ofLp (star x.ofLp)) *ᵥ col i)).re = 1 := by
      rw [← Complex.re_sum]
      simp only [← hentry]
      rw [hsum, htp, trace_vecMulVec, hunit hx, Complex.one_re]
    rw [← hVY, htrV]
    calc
      ‖∑ i, z i * (Wᴴ * Y * W) i i‖ ≤ ∑ i, ‖z i * (Wᴴ * Y * W) i i‖ := norm_sum_le _ _
      _ = ∑ i, ‖star (col i) ⬝ᵥ (Y *ᵥ col i)‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, hz, one_mul, hentry]
      _ ≤ ∑ i, Real.sqrt (a i) * Real.sqrt (b i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Real.sqrt_mul (ha0 i)]
        exact Real.le_sqrt_of_sq_le
          (hT.norm_sq_dotProduct_map_vecMulVec_le (col i) u.ofLp v.ofLp)
      _ ≤ Real.sqrt (∑ i, a i) * Real.sqrt (∑ i, b i) :=
        Real.sum_sqrt_mul_sqrt_le _ ha0 hb0
      _ = 1 := by rw [hsumre hu, hsumre hv, Real.sqrt_one, mul_one]
  have h := (superopTraceNorm_le_iff_unit_dyads T zero_le_one).2 key
  exact (rectangularTraceNorm_map_le_superopTraceNorm T X).trans
    (by simpa using mul_le_mul_of_nonneg_right h (rectangularTraceNorm_nonneg X))

/-- **Induced trace norm of a positive trace-preserving map** is at most one; complete
positivity is not assumed.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Remark containing Eq. (2.4). -/
theorem superopTraceNorm_le_one_of_isPositiveMap {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : IsPositiveMap T) (htp : ∀ X, (T X).trace = X.trace) : superopTraceNorm T ≤ 1 :=
  superopTraceNorm_le T zero_le_one fun X ↦ by
    rw [one_mul]; exact rectangularTraceNorm_map_le_of_isPositiveMap hT htp X

/-- A positive trace-preserving map on a nonzero input algebra has induced trace norm exactly
one, $\lVert S\rVert_{1\to1}=1$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Remark containing Eq. (2.4). -/
theorem superopTraceNorm_eq_one_of_isPositiveMap [Nonempty m]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T)
    (htp : ∀ X, (T X).trace = X.trace) : superopTraceNorm T = 1 := by
  refine le_antisymm (superopTraceNorm_le_one_of_isPositiveMap hT htp) ?_
  obtain ⟨i⟩ := ‹Nonempty m›
  set w : m → ℂ := Pi.single i 1
  set ρ : Matrix m m ℂ := vecMulVec w (star w)
  have hρ : ρ.PosSemidef := posSemidef_vecMulVec_self_star w
  have hρtr : ρ.trace = 1 := by simp [ρ, w, trace_vecMulVec]
  have h := rectangularTraceNorm_map_le_superopTraceNorm T ρ
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (hT ρ hρ), htp,
    rectangularTraceNorm_eq_re_trace_of_posSemidef hρ, hρtr, Complex.one_re, mul_one] at h
  exact h

end Matrix
