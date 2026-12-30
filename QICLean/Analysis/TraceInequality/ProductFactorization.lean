/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.ProductPurity
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Analysis.Norm.RootChannel

/-!
# A unitary that factors through a third system is nearly a product

Let `W` be a unitary of `a ⊗ b` that agrees, on a product state `ρ_a ⊗ ρ_b ⊗ ρ_c`, with a product
`X Y` of an operator `X` of `a ⊗ c` and an operator `Y` of `c ⊗ b`. If `Y` maps `ρ_c ⊗ ρ_b` close
to a product state whose factor on `b` has norm at most that of `ρ_b`, then `W` is close to a
product `A ⊗ B` of operators of `a` and of `b` on `ρ_a ⊗ ρ_b`.

The proof purifies `ρ_a` by a second copy of `a`. The operator `W` maps this purification and `ρ_b`
to a state of `(a ⊗ a) ⊗ b` that is nearly a product, since `Y` does so first and `X` does not act
on `b`. The factor on `a ⊗ a` is nearly pure (`QICLean.Analysis.TraceInequality.ProductPurity`), so
the matrix of `W √(ρ_a ⊗ ρ_b)` read from `b ⊗ b` to `a ⊗ a` has rank nearly one. The operators `A`
and `B` are the parts of `W` along the two vectors of this rank-one matrix.

## Main definitions

* `Matrix.rowReshape`, `Matrix.rowSlice`: an operator of `a ⊗ b` read as a map from `b` to
  `(a ⊗ a) ⊗ b`, and its part along a vector of `a ⊗ a`.
* `Matrix.factorizationDefect`: the operator `W - X Y` of three systems.

## Main results

* `Matrix.re_trace_sub_smul_vecMulVec_le` controls the rank-one residual at arbitrary scale.
* `Matrix.re_trace_sub_normalized_vecMulVec_le` normalizes one slice, with squared error
  at most `rankOneError d ≤ 11d/10` for overlap deficit `d`.
* `Matrix.exists_contractions_re_trace_sub_kronecker_le_of_effect` gives the factorization.

## References

* N. Schuch, D. Pérez-García, I. Cirac, *Classifying quantum phases using matrix product states and
  projected entangled pair states*, arXiv:1010.3732, Section II.C, where the action of the symmetry
  on a block is a product of operators at its two ends. The estimates here are for states that
  need not be matrix product states.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Truncation to a product along a unit vector -/

section Truncation

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- Squared Hilbert--Schmidt error of a scaled rank-one approximation.
Writing `β = αᴴ Θ` and `q = ‖β‖²`, the excess over the one-sided projection
error `1 - q` is at most `q (1 - t q)²`. -/
theorem re_trace_sub_smul_vecMulVec_le {Θ : Matrix P Q ℂ} (hΘ : (Θᴴ * Θ).trace = 1) {α : P → ℂ}
    (hα : star α ⬝ᵥ α = 1) {q : ℝ} (hq : (star α ᵥ* Θ) ⬝ᵥ star (star α ᵥ* Θ) = q)
    {t : ℝ} (ht : 0 ≤ t) (htq : t * q ≤ 2) :
    ((Θ - t • vecMulVec (Θ *ᵥ star (star α ᵥ* Θ)) (star α ᵥ* Θ))ᴴ *
      (Θ - t • vecMulVec (Θ *ᵥ star (star α ᵥ* Θ)) (star α ᵥ* Θ))).trace.re ≤
      1 - q + q * (1 - t * q) ^ 2 := by
  classical
  set β := star α ᵥ* Θ with hβ
  set γ := Θ *ᵥ star β with hγ
  have hαγ : star α ⬝ᵥ γ = q := by rw [hγ, dotProduct_mulVec, ← hβ, hq]
  set r := (star γ ⬝ᵥ γ).re with hr
  have hrγ : star γ ⬝ᵥ γ = r := by
    have h : (0 : ℂ) ≤ star γ ⬝ᵥ γ := dotProduct_star_self_nonneg γ
    exact Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp h).2.symm)
  have hγα : star γ ⬝ᵥ α = q := by
    have := congrArg star hαγ
    rwa [← star_dotProduct_star, star_star, Complex.star_def, Complex.conj_ofReal] at this
  have hqr : q ^ 2 ≤ r := by
    have h : (0 : ℂ) ≤ star (γ - (q : ℂ) • α) ⬝ᵥ (γ - (q : ℂ) • α) := dotProduct_star_self_nonneg _
    have h1 : star (γ - (q : ℂ) • α) ⬝ᵥ (γ - (q : ℂ) • α) = ((r - q ^ 2 : ℝ) : ℂ) := by
      simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, hrγ, hγα, hαγ, hα, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      push_cast
      ring
    rw [h1] at h
    have : 0 ≤ r - q ^ 2 := by exact_mod_cast h
    linarith
  have h1 : (Θᴴ * vecMulVec γ β).trace = r := by
    have h : star γ = β ᵥ* Θᴴ := by rw [hγ, star_mulVec, star_star]
    rw [mul_vecMulVec, trace_vecMulVec, ← hrγ, h, ← dotProduct_mulVec, dotProduct_comm]
  have h2 : ((vecMulVec γ β)ᴴ * Θ).trace = r := by
    have := congrArg star h1
    rwa [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_ofReal] at this
  have h3 : ((vecMulVec γ β)ᴴ * vecMulVec γ β).trace = r * q := by
    rw [conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, trace_vecMulVec, hrγ,
      dotProduct_smul, dotProduct_comm, hq, smul_eq_mul]
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul,
    trace_smul, hΘ, h1, h2, h3, ← Complex.ofReal_mul]
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.smul_re, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hqr (mul_nonneg ht (sub_nonneg.mpr htq))
  linarith

/-- The squared norm of a row obtained by contracting a matrix
of Hilbert--Schmidt norm one against a unit vector is at most one. -/
theorem vecMul_norm_sq_le_one_of_trace_one {Θ : Matrix P Q ℂ} (hΘ : (Θᴴ * Θ).trace = 1)
    {α : P → ℂ} (hα : star α ⬝ᵥ α = 1) {q : ℝ}
    (hq : (star α ᵥ* Θ) ⬝ᵥ star (star α ᵥ* Θ) = q) : q ≤ 1 := by
  classical
  set β := star α ᵥ* Θ with hβ
  have h := (posSemidef_conjTranspose_mul_self (Θ - vecMulVec α β)).trace_nonneg
  have h4 : (Θᴴ * vecMulVec α β).trace = q := by
    rw [mul_vecMulVec, trace_vecMulVec, ← hq, hβ, dotProduct_comm, star_vecMul, star_star]
  have h5 : ((vecMulVec α β)ᴴ * Θ).trace = q := by
    have := congrArg star h4
    rwa [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_ofReal] at this
  have h6 : ((vecMulVec α β)ᴴ * vecMulVec α β).trace = q := by
    rw [conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, hα, one_smul, trace_vecMulVec,
      dotProduct_comm, hq]
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
    trace_sub, hΘ, h4, h5, h6, sub_self, sub_zero] at h
  have : (0 : ℝ) ≤ 1 - q := by exact_mod_cast h
  linarith

/-- The unscaled rank-one approximation loses at most a factor `5/4`. -/
theorem re_trace_sub_vecMulVec_le_five_fourths {Θ : Matrix P Q ℂ}
    (hΘ : (Θᴴ * Θ).trace = 1) {α : P → ℂ}
    (hα : star α ⬝ᵥ α = 1) {q : ℝ} (hq : (star α ᵥ* Θ) ⬝ᵥ star (star α ᵥ* Θ) = q) :
    ((Θ - vecMulVec (Θ *ᵥ star (star α ᵥ* Θ)) (star α ᵥ* Θ))ᴴ *
      (Θ - vecMulVec (Θ *ᵥ star (star α ᵥ* Θ)) (star α ᵥ* Θ))).trace.re ≤ 5 / 4 * (1 - q) := by
  have hq1 := vecMul_norm_sq_le_one_of_trace_one hΘ hα hq
  have he := re_trace_sub_smul_vecMulVec_le hΘ hα hq (t := 1) zero_le_one (by linarith)
  rw [one_smul] at he
  refine he.trans ?_
  nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg (q - 1 / 2))]

/-- **Replacing a matrix by a rank-one matrix.** Let `Θ` have square sum one and let `α` be a unit
vector. With `β = αᴴ Θ` the matrix `Θ βᴴ β` of rank one differs from `Θ` by at most
`2 (1 - ‖β‖²)` in square sum. -/
theorem re_trace_sub_vecMulVec_le {Θ : Matrix P Q ℂ} (hΘ : (Θᴴ * Θ).trace = 1) {α : P → ℂ}
    (hα : star α ⬝ᵥ α = 1) {q : ℝ} (hq : (star α ᵥ* Θ) ⬝ᵥ star (star α ᵥ* Θ) = q) :
    ((Θ - vecMulVec (Θ *ᵥ star (star α ᵥ* Θ)) (star α ᵥ* Θ))ᴴ *
      (Θ - vecMulVec (Θ *ᵥ star (star α ᵥ* Θ)) (star α ᵥ* Θ))).trace.re ≤ 2 * (1 - q) := by
  refine (re_trace_sub_vecMulVec_le_five_fourths hΘ hα hq).trans ?_
  linarith [vecMul_norm_sq_le_one_of_trace_one hΘ hα hq]

/-- Error bound for a normalized slice when the missing squared mass
is at most `d`. Its linear coefficient tends to one at zero. -/
noncomputable def rankOneError (d : ℝ) : ℝ :=
  min ((5 * √5 - 9) / 2 * d) (d + d ^ 2 / 4)

theorem rankOneError_le {d : ℝ} (hd : 0 ≤ d) : rankOneError d ≤ 11 / 10 * d := by
  refine (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ?_ hd)
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem normalized_error {t z : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hz : 1 - t ^ 2 ≤ z) : 1 - t ^ 2 + t ^ 2 * (1 - t) ^ 2 ≤ rankOneError z := by
  have h5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs : (2 : ℝ) ≤ √5 := by nlinarith [Real.sqrt_nonneg 5]
  have ht : 0 ≤ 1 - t := sub_nonneg.mpr h1
  refine le_min ?_ ?_
  · have hi : (5 * √5 - 11) / 2 * (1 + t) - t ^ 2 * (1 - t) =
        (t - (√5 - 1) / 2) ^ 2 * (t + √5 - 2) := by
      linear_combination (3 * t - √5 + 4) / 4 * h5
    have hpos : 0 ≤ (5 * √5 - 11) / 2 * (1 + t) - t ^ 2 * (1 - t) := by
      rw [hi]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (show 0 ≤ (5 * √5 - 9) / 2 by linarith))
    linarith [mul_nonneg ht hpos]
  · have hsq : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr ((sq_le_one_iff₀ h0).mpr h1)
    have he : 4 * (t ^ 2 * (1 - t) ^ 2) ≤ (1 - t ^ 2) ^ 2 := by
      linarith [mul_nonneg (pow_nonneg ht 3) (show 0 ≤ 1 + 3 * t by positivity)]
    linarith [pow_le_pow_left₀ hsq hz 2]

/-- Normalizing the second direction gives a rank-one approximation
with error at most `d + d²/4` and at most `(5√5-9)d/2`. The formula is
total even if the selected row vanishes. -/
theorem re_trace_sub_normalized_vecMulVec_le {Θ : Matrix P Q ℂ}
    (hΘ : (Θᴴ * Θ).trace = 1) {α : P → ℂ} (hα : star α ⬝ᵥ α = 1)
    {q d : ℝ} (hq : (star α ᵥ* Θ) ⬝ᵥ star (star α ᵥ* Θ) = q) (hd : 1 - q ≤ d) :
    ((Θ - (√q)⁻¹ • vecMulVec (Θ *ᵥ star (star α ᵥ* Θ)) (star α ᵥ* Θ))ᴴ *
      (Θ - (√q)⁻¹ • vecMulVec (Θ *ᵥ star (star α ᵥ* Θ)) (star α ᵥ* Θ))).trace.re ≤
      rankOneError d := by
  have h0 : 0 ≤ q := by
    have h : (0 : ℂ) ≤ q := hq ▸ dotProduct_self_star_nonneg _
    exact_mod_cast h
  have ht := Real.sqrt_le_one.mpr (vecMul_norm_sq_le_one_of_trace_one hΘ hα hq)
  have he : (√q)⁻¹ * q = √q := by
    rcases h0.eq_or_lt with rfl | hp
    · simp
    nth_rw 2 [← Real.mul_self_sqrt h0]
    rw [inv_mul_cancel_left₀ (Real.sqrt_pos_of_pos hp).ne']
  refine (re_trace_sub_smul_vecMulVec_le hΘ hα hq (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (by linarith)).trans ?_
  rw [he]
  simpa only [Real.sq_sqrt h0] using normalized_error (Real.sqrt_nonneg q) ht
    (show 1 - (√q) ^ 2 ≤ d by rwa [Real.sq_sqrt h0])

end Truncation

/-! ### The columns of an operator along one factor -/

section Reshape

variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
  [DecidableEq a] [DecidableEq b] [DecidableEq c]

/-- The matrix of an operator of `a ⊗ b` read as a map from `b` to `(a ⊗ a) ⊗ b`: the column index
in `a` becomes a row index. -/
def rowReshape (M : Matrix (a × b) (a × b) ℂ) : Matrix ((a × a) × b) b ℂ :=
  of fun p j ↦ M (p.1.1, p.2) (p.1.2, j)

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
@[simp] theorem rowReshape_apply (M : Matrix (a × b) (a × b) ℂ) (p : (a × a) × b) (j : b) :
    rowReshape M p j = M (p.1.1, p.2) (p.1.2, j) := rfl

omit [DecidableEq a] [DecidableEq b] in
theorem conjTranspose_rowReshape_mul (M N : Matrix (a × b) (a × b) ℂ) :
    (rowReshape M)ᴴ * rowReshape N = partialTraceLeft (Mᴴ * N) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, rowReshape_apply, partialTraceLeft_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- For `s` Hermitian with `tr s² = 1` and `W` an isometry of `a ⊗ b`, the map `W (s ⊗ 1)` read
from `b` to `(a ⊗ a) ⊗ b` is an isometry. -/
theorem conjTranspose_rowReshape_mul_self_eq_one {W : Matrix (a × b) (a × b) ℂ}
    (hW : Wᴴ * W = 1) {s : Matrix a a ℂ} (hs : s.IsHermitian) (hs1 : (s * s).trace = 1) :
    (rowReshape (W * (s ⊗ₖ (1 : Matrix b b ℂ))))ᴴ *
      rowReshape (W * (s ⊗ₖ (1 : Matrix b b ℂ))) = 1 := by
  have h : (W * (s ⊗ₖ (1 : Matrix b b ℂ)))ᴴ * (W * (s ⊗ₖ (1 : Matrix b b ℂ))) =
      (s * s) ⊗ₖ (1 : Matrix b b ℂ) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul,
      conjTranspose_kronecker, conjTranspose_one, hs.eq, ← mul_kronecker_mul, Matrix.one_mul]
  rw [conjTranspose_rowReshape_mul, h, partialTraceLeft_kronecker, hs1, one_smul]

/-- For `s` Hermitian with `tr s² = 1` and `X` a contraction of `a ⊗ b`, the map `X (s ⊗ 1)` read
from `b` to `(a ⊗ a) ⊗ b` is a contraction. -/
theorem norm_rowReshape_le_one {X : Matrix (a × b) (a × b) ℂ} (hX : ‖X‖ ≤ 1)
    {s : Matrix a a ℂ} (hs : s.IsHermitian) (hs1 : (s * s).trace = 1) :
    ‖rowReshape (X * (s ⊗ₖ (1 : Matrix b b ℂ)))‖ ≤ 1 := by
  have h : rowReshape (X * (s ⊗ₖ (1 : Matrix b b ℂ))) =
      (X ⊗ₖ (1 : Matrix a a ℂ)).submatrix (swapLast a a b) (swapLast a a b) *
        rowReshape ((1 : Matrix (a × b) (a × b) ℂ) * (s ⊗ₖ (1 : Matrix b b ℂ))) := by
    ext ⟨⟨i, i'⟩, j⟩ j'
    simp only [rowReshape_apply, Matrix.one_mul, Matrix.mul_apply (M := X),
      Matrix.mul_apply (M := (X ⊗ₖ (1 : Matrix a a ℂ)).submatrix _ _), Fintype.sum_prod_type]
    simp [swapLast, Matrix.one_apply]
  rw [h]
  refine l2_opNorm_mul_le_one _ _ ?_ (IsIsometry.l2_opNorm_le_one
    (conjTranspose_rowReshape_mul_self_eq_one (by simp) hs hs1))
  exact (l2_opNorm_submatrix_le_of_injective _ (swapLast a a b).injective
    (swapLast a a b).injective).trans ((l2_opNorm_kronecker_one_le X).trans hX)

/-- The part of an operator along a vector `u` of `a ⊗ a`. -/
def rowSlice (u : a × a → ℂ) (M : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  of fun j j' ↦ ∑ p : a × a, star (u p) * M (p.1, j) (p.2, j')

/-- The map `x ↦ u ⊗ x` from `b` to `(a ⊗ a) ⊗ b`. -/
private def vecEmbed (u : a × a → ℂ) : Matrix ((a × a) × b) b ℂ :=
  of fun p j ↦ if p.2 = j then u p.1 else 0

omit [DecidableEq a] in
private theorem rowSlice_eq (u : a × a → ℂ) (M : Matrix (a × b) (a × b) ℂ) :
    rowSlice u M = (vecEmbed u)ᴴ * rowReshape M := by
  ext j j'
  simp [rowSlice, vecEmbed, Matrix.mul_apply, Fintype.sum_prod_type, apply_ite]

omit [Fintype a] [DecidableEq a] in
private theorem vecEmbed_mul_conjTranspose (u : a × a → ℂ) :
    (vecEmbed u : Matrix ((a × a) × b) b ℂ) * (vecEmbed u)ᴴ =
      vecMulVec u (star u) ⊗ₖ (1 : Matrix b b ℂ) := by
  ext ⟨p, j⟩ ⟨p', j'⟩
  by_cases hj : j = j'
  · subst hj
    simp [vecEmbed, Matrix.mul_apply, vecMulVec_apply, apply_ite]
  · simp [vecEmbed, Matrix.mul_apply, vecMulVec_apply, apply_ite, hj]

omit [DecidableEq a] in
/-- A slice costs at most the length of its defining vector times
the operator norm of the reshaped matrix. -/
theorem norm_rowSlice_le {u : a × a → ℂ} {q : ℝ} (hu : star u ⬝ᵥ u = q)
    (M : Matrix (a × b) (a × b) ℂ) : ‖rowSlice u M‖ ≤ √q * ‖rowReshape M‖ := by
  have hq0 : 0 ≤ q := by
    have h : (0 : ℂ) ≤ q := by rw [← hu]; exact dotProduct_star_self_nonneg u
    exact_mod_cast h
  have hC : ‖(vecEmbed u : Matrix ((a × a) × b) b ℂ)‖ ≤ √q := by
    have h1 : (vecEmbed u : Matrix ((a × a) × b) b ℂ)ᴴ * vecEmbed u =
        (q : ℂ) • (1 : Matrix b b ℂ) := by
      rw [← hu]
      ext j j'
      by_cases hj : j = j'
      · subst hj
        simp [vecEmbed, Matrix.mul_apply, Fintype.sum_prod_type, dotProduct, apply_ite]
      · simp [vecEmbed, Matrix.mul_apply, Fintype.sum_prod_type, apply_ite, hj, Ne.symm hj]
    apply Real.le_sqrt_of_sq_le
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, h1, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hq0]
    exact mul_le_of_le_one_right hq0 (IsStarProjection.one _).norm_le
  classical
  rw [rowSlice_eq]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)

omit [DecidableEq a] in
/-- The part of a contraction along a vector of norm at most one is a contraction. -/
theorem norm_rowSlice_le_one {u : a × a → ℂ} {q : ℝ} (hu : star u ⬝ᵥ u = q) (hq : q ≤ 1)
    {M : Matrix (a × b) (a × b) ℂ} (hM : ‖rowReshape M‖ ≤ 1) : ‖rowSlice u M‖ ≤ 1 := by
  exact (norm_rowSlice_le hu M).trans
    ((mul_le_of_le_one_right (Real.sqrt_nonneg _) hM).trans (Real.sqrt_le_one.mpr hq))

omit [DecidableEq a] in
/-- Multiplying a part of `M (s ⊗ 1)` by `t` gives the part of `M (s ⊗ t)`. -/
theorem rowSlice_mul (u : a × a → ℂ) (M : Matrix (a × b) (a × b) ℂ) (s : Matrix a a ℂ)
    (t : Matrix b b ℂ) :
    rowSlice u (M * (s ⊗ₖ (1 : Matrix b b ℂ))) * t = rowSlice u (M * (s ⊗ₖ t)) := by
  classical
  have h : M * (s ⊗ₖ t) = M * (s ⊗ₖ (1 : Matrix b b ℂ)) * ((1 : Matrix a a ℂ) ⊗ₖ t) := by
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [h]
  generalize M * (s ⊗ₖ (1 : Matrix b b ℂ)) = N
  ext j j'
  simp only [rowSlice, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

omit [DecidableEq a] [DecidableEq b] [DecidableEq c] in
/-- A weighted square sum of an operator of `(a ⊗ b) ⊗ c` read as a map from `c ⊗ b`. -/
theorem trace_mul_conjTranspose_reshape_mul (M : Matrix ((a × b) × c) ((a × b) × c) ℂ)
    [DecidableEq a] (ρb : Matrix b b ℂ) (ρc : Matrix c c ℂ) :
    ((ρc ⊗ₖ ρb) * ((of fun (p : ((a × a) × b) × c) (q : c × b) ↦
      M ((p.1.1.1, p.1.2), p.2) ((p.1.1.2, q.2), q.1))ᴴ *
        of fun (p : ((a × a) × b) × c) (q : c × b) ↦
          M ((p.1.1.1, p.1.2), p.2) ((p.1.1.2, q.2), q.1))).trace =
      ((((1 : Matrix a a ℂ) ⊗ₖ ρb) ⊗ₖ ρc) * (Mᴴ * M)).trace := by
  set g : a → c × b → (a × b) × c := fun i q ↦ ((i, q.2), q.1)
  have h1 : (of fun (p : ((a × a) × b) × c) (q : c × b) ↦
      M ((p.1.1.1, p.1.2), p.2) ((p.1.1.2, q.2), q.1))ᴴ *
        (of fun (p : ((a × a) × b) × c) (q : c × b) ↦
          M ((p.1.1.1, p.1.2), p.2) ((p.1.1.2, q.2), q.1)) =
      ∑ i, (Mᴴ * M).submatrix (g i) (g i) := by
    ext x y
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
      Matrix.sum_apply, submatrix_apply, g]
    rw [Finset.sum_comm]
  have h2 (K : Matrix ((a × b) × c) ((a × b) × c) ℂ) :
      ((((1 : Matrix a a ℂ) ⊗ₖ ρb) ⊗ₖ ρc) * K).trace =
        ∑ i, ((ρc ⊗ₖ ρb) * K.submatrix (g i) (g i)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, submatrix_apply, g, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [h1, h2, Matrix.mul_sum, trace_sum]

/-- An operator of `a ⊗ b` read as a map from `b ⊗ b` to `a ⊗ a`. -/
private def realign (M : Matrix (a × b) (a × b) ℂ) : Matrix (a × a) (b × b) ℂ :=
  of fun p r ↦ M (p.1, r.1) (p.2, r.2)

omit [DecidableEq a] [DecidableEq b] in
private theorem trace_conjTranspose_realign_mul (M N : Matrix (a × b) (a × b) ℂ) :
    ((realign M)ᴴ * realign N).trace = (Mᴴ * N).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, realign,
    of_apply, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

end Reshape

/-! ### Factorization of a unitary into a product -/

section Factorization

variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
  [DecidableEq a] [DecidableEq b] [DecidableEq c]

/-- The square sum of `D √ρ` is the expectation of `Dᴴ D` in `ρ`. -/
private theorem trace_conjTranspose_mul_sqrt {n : Type*} [Fintype n] {ρ s : Matrix n n ℂ}
    (hs : s.IsHermitian) (hsρ : s * s = ρ) (D : Matrix n n ℂ) :
    ((D * s)ᴴ * (D * s)).trace = (ρ * (Dᴴ * D)).trace := by
  rw [conjTranspose_mul, hs.eq, ← Matrix.mul_assoc, trace_mul_comm, ← hsρ]
  simp only [Matrix.mul_assoc]

private theorem trace_conj_mul_conj {n : Type*} [Fintype n] (R S D : Matrix n n ℂ) :
    (R * (S * Dᴴ * (D * S))).trace = (S * R * S * (Dᴴ * D)).trace := by
  rw [← Matrix.mul_assoc (S * Dᴴ), ← Matrix.mul_assoc R, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `((a, b), c) ↦ (a, (c, b))`. -/
def assocSwap (a b c : Type*) : (a × b) × c ≃ a × (c × b) where
  toFun p := (p.1.1, (p.2, p.1.2))
  invFun p := ((p.1, p.2.2), p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b] [DecidableEq c] in
@[simp] theorem assocSwap_apply (p : (a × b) × c) :
    assocSwap a b c p = (p.1.1, (p.2, p.1.2)) := rfl

/-- The operator `W - X Y` of `(a ⊗ b) ⊗ c`, where `W` acts on `a ⊗ b`, `X` on `a ⊗ c` and `Y` on
`c ⊗ b`. -/
def factorizationDefect (W : Matrix (a × b) (a × b) ℂ) (X : Matrix (a × c) (a × c) ℂ)
    (Y : Matrix (c × b) (c × b) ℂ) : Matrix ((a × b) × c) ((a × b) × c) ℂ :=
  W ⊗ₖ (1 : Matrix c c ℂ) -
    (X ⊗ₖ (1 : Matrix b b ℂ)).submatrix (swapLast a b c) (swapLast a b c) *
      ((1 : Matrix a a ℂ) ⊗ₖ Y).submatrix (assocSwap a b c) (assocSwap a b c)

/-- Multiplying `W - X Y` on the right by an operator `s` of `a`, read as a map from `c ⊗ b`. -/
private theorem reshape_factorizationDefect_mul (W : Matrix (a × b) (a × b) ℂ)
    (X : Matrix (a × c) (a × c) ℂ) (Y : Matrix (c × b) (c × b) ℂ) (s : Matrix a a ℂ) :
    (of fun (p : ((a × a) × b) × c) (q : c × b) ↦
      (factorizationDefect W X Y * ((s ⊗ₖ (1 : Matrix b b ℂ)) ⊗ₖ (1 : Matrix c c ℂ)))
        ((p.1.1.1, p.1.2), p.2) ((p.1.1.2, q.2), q.1)) =
      (rowReshape (W * (s ⊗ₖ (1 : Matrix b b ℂ))) ⊗ₖ (1 : Matrix c c ℂ)).submatrix id Prod.swap -
        (rowReshape (X * (s ⊗ₖ (1 : Matrix c c ℂ))) ⊗ₖ (1 : Matrix b b ℂ)).submatrix
          (swapLast (a × a) b c) id * Y := by
  have h1 : (W ⊗ₖ (1 : Matrix c c ℂ)) * ((s ⊗ₖ (1 : Matrix b b ℂ)) ⊗ₖ (1 : Matrix c c ℂ)) =
      (W * (s ⊗ₖ (1 : Matrix b b ℂ))) ⊗ₖ (1 : Matrix c c ℂ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have h2 : (X ⊗ₖ (1 : Matrix b b ℂ)).submatrix (swapLast a b c) (swapLast a b c) *
      ((1 : Matrix a a ℂ) ⊗ₖ Y).submatrix (assocSwap a b c) (assocSwap a b c) *
        ((s ⊗ₖ (1 : Matrix b b ℂ)) ⊗ₖ (1 : Matrix c c ℂ)) =
      ((X * (s ⊗ₖ (1 : Matrix c c ℂ))) ⊗ₖ (1 : Matrix b b ℂ)).submatrix
        (swapLast a b c) (swapLast a b c) *
          ((1 : Matrix a a ℂ) ⊗ₖ Y).submatrix (assocSwap a b c) (assocSwap a b c) := by
    have h3 : ((s ⊗ₖ (1 : Matrix b b ℂ)) ⊗ₖ (1 : Matrix c c ℂ)) =
        (s ⊗ₖ (1 : Matrix (c × b) (c × b) ℂ)).submatrix (assocSwap a b c) (assocSwap a b c) := by
      ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
      by_cases hj : j = j' <;> by_cases hk : k = k' <;> simp [assocSwap, hj, hk]
    have h4 : ((s ⊗ₖ (1 : Matrix b b ℂ)) ⊗ₖ (1 : Matrix c c ℂ)) =
        ((s ⊗ₖ (1 : Matrix c c ℂ)) ⊗ₖ (1 : Matrix b b ℂ)).submatrix
          (swapLast a b c) (swapLast a b c) := by
      ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
      by_cases hj : j = j' <;> by_cases hk : k = k' <;> simp [swapLast, hj, hk]
    have h5 : ((1 : Matrix a a ℂ) ⊗ₖ Y).submatrix (assocSwap a b c) (assocSwap a b c) *
        ((s ⊗ₖ (1 : Matrix b b ℂ)) ⊗ₖ (1 : Matrix c c ℂ)) =
        ((s ⊗ₖ (1 : Matrix b b ℂ)) ⊗ₖ (1 : Matrix c c ℂ)) *
          ((1 : Matrix a a ℂ) ⊗ₖ Y).submatrix (assocSwap a b c) (assocSwap a b c) := by
      rw [h3, submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul]
      simp
    rw [Matrix.mul_assoc, h5, ← Matrix.mul_assoc]
    nth_rw 1 [h4]
    rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
  rw [factorizationDefect, Matrix.sub_mul, h1, h2]
  generalize X * (s ⊗ₖ (1 : Matrix c c ℂ)) = N
  ext ⟨⟨⟨i, i'⟩, j⟩, k⟩ ⟨k', j'⟩
  simp only [of_apply, Matrix.sub_apply, submatrix_apply, kroneckerMap_apply, rowReshape_apply,
    Matrix.mul_apply (N := Y), Matrix.mul_apply (N := ((1 : Matrix a a ℂ) ⊗ₖ Y).submatrix _ _)]
  congr 1
  change ∑ r : (a × b) × c, N (i, k) (r.1.1, r.2) * (1 : Matrix b b ℂ) j r.1.2 *
      ((1 : Matrix a a ℂ) r.1.1 i' * Y (r.2, r.1.2) (k', j')) =
    ∑ r : c × b, N (i, k) (i', r.1) * (1 : Matrix b b ℂ) j r.2 * Y r (k', j')
  simp [Fintype.sum_prod_type, Matrix.one_apply]

/-- **Factorization with an arbitrary input effect.** The positive
contraction `E` captures input mass at least `p - s` while its trace
times the output norm is at most `p`. The estimate uses a normalized
row slice, whose squared-error factor approaches one for small errors. -/
theorem exists_contractions_re_trace_sub_kronecker_le_of_effect {W : Matrix (a × b) (a × b) ℂ}
    (hW : Wᴴ * W = 1) {X : Matrix (a × c) (a × c) ℂ} (hX : ‖X‖ ≤ 1)
    {Y : Matrix (c × b) (c × b) ℂ} (hY : ‖Y‖ ≤ 1)
    {ρa : Matrix a a ℂ} {ρb σb : Matrix b b ℂ} {ρc σc : Matrix c c ℂ} (hρa : ρa.PosSemidef)
    (hρb : ρb.PosSemidef) (hρc : ρc.PosSemidef) (hσc : σc.PosSemidef) (hρa1 : ρa.trace = 1)
    (hρb1 : ρb.trace = 1) (hρc1 : ρc.trace = 1) (hσb1 : σb.trace = 1) {p s ε ε' : ℝ} (hp : 0 < p)
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {E : Matrix b b ℂ} (hE : E.PosSemidef) (hE1 : ‖E‖ ≤ 1)
    (hσp : E.trace.re * ‖σb‖ ≤ p) (he : p - s ≤ (E * ρb).trace.re)
    (h₁ : (((ρa ⊗ₖ ρb) ⊗ₖ ρc) *
      ((factorizationDefect W X Y)ᴴ * factorizationDefect W X Y)).trace.re ≤ ε ^ 2)
    (h₂ : ∀ Z : Matrix (c × b) (c × b) ℂ, ‖((ρc ⊗ₖ ρb) * (Yᴴ * Z * Y)).trace -
      ((σc ⊗ₖ σb) * Z).trace‖ ≤ ε' * ‖Z‖) :
    ∃ (A : Matrix a a ℂ) (B : Matrix b b ℂ), ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      ((ρa ⊗ₖ ρb) * ((W - A ⊗ₖ B)ᴴ * (W - A ⊗ₖ B))).trace.re ≤
        rankOneError (((2 * ε + ε') * max 1 p + s) / p) := by
  set sa := CFC.sqrt ρa
  set sb := CFC.sqrt ρb
  have hsa : sa.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hsb : sb.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hsaa : sa * sa = ρa := CFC.sqrt_mul_sqrt_self _ hρa.nonneg
  have hsbb : sb * sb = ρb := CFC.sqrt_mul_sqrt_self _ hρb.nonneg
  have hsa1 : (sa * sa).trace = 1 := by rw [hsaa, hρa1]
  have hsb1 : (sb * sb).trace = 1 := by rw [hsbb, hρb1]
  set T := rowReshape (W * (sa ⊗ₖ (1 : Matrix b b ℂ))) with hT
  have hTT : Tᴴ * T = 1 := conjTranspose_rowReshape_mul_self_eq_one hW hsa hsa1
  set X' := rowReshape (X * (sa ⊗ₖ (1 : Matrix c c ℂ))) with hX'
  have hXn : ‖X'‖ ≤ 1 := norm_rowReshape_le_one hX hsa hsa1
  -- the hypothesis on `W - X Y`, with the state of `a` moved into the operators
  have h₁' : ((ρc ⊗ₖ ρb) * (((T ⊗ₖ (1 : Matrix c c ℂ)).submatrix id Prod.swap -
      (X' ⊗ₖ (1 : Matrix b b ℂ)).submatrix (swapLast (a × a) b c) id * Y)ᴴ *
        ((T ⊗ₖ (1 : Matrix c c ℂ)).submatrix id Prod.swap -
          (X' ⊗ₖ (1 : Matrix b b ℂ)).submatrix (swapLast (a × a) b c) id * Y))).trace.re ≤
            ε ^ 2 := by
    have hs3 : ((sa ⊗ₖ (1 : Matrix b b ℂ)) ⊗ₖ (1 : Matrix c c ℂ)) *
        (((1 : Matrix a a ℂ) ⊗ₖ ρb) ⊗ₖ ρc) * ((sa ⊗ₖ (1 : Matrix b b ℂ)) ⊗ₖ (1 : Matrix c c ℂ)) =
        (ρa ⊗ₖ ρb) ⊗ₖ ρc := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
      simp [hsaa]
    rw [hT, hX', ← reshape_factorizationDefect_mul, trace_mul_conjTranspose_reshape_mul,
      conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_one, hsa.eq]
    refine le_of_eq_of_le (congrArg Complex.re ?_) h₁
    rw [← hs3, ← trace_conj_mul_conj]
  obtain ⟨α, hα, hαq⟩ := exists_unit_vector_le_re_trace_of_effect hTT
    (μ := partialTraceRight (X' * σc * X'ᴴ)) (hσc.mul_mul_conjTranspose_same X').partialTraceRight
    hσb1 hp (by positivity) hE hE1 hσp he
    (norm_trace_mul_isometry_conj_sub_le_of_product_output hTT hXn hY hρb hρc hρb1 hρc1 hε hε'
      h₁' h₂)
  set Θ := realign (W * (sa ⊗ₖ sb)) with hΘdef
  have hΘ : (Θᴴ * Θ).trace = 1 := by
    rw [hΘdef, trace_conjTranspose_realign_mul, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, conjTranspose_kronecker, hsa.eq, hsb.eq,
      ← mul_kronecker_mul, trace_kronecker, hsa1, hsb1, mul_one]
  set β := star α ᵥ* Θ with hβ
  set q := (β ⬝ᵥ star β).re with hqdef
  have hq : β ⬝ᵥ star β = q := by
    have h : (0 : ℂ) ≤ β ⬝ᵥ star β := dotProduct_self_star_nonneg β
    exact Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp h).2.symm)
  set W' := W.submatrix Prod.swap Prod.swap with hW'
  have hWn : ‖W'‖ ≤ 1 := (l2_opNorm_submatrix_le_of_injective _ Prod.swap_injective
    Prod.swap_injective).trans (IsIsometry.l2_opNorm_le_one hW)
  set A := rowSlice β (W' * (sb ⊗ₖ (1 : Matrix a a ℂ))) with hAdef
  set B := rowSlice α (W * (sa ⊗ₖ (1 : Matrix b b ℂ))) with hBdef
  have hA1 : ‖A‖ ≤ √q := by
    refine (norm_rowSlice_le (u := β) (q := q) (by rw [dotProduct_comm, hq]) _).trans ?_
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (norm_rowReshape_le_one hWn hsb hsb1)
  refine ⟨(√q)⁻¹ • A, B, ?_, norm_rowSlice_le_one (q := 1) (by rw [hα]; simp) le_rfl
    (norm_rowReshape_le_one (IsIsometry.l2_opNorm_le_one hW) hsa hsa1), ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hA1 (by positivity)).trans (inv_mul_le_one)
  have hA (i i' : a) : (A * sa) i i' = (Θ *ᵥ star β) (i, i') := by
    have h : W' * (sb ⊗ₖ sa) = (W * (sa ⊗ₖ sb)).submatrix Prod.swap Prod.swap := by
      have h1 : sb ⊗ₖ sa = (sa ⊗ₖ sb).submatrix Prod.swap Prod.swap := by
        ext ⟨x, y⟩ ⟨x', y'⟩
        simp [mul_comm]
      rw [h1]
      exact submatrix_mul_equiv _ _ _ (Equiv.prodComm b a) _
    rw [hAdef, rowSlice_mul, h]
    simp [rowSlice, mulVec, dotProduct, hΘdef, realign, mul_comm]
  have hB (j j' : b) : (B * sb) j j' = β (j, j') := by
    rw [hBdef, rowSlice_mul]
    simp [rowSlice, vecMul, dotProduct, hβ, hΘdef, realign]
  have hqα : ((vecMulVec α (star α) ⊗ₖ (1 : Matrix b b ℂ)) * (T * ρb * Tᴴ)).trace.re = q := by
    have h1 : ((vecMulVec α (star α) ⊗ₖ (1 : Matrix b b ℂ)) * (T * ρb * Tᴴ)).trace =
        ((B * sb) * (B * sb)ᴴ).trace := by
      rw [hBdef, rowSlice_eq, ← hT, ← vecEmbed_mul_conjTranspose, Matrix.mul_assoc, trace_mul_comm,
        ← hsbb]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hsb.eq, Matrix.mul_assoc]
    rw [h1, hqdef]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := B * sb),
      conjTranspose_apply, hB, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  rw [hqα] at hαq
  have hmain := re_trace_sub_normalized_vecMulVec_le hΘ hα hq (sub_le_comm.mp hαq)
  have hAB : Θ - (√q)⁻¹ • vecMulVec (Θ *ᵥ star β) β =
      realign ((W - ((√q)⁻¹ • A) ⊗ₖ B) * (sa ⊗ₖ sb)) := by
    ext ⟨i, i'⟩ ⟨j, j'⟩
    rw [smul_kronecker, Matrix.sub_mul, Matrix.smul_mul, ← mul_kronecker_mul]
    simp only [realign, of_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply,
      hA, hB, vecMulVec_apply, hΘdef]
  rw [hAB, trace_conjTranspose_realign_mul, trace_conjTranspose_mul_sqrt (ρ := ρa ⊗ₖ ρb)
    (by rw [IsHermitian, conjTranspose_kronecker, hsa.eq, hsb.eq])
    (by rw [← mul_kronecker_mul, hsaa, hsbb])] at hmain
  exact hmain

/-- **A unitary that factors through a third system is nearly a product.** Let `W` be an isometry
of `a ⊗ b`, let `X` and `Y` be contractions of `a ⊗ c` and `c ⊗ b`, and let `ρ_a`, `ρ_b`, `ρ_c` be
states such that `W` and `X Y` are within `ε` of one another on `ρ_a ⊗ ρ_b ⊗ ρ_c`. Suppose that
`Y (ρ_c ⊗ ρ_b) Yᴴ` is within `ε'` of a product `σ_c ⊗ σ_b`, where `ρ_b` has the expectation `p > 0`
in a unit vector and `σ_b` is a state of norm at most `p`. Then there are contractions `A` of `a`
and `B` of `b` with `‖(W - A ⊗ B) √(ρ_a ⊗ ρ_b)‖₂² ≤ 2 (2 ε + ε') (1 + 1 / p)`. -/
theorem exists_contractions_re_trace_sub_kronecker_le {W : Matrix (a × b) (a × b) ℂ}
    (hW : Wᴴ * W = 1) {X : Matrix (a × c) (a × c) ℂ} (hX : ‖X‖ ≤ 1)
    {Y : Matrix (c × b) (c × b) ℂ} (hY : ‖Y‖ ≤ 1)
    {ρa : Matrix a a ℂ} {ρb σb : Matrix b b ℂ} {ρc σc : Matrix c c ℂ} (hρa : ρa.PosSemidef)
    (hρb : ρb.PosSemidef) (hρc : ρc.PosSemidef) (hσc : σc.PosSemidef) (hρa1 : ρa.trace = 1)
    (hρb1 : ρb.trace = 1) (hρc1 : ρc.trace = 1) (hσb1 : σb.trace = 1) {p ε ε' : ℝ} (hp : 0 < p)
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hσp : ‖σb‖ ≤ p)
    {v : b → ℂ} (hv : star v ⬝ᵥ v = 1) (hvp : star v ⬝ᵥ ρb *ᵥ v = p)
    (h₁ : (((ρa ⊗ₖ ρb) ⊗ₖ ρc) *
      ((factorizationDefect W X Y)ᴴ * factorizationDefect W X Y)).trace.re ≤ ε ^ 2)
    (h₂ : ∀ Z : Matrix (c × b) (c × b) ℂ, ‖((ρc ⊗ₖ ρb) * (Yᴴ * Z * Y)).trace -
      ((σc ⊗ₖ σb) * Z).trace‖ ≤ ε' * ‖Z‖) :
    ∃ (A : Matrix a a ℂ) (B : Matrix b b ℂ), ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      ((ρa ⊗ₖ ρb) * ((W - A ⊗ₖ B)ᴴ * (W - A ⊗ₖ B))).trace.re ≤
        2 * ((2 * ε + ε') * (1 + 1 / p)) := by
  obtain ⟨E, hE, hE1, hEt, hEv⟩ := exists_effect_of_unit_vector hv ρb
  obtain ⟨A, B, hA, hB, he⟩ := exists_contractions_re_trace_sub_kronecker_le_of_effect hW hX hY
    hρa hρb hρc hσc hρa1 hρb1 hρc1 hσb1 hp hε hε' hE hE1
    (by rwa [hEt, one_mul]) (s := 0) (by rw [hEv, hvp, Complex.ofReal_re, sub_zero]) h₁ h₂
  refine ⟨A, B, hA, hB, he.trans ((rankOneError_le (by positivity)).trans ?_)⟩
  have hb : ((2 * ε + ε') * max 1 p + 0) / p ≤ (2 * ε + ε') * (1 + 1 / p) := by
    rw [add_zero, div_le_iff₀ hp, mul_assoc, add_mul 1 _ p, one_mul, one_div,
      inv_mul_cancel₀ hp.ne']
    exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (by positivity)
  gcongr
  norm_num

end Factorization

end Matrix
