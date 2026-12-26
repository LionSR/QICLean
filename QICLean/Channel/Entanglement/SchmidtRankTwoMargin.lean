/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.SchmidtRankSupermultiplicative

/-!
# The least expectation of `(1 - Ω)^{⊗ n}` on vectors of Schmidt rank two

Let `Ω` be the projection onto the maximally entangled vector of `ℂ^d ⊗ ℂ^d`. For `d ≥ 2` and
`n ≥ 1`, the least value of `⟨ψ|(1 - Ω)^{⊗ n}|ψ⟩` on unit vectors `ψ` of Schmidt rank at most two,
between the `n` first and the `n` second factors, is `(1 - 2/d) (1 - 1/d)^{n-1}`. This proves the
conjecture `m_n(d) = (1 - 2/d) (1 - 1/d)^{n-1}` of arXiv:2612.02372, Supplemental Material, stated
there for `d ≥ 3`.

## The proof

A vector of Schmidt rank at most two has a coefficient matrix `M Nᴴ` with two columns in `M` and in
`N`. The bound proved by induction on `n`, with `t = 1/d` and `c = (1 - t)^n`, is

  `c ((1 - t) ‖ψ‖² - t (det (Mᴴ M) + det (Nᴴ N))) ≤ (1 - t) ⟨ψ|(1 - Ω)^{⊗ n}|ψ⟩`,

and rescaling `M` and `N` replaces the sum of the determinants by
`2 √(det (Mᴴ M) det (Nᴴ N))`, which is at most `‖ψ‖²`.

For the step let `A i`, `B j` be the blocks of `M`, `N` with respect to an orthonormal basis of the
first copy, and `G i j = (A i)ᴴ (A j)`, `H i j = (B i)ᴴ (B j)`. The matrix `1 - Ω` is a positive
combination of projections onto the product vectors `e_i ⊗ e_j` and
`(e_i + ω e_j) ⊗ (e_i - ω̄ e_j)`, with `i ≠ j` and `ω⁴ = 1`. The induction hypothesis applies to the
components along these vectors. The sum of the resulting bounds suffices if the basis is an
eigenbasis of the sum of the two marginals of `M Mᴴ` and `N Nᴴ`: then
`tr (G i j) + tr (H i j) = 0` for `i ≠ j`, which bounds `Re tr (G i j H j i)` by determinants,
`Matrix.re_trace_mul_conjTranspose_add_le`.

## Main results

* `QuantumInfo.RankTwoBound.tensor`: the induction step.
* `QuantumInfo.margin_mul_le_quadForm_bipartiteCopies`: the lower bound.
* `QuantumInfo.isLeast_quadForm_bipartiteCopies`: the least value.

## Reference

* arXiv:2612.02372 (S. Das, S. Bäuml, K. Horodecki), Supplemental Material.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace QuantumInfo

section Blocks

variable {α β : Type*} [Fintype α] [Fintype β] {d : ℕ}

/-- The vector with coefficient matrix `M Nᴴ`. -/
def pairVec {α β : Type*} (M : Matrix α (Fin 2) ℂ) (N : Matrix β (Fin 2) ℂ) : α × β → ℂ :=
  fun p ↦ (M * Nᴴ) p.1 p.2

/-- The vector whose blocks have coefficient matrices `A x (B y)ᴴ`. -/
def blockVec {α β : Type*} (A : Fin d → Matrix α (Fin 2) ℂ) (B : Fin d → Matrix β (Fin 2) ℂ) :
    (Fin d × α) × (Fin d × β) → ℂ :=
  fun p ↦ (A p.1.1 * (B p.2.1)ᴴ) p.1.2 p.2.2

/-- The expectation of `|u ⊗ v⟩⟨u ⊗ v| ⊗ ρ` in a vector with blocks `A x (B y)ᴴ`. -/
theorem quadForm_vecKronecker_blockVec (u v : Fin d → ℂ) (ρ : Matrix (α × β) (α × β) ℂ)
    (A : Fin d → Matrix α (Fin 2) ℂ) (B : Fin d → Matrix β (Fin 2) ℂ) :
    star (blockVec A B) ⬝ᵥ bipartiteTensor
        (vecMulVec (vecKronecker u v) (star (vecKronecker u v))) ρ *ᵥ blockVec A B =
      star (pairVec (∑ x, star (u x) • A x) (∑ y, v y • B y)) ⬝ᵥ
        ρ *ᵥ pairVec (∑ x, star (u x) • A x) (∑ y, v y • B y) := by
  let E : Matrix Unit (Fin d × Fin d) ℂ := Matrix.of fun _ p ↦ star (vecKronecker u v p)
  have hE : vecMulVec (vecKronecker u v) (star (vecKronecker u v)) = Eᴴ * E := by
    ext p q
    simp [E, Matrix.mul_apply, vecMulVec_apply]
  have hrow : (E * pairMatrix (blockVec A B)) () =
      pairVec (∑ x, star (u x) • A x) (∑ y, v y • B y) := by
    funext s
    trans ∑ k, ∑ x, ∑ y, (star (u x) * A x s.1 k) * (star (v y) * star (B y s.2 k))
    · simp only [E, Matrix.mul_apply, of_apply, pairMatrix, blockVec, Fintype.sum_prod_type,
        vecKronecker_apply, star_mul', conjTranspose_apply, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun y _ ↦ by ring
    · simp only [pairVec, Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, star_sum, star_mul', ← Finset.sum_mul_sum]
  rw [quadForm_bipartiteTensor, hE, ← hrow]
  have h := trace_gram_mul_transpose (E * pairMatrix (blockVec A B)) ρ
  rw [conjTranspose_mul] at h
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  simpa only [Matrix.mul_assoc] using h

/-- A lower bound for the expectation of `ρ` on vectors of Schmidt rank at most two, with
coefficient matrix `M Nᴴ`, in terms of the norm and of the determinants of the Gram matrices. -/
def RankTwoBound (t c : ℝ) (ρ : Matrix (α × β) (α × β) ℂ) : Prop :=
  ∀ (M : Matrix α (Fin 2) ℂ) (N : Matrix β (Fin 2) ℂ),
    c * ((1 - t) * ((Mᴴ * M) * (Nᴴ * N)).trace.re - t * ((Mᴴ * M).det.re + (Nᴴ * N).det.re)) ≤
      (1 - t) * (star (pairVec M N) ⬝ᵥ ρ *ᵥ pairVec M N).re

private theorem gram_real_smul {γ : Type*} [Fintype γ] (z : ℝ) (X : Matrix γ (Fin 2) ℂ) :
    ((z : ℂ) • X)ᴴ * ((z : ℂ) • X) = ((z ^ 2 : ℝ) : ℂ) • (Xᴴ * X) := by
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  push_cast
  rw [sq]

private theorem le_two_sqrt_of_forall_scale {x y V : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ s : ℝ, 0 < s → V ≤ s * x + s⁻¹ * y) : V ≤ 2 * √(x * y) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- take `s = (√y + δ) / (√x + δ)`
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℝ, 0 ≤ p ∧ p ^ 2 = x := ⟨√x, Real.sqrt_nonneg _, Real.sq_sqrt hx⟩
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ^ 2 = y := ⟨√y, Real.sqrt_nonneg _, Real.sq_sqrt hy⟩
  have hs : √(x * y) = p * q := by
    rw [← hp, ← hq, ← mul_pow, Real.sqrt_sq (mul_nonneg hp0 hq0)]
  set δ := ε / (p + q + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hs0 : 0 < (q + δ) / (p + δ) := by positivity
  have h1 := h _ hs0
  have h2 : (q + δ) / (p + δ) * x ≤ (q + δ) * p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← hp]
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg hq0 hδ0.le) hp0) hδ0.le]
  have h3 : ((q + δ) / (p + δ))⁻¹ * y ≤ (p + δ) * q := by
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← hq]
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg hp0 hδ0.le) hq0) hδ0.le]
  have h4 : δ * (p + q) ≤ ε := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [hs]
  linarith

/-- Rescaling the two factors turns the sum of the two determinants into twice the square root of
their product. -/
theorem RankTwoBound.sqrt {t c : ℝ} {ρ : Matrix (α × β) (α × β) ℂ} (h : RankTwoBound t c ρ)
    (ht : 0 ≤ t) (hc : 0 ≤ c) (M : Matrix α (Fin 2) ℂ) (N : Matrix β (Fin 2) ℂ) :
    c * ((1 - t) * ((Mᴴ * M) * (Nᴴ * N)).trace.re -
        t * (2 * √((Mᴴ * M).det.re * (Nᴴ * N).det.re))) ≤
      (1 - t) * (star (pairVec M N) ⬝ᵥ ρ *ᵥ pairVec M N).re := by
  have hx := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self M).det_nonneg).1
  have hy := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self N).det_nonneg).1
  have hs (s : ℝ) (hs : 0 < s) : c * ((1 - t) * ((Mᴴ * M) * (Nᴴ * N)).trace.re) -
      (1 - t) * (star (pairVec M N) ⬝ᵥ ρ *ᵥ pairVec M N).re ≤
      s * (c * t * (Mᴴ * M).det.re) + s⁻¹ * (c * t * (Nᴴ * N).det.re) := by
    obtain ⟨r, hr, hr4⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 4 = s := by
      refine ⟨√√s, by positivity, ?_⟩
      rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg s), Real.sq_sqrt hs.le]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h1 := h ((r : ℂ) • M) (((r⁻¹ : ℝ) : ℂ) • N)
    have hv : pairVec ((r : ℂ) • M) (((r⁻¹ : ℝ) : ℂ) • N) = pairVec M N := by
      funext p
      simp only [pairVec, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      push_cast
      rw [inv_mul_cancel₀ hr', one_smul]
    have hdet (z : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
        (((z ^ 2 : ℝ) : ℂ) • X).det.re = z ^ 4 * X.det.re := by
      rw [det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      ring
    have htr : ((((r ^ 2 : ℝ) : ℂ) • (Mᴴ * M)) * (((r⁻¹ ^ 2 : ℝ) : ℂ) • (Nᴴ * N))).trace =
        ((Mᴴ * M) * (Nᴴ * N)).trace := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      push_cast
      rw [← mul_pow, mul_inv_cancel₀ hr', one_pow, one_smul]
    rw [hv, gram_real_smul, gram_real_smul, htr, hdet, hdet, inv_pow, hr4] at h1
    linarith
  have h2 := le_two_sqrt_of_forall_scale (mul_nonneg (mul_nonneg hc ht) hx)
    (mul_nonneg (mul_nonneg hc ht) hy) hs
  have h3 : √(c * t * (Mᴴ * M).det.re * (c * t * (Nᴴ * N).det.re)) =
      c * t * √((Mᴴ * M).det.re * (Nᴴ * N).det.re) := by
    rw [show c * t * (Mᴴ * M).det.re * (c * t * (Nᴴ * N).det.re) =
      (c * t) ^ 2 * ((Mᴴ * M).det.re * (Nᴴ * N).det.re) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hc ht)]
  rw [h3] at h2
  linarith

/-! ### One more copy, in an adapted basis -/

private theorem sum_offDiag_eq (F : Fin d → Fin d → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin d)).offDiag, F p.1 p.2 =
      (∑ i, ∑ j, F i j) - ∑ i, F i i := by
  have h := Finset.sum_union (f := fun p : Fin d × Fin d ↦ F p.1 p.2)
    (Finset.disjoint_diag_offDiag (Finset.univ : Finset (Fin d)))
  rw [Finset.diag_union_offDiag, Finset.sum_diag, Finset.univ_product_univ,
    Fintype.sum_prod_type] at h
  linarith

/-- The summation over ordered pairs behind the induction step. -/
private theorem sum_pair_bound {t : ℝ} (hd : t * d = 1) (τ e : Fin d → Fin d → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin d)).offDiag,
      (t / 2 * ((1 - t) * (τ p.1 p.1 + τ p.2 p.2 + τ p.1 p.2 + τ p.2 p.1) -
          t * (e p.1 p.1 + e p.2 p.2)) - t * (1 - t) * e p.1 p.2 +
        (1 - t) * (1 - 2 * t) * τ p.1 p.2) =
      (1 - t) * ((1 - t) * (∑ i, ∑ j, τ i j) - t * ∑ i, ∑ j, e i j) := by
  rw [sum_offDiag_eq fun i j ↦ t / 2 * ((1 - t) * (τ i i + τ j j + τ i j + τ j i) -
    t * (e i i + e j j)) - t * (1 - t) * e i j + (1 - t) * (1 - 2 * t) * τ i j]
  have hc : ∑ i, ∑ j, τ j i = ∑ i, ∑ j, τ i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination ((1 - t) * (∑ i, τ i i) - t * ∑ i, e i i) * hd

/-- The lower bound for one ordered pair of basis vectors. -/
private theorem pair_bound {t c : ℝ} {ρ : Matrix (α × β) (α × β) ℂ} (h : RankTwoBound t c ρ)
    (ht : 0 ≤ t) (ht2 : 2 * t ≤ 1) (hc : 0 ≤ c) (X X' : Matrix α (Fin 2) ℂ)
    (Y Y' : Matrix β (Fin 2) ℂ) (hXY : (Xᴴ * X').trace + (Yᴴ * Y').trace = 0) :
    c * (t / 2 * ((1 - t) * (((Xᴴ * X) * (Yᴴ * Y)).trace.re + ((X'ᴴ * X') * (Y'ᴴ * Y')).trace.re +
          ((Xᴴ * X) * (Y'ᴴ * Y')).trace.re + ((X'ᴴ * X') * (Yᴴ * Y)).trace.re) -
        t * (((Xᴴ * X).det.re + (Yᴴ * Y).det.re) + ((X'ᴴ * X').det.re + (Y'ᴴ * Y').det.re))) -
        t * (1 - t) * ((detPolar (Xᴴ * X) (X'ᴴ * X')).re + (detPolar (Yᴴ * Y) (Y'ᴴ * Y')).re) +
        (1 - t) * (1 - 2 * t) * ((Xᴴ * X) * (Y'ᴴ * Y')).trace.re) ≤
      t / 8 * ∑ k, (1 - t) * (star (pairVec (X + star (fourPhase k) • X')
          (Y - star (fourPhase k) • Y')) ⬝ᵥ ρ *ᵥ pairVec (X + star (fourPhase k) • X')
          (Y - star (fourPhase k) • Y')).re +
        (1 - t) * ((1 - t) * (star (pairVec X Y') ⬝ᵥ ρ *ᵥ pairVec X Y').re) := by
  have hf := two_mul_sqrt_det_mul_det_le_trace_mul (posSemidef_conjTranspose_mul_self X)
    (posSemidef_conjTranspose_mul_self Y')
  have h0 := h.sqrt ht hc X Y'
  have hθ1 := detPolar_gram_add_nonneg X X'
  have hθ2 := detPolar_gram_add_nonneg Y Y'
  have hk := re_trace_mul_conjTranspose_add_le hXY
  have hk' : (X'ᴴ * X * (Yᴴ * Y')).trace.re = (Xᴴ * X' * (Y'ᴴ * Y)).trace.re := by
    have e : X'ᴴ * X * (Yᴴ * Y') = (Y'ᴴ * Y * (Xᴴ * X'))ᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [e, trace_conjTranspose, trace_mul_comm, Complex.star_def, Complex.conj_re]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at hk
  have hGk (k : Fin 4) : (X + star (fourPhase k) • X')ᴴ * (X + star (fourPhase k) • X') =
      (Xᴴ * X + X'ᴴ * X') + star (fourPhase k) • (Xᴴ * X') + fourPhase k • (X'ᴴ * X) := by
    have e : star (fourPhase k) * fourPhase k = 1 := by rw [mul_comm, fourPhase_mul_star]
    simp only [conjTranspose_add, conjTranspose_smul, star_star, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, e, one_smul]
    abel
  have hHk (k : Fin 4) : (Y - star (fourPhase k) • Y')ᴴ * (Y - star (fourPhase k) • Y') =
      (Yᴴ * Y + Y'ᴴ * Y') - star (fourPhase k) • (Yᴴ * Y') - fourPhase k • (Y'ᴴ * Y) := by
    have e : star (fourPhase k) * fourPhase k = 1 := by rw [mul_comm, fourPhase_mul_star]
    simp only [conjTranspose_sub, conjTranspose_smul, star_star, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, e, one_smul]
    abel
  have h4 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    h (X + star (fourPhase k) • X') (Y - star (fourPhase k) • Y')
  have hT := congrArg Complex.re (sum_fourPhase_trace (Xᴴ * X + X'ᴴ * X') (Xᴴ * X') (X'ᴴ * X)
    (Yᴴ * Y + Y'ᴴ * Y') (Yᴴ * Y') (Y'ᴴ * Y))
  have hD1 := congrArg Complex.re (sum_fourPhase_det (Xᴴ * X + X'ᴴ * X') (Xᴴ * X') (X'ᴴ * X))
  have hD2 := congrArg Complex.re
    (sum_fourPhase_det (Yᴴ * Y + Y'ᴴ * Y') (-(Yᴴ * Y')) (-(Y'ᴴ * Y)))
  have hneg (P Q : Matrix (Fin 2) (Fin 2) ℂ) : detPolar (-P) (-Q) = detPolar P Q := by
    simp [detPolar]
  simp only [smul_neg, ← sub_eq_add_neg, hneg] at hD2
  simp only [hGk, hHk, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Complex.re_sum] at h4
  rw [hT, hD1, hD2] at h4
  simp only [det_add_eq_detPolar, Matrix.add_mul, Matrix.mul_add, trace_add, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hk',
    Complex.add_im, Complex.sub_im, Complex.mul_im] at h4 hθ1 hθ2
  rw [← Finset.mul_sum, ← Complex.re_sum]
  have ht1 : 0 ≤ 1 - t := by linarith
  have p1 := mul_le_mul_of_nonneg_left h4 (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 8))
  have p2 := mul_le_mul_of_nonneg_left h0 ht1
  have p3 := mul_le_mul_of_nonneg_left hk (mul_nonneg hc (mul_nonneg ht ht1))
  have p4 := mul_nonneg (mul_nonneg hc (mul_nonneg ht (by linarith : 0 ≤ 1 - 2 * t)))
    (add_nonneg hθ1 hθ2)
  have p5 := mul_le_mul_of_nonneg_left hf (mul_nonneg hc (mul_nonneg ht ht1))
  linarith

/-- The induction step for blocks whose off-diagonal Gram matrices have opposite traces. -/
private theorem step_of_trace_eq_zero (hd : 2 ≤ d) {c : ℝ} {ρ : Matrix (α × β) (α × β) ℂ}
    (h : RankTwoBound (1 / d) c ρ) (hc : 0 ≤ c) (A : Fin d → Matrix α (Fin 2) ℂ)
    (B : Fin d → Matrix β (Fin 2) ℂ)
    (hAB : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace + ((B i)ᴴ * B j).trace = 0) :
    c * ((1 - 1 / d) * ((1 - 1 / d) * ((∑ i, (A i)ᴴ * A i) * (∑ i, (B i)ᴴ * B i)).trace.re -
        1 / d * ((∑ i, (A i)ᴴ * A i).det.re + (∑ i, (B i)ᴴ * B i).det.re))) ≤
      (1 - 1 / d) * (star (blockVec A B) ⬝ᵥ
        bipartiteTensor (1 - omegaProj d) ρ *ᵥ blockVec A B).re := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set t : ℝ := 1 / d with ht
  have htd : t * d = 1 := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := by positivity
  have ht2 : 2 * t ≤ 1 := by
    rw [← htd, mul_comm]
    exact mul_le_mul_of_nonneg_left hd2 ht0
  -- the expectation is linear in the first tensor factor
  let L : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun σ ↦
        ((pairMatrix (blockVec A B))ᴴ * σ * pairMatrix (blockVec A B) * ρᵀ).trace
      map_add' := fun σ τ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun z σ ↦ by simp }
  have hL (σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
      star (blockVec A B) ⬝ᵥ bipartiteTensor σ ρ *ᵥ blockVec A B = L σ :=
    quadForm_bipartiteTensor σ ρ _
  have hphase (i j : Fin d) (k : Fin 4) :
      L (vecMulVec (phasePairVec i j k) (star (phasePairVec i j k))) =
        star (pairVec (A i + star (fourPhase k) • A j) (B i - star (fourPhase k) • B j)) ⬝ᵥ
          ρ *ᵥ pairVec (A i + star (fourPhase k) • A j) (B i - star (fourPhase k) • B j) := by
    have h1 := quadForm_vecKronecker_blockVec (Pi.single i 1 + fourPhase k • Pi.single j 1)
      (Pi.single i 1 - star (fourPhase k) • Pi.single j 1) ρ A B
    have h2 : ∑ x, star ((Pi.single i 1 + fourPhase k • Pi.single j 1 : Fin d → ℂ) x) • A x =
        A i + star (fourPhase k) • A j := by
      simp [Pi.single_apply, add_smul, Finset.sum_add_distrib, mul_ite, apply_ite star, ite_smul]
    have h3 : ∑ y, (Pi.single i 1 - star (fourPhase k) • Pi.single j 1 : Fin d → ℂ) y • B y =
        B i - star (fourPhase k) • B j := by
      simp [Pi.single_apply, sub_smul, Finset.sum_sub_distrib, mul_ite, ite_smul]
    rw [h2, h3, hL] at h1
    exact h1
  have hbasis (i j : Fin d) :
      L (vecMulVec (vecKronecker (Pi.single i 1) (Pi.single j 1))
        (star (vecKronecker (Pi.single i 1) (Pi.single j 1)))) =
        star (pairVec (A i) (B j)) ⬝ᵥ ρ *ᵥ pairVec (A i) (B j) := by
    have h1 := quadForm_vecKronecker_blockVec (Pi.single i 1) (Pi.single j 1) ρ A B
    have h2 : ∑ x, star ((Pi.single i 1 : Fin d → ℂ) x) • A x = A i := by
      simp [Pi.single_apply, apply_ite star, ite_smul]
    have h3 : ∑ y, (Pi.single j 1 : Fin d → ℂ) y • B y = B j := by
      simp [Pi.single_apply, ite_smul]
    rw [h2, h3, hL] at h1
    exact h1
  let τ (i j : Fin d) : ℝ := (((A i)ᴴ * A i) * ((B j)ᴴ * B j)).trace.re
  let e (i j : Fin d) : ℝ := (detPolar ((A i)ᴴ * A i) ((A j)ᴴ * A j)).re +
    (detPolar ((B i)ᴴ * B i) ((B j)ᴴ * B j)).re
  have hτ : ((∑ i, (A i)ᴴ * A i) * (∑ i, (B i)ᴴ * B i)).trace.re = ∑ i, ∑ j, τ i j := by
    simp only [Matrix.sum_mul, Matrix.mul_sum, trace_sum, Complex.re_sum]
    exact Finset.sum_comm
  have he : (∑ i, (A i)ᴴ * A i).det.re + (∑ i, (B i)ᴴ * B i).det.re = ∑ i, ∑ j, e i j := by
    simp only [← detPolar_self, detPolar_sum, Complex.re_sum, e, Finset.sum_add_distrib]
  rw [hτ, he, ← sum_pair_bound htd, hL, one_sub_omegaProj_eq_sum (by omega), map_sum,
    Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp' : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  have h1 := pair_bound h ht0 ht2 hc (A p.1) (A p.2) (B p.1) (B p.2) (hAB _ _ hp')
  have c1 : (1 / (8 * d) : ℝ) = t / 8 := by rw [ht]; field_simp
  have c2 : ((d - 1) / d : ℝ) = 1 - t := by rw [ht]; field_simp
  rw [map_add, map_smul, map_smul, map_sum, c1, c2, hbasis]
  simp only [hphase, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [τ, e, detPolar_self]
  rw [← Finset.mul_sum] at h1
  linarith

/-! ### Change of basis -/

/-- The complement of the maximally entangled projection commutes with `U ⊗ Ū`. -/
private theorem one_sub_omegaProj_conj {U : Matrix (Fin d) (Fin d) ℂ} (hU : U * Uᴴ = 1) :
    (U ⊗ₖ U.map star) * (1 - omegaProj d) * (U ⊗ₖ U.map star)ᴴ = 1 - omegaProj d := by
  have hU' : U.map star * (U.map star)ᴴ = 1 := by
    have h := congrArg (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X.map star) hU
    ext i j
    have h' := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul',
      star_star, Matrix.one_apply, apply_ite star, star_one, star_zero] at h' ⊢
    exact h'
  have h1 : (U ⊗ₖ U.map star) * (U ⊗ₖ U.map star)ᴴ = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hU', one_kronecker_one]
  have hv : (U ⊗ₖ U.map star) *ᵥ omegaVec d = omegaVec d := by
    funext p
    have h := congrFun (congrFun hU p.1) p.2
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.map_apply,
      omegaVec, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, h]
    split_ifs <;> simp
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1, omegaProj, mul_vecMulVec, hv,
    vecMulVec_mul, ← star_mulVec, hv]

/-- The blocks of a vector in the basis given by the columns of `U`. -/
private def rotate {γ : Type*} (U : Matrix (Fin d) (Fin d) ℂ) (A : Fin d → Matrix γ (Fin 2) ℂ)
    (p : Fin d) : Matrix γ (Fin 2) ℂ :=
  ∑ x, star (U x p) • A x

private theorem gram_rotate {γ : Type*} [Fintype γ] (U : Matrix (Fin d) (Fin d) ℂ)
    (A : Fin d → Matrix γ (Fin 2) ℂ) (p q : Fin d) :
    (rotate U A p)ᴴ * rotate U A q =
      ∑ x, ∑ y, (U x p * star (U y q)) • ((A x)ᴴ * A y) := by
  simp only [rotate, conjTranspose_sum, conjTranspose_smul, star_star, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [mul_comm]

private theorem sum_gram_rotate {γ : Type*} [Fintype γ] {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U * Uᴴ = 1) (A : Fin d → Matrix γ (Fin 2) ℂ) :
    ∑ p, (rotate U A p)ᴴ * rotate U A p = ∑ x, (A x)ᴴ * A x := by
  simp only [gram_rotate]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  have h (y : Fin d) : ∑ p, (U x p * star (U y p)) • ((A x)ᴴ * A y) =
      if x = y then (A x)ᴴ * A y else 0 := by
    have h' := congrFun (congrFun hU x) y
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h'
    rw [← Finset.sum_smul, h', ite_smul, one_smul, zero_smul]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem quadForm_rotate {U : Matrix (Fin d) (Fin d) ℂ} (hU : U * Uᴴ = 1)
    (ρ : Matrix (α × β) (α × β) ℂ) (A : Fin d → Matrix α (Fin 2) ℂ)
    (B : Fin d → Matrix β (Fin 2) ℂ) :
    star (blockVec (rotate U A) (rotate U B)) ⬝ᵥ
        bipartiteTensor (1 - omegaProj d) ρ *ᵥ blockVec (rotate U A) (rotate U B) =
      star (blockVec A B) ⬝ᵥ bipartiteTensor (1 - omegaProj d) ρ *ᵥ blockVec A B := by
  have hX : pairMatrix (blockVec (rotate U A) (rotate U B)) =
      (U ⊗ₖ U.map star)ᴴ * pairMatrix (blockVec A B) := by
    ext p s
    trans ∑ k, ∑ x, ∑ y, (star (U x p.1) * A x s.1 k) * (U y p.2 * star (B y s.2 k))
    · simp only [pairMatrix, blockVec, rotate, Matrix.mul_apply, conjTranspose_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul', star_star,
        ← Finset.sum_mul_sum]
    · simp only [Matrix.mul_apply, pairMatrix, blockVec, Fintype.sum_prod_type,
        conjTranspose_apply, kroneckerMap_apply, Matrix.map_apply, star_mul', star_star,
        Finset.mul_sum]
      symm
      rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun y _ ↦ by ring
  rw [quadForm_bipartiteTensor, quadForm_bipartiteTensor, hX, conjTranspose_mul,
    conjTranspose_conjTranspose]
  conv_rhs => rw [← one_sub_omegaProj_conj hU]
  simp only [Matrix.mul_assoc]

/-- An orthonormal basis in which the off-diagonal Gram matrices of two families of blocks have
opposite traces: an eigenbasis of the sum of the two marginals. -/
private theorem exists_rotate_trace_eq_zero (A : Fin d → Matrix α (Fin 2) ℂ)
    (B : Fin d → Matrix β (Fin 2) ℂ) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ, U * Uᴴ = 1 ∧ ∀ i j, i ≠ j →
      ((rotate U A i)ᴴ * rotate U A j).trace + ((rotate U B i)ᴴ * rotate U B j).trace = 0 := by
  let K : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun y x ↦ ((A x)ᴴ * A y).trace + ((B x)ᴴ * B y).trace
  have hK : K.IsHermitian := by
    ext y x
    simp only [K, conjTranspose_apply, of_apply, star_add, ← trace_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose]
  refine ⟨hK.eigenvectorUnitary.val,
    Unitary.mul_star_self_of_mem hK.eigenvectorUnitary.property, ?_⟩
  intro i j hij
  set U : Matrix (Fin d) (Fin d) ℂ := hK.eigenvectorUnitary.val with hU
  have hdiag : (Uᴴ * K * U) j i = 0 := by
    have h := hK.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    change Uᴴ * K * U = _ at h
    rw [h, diagonal_apply_ne _ hij.symm]
  rw [← hdiag]
  simp only [gram_rotate, trace_sum, trace_smul, smul_eq_mul, ← Finset.sum_add_distrib,
    Matrix.mul_apply, conjTranspose_apply, K, of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- **One more copy.** A bound for `ρ` on vectors of Schmidt rank at most two gives a bound for
`(1 - Ω) ⊗ ρ` with the constant multiplied by `1 - 1 / d`. -/
theorem RankTwoBound.tensor (hd : 2 ≤ d) {c : ℝ} {ρ : Matrix (α × β) (α × β) ℂ}
    (h : RankTwoBound (1 / d) c ρ) (hc : 0 ≤ c) :
    RankTwoBound (1 / d) (c * (1 - 1 / d)) (bipartiteTensor (1 - omegaProj d) ρ) := by
  intro M N
  let A (x : Fin d) : Matrix α (Fin 2) ℂ := Matrix.of fun a k ↦ M (x, a) k
  let B (y : Fin d) : Matrix β (Fin 2) ℂ := Matrix.of fun b k ↦ N (y, b) k
  have hM : Mᴴ * M = ∑ x, (A x)ᴴ * A x := by
    ext k l
    simp [A, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have hN : Nᴴ * N = ∑ y, (B y)ᴴ * B y := by
    ext k l
    simp [B, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have hv : pairVec M N = blockVec A B := rfl
  obtain ⟨U, hU, hzero⟩ := exists_rotate_trace_eq_zero A B
  have h1 := step_of_trace_eq_zero hd h hc (rotate U A) (rotate U B) hzero
  rw [sum_gram_rotate hU, sum_gram_rotate hU, quadForm_rotate hU, ← hM, ← hN] at h1
  rw [hv, mul_assoc]
  exact h1

/-! ### Tensor powers -/

/-- The squared norm of the vector with coefficient matrix `M Nᴴ`. -/
theorem star_pairVec_dotProduct_self (M : Matrix α (Fin 2) ℂ) (N : Matrix β (Fin 2) ℂ) :
    star (pairVec M N) ⬝ᵥ pairVec M N = ((Mᴴ * M) * (Nᴴ * N)).trace := by
  have h := star_dotProduct_eq_trace_conjTranspose_mul (pairVec M N) (pairVec M N)
  have h' : schmidtCoeffMatrix (pairVec M N) = M * Nᴴ := rfl
  rw [h, h', conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    Matrix.trace_mul_comm N]
  simp only [Matrix.mul_assoc]

/-- The bound for `n` copies of `1 - Ω`. -/
theorem rankTwoBound_bipartiteCopies (hd : 2 ≤ d) (n : ℕ) :
    RankTwoBound (1 / d) ((1 - 1 / d : ℝ) ^ n) (bipartiteCopies n (1 - omegaProj d)) := by
  have ht0 : (0 : ℝ) ≤ 1 / d := by positivity
  have ht1 : (0 : ℝ) ≤ 1 - 1 / d := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast (by omega : 0 < d))]
    exact_mod_cast (by omega : 1 ≤ d)
  induction n with
  | zero =>
    intro M N
    have h : bipartiteCopies 0 (1 - omegaProj d) = 1 := by
      ext p q
      rw [Subsingleton.elim p q]
      simp [bipartiteCopies]
    have hx := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self M).det_nonneg).1
    have hy := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self N).det_nonneg).1
    rw [h, one_mulVec, star_pairVec_dotProduct_self, pow_zero, one_mul]
    linarith [mul_nonneg ht0 (add_nonneg hx hy)]
  | succ n ih =>
    intro M N
    have hgram (X : Matrix (Fin (n + 1) → Fin d) (Fin 2) ℂ) :
        (X.submatrix (Fin.consEquiv fun _ ↦ Fin d) id)ᴴ *
          X.submatrix (Fin.consEquiv fun _ ↦ Fin d) id = Xᴴ * X := by
      ext k l
      exact (Fin.consEquiv (n := n) fun _ ↦ Fin d).sum_comp fun x ↦ star (X x k) * X x l
    have h1 := ih.tensor hd (pow_nonneg ht1 n) (M.submatrix (Fin.consEquiv fun _ ↦ Fin d) id)
      (N.submatrix (Fin.consEquiv fun _ ↦ Fin d) id)
    rw [hgram, hgram, ← pow_succ] at h1
    rw [quadForm_bipartiteCopies_succ]
    exact h1

/-- **Lower bound.** For `d ≥ 2` and `ψ` of Schmidt rank at most two,
`⟨ψ|(1 - Ω)^{⊗ (n + 1)}|ψ⟩ ≥ (1 - 2/d) (1 - 1/d)^n ⟨ψ|ψ⟩`. -/
theorem margin_mul_le_quadForm_bipartiteCopies (hd : 2 ≤ d) (n : ℕ)
    {ψ : (Fin (n + 1) → Fin d) × (Fin (n + 1) → Fin d) → ℂ} (hψ : HasSchmidtRankLE 2 ψ) :
    (1 - 2 / d : ℝ) * (1 - 1 / d) ^ n * (star ψ ⬝ᵥ ψ).re ≤
      (star ψ ⬝ᵥ bipartiteCopies (n + 1) (1 - omegaProj d) *ᵥ ψ).re := by
  have ht0 : (0 : ℝ) ≤ 1 / d := by positivity
  have ht1 : (0 : ℝ) < 1 - 1 / d := by
    rw [sub_pos, div_lt_one (by exact_mod_cast (by omega : 0 < d))]
    exact_mod_cast (by omega : 1 < d)
  obtain ⟨M, N, hMN⟩ := exists_mul_eq_of_rank_le (schmidtCoeffMatrix ψ) hψ
  have hv : pairVec M Nᴴ = ψ := by
    funext p
    change (M * Nᴴᴴ) p.1 p.2 = ψ p
    rw [conjTranspose_conjTranspose, hMN]
    rfl
  have h1 := (rankTwoBound_bipartiteCopies hd (n + 1)).sqrt ht0 (pow_nonneg ht1.le _) M Nᴴ
  have h2 := two_mul_sqrt_det_mul_det_le_trace_mul (posSemidef_conjTranspose_mul_self M)
    (posSemidef_conjTranspose_mul_self Nᴴ)
  rw [hv] at h1
  rw [← star_pairVec_dotProduct_self, hv] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 ht0)
    (pow_nonneg ht1.le (n + 1))
  refine le_of_mul_le_mul_left ?_ ht1
  calc (1 - 1 / d : ℝ) * ((1 - 2 / d) * (1 - 1 / d) ^ n * (star ψ ⬝ᵥ ψ).re)
      = (1 - 1 / d) ^ (n + 1) * ((1 - 1 / d) * (star ψ ⬝ᵥ ψ).re - 1 / d * (star ψ ⬝ᵥ ψ).re) := by
        ring
    _ ≤ _ := by linarith

/-- **The least expectation of `(1 - Ω)^{⊗ (n + 1)}` on unit vectors of Schmidt rank at most two**
is `(1 - 2/d) (1 - 1/d)^n`, for every `d ≥ 2` and `n ≥ 0`. This is the conjectured
value of `m_{n+1}(d)` in arXiv:2612.02372, Supplemental Material, where `d ≥ 3`. -/
theorem isLeast_quadForm_bipartiteCopies (hd : 2 ≤ d) (n : ℕ) :
    IsLeast {q : ℝ | ∃ ψ : (Fin (n + 1) → Fin d) × (Fin (n + 1) → Fin d) → ℂ,
        HasSchmidtRankLE 2 ψ ∧ star ψ ⬝ᵥ ψ = 1 ∧
          q = (star ψ ⬝ᵥ bipartiteCopies (n + 1) (1 - omegaProj d) *ᵥ ψ).re}
      ((1 - 2 / d) * (1 - 1 / d) ^ n) := by
  constructor
  · -- two labels which differ in the first copy only
    let w (k : Fin 2) : Fin (n + 1) → Fin d :=
      Fin.cons (Fin.castLE hd k) fun _ ↦ Fin.castLE hd 0
    have hw (k l : Fin 2) : w k = w l ↔ k = l := by
      simp [w, Fin.cons_inj]
    let ψ : (Fin (n + 1) → Fin d) × (Fin (n + 1) → Fin d) → ℂ :=
      ∑ k, ((√2)⁻¹ : ℂ) • Pi.single (w k, w k) 1
    have hquad (X : Matrix ((Fin (n + 1) → Fin d) × (Fin (n + 1) → Fin d))
        ((Fin (n + 1) → Fin d) × (Fin (n + 1) → Fin d)) ℂ) :
        star ψ ⬝ᵥ X *ᵥ ψ = 1 / 2 * ∑ k, ∑ l, X (w k, w k) (w l, w l) := by
      have h2 : ((√2)⁻¹ : ℂ) * ((√2)⁻¹ : ℂ) = 1 / 2 := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      have h3 : star ψ = ∑ k, ((√2)⁻¹ : ℂ) • Pi.single (w k, w k) 1 := by
        simp only [ψ, star_sum, star_smul, ← Pi.single_star, star_one, Complex.star_def, map_inv₀,
          Complex.conj_ofReal]
      rw [h3, ← h2, Finset.mul_sum]
      simp only [ψ, sum_dotProduct, mulVec_sum, dotProduct_sum, mulVec_smul, smul_dotProduct,
        dotProduct_smul, mulVec_single_one, single_one_dotProduct, smul_eq_mul, Finset.mul_sum,
        Matrix.col_apply, mul_assoc]
      exact Finset.sum_comm
    refine ⟨ψ, ?_, ?_, ?_⟩
    · have h : schmidtCoeffMatrix ψ =
          (Matrix.of fun (x : Fin (n + 1) → Fin d) (k : Fin 2) ↦
              if x = w k then ((√2)⁻¹ : ℂ) else 0) *
            Matrix.of fun (k : Fin 2) (y : Fin (n + 1) → Fin d) ↦
              if y = w k then (1 : ℂ) else 0 := by
        ext x y
        simp only [schmidtCoeffMatrix_apply, ψ, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
          Matrix.mul_apply, of_apply, smul_eq_mul, Prod.mk.injEq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h1 : x = w k <;> by_cases h2 : y = w k <;> simp [h1, h2]
      change (schmidtCoeffMatrix ψ).rank ≤ 2
      rw [h]
      exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))
    · have h := hquad 1
      rw [one_mulVec] at h
      rw [h]
      simp [Matrix.one_apply, hw]
    · have hentry (k l : Fin 2) : bipartiteCopies (n + 1) (1 - omegaProj d) (w k, w k) (w l, w l) =
          ((if k = l then 1 else 0) - (d : ℂ)⁻¹) * (1 - (d : ℂ)⁻¹) ^ n := by
        rw [bipartiteCopies_apply, Fin.prod_univ_succ]
        simp [w, Matrix.sub_apply, omegaProj_apply_ite, Matrix.one_apply]
      have h : (1 / 2 : ℂ) * ∑ k : Fin 2, ∑ l : Fin 2,
          ((if k = l then 1 else 0) - (d : ℂ)⁻¹) * (1 - (d : ℂ)⁻¹) ^ n =
            (((1 - 2 / d) * (1 - 1 / d) ^ n : ℝ) : ℂ) := by
        simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
        push_cast
        ring
      rw [hquad]
      simp only [hentry]
      rw [h, Complex.ofReal_re]
  · rintro q ⟨ψ, hψ, hn, rfl⟩
    have h := margin_mul_le_quadForm_bipartiteCopies hd n hψ
    rwa [hn, Complex.one_re, mul_one] at h

end Blocks

end QuantumInfo
