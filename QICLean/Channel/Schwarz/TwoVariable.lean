/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Schwarz.TwoPositive
public import Mathlib.Data.Matrix.Block

/-!
# Two-variable operator Schwarz inequality

This file proves the two-variable operator Schwarz inequality for 2-positive
linear maps between matrix algebras of independent finite dimensions (Wolf,
Theorem 5.3).

## Main results

* `schwarz_two_variable`: The two-variable operator Schwarz inequality: for a
  2-positive map `E` and all matrices `A, B`, for all vectors `v, w` with
  `E(B†B) w = E(B†A) v`, we have `v† E(A†A) v ≥ v† E(A†B) w`.  This is the
  pseudoinverse-free formulation of Wolf's Eq. (5.4).

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5,
  Theorems 5.3][Wolf2012QChannels]
* Local source: `Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`,
  lines 180--190.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Finset Complex

namespace SchwarzTwoVariable

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

local notation "MatIn" => Matrix m m ℂ
local notation "MatOut" => Matrix n n ℂ

omit [DecidableEq m] in
/-- The block matrix `C†C` for `C = [A B]` (horizontal concatenation) is PSD. -/
lemma blockMatrix_CtC_posSemidef (A B : MatIn) :
    (Matrix.fromBlocks (Aᴴ * A) (Aᴴ * B) (Bᴴ * A) (Bᴴ * B) :
      Matrix (m ⊕ m) (m ⊕ m) ℂ).PosSemidef := by
  let C : Matrix m (m ⊕ m) ℂ := fun i j =>
    match j with
    | Sum.inl a => A i a
    | Sum.inr b => B i b
  have hC_sq : Cᴴ * C = Matrix.fromBlocks (Aᴴ * A) (Aᴴ * B) (Bᴴ * A) (Bᴴ * B) := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j)
    · change (∑ k, star (A k i) * A k j) = ∑ k, star (A k i) * A k j
      rfl
    · change (∑ k, star (A k i) * B k j) = ∑ k, star (A k i) * B k j
      rfl
    · change (∑ k, star (B k i) * A k j) = ∑ k, star (B k i) * A k j
      rfl
    · change (∑ k, star (B k i) * B k j) = ∑ k, star (B k i) * B k j
      rfl
  rw [← hC_sq]
  exact Matrix.posSemidef_conjTranspose_mul_self C

/-! ### 2-positivity ampliation of the block matrix -/

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- The 2-positivity ampliation applied to the block matrix `C†C` yields a PSD
`2×2` block matrix of the form `[[E(A†A), E(A†B)], [E(B†A), E(B†B)]]`. -/
lemma ampliated_block_matrix_posSemidef
    (E : MatIn →ₗ[ℂ] MatOut) (h2pos : Is2PositiveMap E) (A B : MatIn) :
    (Matrix.fromBlocks (E (Aᴴ * A)) (E (Aᴴ * B)) (E (Bᴴ * A)) (E (Bᴴ * B)) :
      Matrix (n ⊕ n) (n ⊕ n) ℂ).PosSemidef := by
  let P : Matrix (m ⊕ m) (m ⊕ m) ℂ :=
    Matrix.fromBlocks (Aᴴ * A) (Aᴴ * B) (Bᴴ * A) (Bᴴ * B)
  have hP : P.PosSemidef := blockMatrix_CtC_posSemidef A B
  let eIn : m × Fin 2 ≃ m ⊕ m := finTwoSumEquiv m
  let P' : Matrix (m × Fin 2) (m × Fin 2) ℂ := Matrix.reindex eIn.symm eIn.symm P
  have hP' : P'.PosSemidef := by
    simpa [P', Matrix.reindex_apply] using hP.submatrix eIn
  have hY' := h2pos P' hP'
  set Y : Matrix (n × Fin 2) (n × Fin 2) ℂ :=
    Matrix.of fun (ip : n × Fin 2) (jq : n × Fin 2) =>
      (E (Matrix.of fun i j => P' (i, ip.2) (j, jq.2))) ip.1 jq.1
    with hY_def
  have hY_psd : Y.PosSemidef := hY'
  let eOut : n × Fin 2 ≃ n ⊕ n := finTwoSumEquiv n
  let Q : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.reindex eOut eOut Y
  have hQ_psd : Q.PosSemidef := by
    have hsub := hY_psd.submatrix eOut.symm
    simpa [Q, Matrix.reindex_apply, Matrix.submatrix_apply] using hsub
  have hP'Block (p q : Fin 2) :
      Matrix.of (fun i j => P' (i, p) (j, q)) =
        match p, q with
        | 0, 0 => Aᴴ * A
        | 0, 1 => Aᴴ * B
        | 1, 0 => Bᴴ * A
        | 1, 1 => Bᴴ * B := by
    fin_cases p <;> fin_cases q <;>
      ext i j <;> simp [P', Matrix.reindex_apply, P, eIn, finTwoSumEquiv, finTwoEquiv]
  have hQ_eq : Q =
      Matrix.fromBlocks (E (Aᴴ * A)) (E (Aᴴ * B)) (E (Bᴴ * A)) (E (Bᴴ * B)) := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j) <;>
      simp [Q, Y, hP'Block, eOut, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.of_apply]
  rw [hQ_eq] at hQ_psd
  exact hQ_psd

omit [DecidableEq n] in
/-- The quadratic form of a `fromBlocks` matrix on a `Sum`-type vector.

For M = [[A, B], [C, D]] and x = (v, w), we have
x† M x = v†A v + v†B w + w†C v + w†D w. -/
private lemma fromBlocks_quadratic_form {A B C D : MatOut} (v w : n → ℂ) :
    star (Sum.elim v w) ⬝ᵥ ((Matrix.fromBlocks A B C D).mulVec (Sum.elim v w)) =
    star v ⬝ᵥ (A.mulVec v) + star v ⬝ᵥ (B.mulVec w) +
    star w ⬝ᵥ (C.mulVec v) + star w ⬝ᵥ (D.mulVec w) := by
  calc
    star (Sum.elim v w) ⬝ᵥ ((Matrix.fromBlocks A B C D).mulVec (Sum.elim v w))
        = star (Sum.elim v w) ⬝ᵥ
          (Sum.elim (A.mulVec v + B.mulVec w) (C.mulVec v + D.mulVec w)) := by
      rw [fromBlocks_mulVec (A := A) (B := B) (C := C) (D := D) (x := Sum.elim v w)]
      simp
    _ = star v ⬝ᵥ (A.mulVec v + B.mulVec w) + star w ⬝ᵥ (C.mulVec v + D.mulVec w) := by
      have h_star_elim : star (Sum.elim v w) = Sum.elim (star v) (star w) := by
        ext x; cases x <;> simp
      rw [h_star_elim, sumElim_dotProduct_sumElim]
    _ = (star v ⬝ᵥ (A.mulVec v) + star v ⬝ᵥ (B.mulVec w)) +
        (star w ⬝ᵥ (C.mulVec v) + star w ⬝ᵥ (D.mulVec w)) := by
      simp [dotProduct_add]
    _ = star v ⬝ᵥ (A.mulVec v) + star v ⬝ᵥ (B.mulVec w) +
        star w ⬝ᵥ (C.mulVec v) + star w ⬝ᵥ (D.mulVec w) := by ring

/-! ### Schur complement lemmas (singular-block case) -/

omit [DecidableEq n] in
/-- If the `2×2` block matrix `[[A, C], [C†, B]]` is PSD, then `ker(B) ≤ ker(C)`.

This is the kernel-absorption clause of Wolf's Theorem 5.2 (block matrices
and Schur complements): the kernel of the bottom-right block is contained in
the kernel of the off-diagonal block. It is the Schur-complement fact
underlying the range-inclusion and well-definedness steps of the two-variable
Schwarz inequality. -/
lemma ker_inclusion_of_fromBlocks_posSemidef {A C B : MatOut}
    (h : (Matrix.fromBlocks A C Cᴴ B : Matrix (n ⊕ n) (n ⊕ n) ℂ).PosSemidef)
    (y : n → ℂ) (hy : B.mulVec y = 0) : C.mulVec y = 0 := by
  have hM := (h.dotProduct_mulVec_zero_iff (x := Sum.elim 0 y)).mp (by
    rw [fromBlocks_quadratic_form]
    simp [hy])
  ext i
  simpa [fromBlocks_mulVec] using congrFun hM (Sum.inl i)

omit [DecidableEq n] in
/-- Schur-complement quadratic-form inequality for a PSD block matrix.

Given a PSD block matrix `[[Amat, Cmat], [CstarMat, Bmat]]` and vectors `v, w`
satisfying `Bmat * w = CstarMat * v`, the quadratic form yields
`v† Amat v ≥ v† Cmat w`.  When the block matrix is Hermitian (as it is when PSD),
`CstarMat = Cmat†` and this specializes to Wolf's Schur complement
characterization (Theorem 5.2). -/
lemma schwarz_inequality_of_fromBlocks_posSemidef {Amat Cmat CstarMat Bmat : MatOut}
    (h : (Matrix.fromBlocks Amat Cmat CstarMat Bmat :
      Matrix (n ⊕ n) (n ⊕ n) ℂ).PosSemidef)
    (v w : n → ℂ) (hwB : Bmat.mulVec w = CstarMat.mulVec v) :
    star v ⬝ᵥ (Amat.mulVec v) ≥ star v ⬝ᵥ (Cmat.mulVec w) := by
  let x : (n ⊕ n) → ℂ := Sum.elim v (-w)
  have hx_nonneg := h.dotProduct_mulVec_nonneg x
  dsimp [x] at hx_nonneg
  rw [fromBlocks_mulVec (A := Amat) (B := Cmat)
    (C := CstarMat) (D := Bmat) (x := Sum.elim v (-w))] at hx_nonneg
  -- Now: 0 ≤ star (Sum.elim v (-w)) ⬝ᵥ
  --   Sum.elim (Amat.mulVec v + Cmat.mulVec (-w)) (CstarMat.mulVec v + Bmat.mulVec (-w))
  have h_star_elim : star (Sum.elim v (-w)) = Sum.elim (star v) (star (-w)) := by
    ext i; cases i <;> simp
  rw [h_star_elim] at hx_nonneg
  -- 0 ≤ Sum.elim (star v) (-star w) ⬝ᵥ
  --   Sum.elim (Amat.mulVec v - Cmat.mulVec w) (CstarMat.mulVec v - Bmat.mulVec w)
  rw [sumElim_dotProduct_sumElim] at hx_nonneg
  -- 0 ≤ (star v ⬝ᵥ (Amat.mulVec v - Cmat.mulVec w))
  --   + (-star w ⬝ᵥ (CstarMat.mulVec v - Bmat.mulVec w))
  have hx_nonneg' :
      0 ≤ star v ⬝ᵥ (Amat.mulVec v) + -(star v ⬝ᵥ (Cmat.mulVec w)) +
        (-(star w ⬝ᵥ (CstarMat.mulVec v)) + star w ⬝ᵥ (Bmat.mulVec w)) := by
    simpa [Matrix.mulVec_neg, dotProduct_neg, dotProduct_add] using hx_nonneg
  -- 0 ≤ star v ⬝ᵥ Amat.mulVec v - star v ⬝ᵥ Cmat.mulVec w
  --   - star w ⬝ᵥ CstarMat.mulVec v + star w ⬝ᵥ Bmat.mulVec w
  rw [hwB] at hx_nonneg'
  -- 0 ≤ star v ⬝ᵥ Amat.mulVec v - star v ⬝ᵥ Cmat.mulVec w
  --   - star w ⬝ᵥ CstarMat.mulVec v + star w ⬝ᵥ CstarMat.mulVec v
  ring_nf at hx_nonneg'
  simpa using hx_nonneg'

/-! ### Main theorem -/

omit [DecidableEq m] [DecidableEq n] in
/-- **Two-variable operator Schwarz inequality** (Wolf, Theorem 5.3).

For a 2-positive linear map `E : M_m(ℂ) → M_n(ℂ)`, matrices `A, B ∈ M_m(ℂ)`,
and vectors `v, w ∈ ℂⁿ` with `E(B†B) w = E(B†A) v`, we have
`v† E(A†A) v ≥ v† E(A†B) w`.

This is the pseudoinverse-free formulation of Wolf's Eq. (5.4):
`E(A†B) E(B†B)⁻¹ E(B†A) ≤ E(A†A)` where the inverse is taken on the range. -/
theorem schwarz_two_variable (E : MatIn →ₗ[ℂ] MatOut) (h2pos : Is2PositiveMap E)
    (A B : MatIn) (v w : n → ℂ)
    (hw : (E (Bᴴ * B)).mulVec w = (E (Bᴴ * A)).mulVec v) :
    star v ⬝ᵥ ((E (Aᴴ * A)).mulVec v) ≥ star v ⬝ᵥ ((E (Aᴴ * B)).mulVec w) := by
  have h_block_psd := ampliated_block_matrix_posSemidef E h2pos A B
  exact schwarz_inequality_of_fromBlocks_posSemidef h_block_psd v w hw

end SchwarzTwoVariable
