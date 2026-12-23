/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Sharp Frobenius bounds for the Sylvester equation

In two unitary eigenbases the Sylvester operator acts entrywise by the
cross differences of the eigenvalues. The least absolute difference is
therefore its exact minimum gain in Frobenius norm. When the difference
is positive, entrywise division gives the unique solution. Unlike the
operator-norm estimate with constant one, this argument does not require
ordered spectra.

See Bhatia and Rosenthal, *How and Why to Solve the Operator Equation AX − XB = Y*,
§10, DOI: 10.1112/S0024609396001828.

## Main results

* `Matrix.frobenius_norm_unitary_sandwich`: invariance under two unitary basis changes.
* `Matrix.isLeast_frobenius_norm_diagonal_sylvester`: a closest pair attains the diagonal bound.
* `Matrix.isLeast_frobenius_norm_sylvester_of_diagonalizations`: transport through two bases.
* `Matrix.isLeast_frobenius_norm_sylvester_of_isHermitian`: specialization to Hermitian matrices.
* `Matrix.existsUnique_sylvester_of_diagonalizations`: exact solvability for disjoint spectra.
* `Matrix.isLeast_frobenius_sylvester_solution_constant`: sharpness of the reciprocal-gap bound.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius BigOperators

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
private theorem frobenius_norm_sq_sum (X : Matrix m n ℂ) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (by positivity : 0 ≤ ∑ i : m, ∑ j : n, ‖X i j‖ ^ (2 : ℕ))

omit [DecidableEq m] [DecidableEq n] in
private theorem frobenius_norm_sq_trace (X : Matrix m n ℂ) :
    ‖X‖ ^ 2 = (trace (Xᴴ * X)).re := by
  rw [frobenius_norm_sq_sum, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, conjTranspose_apply,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
    Complex.sq_norm, Complex.normSq_apply]

/-- Left and right unitary changes of basis preserve the rectangular Frobenius norm. -/
theorem frobenius_norm_unitary_sandwich (U : unitary (Matrix m m ℂ))
    (V : unitary (Matrix n n ℂ)) (X : Matrix m n ℂ) :
    ‖(U : Matrix m m ℂ) * X * (V : Matrix n n ℂ)‖ = ‖X‖ := by
  have hU : (U : Matrix m m ℂ)ᴴ * U = 1 := Unitary.coe_star_mul_self U
  have hV : (V : Matrix n n ℂ) * (V : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self V
  have hs : ‖(U : Matrix m m ℂ) * X * (V : Matrix n n ℂ)‖ ^ 2 = ‖X‖ ^ 2 := by
    simp only [frobenius_norm_sq_trace, conjTranspose_mul]
    rw [show (V : Matrix n n ℂ)ᴴ * (Xᴴ * (U : Matrix m m ℂ)ᴴ) *
        ((U : Matrix m m ℂ) * X * (V : Matrix n n ℂ)) =
          (V : Matrix n n ℂ)ᴴ * (Xᴴ * X) * (V : Matrix n n ℂ) by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((U : Matrix m m ℂ)ᴴ), hU, Matrix.one_mul]]
    rw [trace_mul_cycle, hV, Matrix.one_mul]
  nlinarith [norm_nonneg ((U : Matrix m m ℂ) * X * (V : Matrix n n ℂ)), norm_nonneg X]

private theorem diagonal_sylvester_apply (a : m → ℂ) (b : n → ℂ)
    (X : Matrix m n ℂ) (i : m) (j : n) :
    (diagonal a * X - X * diagonal b) i j = (a i - b j) * X i j := by
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

/-- A common lower bound for all cross differences bounds the Frobenius gain below. -/
theorem mul_frobenius_norm_le_diagonal_sylvester (a : m → ℂ) (b : n → ℂ)
    (X : Matrix m n ℂ) {d : ℝ} (hd : 0 ≤ d) (h : ∀ i j, d ≤ ‖a i - b j‖) :
    d * ‖X‖ ≤ ‖diagonal a * X - X * diagonal b‖ := by
  have hs : (d * ‖X‖) ^ 2 ≤ ‖diagonal a * X - X * diagonal b‖ ^ 2 := by
    rw [mul_pow, frobenius_norm_sq_sum, frobenius_norm_sq_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [diagonal_sylvester_apply, norm_mul, mul_pow]
    gcongr
    exact h i j
  exact le_of_sq_le_sq hs (norm_nonneg _)

private theorem frobenius_norm_single (i : m) (j : n) (c : ℂ) :
    ‖(single i j c : Matrix m n ℂ)‖ = ‖c‖ := by
  have hs : ‖(single i j c : Matrix m n ℂ)‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [frobenius_norm_sq_sum]
    simp [single_apply, apply_ite, ite_and]
  nlinarith [norm_nonneg (single i j c : Matrix m n ℂ), norm_nonneg c]

/-- The diagonal Sylvester map multiplies a matrix unit by its cross difference. -/
theorem diagonal_sylvester_single (a : m → ℂ) (b : n → ℂ) (i : m) (j : n) (c : ℂ) :
    diagonal a * single i j c - single i j c * diagonal b =
      single i j ((a i - b j) * c) := by
  ext r s
  rw [diagonal_sylvester_apply]
  by_cases hr : r = i <;> by_cases hs : s = j <;> simp_all [eq_comm]

/-- A closest pair of diagonal entries yields a unit matrix attaining the lower bound. -/
theorem isLeast_frobenius_norm_diagonal_sylvester (a : m → ℂ) (b : n → ℂ)
    (i : m) (j : n) (h : ∀ r s, ‖a i - b j‖ ≤ ‖a r - b s‖) :
    IsLeast {q : ℝ | ∃ X : Matrix m n ℂ, ‖X‖ = 1 ∧
      q = ‖diagonal a * X - X * diagonal b‖} ‖a i - b j‖ := by
  constructor
  · exact ⟨single i j 1, by simp [frobenius_norm_single],
      by simp [diagonal_sylvester_single, frobenius_norm_single]⟩
  · rintro q ⟨X, hX, rfl⟩
    simpa [hX] using
      mul_frobenius_norm_le_diagonal_sylvester a b X (norm_nonneg _) h

/-- Entrywise division solves the diagonal equation when every cross difference is nonzero. -/
theorem existsUnique_diagonal_sylvester (a : m → ℂ) (b : n → ℂ) (Y : Matrix m n ℂ)
    (h : ∀ i j, a i ≠ b j) :
    ∃! X : Matrix m n ℂ, diagonal a * X - X * diagonal b = Y := by
  let X := of fun i j ↦ Y i j / (a i - b j)
  refine ⟨X, ?_, ?_⟩
  · ext i j
    rw [diagonal_sylvester_apply]
    change (a i - b j) * (Y i j / (a i - b j)) = _
    field_simp [sub_ne_zero.mpr (h i j)]
  · intro Z hZ
    ext i j
    have hz := congrArg (fun M : Matrix m n ℂ ↦ M i j) hZ
    change (diagonal a * Z - Z * diagonal b) i j = Y i j at hz
    rw [diagonal_sylvester_apply] at hz
    change Z i j = Y i j / (a i - b j)
    exact (eq_div_iff (sub_ne_zero.mpr (h i j))).mpr (by rw [mul_comm, hz])

variable (U : unitary (Matrix m m ℂ)) (V : unitary (Matrix n n ℂ))

private theorem sylvester_sandwich (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (X : Matrix m n ℂ) :
    (U : Matrix m m ℂ) * (A * X - X * B) * (V : Matrix n n ℂ) =
      ((U : Matrix m m ℂ) * A * (U : Matrix m m ℂ)ᴴ) *
        ((U : Matrix m m ℂ) * X * (V : Matrix n n ℂ)) -
      ((U : Matrix m m ℂ) * X * (V : Matrix n n ℂ)) *
        ((V : Matrix n n ℂ)ᴴ * B * (V : Matrix n n ℂ)) := by
  have hU : (U : Matrix m m ℂ)ᴴ * U = 1 := Unitary.coe_star_mul_self U
  have hV : (V : Matrix n n ℂ) * (V : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self V
  rw [Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((U : Matrix m m ℂ)ᴴ), hU, Matrix.one_mul,
    ← Matrix.mul_assoc (V : Matrix n n ℂ), hV, Matrix.one_mul]

private theorem sandwich_surjective :
    Function.Surjective (fun X : Matrix m n ℂ ↦
      (U : Matrix m m ℂ) * X * (V : Matrix n n ℂ)) := by
  intro X
  refine ⟨(U : Matrix m m ℂ)ᴴ * X * (V : Matrix n n ℂ)ᴴ, ?_⟩
  have hU : (U : Matrix m m ℂ) * (U : Matrix m m ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hV : (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self V
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix m m ℂ), hU, Matrix.one_mul, hV, Matrix.mul_one]

private theorem sandwich_injective :
    Function.Injective (fun X : Matrix m n ℂ ↦
      (U : Matrix m m ℂ) * X * (V : Matrix n n ℂ)) := by
  intro X Y h
  have hzero : (U : Matrix m m ℂ) * (X - Y) * (V : Matrix n n ℂ) = 0 := by
    simpa only [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero] using h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    rw [← frobenius_norm_unitary_sandwich U V (X - Y), hzero, norm_zero]))

section Diagonalizations

variable {A : Matrix m m ℂ} {B : Matrix n n ℂ} {a : m → ℂ} {b : n → ℂ}
  (hA : (U : Matrix m m ℂ) * A * (U : Matrix m m ℂ)ᴴ = diagonal a)
  (hB : (V : Matrix n n ℂ)ᴴ * B * (V : Matrix n n ℂ) = diagonal b)

include hA hB in
/-- A cross-spectrum separation bound in supplied unitary eigenbases. -/
theorem mul_frobenius_norm_le_sylvester_of_diagonalizations
    (X : Matrix m n ℂ) {d : ℝ} (hd : 0 ≤ d) (h : ∀ i j, d ≤ ‖a i - b j‖) :
    d * ‖X‖ ≤ ‖A * X - X * B‖ := by
  rw [← frobenius_norm_unitary_sandwich U V X,
    ← frobenius_norm_unitary_sandwich U V (A * X - X * B), sylvester_sandwich, hA, hB]
  exact mul_frobenius_norm_le_diagonal_sylvester a b _ hd h

include hA hB in
/-- The Frobenius minimum gain is the closest cross distance in the two unitary eigenbases. -/
theorem isLeast_frobenius_norm_sylvester_of_diagonalizations
    (i : m) (j : n) (h : ∀ r s, ‖a i - b j‖ ≤ ‖a r - b s‖) :
    IsLeast {q : ℝ | ∃ X : Matrix m n ℂ, ‖X‖ = 1 ∧ q = ‖A * X - X * B‖}
      ‖a i - b j‖ := by
  constructor
  · obtain ⟨X, hX⟩ := sandwich_surjective U V (single i j 1)
    refine ⟨X, ?_, ?_⟩
    · rw [← frobenius_norm_unitary_sandwich U V X]
      change (U : Matrix m m ℂ) * X * (V : Matrix n n ℂ) = single i j 1 at hX
      simp [hX, frobenius_norm_single]
    · change (U : Matrix m m ℂ) * X * (V : Matrix n n ℂ) = single i j 1 at hX
      rw [← frobenius_norm_unitary_sandwich U V (A * X - X * B),
        sylvester_sandwich, hA, hB, hX, diagonal_sylvester_single,
        frobenius_norm_single, mul_one]
  · rintro q ⟨X, hX, rfl⟩
    simpa [hX] using
      mul_frobenius_norm_le_sylvester_of_diagonalizations U V hA hB X (norm_nonneg _) h

include hA hB in
/-- The unique solution is obtained by dividing entries in the separated eigenbases. -/
theorem existsUnique_sylvester_of_diagonalizations
    (Y : Matrix m n ℂ) (h : ∀ i j, a i ≠ b j) :
    ∃! X : Matrix m n ℂ, A * X - X * B = Y := by
  obtain ⟨Z, hZ, hu⟩ :=
    existsUnique_diagonal_sylvester a b ((U : Matrix m m ℂ) * Y * (V : Matrix n n ℂ)) h
  obtain ⟨X, hX⟩ := sandwich_surjective U V Z
  change (U : Matrix m m ℂ) * X * (V : Matrix n n ℂ) = Z at hX
  refine ⟨X, sandwich_injective U V ?_, ?_⟩
  · change (U : Matrix m m ℂ) * (A * X - X * B) * (V : Matrix n n ℂ) =
      (U : Matrix m m ℂ) * Y * (V : Matrix n n ℂ)
    rw [sylvester_sandwich, hA, hB, hX, hZ]
  · intro T hT
    apply sandwich_injective U V
    change (U : Matrix m m ℂ) * T * (V : Matrix n n ℂ) =
      (U : Matrix m m ℂ) * X * (V : Matrix n n ℂ)
    rw [hX]
    apply hu
    rw [← hA, ← hB, ← sylvester_sandwich, hT]

end Diagonalizations

/-- Two Hermitian matrices attain the Frobenius spectral separation bound,
even if their spectra interlace or touch. -/
theorem isLeast_frobenius_norm_sylvester_of_isHermitian
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : m) (j : n) (h : ∀ r s, |hA.eigenvalues i - hB.eigenvalues j| ≤
      |hA.eigenvalues r - hB.eigenvalues s|) :
    IsLeast {q : ℝ | ∃ X : Matrix m n ℂ, ‖X‖ = 1 ∧ q = ‖A * X - X * B‖}
      |hA.eigenvalues i - hB.eigenvalues j| := by
  let u := hA.eigenvectorUnitary
  let v := hB.eigenvectorUnitary
  let a : m → ℂ := RCLike.ofReal ∘ hA.eigenvalues
  let b : n → ℂ := RCLike.ofReal ∘ hB.eigenvalues
  have ha : ((star u : unitary (Matrix m m ℂ)) : Matrix m m ℂ) * A *
      (((star u : unitary (Matrix m m ℂ)) : Matrix m m ℂ))ᴴ = diagonal a := by
    simpa only [← star_eq_conjTranspose, Unitary.coe_star, star_star, a] using
      (Unitary.conjStarAlgAut_star_apply (S := ℂ) u A).symm.trans
        hA.conjStarAlgAut_star_eigenvectorUnitary
  have hb : (v : Matrix n n ℂ)ᴴ * B * (v : Matrix n n ℂ) = diagonal b := by
    rw [← star_eq_conjTranspose, ← Unitary.conjStarAlgAut_star_apply (S := ℂ) v B]
    exact hB.conjStarAlgAut_star_eigenvectorUnitary
  have hz : ∀ r s, ‖(hA.eigenvalues r : ℂ) - (hB.eigenvalues s : ℂ)‖ =
      |hA.eigenvalues r - hB.eigenvalues s| := fun r s ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hmin (r : m) (s : n) :
      ‖(hA.eigenvalues i : ℂ) - (hB.eigenvalues j : ℂ)‖ ≤
        ‖(hA.eigenvalues r : ℂ) - (hB.eigenvalues s : ℂ)‖ := by
    rw [hz i j, hz r s]
    exact h r s
  rw [← hz i j]
  exact isLeast_frobenius_norm_sylvester_of_diagonalizations
    (star u) v (a := a) (b := b) ha hb i j hmin

/-- For a positive cross-spectrum separation every datum has a unique
solution, with Frobenius norm bounded by the data norm divided by that separation. -/
theorem existsUnique_frobenius_bounded_sylvester
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} {a : m → ℂ} {b : n → ℂ}
    (hA : (U : Matrix m m ℂ) * A * (U : Matrix m m ℂ)ᴴ = diagonal a)
    (hB : (V : Matrix n n ℂ)ᴴ * B * (V : Matrix n n ℂ) = diagonal b)
    (Y : Matrix m n ℂ) {d : ℝ} (hd : 0 < d) (hg : ∀ i j, d ≤ ‖a i - b j‖) :
    ∃! X : Matrix m n ℂ, A * X - X * B = Y ∧ ‖X‖ ≤ ‖Y‖ / d := by
  have hne (i : m) (j : n) : a i ≠ b j := by
    intro he
    have := hg i j
    rw [he, sub_self, norm_zero] at this
    exact (not_le_of_gt hd) this
  obtain ⟨X, hX, hu⟩ := existsUnique_sylvester_of_diagonalizations U V hA hB Y hne
  refine ⟨X, ⟨hX, (le_div_iff₀ hd).mpr ?_⟩, fun T hT ↦ hu T hT.1⟩
  rw [mul_comm, ← hX]
  exact mul_frobenius_norm_le_sylvester_of_diagonalizations U V hA hB X hd.le hg

/-- The reciprocal of the positive closest cross distance is the least
uniform Frobenius solution constant. -/
theorem isLeast_frobenius_sylvester_solution_constant
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} {a : m → ℂ} {b : n → ℂ}
    (hA : (U : Matrix m m ℂ) * A * (U : Matrix m m ℂ)ᴴ = diagonal a)
    (hB : (V : Matrix n n ℂ)ᴴ * B * (V : Matrix n n ℂ) = diagonal b)
    (i : m) (j : n) (hpos : 0 < ‖a i - b j‖)
    (hmin : ∀ r s, ‖a i - b j‖ ≤ ‖a r - b s‖) :
    IsLeast {C : ℝ | ∀ X : Matrix m n ℂ, ‖X‖ ≤ C * ‖A * X - X * B‖} ‖a i - b j‖⁻¹ := by
  constructor
  · intro X
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hpos).2 (by
      rw [mul_comm]
      exact mul_frobenius_norm_le_sylvester_of_diagonalizations U V hA hB X hpos.le hmin)
  · intro C hC
    obtain ⟨X, hX, hAX⟩ :=
      (isLeast_frobenius_norm_sylvester_of_diagonalizations U V hA hB i j hmin).1
    have hh := hC X
    rw [hX, ← hAX] at hh
    exact (inv_le_iff_one_le_mul₀ hpos).2 (by simpa only [mul_comm] using hh)

end Matrix
