/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Choi.RectangularChoi

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt

/-!
# Euclidean operator norm, entrywise Frobenius mass, and Sylvester bounds

This file bounds the Euclidean operator norm of a finite complex matrix by its
entrywise Frobenius mass, applies the bound to the reshuffled Choi matrix, and
proves an entrywise Sylvester bound with positive semidefinite coefficients.

## Main results

- `Matrix.toEuclideanCLM_norm_sq_le_sum_norm_sq`
- `Matrix.sum_entry_norm_sq_le_card_mul_norm_sq`
- `Matrix.gramReshuffle_norm_sq_le_rectangularChoi_norm_sq`
- `Matrix.gramReshuffle_norm_sq_le_card_cube_mul_opNorm_sq`
- `Matrix.l2_opNorm_le_sum_norm_entry`: the operator norm is at most the sum of the entries
  weighted by the norms of the matrix units.
- `Matrix.exists_norm_entry_le_mul_l2_opNorm`: each entry is at most a fixed multiple of the
  operator norm.
- `Matrix.norm_le_of_mul_add_mul_eq_mul`: entrywise bound for a Sylvester equation
  `P X + X S = R Z` with positive semidefinite `P, S` (compare R.-C. Li, BIT 37 (1997),
  67–75).

The entrywise and Sylvester bounds were moved from TNLean, `TNLean/Algebra/MatrixEntryNorm.lean`
and `TNLean/Algebra/MatrixSylvesterBound.lean`, at commit `49b78ed821` (Apache-2.0).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The squared Euclidean operator norm of a complex matrix is bounded by the sum of
its squared entry norms. -/
theorem toEuclideanCLM_norm_sq_le_sum_norm_sq (A : Matrix n n ℂ) :
    ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A‖ ^ 2 ≤
      ∑ p : n × n, ‖A p.1 p.2‖ ^ 2 := by
  let S := ∑ p : n × n, ‖A p.1 p.2‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A‖ ≤ √S := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    rw [mul_pow, Real.sq_sqrt hS, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    change (∑ i, ‖∑ j, A i j * WithLp.ofLp x j‖ ^ 2) ≤
      S * ∑ j, ‖WithLp.ofLp x j‖ ^ 2
    calc
      (∑ i, ‖∑ j, A i j * WithLp.ofLp x j‖ ^ 2) ≤
          ∑ i, (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖WithLp.ofLp x j‖ ^ 2 := by
        gcongr with i
        calc
          ‖∑ j, A i j * WithLp.ofLp x j‖ ^ 2 ≤
              (∑ j, ‖A i j‖ * ‖WithLp.ofLp x j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              ((norm_sum_le _ _).trans_eq (by simp only [norm_mul])) 2
          _ ≤ (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖WithLp.ofLp x j‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = S * ∑ j, ‖WithLp.ofLp x j‖ ^ 2 := by
        rw [← Finset.sum_mul]
        unfold S
        rw [Fintype.sum_prod_type]
  calc
    ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A‖ ^ 2 ≤ (√S) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = S := Real.sq_sqrt hS

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The squared Euclidean mass of one column is bounded by the squared L² operator norm. -/
theorem sum_column_norm_sq_le_norm_sq (A : Matrix α α ℂ) (j : α) :
    (∑ i, ‖A i j‖ ^ 2) ≤ ‖A‖ ^ 2 := by
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single j (1 : ℂ))
  change ‖(EuclideanSpace.equiv α ℂ).symm (A *ᵥ Pi.single j 1)‖ ≤
    ‖A‖ * ‖EuclideanSpace.single j (1 : ℂ)‖ at h
  have h' : ‖(EuclideanSpace.equiv α ℂ).symm (A.col j)‖ ≤ ‖A‖ := by
    simpa using h
  simpa [EuclideanSpace.norm_sq_eq, col_apply] using
    pow_le_pow_left₀ (norm_nonneg _) h' 2

/-- The entrywise squared mass of a square matrix is at most its number of columns
multiplied by the squared L² operator norm. -/
theorem sum_entry_norm_sq_le_card_mul_norm_sq (A : Matrix α α ℂ) :
    (∑ p : α × α, ‖A p.1 p.2‖ ^ 2) ≤
      (Fintype.card α : ℝ) * ‖A‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ i, ∑ j, ‖A i j‖ ^ 2) = ∑ j, ∑ i, ‖A i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _j : α, ‖A‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ sum_column_norm_sq_le_norm_sq A j
    _ = (Fintype.card α : ℝ) * ‖A‖ ^ 2 := by simp

/-- Every complex matrix unit has L² operator norm one. -/
theorem l2_opNorm_single_one (i j : α) :
    ‖(single i j 1 : Matrix α α ℂ)‖ = 1 := by
  apply le_antisymm
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖(EuclideanSpace.equiv α ℂ).symm (single i j 1 *ᵥ x)‖ ≤ 1 * ‖x‖
    rw [single_mulVec]
    change ‖EuclideanSpace.single i ((1 : ℂ) * x.ofLp j)‖ ≤ 1 * ‖x‖
    simpa using PiLp.norm_apply_le x j
  · have h := (single i j 1 : Matrix α α ℂ).l2_opNorm_mulVec
      (EuclideanSpace.single j (1 : ℂ))
    rw [single_mulVec_eq] at h
    simpa using h

/-- The squared Euclidean operator norm of the reshuffled Choi matrix is bounded by the
entrywise squared mass of the rectangular Choi matrix. -/
theorem gramReshuffle_norm_sq_le_rectangularChoi_norm_sq
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) :
    ‖gramReshuffle Φ‖ ^ 2 ≤
      ∑ p : (α × α) × (α × α), ‖rectangularChoi Φ p.1 p.2‖ ^ 2 := by
  rw [gramReshuffle]
  exact (toEuclideanCLM_norm_sq_le_sum_norm_sq (gramReshuffleMatrix Φ)).trans_eq
    (gramReshuffleMatrix_norm_sq_eq_rectangularChoi_norm_sq Φ)

/-- Reshuffling the Choi matrix of a linear map on \(\alpha \times \alpha\) matrices
costs at most \((\operatorname{card} \alpha)^3\) when its squared L² operator norm is
compared with that of the map. -/
theorem gramReshuffle_norm_sq_le_card_cube_mul_opNorm_sq
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) :
    ‖gramReshuffle Φ‖ ^ 2 ≤
      (Fintype.card α : ℝ) ^ 3 * ‖LinearMap.toContinuousLinearMap Φ‖ ^ 2 := by
  refine (gramReshuffle_norm_sq_le_rectangularChoi_norm_sq Φ).trans ?_
  simp_rw [Fintype.sum_prod_type]
  simp_rw [rectangularChoi_apply]
  calc
    (∑ c, ∑ e, ∑ a, ∑ b, ‖Φ (single c a 1) e b‖ ^ 2) =
        ∑ c, ∑ a, ∑ e, ∑ b, ‖Φ (single c a 1) e b‖ ^ 2 := by
      congr with c
      rw [Finset.sum_comm]
    _ ≤ ∑ _c : α, ∑ _a : α,
        (Fintype.card α : ℝ) * ‖LinearMap.toContinuousLinearMap Φ‖ ^ 2 := by
      gcongr with c a
      calc
        (∑ e, ∑ b, ‖Φ (single c a 1) e b‖ ^ 2) ≤
            (Fintype.card α : ℝ) * ‖Φ (single c a 1)‖ ^ 2 := by
          simpa only [Fintype.sum_prod_type] using
            sum_entry_norm_sq_le_card_mul_norm_sq (Φ (single c a 1))
        _ ≤ (Fintype.card α : ℝ) * ‖LinearMap.toContinuousLinearMap Φ‖ ^ 2 := by
          gcongr
          calc
            ‖Φ (single c a 1)‖ ≤ ‖LinearMap.toContinuousLinearMap Φ‖ *
                ‖(single c a 1 : Matrix α α ℂ)‖ :=
              (LinearMap.toContinuousLinearMap Φ).le_opNorm _
            _ = ‖LinearMap.toContinuousLinearMap Φ‖ := by
              rw [l2_opNorm_single_one, mul_one]
    _ = (Fintype.card α : ℝ) ^ 3 * ‖LinearMap.toContinuousLinearMap Φ‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end Matrix

section MatrixEntries

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The operator norm of a matrix is at most the sum of its entries weighted by the norms of the
matrix units. -/
theorem Matrix.l2_opNorm_le_sum_norm_entry (M : Matrix m n ℂ) :
    ‖M‖ ≤ ∑ i, ∑ j, ‖M i j‖ * ‖(Matrix.single i j 1 : Matrix m n ℂ)‖ := by
  conv_lhs => rw [M.matrix_eq_sum_single]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], norm_smul]

omit [DecidableEq m] in
/-- The entries of a matrix are bounded by a fixed multiple of its operator norm. -/
theorem Matrix.exists_norm_entry_le_mul_l2_opNorm :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : Matrix m n ℂ) (i : m) (j : n), ‖Y i j‖ ≤ K * ‖Y‖ := by
  let f : m → n → (Matrix m n ℂ →L[ℂ] ℂ) := fun i j =>
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  refine ⟨∑ i, ∑ j, ‖f i j‖, by positivity, fun Y i j => ?_⟩
  calc ‖Y i j‖ = ‖f i j Y‖ := rfl
    _ ≤ ‖f i j‖ * ‖Y‖ := (f i j).le_opNorm Y
    _ ≤ (∑ i, ∑ j, ‖f i j‖) * ‖Y‖ := by
        gcongr
        exact (Finset.single_le_sum (f := fun j => ‖f i j‖) (fun _ _ => by positivity)
          (Finset.mem_univ j)).trans (Finset.single_le_sum
            (f := fun i => ∑ j, ‖f i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))

end MatrixEntries

section MatrixSylvesterBound

open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Cauchy–Schwarz for an entry of a product: `|(A B)ₐᵢ|² ≤ (∑ₖ |Aₐₖ|²)(∑ₖ |Bₖᵢ|²)`. -/
private theorem norm_mul_apply_sq_le (A B : Matrix n n ℂ) (a i : n) :
    ‖(A * B) a i‖ ^ 2 ≤ (∑ k, ‖A a k‖ ^ 2) * ∑ k, ‖B k i‖ ^ 2 := by
  rw [Matrix.mul_apply]
  calc ‖∑ k, A a k * B k i‖ ^ 2 ≤ (∑ k, ‖A a k‖ * ‖B k i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (by simp only [norm_mul])) 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

omit [DecidableEq n] in
/-- The squared norm of the row `a` of `A` is the diagonal entry `(A Aᴴ)ₐₐ`. -/
private theorem ofReal_sum_norm_sq_row (A : Matrix n n ℂ) (a : n) :
    ((∑ k, ‖A a k‖ ^ 2 : ℝ) : ℂ) = (A * Aᴴ) a a := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.star_def, Complex.mul_conj']

/-- **Entrywise bound for a Sylvester equation.** Let `P, S` be positive semidefinite, `λ > 0`
with `λ R Rᴴ ≤ P²`, and let `X = P W₁ + W₂ S` satisfy `P X + X S = R Z`. Then
`‖X‖ ≤ n² λ^{-1/2} ‖Z‖`, where `n` is the dimension.

In the eigenbases `fₐ` of `P` and `eᵢ` of `S` the equation gives
`(pₐ + sᵢ) ⟨fₐ|X|eᵢ⟩ = ⟨Rᴴ fₐ|Z eᵢ⟩`, whose right side is at most `λ^{-1/2} pₐ ‖Z‖`; the entries
with `pₐ = sᵢ = 0` vanish by the form of `X` (compare R.-C. Li, BIT 37 (1997), the relative
perturbation bound for the unitary polar factor). -/
theorem norm_le_of_mul_add_mul_eq_mul {P S W₁ W₂ R Z : Matrix n n ℂ} (hP : P.PosSemidef)
    (hS : S.PosSemidef) {l : ℝ} (hl : 0 < l) (hR : (P * P - (l : ℂ) • (R * Rᴴ)).PosSemidef)
    (h : P * (P * W₁ + W₂ * S) + (P * W₁ + W₂ * S) * S = R * Z) :
    ‖P * W₁ + W₂ * S‖ ≤ (Fintype.card n : ℝ) ^ 2 * ((Real.sqrt l)⁻¹ * ‖Z‖) := by
  set X := P * W₁ + W₂ * S with hXdef
  set u := hP.isHermitian.eigenvectorUnitary
  set v := hS.isHermitian.eigenvectorUnitary
  set U : Matrix n n ℂ := (u : Matrix n n ℂ)
  set V : Matrix n n ℂ := (v : Matrix n n ℂ)
  set p := hP.isHermitian.eigenvalues
  set s := hS.isHermitian.eigenvalues
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self u
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self u
  have hVV : star V * V = 1 := Unitary.coe_star_mul_self v
  have hVV' : V * star V = 1 := Unitary.coe_mul_star_self v
  have hPd : star U * P * U = diagonal (fun a => (p a : ℂ)) := by
    have h := hP.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at h
    exact h
  have hSd : star V * S * V = diagonal (fun i => (s i : ℂ)) := by
    have h := hS.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at h
    exact h
  -- Conjugating a product through the unitaries.
  have hconj : ∀ A B : Matrix n n ℂ, star U * (A * B) * V =
      (star U * A * U) * (star U * B * V) := fun A B => by
    calc star U * (A * B) * V = star U * A * (U * star U) * B * V := by
          rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hconj' : ∀ A B : Matrix n n ℂ, star U * (A * B) * V =
      (star U * A * V) * (star V * B * V) := fun A B => by
    calc star U * (A * B) * V = star U * A * (V * star V) * B * V := by
          rw [hVV', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  set X' := star U * X * V
  -- The Sylvester equation in the eigenbases.
  have hkey : ∀ a i, ((p a : ℂ) + s i) * X' a i = (star U * (R * Z) * V) a i := fun a i => by
    have he : star U * (R * Z) * V =
        diagonal (fun a => (p a : ℂ)) * X' + X' * diagonal (fun i => (s i : ℂ)) := by
      rw [← h, Matrix.mul_add, Matrix.add_mul, hconj, hconj', hPd, hSd]
    rw [he, Matrix.add_apply, diagonal_mul, mul_diagonal]
    ring
  -- Entries with `pₐ = sᵢ = 0` vanish.
  have hzero : ∀ a i, p a = 0 → s i = 0 → X' a i = 0 := fun a i hp hs => by
    have he : X' = diagonal (fun a => (p a : ℂ)) * (star U * W₁ * V) +
        (star U * W₂ * V) * diagonal (fun i => (s i : ℂ)) := by
      simp only [X', hXdef, Matrix.mul_add, Matrix.add_mul]
      rw [hconj, hconj', hPd, hSd]
    rw [he, Matrix.add_apply, diagonal_mul, mul_diagonal, hp, hs]
    simp
  -- The rows of `Uᴴ R` are controlled by the eigenvalues of `P`.
  have hrow : ∀ a, l * ∑ k, ‖(star U * R) a k‖ ^ 2 ≤ p a ^ 2 := fun a => by
    have hpsd := hR.conjTranspose_mul_mul_same U
    rw [← star_eq_conjTranspose] at hpsd
    have hd := hpsd.diag_nonneg (i := a)
    have hPP : star U * (P * P) * U =
        diagonal (fun a => (p a : ℂ)) * diagonal (fun a => (p a : ℂ)) := by
      rw [← hPd]
      calc star U * (P * P) * U = star U * P * (U * star U) * P * U := by
            rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hRR : star U * (R * Rᴴ) * U = (star U * R) * (star U * R)ᴴ := by
      rw [conjTranspose_mul, ← star_eq_conjTranspose (star U), star_star]
      simp only [Matrix.mul_assoc]
    have he : star U * (P * P - (l : ℂ) • (R * Rᴴ)) * U =
        diagonal (fun a => (p a : ℂ)) * diagonal (fun a => (p a : ℂ)) -
          (l : ℂ) • ((star U * R) * (star U * R)ᴴ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hPP, hRR]
    rw [he, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul_diagonal, diagonal_apply_eq,
      ← ofReal_sum_norm_sq_row, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.zero_le_real] at hd
    nlinarith [hd]
  -- The columns of `Z V` are controlled by `‖Z‖`.
  have hcol : ∀ i, ∑ k, ‖(Z * V) k i‖ ^ 2 ≤ ‖Z‖ ^ 2 := fun i =>
    (sum_column_norm_sq_le_norm_sq (Z * V) i).trans_eq (by rw [CStarRing.norm_mul_coe_unitary])
  have hsl : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  -- Every entry of `X'` is at most `λ^{-1/2} ‖Z‖`.
  have hent : ∀ a i, ‖X' a i‖ ≤ (Real.sqrt l)⁻¹ * ‖Z‖ := fun a i => by
    have hp := hP.eigenvalues_nonneg a
    have hs := hS.eigenvalues_nonneg i
    rcases (add_nonneg hp hs).lt_or_eq with hpos | h0
    · have hrhs : ‖(star U * (R * Z) * V) a i‖ ≤ (Real.sqrt l)⁻¹ * p a * ‖Z‖ := by
        rw [show star U * (R * Z) * V = (star U * R) * (Z * V) by simp only [Matrix.mul_assoc]]
        have h1 := norm_mul_apply_sq_le (star U * R) (Z * V) a i
        have h2 : (∑ k, ‖(star U * R) a k‖ ^ 2) * ∑ k, ‖(Z * V) k i‖ ^ 2 ≤
            (p a ^ 2 / l) * ‖Z‖ ^ 2 := by
          gcongr
          · rw [le_div_iff₀ hl, mul_comm]; exact hrow a
          · exact hcol i
        have h3 : ((Real.sqrt l)⁻¹ * p a * ‖Z‖) ^ 2 = p a ^ 2 / l * ‖Z‖ ^ 2 := by
          rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hl.le]; ring
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
          (h1.trans (h2.trans h3.symm.le))
      have hnorm : ‖X' a i‖ * (p a + s i) = ‖(star U * (R * Z) * V) a i‖ := by
        rw [← hkey, norm_mul, mul_comm, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hpos]
      have hle : ‖X' a i‖ * (p a + s i) ≤ (Real.sqrt l)⁻¹ * ‖Z‖ * (p a + s i) := by
        rw [hnorm]
        refine hrhs.trans ?_
        have : 0 ≤ (Real.sqrt l)⁻¹ * ‖Z‖ := by positivity
        nlinarith
      exact le_of_mul_le_mul_right hle hpos
    · have hp0 : p a = 0 := by linarith
      have hs0 : s i = 0 := by linarith
      rw [hzero a i hp0 hs0, norm_zero]
      positivity
  -- Back to `X`.
  have hX : X = U * X' * star V := by
    simp only [X', ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [Matrix.mul_assoc, hVV', Matrix.mul_one]
  have hnormX : ‖X‖ = ‖X'‖ := by
    rw [hX, Matrix.mul_assoc]
    change ‖(u : Matrix n n ℂ) * (X' * star (v : Matrix n n ℂ))‖ = ‖X'‖
    rw [CStarRing.norm_coe_unitary_mul, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary]
  rw [hnormX]
  refine (l2_opNorm_le_sum_norm_entry X').trans ?_
  calc ∑ a, ∑ i, ‖X' a i‖ * ‖(single a i 1 : Matrix n n ℂ)‖
      ≤ ∑ _a : n, ∑ _i : n, (Real.sqrt l)⁻¹ * ‖Z‖ := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => ?_
        rw [l2_opNorm_single_one, mul_one]
        exact hent a i
    _ = (Fintype.card n : ℝ) ^ 2 * ((Real.sqrt l)⁻¹ * ‖Z‖) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Matrix

end MatrixSylvesterBound
