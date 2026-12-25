/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.BipartiteCopies
public import QICLean.Channel.Entanglement.Separable
public import QICLean.Channel.Positive.NPositivityChainStrict
public import QICLean.Channel.Schmidt.MaximalOverlap
public import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Expectation values on vectors of bounded Schmidt rank under tensor products

For a bipartite matrix `σ` let `λ_r(σ)` be the least expectation value of `σ` on unit vectors of
Schmidt rank at most `r`. If `σ` is separable, then `λ_r(σ ⊗ ρ) ≥ λ_r(σ) λ_r(ρ)` for every
bipartite `ρ` with `λ_r(ρ) ≥ 0`: writing `σ = ∑ₖ Eₖ† Eₖ` with product operators `Eₖ = Cₖ ⊗ Dₖ`, the
expectation of `σ ⊗ ρ` in `ψ` is the sum over `k` of the expectations of `ρ` in the components of
`(Eₖ ⊗ 1) ψ`, which have Schmidt rank at most `r`, and the sum of their squared norms is the
expectation of `σ ⊗ 1` in `ψ`.

The matrix `1 - Ω`, with `Ω` the projection onto the maximally entangled vector of
`ℂ^d ⊗ ℂ^d`, is separable, and `λ_r(1 - Ω) ≥ 1 - r / d`. Hence
`⟨ψ|(1 - Ω)^{⊗ n}|ψ⟩ ≥ (1 - r / d)^n ⟨ψ|ψ⟩` for every `ψ` of Schmidt rank at most `r`.

## Main results

* `QuantumInfo.le_quadForm_tensor_of_isSeparable`: the supermultiplicativity.
* `Matrix.isSeparable_one_sub_omegaProj`: the matrix `1 - Ω` is separable.
* `QuantumInfo.one_sub_div_pow_mul_le_quadForm_bipartiteCopies`: the bound for `n` copies.

## Reference

* arXiv:2612.02372, Supplemental Material. For the least value `m_n(d)` of `(1 - Ω)^{⊗ n}` on unit
  vectors of Schmidt rank at most two, the recursion `m_n ≥ m_{n-1}² / 9` is proved there and
  `m_n(d) = (1 - 2/d) (1 - 1/d)^{n-1}` is conjectured. The bound `m_n(d) ≥ (1 - 2/d)^n` below lies
  between the two; it does not prove the conjecture.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace QuantumInfo

section Tensor

variable {S T A B : Type*} [Fintype S] [Fintype T] [Fintype A] [Fintype B]

/-- The tensor product of two bipartite matrices, with the two first factors and the two second
factors grouped together. -/
def bipartiteTensor (σ : Matrix (S × T) (S × T) ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix ((S × A) × (T × B)) ((S × A) × (T × B)) ℂ :=
  fun p q ↦ σ (p.1.1, p.2.1) (q.1.1, q.2.1) * ρ (p.1.2, p.2.2) (q.1.2, q.2.2)

/-- A vector of `(S ⊗ A) ⊗ (T ⊗ B)` as a matrix from `A ⊗ B` to `S ⊗ T`. -/
def pairMatrix (ψ : (S × A) × (T × B) → ℂ) : Matrix (S × T) (A × B) ℂ :=
  fun p s ↦ ψ ((p.1, s.1), (p.2, s.2))

/-- The expectation value of a tensor product as a trace. -/
theorem quadForm_bipartiteTensor (σ : Matrix (S × T) (S × T) ℂ) (ρ : Matrix (A × B) (A × B) ℂ)
    (ψ : (S × A) × (T × B) → ℂ) :
    star ψ ⬝ᵥ bipartiteTensor σ ρ *ᵥ ψ =
      ((pairMatrix ψ)ᴴ * σ * pairMatrix ψ * ρᵀ).trace := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [← (Equiv.prodProdProdComm S T A B).sum_comp]
  simp_rw [← (Equiv.prodProdProdComm S T A B).sum_comp (fun q ↦ star ψ _ * _)]
  simp only [Equiv.prodProdProdComm_apply, Fintype.sum_prod_type (α₁ := S × T) (α₂ := A × B),
    Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, transpose_apply,
    Finset.sum_mul, Pi.star_apply, bipartiteTensor, pairMatrix]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- The trace form of a Gram matrix is a sum of expectation values over the rows. -/
theorem trace_gram_mul_transpose {P Q : Type*} [Fintype P] [Fintype Q] (Y : Matrix P Q ℂ)
    (ρ : Matrix Q Q ℂ) :
    (Yᴴ * Y * ρᵀ).trace = ∑ p, star (Y p) ⬝ᵥ ρ *ᵥ Y p := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, mulVec, transpose_apply,
    conjTranspose_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun y _ ↦ by ring

omit [Fintype A] [Fintype B] in
/-- A product operator on the first pair of factors does not raise the Schmidt rank of a
component. -/
theorem hasSchmidtRankLE_row_kronecker_mul_pairMatrix [Finite A] [Finite B]
    {S' T' : Type*} {r : ℕ}
    {ψ : (S × A) × (T × B) → ℂ} (hψ : HasSchmidtRankLE r ψ) (C : Matrix S' S ℂ)
    (D : Matrix T' T ℂ) (p : S' × T') :
    HasSchmidtRankLE r (((C ⊗ₖ D) * pairMatrix ψ) p) := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have h : schmidtCoeffMatrix (((C ⊗ₖ D) * pairMatrix ψ) p) =
      (Matrix.of fun (a : A) (q : S × A) ↦ if a = q.2 then C p.1 q.1 else 0) *
        schmidtCoeffMatrix ψ *
        Matrix.of fun (q : T × B) (b : B) ↦ if b = q.2 then D p.2 q.1 else 0 := by
    ext a b
    simp only [schmidtCoeffMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, of_apply,
      kroneckerMap_apply, pairMatrix, Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  change (schmidtCoeffMatrix _).rank ≤ r
  rw [h]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hψ)

omit [Fintype S] [Fintype T] [Fintype A] [Fintype B] in
/-- A component of a vector with respect to the last pair of factors has at most the Schmidt rank
of the vector. -/
theorem hasSchmidtRankLE_col_pairMatrix [Finite T] [Finite B] {r : ℕ} {ψ : (S × A) × (T × B) → ℂ}
    (hψ : HasSchmidtRankLE r ψ) (s : A × B) : HasSchmidtRankLE r (fun p ↦ pairMatrix ψ p s) := by
  change ((schmidtCoeffMatrix ψ).submatrix (fun x ↦ (x, s.1)) fun y ↦ (y, s.2)).rank ≤ r
  exact (rank_submatrix_le _ _ _).trans hψ

end Tensor

/-- **Supermultiplicativity on vectors of bounded Schmidt rank.** Let `σ` be separable, with
expectation at least `a` on unit vectors of Schmidt rank at most `r`, and let `ρ` have expectation
at least `b ≥ 0` on such vectors. Then `σ ⊗ ρ` has expectation at least `a b` on them. -/
theorem le_quadForm_tensor_of_isSeparable {d d' : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    {σ : Matrix (Fin d × Fin d') (Fin d × Fin d') ℂ} (hσ : IsSeparable σ)
    {ρ : Matrix (A × B) (A × B) ℂ} {r : ℕ} {a b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ φ : Fin d × Fin d' → ℂ, HasSchmidtRankLE r φ →
      a * (star φ ⬝ᵥ φ).re ≤ (star φ ⬝ᵥ σ *ᵥ φ).re)
    (hρ : ∀ φ : A × B → ℂ, HasSchmidtRankLE r φ →
      b * (star φ ⬝ᵥ φ).re ≤ (star φ ⬝ᵥ ρ *ᵥ φ).re)
    {ψ : (Fin d × A) × (Fin d' × B) → ℂ} (hψ : HasSchmidtRankLE r ψ) :
    a * b * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ bipartiteTensor σ ρ *ᵥ ψ).re := by
  classical
  set X := pairMatrix ψ with hX
  obtain ⟨ι, _, P, Q, hPQ, hsum⟩ := hσ
  choose C hC using fun i ↦ CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hPQ i).1.nonneg
  choose D hD using fun i ↦ CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hPQ i).2.nonneg
  have hE : σ = ∑ i, (C i ⊗ₖ D i)ᴴ * (C i ⊗ₖ D i) := by
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hC i, hD i]
    rfl
  -- the expectation of `σ ⊗ τ` as a sum over the components of `(Eₖ ⊗ 1) ψ`
  have hform (τ : Matrix (A × B) (A × B) ℂ) : (Xᴴ * σ * X * τᵀ).trace =
      ∑ i, ∑ p, star (((C i ⊗ₖ D i) * X) p) ⬝ᵥ τ *ᵥ (((C i ⊗ₖ D i) * X) p) := by
    rw [hE, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← trace_gram_mul_transpose, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  -- the squared norm of `ψ` and the expectation of `σ ⊗ 1` over the last pair of factors
  have hcol (τ : Matrix (Fin d × Fin d') (Fin d × Fin d') ℂ) : (Xᴴ * τ * X).trace =
      ∑ s, star (fun p ↦ X p s) ⬝ᵥ τ *ᵥ fun p ↦ X p s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_assoc]
    rfl
  have hnorm : star ψ ⬝ᵥ ψ = ∑ s, star (fun p ↦ X p s) ⬝ᵥ fun p ↦ X p s := by
    have h := quadForm_bipartiteTensor (1 : Matrix (Fin d × Fin d') (Fin d × Fin d') ℂ)
      (1 : Matrix (A × B) (A × B) ℂ) ψ
    have h1 : bipartiteTensor (1 : Matrix (Fin d × Fin d') (Fin d × Fin d') ℂ)
        (1 : Matrix (A × B) (A × B) ℂ) = 1 := by
      ext ⟨⟨x, u⟩, y, v⟩ ⟨⟨x', u'⟩, y', v'⟩
      simp only [bipartiteTensor, Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [h1, one_mulVec, transpose_one, Matrix.mul_one, ← hX, hcol] at h
    simpa using h
  rw [quadForm_bipartiteTensor, ← hX, hform, hnorm]
  calc a * b * (∑ s, star (fun p ↦ X p s) ⬝ᵥ fun p ↦ X p s).re
      = b * ∑ s, a * (star (fun p ↦ X p s) ⬝ᵥ fun p ↦ X p s).re := by
        rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ b * (Xᴴ * σ * X * (1 : Matrix (A × B) (A × B) ℂ)ᵀ).trace.re := by
        rw [transpose_one, Matrix.mul_one, hcol, Complex.re_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
          ha _ (hasSchmidtRankLE_col_pairMatrix hψ s)) hb
    _ = ∑ i, ∑ p, b * (star (((C i ⊗ₖ D i) * X) p) ⬝ᵥ (((C i ⊗ₖ D i) * X) p)).re := by
        rw [hform]
        simp only [one_mulVec, Complex.re_sum, Finset.mul_sum]
    _ ≤ _ := by
        simp only [Complex.re_sum]
        exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦
          hρ _ (hasSchmidtRankLE_row_kronecker_mul_pairMatrix hψ (C i) (D i) p)

/-! ### Tensor powers -/

section Copies

variable {d d' : ℕ}

/-- The tensor power of `n + 1` copies is the tensor product of the first copy with the
others. -/
theorem bipartiteCopies_succ_submatrix (n : ℕ) (σ : Matrix (Fin d × Fin d') (Fin d × Fin d') ℂ) :
    (bipartiteCopies (n + 1) σ).submatrix
        (Prod.map (fun q : Fin d × (Fin n → Fin d) ↦ Fin.cons q.1 q.2)
          fun q : Fin d' × (Fin n → Fin d') ↦ Fin.cons q.1 q.2)
        (Prod.map (fun q : Fin d × (Fin n → Fin d) ↦ Fin.cons q.1 q.2)
          fun q : Fin d' × (Fin n → Fin d') ↦ Fin.cons q.1 q.2) =
      bipartiteTensor σ (bipartiteCopies n σ) := by
  ext ⟨⟨x, u⟩, y, v⟩ ⟨⟨x', u'⟩, y', v'⟩
  simp [bipartiteTensor, Fin.prod_univ_succ]

/-- **One more copy.** If the expectation of a separable `σ` on unit vectors of Schmidt rank at
most `r` is at least `a`, and that of `σ^{⊗ n}` is at least `b ≥ 0`, then that of `σ^{⊗ (n + 1)}`
is at least `a b`. -/
theorem le_quadForm_bipartiteCopies_succ {σ : Matrix (Fin d × Fin d') (Fin d × Fin d') ℂ}
    (hσ : IsSeparable σ) {r n : ℕ} {a b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ φ : Fin d × Fin d' → ℂ, HasSchmidtRankLE r φ →
      a * (star φ ⬝ᵥ φ).re ≤ (star φ ⬝ᵥ σ *ᵥ φ).re)
    (hn : ∀ φ : (Fin n → Fin d) × (Fin n → Fin d') → ℂ, HasSchmidtRankLE r φ →
      b * (star φ ⬝ᵥ φ).re ≤ (star φ ⬝ᵥ bipartiteCopies n σ *ᵥ φ).re)
    {ψ : (Fin (n + 1) → Fin d) × (Fin (n + 1) → Fin d') → ℂ} (hψ : HasSchmidtRankLE r ψ) :
    a * b * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ bipartiteCopies (n + 1) σ *ᵥ ψ).re := by
  let e : (Fin d × (Fin n → Fin d)) × (Fin d' × (Fin n → Fin d')) ≃
      (Fin (n + 1) → Fin d) × (Fin (n + 1) → Fin d') :=
    (Fin.consEquiv fun _ ↦ Fin d).prodCongr (Fin.consEquiv fun _ ↦ Fin d')
  have hr : HasSchmidtRankLE r (ψ ∘ e) := by
    change ((schmidtCoeffMatrix ψ).submatrix (Fin.consEquiv fun _ ↦ Fin d)
      (Fin.consEquiv fun _ ↦ Fin d')).rank ≤ r
    rw [rank_submatrix]
    exact hψ
  have h := le_quadForm_tensor_of_isSeparable hσ hb ha hn hr
  have hs : bipartiteTensor σ (bipartiteCopies n σ) = (bipartiteCopies (n + 1) σ).submatrix e e :=
    (bipartiteCopies_succ_submatrix n σ).symm
  have h1 : star (ψ ∘ e) ⬝ᵥ (ψ ∘ e) = star ψ ⬝ᵥ ψ :=
    e.sum_comp fun q ↦ star ψ q * ψ q
  have h2 : star (ψ ∘ e) ⬝ᵥ (bipartiteCopies (n + 1) σ).submatrix e e *ᵥ (ψ ∘ e) =
      star ψ ⬝ᵥ bipartiteCopies (n + 1) σ *ᵥ ψ := by
    refine Eq.trans ?_ (e.sum_comp fun q ↦ star ψ q * (bipartiteCopies (n + 1) σ *ᵥ ψ) q)
    refine Finset.sum_congr rfl fun p _ ↦ congrArg (star ψ (e p) * ·) ?_
    exact e.sum_comp fun q ↦ bipartiteCopies (n + 1) σ (e p) q * ψ q
  rwa [hs, h1, h2] at h

/-- If the expectation of a separable `σ` on unit vectors of Schmidt rank at most `r` is at least
`a ≥ 0`, then that of `σ^{⊗ n}` is at least `a^n`. -/
theorem pow_le_quadForm_bipartiteCopies {σ : Matrix (Fin d × Fin d') (Fin d × Fin d') ℂ}
    (hσ : IsSeparable σ) {r : ℕ} {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ φ : Fin d × Fin d' → ℂ, HasSchmidtRankLE r φ →
      a * (star φ ⬝ᵥ φ).re ≤ (star φ ⬝ᵥ σ *ᵥ φ).re) (n : ℕ)
    {ψ : (Fin n → Fin d) × (Fin n → Fin d') → ℂ} (hψ : HasSchmidtRankLE r ψ) :
    a ^ n * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ bipartiteCopies n σ *ᵥ ψ).re := by
  induction n with
  | zero =>
    have h : bipartiteCopies 0 σ = 1 := by
      ext p q
      rw [Subsingleton.elim p q]
      simp [bipartiteCopies]
    rw [h, one_mulVec, pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ']
    exact le_quadForm_bipartiteCopies_succ hσ (pow_nonneg ha0 n) ha (fun φ hφ ↦ ih hφ) hψ

end Copies

/-! ### The complement of the maximally entangled projection -/

section Omega

variable {d : ℕ}

/-- On vectors of Schmidt rank at most `r` the expectation of `1 - Ω` is at least `1 - r / d`. -/
theorem one_sub_div_mul_le_quadForm_one_sub_omegaProj (hd : 0 < d) {r : ℕ}
    {φ : Fin d × Fin d → ℂ} (hφ : HasSchmidtRankLE r φ) :
    (1 - r / d : ℝ) * (star φ ⬝ᵥ φ).re ≤ (star φ ⬝ᵥ (1 - omegaProj d) *ᵥ φ).re := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hw : 0 ≤ (star φ ⬝ᵥ φ).re := by rw [dotProduct_star_self_re]; positivity
  have hΩ : (star φ ⬝ᵥ omegaProj d *ᵥ φ).re = ‖star (omegaVec d) ⬝ᵥ φ‖ ^ 2 := by
    have h : star φ ⬝ᵥ omegaVec d = star (star (omegaVec d) ⬝ᵥ φ) := by
      simp [dotProduct, mul_comm]
    rw [omegaProj, vecMulVec_mulVec, dotProduct_smul, h, ← Complex.normSq_eq_norm_sq]
    change ((MulOpposite.op _ • star _ : ℂ)).re = _
    rw [op_smul_eq_mul, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have htr : ‖(schmidtCoeffMatrix φ).trace‖ ^ 2 ≤ r * (star φ ⬝ᵥ φ).re := by
    have hrank : ((schmidtCoeffMatrix φ).rank : ℝ) ≤ r := Nat.cast_le.mpr hφ
    rw [star_dotProduct_self_eq_trace_conjTranspose_mul] at hw ⊢
    exact (norm_trace_sq_le_rank_mul _).trans (mul_le_mul_of_nonneg_right hrank hw)
  rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, hΩ,
    norm_star_omegaVec_dotProduct_sq, sub_mul, one_mul, div_mul_eq_mul_div, div_eq_inv_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left htr (by positivity)) _

/-- The projection onto `e_i + z e_j`, without normalization, for a phase `z`. -/
private theorem posSemidef_phase (i j : Fin d) {z : ℂ} (hz : z * star z = 1) :
    (single i i (1 : ℂ) + single j j 1 + star z • single i j (1 : ℂ) +
      z • single j i (1 : ℂ)).PosSemidef := by
  have hz' : star z * z = 1 := by rw [mul_comm, hz]
  have h : single i i (1 : ℂ) + single j j 1 + star z • single i j (1 : ℂ) +
      z • single j i (1 : ℂ) =
      vecMulVec (Pi.single i 1 + z • Pi.single j 1) (star (Pi.single i 1 + z • Pi.single j 1)) := by
    simp only [star_add, star_smul, ← Pi.single_star, star_one, add_vecMulVec, vecMulVec_add,
      smul_vecMulVec, vecMulVec_smul, single_eq_single_vecMulVec_single, smul_add, smul_smul, hz',
      one_smul]
    abel
  rw [h]
  exact posSemidef_vecMulVec_self_star _

/-- The separable matrix of a pair `i, j` of basis vectors: the mean over the four phases `ω` of the
projections onto `(e_i + ω e_j) ⊗ (e_i - ω̄ e_j)`. -/
theorem isSeparable_pairMean (i j : Fin d) :
    IsSeparable ((single i i (1 : ℂ) + single j j 1) ⊗ₖ (single i i (1 : ℂ) + single j j 1) -
      single i j (1 : ℂ) ⊗ₖ single i j (1 : ℂ) - single j i (1 : ℂ) ⊗ₖ single j i (1 : ℂ)) := by
  let T (z : ℂ) : Matrix (Fin d) (Fin d) ℂ := single i i (1 : ℂ) + single j j 1 +
    star z • single i j (1 : ℂ) + z • single j i (1 : ℂ)
  have hT {z : ℂ} (hz : z * star z = 1) : IsSeparable (T z ⊗ₖ T (-star z)) :=
    isSeparable_kronecker (posSemidef_phase i j hz)
      (posSemidef_phase i j (by rw [star_neg, star_star, neg_mul_neg, mul_comm, hz]))
  have h := (((hT (z := 1) (by simp)).add (hT (z := -1) (by simp))).add
    ((hT (z := Complex.I) (by simp)).add (hT (z := -Complex.I) (by simp)))).smul
      (c := 1 / 4) (by norm_num)
  convert h using 1
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [T, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
    smul_eq_mul, star_neg, star_one, Complex.star_def, Complex.conj_I, map_neg, map_one, neg_neg]
  push_cast
  linear_combination (-1 / 2 * (single i j (1 : ℂ) a a' - single j i (1 : ℂ) a a') *
    (single i j (1 : ℂ) b b' - single j i (1 : ℂ) b b')) * Complex.I_sq

/-- **The complement of the maximally entangled projection is separable.** -/
theorem _root_.Matrix.isSeparable_one_sub_omegaProj (hd : 0 < d) :
    IsSeparable (1 - omegaProj d) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let G (p : Fin d × Fin d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    ((single p.1 p.1 (1 : ℂ) + single p.2 p.2 1) ⊗ₖ (single p.1 p.1 (1 : ℂ) + single p.2 p.2 1) -
      single p.1 p.2 (1 : ℂ) ⊗ₖ single p.1 p.2 (1 : ℂ) -
      single p.2 p.1 (1 : ℂ) ⊗ₖ single p.2 p.1 (1 : ℂ)) +
      (((2 * ((d : ℝ) - 1) : ℝ) : ℂ)) • (single p.1 p.1 (1 : ℂ) ⊗ₖ single p.2 p.2 (1 : ℂ))
  have hG (p : Fin d × Fin d) : IsSeparable (G p) := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    refine (isSeparable_pairMean p.1 p.2).add (IsSeparable.smul (isSeparable_kronecker ?_ ?_)
      (by linarith))
    all_goals
      rw [single_eq_single_vecMulVec_single]
      convert posSemidef_vecMulVec_self_star (Pi.single _ (1 : ℂ)) using 2
      rw [← Pi.single_star, star_one]
  have h := (isSeparable_sum (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 ≠ p.2)
    fun p _ ↦ hG p).smul (c := 1 / (2 * d)) (by positivity)
  convert h using 1
  ext ⟨a, b⟩ ⟨a', b'⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (d : ℂ)⁻¹ := ⟨_, rfl⟩
  have hdc : (d : ℂ) * c = 1 := by rw [hc, mul_inv_cancel₀ hd']
  have hcoef : ((1 / (2 * d) : ℝ) : ℂ) = c / 2 := by
    rw [hc]
    push_cast
    field_simp
  rw [Matrix.sub_apply, omegaProj_apply_ite, Matrix.smul_apply, Matrix.sum_apply,
    Finset.sum_filter, Fintype.sum_prod_type, hcoef, ← hc]
  clear h hG hcoef hc
  simp only [G, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
    single_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : a = b <;>
    by_cases h4 : a' = b' <;> 
    simp_all [Finset.sum_ite, ite_and, Finset.filter_eq, Finset.filter_ne, mul_add,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  all_goals grind

/-- **Expectation of `(1 - Ω)^{⊗ n}` on vectors of bounded Schmidt rank.** For `ψ` of Schmidt rank
at most `r ≤ d`, `⟨ψ|(1 - Ω)^{⊗ n}|ψ⟩ ≥ (1 - r / d)^n ⟨ψ|ψ⟩`. For `r = 2` this is the bound
`m_n(d) ≥ (1 - 2/d)^n` for the quantity of arXiv:2612.02372, Supplemental Material. -/
theorem one_sub_div_pow_mul_le_quadForm_bipartiteCopies (hd : 0 < d) {r : ℕ} (hr : r ≤ d) (n : ℕ)
    {ψ : (Fin n → Fin d) × (Fin n → Fin d) → ℂ} (hψ : HasSchmidtRankLE r ψ) :
    (1 - r / d : ℝ) ^ n * (star ψ ⬝ᵥ ψ).re ≤
      (star ψ ⬝ᵥ bipartiteCopies n (1 - omegaProj d) *ᵥ ψ).re := by
  refine pow_le_quadForm_bipartiteCopies (isSeparable_one_sub_omegaProj hd) ?_
    (fun φ hφ ↦ one_sub_div_mul_le_quadForm_one_sub_omegaProj hd hφ) n hψ
  rw [sub_nonneg, div_le_one (by exact_mod_cast hd)]
  exact_mod_cast hr

end Omega

end QuantumInfo
