/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Polynomial.Basic
public import QICLean.Kraus.Wielandt.ConfusabilitySpan
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Sharp determinantal bound for spaces of matrices avoiding small rank

A complex subspace \(U \subseteq M_{m \times n}(\mathbb{C})\) whose nonzero elements all have rank
greater than \(r\) satisfies \(\dim_{\mathbb{C}} U \le (m - r)(n - r)\) (Flanders 1962; Westwick
1987), with truncated subtraction: \(U = \{0\}\) when \(r \ge m\) or \(r \ge n\). The proof uses
Hilbert's Nullstellensatz, Krull's height theorem, and an explicit prime chain of length
\(r(m + n - r)\) below the origin ideal of the generic rank-\(r\) factorization ideal. For subspaces
of \(\{A C B\}\) the numbers \(m\) and \(n\) are replaced by the ranks of \(A\) and \(B\).

## Main definitions and results

* `Kraus.rectTwoSidedMul`: the linear map \(C \mapsto A C B\);
  `Kraus.finrank_range_rectTwoSidedMul`: its rank is
  \(\operatorname{rank}(A)\operatorname{rank}(B)\).
* `Kraus.finrank_map_add_finrank_inf_range_rect_eq`, `Kraus.finrank_map_add_finrank_inf_range_eq`:
  rank--nullity for the image \(\{A C B : C \in S\}\) of a subspace and the part of its
  trace-orthogonal complement in \(\{B^\dagger C A^\dagger\}\).
* `Kraus.finrank_le_mul_sub_of_forall_rank_gt`: the determinantal bound.
* `Kraus.finrank_le_mul_sub_of_le_range_rectTwoSidedMul`,
  `Kraus.finrank_le_mul_sub_of_le_range_mulLeft_mulRight`: the bound for subspaces of
  \(\{A C B\}\); `Kraus.exists_rank_le_of_lt_finrank_of_le_range_rectTwoSidedMul` is the resulting
  existence of a nonzero matrix of small rank.
* `Kraus.rank_mul_rank_le_of_rank_gt`: the two bounds together on the two parts of the
  rank--nullity identity, the rank product bound for split zero-error witnesses.
* `Kraus.finrank_le_finrank_inf_ker_mulRight_add`: a lower bound on right kernels.

## References

* H. Flanders, *On spaces of linear transformations with bounded rank*, J. London Math. Soc.
  37 (1962), 10--16.
* R. Westwick, *Spaces of matrices of fixed rank*, Linear and Multilinear Algebra 20 (1987),
  171--174.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators Kronecker
open Matrix

namespace Kraus

/-! ### Rectangular two-sided multiplication and rank-nullity -/

/-- Rectangular two-sided matrix multiplication \(C \mapsto A C B\) from
\(M_{q \times r}(\mathbb{C})\) to \(M_{p \times s}(\mathbb{C})\). -/
def rectTwoSidedMul {p q r s : Type*} [Fintype q] [Fintype r]
    (A : Matrix p q ℂ) (B : Matrix r s ℂ) : Matrix q r ℂ →ₗ[ℂ] Matrix p s ℂ where
  toFun C := A * C * B
  map_add' C₁ C₂ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c C := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- On square matrices, `(LinearMap.mulLeft ℂ A).comp (LinearMap.mulRight ℂ B)` coincides with
`rectTwoSidedMul A B`. -/
theorem mulLeft_comp_mulRight_eq_rectTwoSidedMul {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    (LinearMap.mulLeft ℂ A).comp (LinearMap.mulRight ℂ B) = rectTwoSidedMul A B :=
  LinearMap.ext fun C ↦ by simp [rectTwoSidedMul, Matrix.mul_assoc]

/-- The elements of a subspace \(S\) with \(A C B = 0\) and \((1 - A) C B = 0\) are those with
\(C B = 0\). -/
lemma inf_ker_rectTwoSidedMul_compl_left {D : ℕ}
    (S : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) (A B : Matrix (Fin D) (Fin D) ℂ) :
    S ⊓ LinearMap.ker (rectTwoSidedMul A B) ⊓ LinearMap.ker (rectTwoSidedMul (1 - A) B) =
      S ⊓ LinearMap.ker (LinearMap.mulRight ℂ B) := by
  rw [inf_assoc]
  congr 1
  ext C
  change A * C * B = 0 ∧ (1 - A) * C * B = 0 ↔ C * B = 0
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ by rwa [h₁, sub_zero] at h₂, fun h ↦ ?_⟩
  rw [Matrix.mul_assoc, h, Matrix.mul_zero, sub_zero]
  exact ⟨rfl, rfl⟩

/-- The elements of a subspace \(S\) with \(A C B = 0\) and \(A C (1 - B) = 0\) are those with
\(A C = 0\). -/
lemma inf_ker_rectTwoSidedMul_compl_right {D : ℕ}
    (S : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) (A B : Matrix (Fin D) (Fin D) ℂ) :
    S ⊓ LinearMap.ker (rectTwoSidedMul A B) ⊓ LinearMap.ker (rectTwoSidedMul A (1 - B)) =
      S ⊓ LinearMap.ker (LinearMap.mulLeft ℂ A) := by
  rw [inf_assoc]
  congr 1
  ext C
  change A * C * B = 0 ∧ A * C * (1 - B) = 0 ↔ A * C = 0
  rw [Matrix.mul_sub, Matrix.mul_one]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ by rwa [h₁, sub_zero] at h₂, fun h ↦ ?_⟩
  rw [h, Matrix.zero_mul, sub_zero]
  exact ⟨rfl, rfl⟩

lemma finrank_range_rectTwoSidedMul {p q r s : ℕ}
    (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin r) (Fin s) ℂ) :
    Module.finrank ℂ (LinearMap.range (rectTwoSidedMul A B)) = A.rank * B.rank := by
  let e₁ : Matrix (Fin q) (Fin r) ℂ ≃ₗ[ℂ] (Fin q × Fin r → ℂ) :=
    { toFun := fun C x ↦ C x.1 x.2
      invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      left_inv := fun _ ↦ by ext i j; rfl
      right_inv := fun _ ↦ by funext ⟨i, j⟩; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e₂ : Matrix (Fin p) (Fin s) ℂ ≃ₗ[ℂ] (Fin p × Fin s → ℂ) :=
    { toFun := fun C x ↦ C x.1 x.2
      invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      left_inv := fun _ ↦ by ext i j; rfl
      right_inv := fun _ ↦ by funext ⟨i, j⟩; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hconj : e₂.toLinearMap.comp (rectTwoSidedMul A B) =
      (A ⊗ₖ Bᵀ).mulVecLin.comp e₁.toLinearMap := by
    apply LinearMap.ext; intro C; funext ⟨i, j⟩
    change (A * C * B) i j = ((A ⊗ₖ Bᵀ) *ᵥ fun x ↦ C x.1 x.2) (i, j)
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have h1 : Module.finrank ℂ (LinearMap.range (rectTwoSidedMul A B)) =
      Module.finrank ℂ (LinearMap.range (e₂.toLinearMap.comp (rectTwoSidedMul A B))) := by
    conv_rhs => rw [LinearMap.range_comp, LinearEquiv.finrank_map_eq]
  have h2 : LinearMap.range ((A ⊗ₖ Bᵀ).mulVecLin.comp e₁.toLinearMap) =
      LinearMap.range (A ⊗ₖ Bᵀ).mulVecLin :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e₁.surjective)
  rw [h1, hconj, h2, Matrix.finrank_range_mulVecLin, Matrix.rank_kronecker, Matrix.rank_transpose]

/-- **Exact rectangular rank-nullity identity.** For any subspace
\(S \subseteq M_m(\mathbb{C})\) with trace-orthogonal complement \(W = S^\perp\) and any
rectangular matrices \(X, Y \in M_{m \times n}(\mathbb{C})\), the two-sided multiplication
\(\Phi(A) = Y^\dagger A X\) and its trace-bilinear adjoint \(\Psi(C) = X C Y^\dagger\) satisfy
\(\dim_{\mathbb{C}} \Phi(S) + \dim_{\mathbb{C}}(W \cap \operatorname{ran}\Psi) =
\operatorname{rank}(X)\operatorname{rank}(Y)\). -/
theorem finrank_map_add_finrank_inf_range_rect_eq {m n : ℕ}
    (S : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ))
    (X Y : Matrix (Fin m) (Fin n) ℂ) :
    let Φ := rectTwoSidedMul Yᴴ X
    let Ψ := rectTwoSidedMul X Yᴴ
    let W : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ) :=
      (Matrix.traceBilinForm (Fin m)).orthogonal S
    Module.finrank ℂ (S.map Φ) +
        Module.finrank ℂ (W ⊓ LinearMap.range Ψ : Submodule ℂ _) =
      X.rank * Y.rank := by
  intro Φ Ψ W
  let Bform := Matrix.traceBilinForm (Fin m)
  have hNondeg : Bform.Nondegenerate := Matrix.traceBilinForm_nondegenerate
  have hRefl : Bform.IsRefl := traceBilinForm_isRefl
  have hadj : ∀ (A : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin n) (Fin n) ℂ),
      (Ψ C * A).trace = (C * Φ A).trace := fun A C ↦ by
    change (X * C * Yᴴ * A).trace = (C * (Yᴴ * A * X)).trace
    calc (X * C * Yᴴ * A).trace
        = (X * (C * Yᴴ * A)).trace := by simp only [Matrix.mul_assoc]
      _ = (C * Yᴴ * A * X).trace := Matrix.trace_mul_comm _ _
      _ = (C * (Yᴴ * A * X)).trace := by simp only [Matrix.mul_assoc]
  have horth_rangeΨ : Bform.orthogonal (LinearMap.range Ψ) = LinearMap.ker Φ := by
    ext A; rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker]
    constructor
    · intro h
      refine (Matrix.trace_mul_right_eq_zero_iff (Φ A)).mp fun C ↦ ?_
      rw [Matrix.trace_mul_comm, ← hadj A C]; exact h (Ψ C) ⟨C, rfl⟩
    · rintro hA _ ⟨C, rfl⟩
      rw [Matrix.traceBilinForm_apply, hadj A C, hA, Matrix.mul_zero, Matrix.trace_zero]
  have horth_kerΦ : Bform.orthogonal (LinearMap.ker Φ) = LinearMap.range Ψ := by
    rw [← horth_rangeΨ, LinearMap.BilinForm.orthogonal_orthogonal hNondeg hRefl]
  have hW₂_eq : W ⊓ LinearMap.range Ψ = Bform.orthogonal (S ⊔ LinearMap.ker Φ) := by
    ext Z
    simp only [W, Bform, ← horth_kerΦ, Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · rintro ⟨h1, h2⟩ M hM
      obtain ⟨M₁, hM₁, M₂, hM₂, rfl⟩ := Submodule.mem_sup.mp hM
      rw [map_add, LinearMap.add_apply, h1 M₁ hM₁, h2 M₂ hM₂, add_zero]
    · intro h
      exact ⟨fun M hM ↦ h M (Submodule.mem_sup_left hM),
        fun M hM ↦ h M (Submodule.mem_sup_right hM)⟩
  have h1 := finrank_map_add_inf_ker S Φ
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.ker Φ)
  have h3 : Module.finrank ℂ (W ⊓ LinearMap.range Ψ : Submodule ℂ _) +
      Module.finrank ℂ (S ⊔ LinearMap.ker Φ : Submodule ℂ _) =
      Module.finrank ℂ (Matrix (Fin m) (Fin m) ℂ) := by
    have ho := LinearMap.BilinForm.finrank_orthogonal hNondeg (S ⊔ LinearMap.ker Φ)
    have hle := Submodule.finrank_le (S ⊔ LinearMap.ker Φ)
    rw [hW₂_eq]; omega
  have h4 := LinearMap.finrank_range_add_finrank_ker Φ
  have hΦ_rank : Module.finrank ℂ (LinearMap.range Φ) = X.rank * Y.rank := by
    rw [finrank_range_rectTwoSidedMul Yᴴ X, Matrix.rank_conjTranspose, mul_comm]
  omega

/-! ### Minor characterization of matrix rank -/

private lemma det_mul_eq_zero_of_lt {A : Type*} [CommRing A] {r : ℕ}
    (P : Matrix (Fin (r + 1)) (Fin r) A) (Q : Matrix (Fin r) (Fin (r + 1)) A) :
    (P * Q).det = 0 := by
  let P' : Matrix (Fin (r + 1)) (Fin (r + 1)) A :=
    Matrix.of fun i j ↦ Fin.lastCases (0 : A) (P i) j
  let Q' : Matrix (Fin (r + 1)) (Fin (r + 1)) A :=
    Matrix.of fun i j ↦ Fin.lastCases (0 : A) (fun k ↦ Q k j) i
  have hmul : P' * Q' = P * Q := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, P', Q', Matrix.of_apply,
      Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero]
  have hP'0 : P'.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last r) fun i ↦ by
      simp only [P', Matrix.of_apply, Fin.lastCases_last]
  rw [← hmul, Matrix.det_mul, hP'0, zero_mul]

private lemma exists_linearIndependent_cols_of_le_rank {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} (hk : k ≤ A.rank) :
    ∃ col : Fin k → Fin n, LinearIndependent ℂ (A.submatrix id col).col := by
  classical
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' ℂ A.col
  have : Finite κ := Finite.of_injective a ha_inj
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = A.rank := by
    rw [← Matrix.finrank_span_range_col, ← hspan, ← finrank_span_eq_card hli]
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let f : Fin k → κ := fun t ↦ e ⟨t.val, by omega⟩
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦
    Fin.ext (congrArg (fun x : Fin (Fintype.card κ) ↦ x.val) (e.injective h))
  refine ⟨a ∘ f, ?_⟩
  have hcol : (A.submatrix id (a ∘ f)).col = (A.col ∘ a) ∘ f := by ext t i; rfl
  rw [hcol]
  exact hli.comp f hf_inj

private lemma exists_submatrix_det_ne_zero_of_lt_rank {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} (hr : r < A.rank) :
    ∃ (row : Fin (r + 1) → Fin m) (col : Fin (r + 1) → Fin n),
      (A.submatrix row col).det ≠ 0 := by
  obtain ⟨col, hcol⟩ := exists_linearIndependent_cols_of_le_rank (A := A) (k := r + 1) (by omega)
  let A' : Matrix (Fin m) (Fin (r + 1)) ℂ := A.submatrix id col
  have hA'T_rank : (A'ᵀ).rank = r + 1 := by
    have hli_row : LinearIndependent ℂ (A'ᵀ).row := hcol
    simpa only [Fintype.card_fin] using hli_row.rank_matrix
  obtain ⟨row, hrow⟩ := exists_linearIndependent_cols_of_le_rank (A := A'ᵀ) (k := r + 1)
    (le_of_eq hA'T_rank.symm)
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := A.submatrix row col
  have hBrow : LinearIndependent ℂ B.row := by
    have hEq : B.row = ((A'ᵀ).submatrix id row).col := by ext i j; rfl
    rw [hEq]; exact hrow
  have hBrank : B.rank = Fintype.card (Fin (r + 1)) := hBrow.rank_matrix
  have hsurj : B.mulVec.Surjective := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hBrank
  have hrange : LinearMap.range B.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  obtain ⟨g, hg⟩ := B.mulVecLin.exists_rightInverse_of_surjective hrange
  let C : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := LinearMap.toMatrix' g
  have hC_apply : ∀ v : Fin (r + 1) → ℂ, C *ᵥ v = g v := fun v ↦ by simp [C]
  have hBC : B * C = 1 := by
    ext i j
    have hvec : (B * C) *ᵥ Pi.single j (1 : ℂ) = Pi.single j (1 : ℂ) := by
      rw [← Matrix.mulVec_mulVec, hC_apply]
      exact congrArg (fun f ↦ f (Pi.single j (1 : ℂ))) hg
    have h1 := congrFun hvec i
    simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  refine ⟨row, col, fun hdet0 ↦ ?_⟩
  have h1 := congrArg Matrix.det hBC
  rw [Matrix.det_mul, Matrix.det_one, hdet0, zero_mul] at h1
  exact zero_ne_one h1

/-! ### Determinantal ideal prime chain and sharp rank-avoiding subspace bound -/

private abbrev ParamIdx (m n r : ℕ) :=
  (Fin (m - r) × Fin r) ⊕ ((Fin r × Fin (n - r)) ⊕ (Fin r × Fin r))

private lemma prime_chain_height_ge {A : Type*} [CommRing A] {N : ℕ}
    (p : Fin (N + 1) → Ideal A) (hprime : ∀ u, (p u).IsPrime)
    (hlt : ∀ u : Fin N, p u.castSucc < p u.succ) :
    (N : ENat) ≤ (p (Fin.last N)).height := by
  induction N with
  | zero => exact bot_le
  | succ k ih =>
    have hsub := ih (fun u ↦ p u.castSucc) (fun u ↦ hprime u.castSucc)
      (fun u ↦ hlt u.castSucc)
    have hstep : (p (Fin.last k).castSucc).height + 1 ≤ (p (Fin.last (k + 1))).height := by
      have := hprime (Fin.last k).castSucc
      have := hprime (Fin.last (k + 1))
      exact Ideal.height_add_one_le_of_lt_of_isPrime (hlt (Fin.last k))
    have hcast : ((k + 1 : ℕ) : ENat) = (k : ENat) + 1 := Nat.cast_succ k
    rw [hcast]
    exact (add_le_add hsub le_rfl).trans hstep

private theorem quotient_prime_chain_height_ge {A : Type*} [CommRing A] {N : ℕ} (Pr : Ideal A)
    (qChain : Fin (N + 1) → Ideal A) (hPr_le : ∀ u, Pr ≤ qChain u)
    (hq_prime : ∀ u, (qChain u).IsPrime)
    (hq_strict : ∀ u : Fin N, qChain u.castSucc < qChain u.succ) :
    (N : ENat) ≤ ((qChain (Fin.last N)).map (Ideal.Quotient.mk Pr)).height := by
  let mk : A →+* A ⧸ Pr :=
    Ideal.Quotient.mk Pr
  have hmk_surj : Function.Surjective mk := Ideal.Quotient.mk_surjective
  let barQ : Fin (N + 1) → Ideal (A ⧸ Pr) :=
    fun u ↦ (qChain u).map mk
  have hbarQ_prime : ∀ u, (barQ u).IsPrime := fun u ↦ by
    have := hq_prime u
    exact Ideal.map_isPrime_of_surjective hmk_surj (by rw [Ideal.mk_ker]; exact hPr_le u)
  have hbarQ_strict : ∀ u : Fin N, barQ u.castSucc < barQ u.succ := fun u ↦ by
    refine lt_of_le_of_ne (Ideal.map_mono (hq_strict u).le) fun heq ↦ (hq_strict u).ne ?_
    have hcomap := congrArg (Ideal.comap mk) heq
    rw [Ideal.comap_map_of_surjective mk hmk_surj, Ideal.comap_map_of_surjective mk hmk_surj,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr (hPr_le u.castSucc), sup_eq_left.mpr (hPr_le u.succ)] at hcomap
    exact hcomap
  have hheight := prime_chain_height_ge barQ hbarQ_prime hbarQ_strict
  exact hheight

private theorem vanishingIdeal_eq_ker_at_zero {m n : ℕ} {ι : Type}
    (ψ : MvPolynomial (Fin m × Fin n) ℂ →ₐ[ℂ] MvPolynomial ι ℂ)
    (hψ : ∀ (i : Fin m) (j : Fin n), ψ (MvPolynomial.X (i, j)) = 0) :
    RingHom.ker ψ.toRingHom =
      MvPolynomial.vanishingIdeal ℂ ({0} : Set (Fin m × Fin n → ℂ)) := by
  have hψ_zero : ψ = (Algebra.ofId ℂ (MvPolynomial ι ℂ)).comp
      (MvPolynomial.aeval (0 : Fin m × Fin n → ℂ)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, Pi.zero_apply, map_zero] using hψ i j
  rw [hψ_zero]
  ext f
  rw [RingHom.mem_ker, MvPolynomial.mem_vanishingIdeal_singleton_iff]
  change MvPolynomial.C (MvPolynomial.aeval (0 : Fin m × Fin n → ℂ) f) = 0 ↔ _
  exact MvPolynomial.C_eq_zero

private noncomputable def clearParameters {ι : Type} {N : ℕ} (eIdx : ι ≃ Fin N)
    (u : Fin (N + 1)) : MvPolynomial (Option ι) ℂ →ₐ[ℂ] MvPolynomial (Option ι) ℂ :=
  MvPolynomial.aeval fun o ↦
    match o with
    | none => MvPolynomial.X none
    | some p => if (eIdx p).val < u.val then 0 else MvPolynomial.X (some p)

private theorem clearParameters_succ_comp {ι : Type} {N : ℕ} (eIdx : ι ≃ Fin N) (u : Fin N) :
    (clearParameters eIdx u.succ).comp (clearParameters eIdx u.castSucc) =
      clearParameters eIdx u.succ := by
  apply MvPolynomial.algHom_ext
  rintro (_ | p)
  · simp only [AlgHom.comp_apply, clearParameters, MvPolynomial.aeval_X]
  · simp only [AlgHom.comp_apply, clearParameters, MvPolynomial.aeval_X,
      Fin.val_castSucc, Fin.val_succ]
    by_cases h : (eIdx p).val < u.val
    · have h' : (eIdx p).val < u.val + 1 := by omega
      simp only [h, h', ↓reduceIte, map_zero]
    · simp only [h, ↓reduceIte, MvPolynomial.aeval_X]

private lemma determinantal_prime_height_ge {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n) :
    let φ : MvPolynomial (Fin m × Fin n) ℂ →ₐ[ℂ]
        MvPolynomial ((Fin m × Fin r) ⊕ (Fin r × Fin n)) ℂ :=
      MvPolynomial.aeval fun p ↦
        ∑ k : Fin r, MvPolynomial.X (Sum.inl (p.1, k)) * MvPolynomial.X (Sum.inr (k, p.2))
    let Pr : Ideal (MvPolynomial (Fin m × Fin n) ℂ) := RingHom.ker φ.toRingHom
    let m₀ : Ideal (MvPolynomial (Fin m × Fin n) ℂ) :=
      MvPolynomial.vanishingIdeal ℂ ({0} : Set (Fin m × Fin n → ℂ))
    (((m - r) * r + (r * (n - r) + r * r) : ℕ) : ENat) ≤
      (m₀.map (Ideal.Quotient.mk Pr)).height := by
  classical
  intro φ Pr m₀
  let N : ℕ := (m - r) * r + (r * (n - r) + r * r)
  let eIdx : ParamIdx m n r ≃ Fin N :=
    (Equiv.sumCongr finProdFinEquiv
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv
  let tVar : MvPolynomial (Option (ParamIdx m n r)) ℂ := MvPolynomial.X none
  have htVar_ne : tVar ≠ 0 := MvPolynomial.X_ne_zero none
  let σ₀ : MvPolynomial ((Fin m × Fin r) ⊕ (Fin r × Fin n)) ℂ →ₐ[ℂ]
      MvPolynomial (Option (ParamIdx m n r)) ℂ :=
    MvPolynomial.aeval fun s ↦
      match s with
      | Sum.inl (i, k) =>
          if hi : i.val < r then
            if i.val = k.val then tVar else 0
          else
            MvPolynomial.X (some (Sum.inl (⟨i.val - r, by omega⟩, k)))
      | Sum.inr (k, j) =>
          if hj : j.val < r then
            MvPolynomial.X (some (Sum.inr (Sum.inr (k, ⟨j.val, hj⟩))))
          else
            MvPolynomial.X (some (Sum.inr (Sum.inl (k, ⟨j.val - r, by omega⟩))))
  let kill := clearParameters eIdx
  let ψ : Fin (N + 1) →
      (MvPolynomial (Fin m × Fin n) ℂ →ₐ[ℂ] MvPolynomial (Option (ParamIdx m n r)) ℂ) :=
    fun u ↦ (kill u).comp (σ₀.comp φ)
  let qChain : Fin (N + 1) → Ideal (MvPolynomial (Fin m × Fin n) ℂ) :=
    fun u ↦ RingHom.ker (ψ u).toRingHom
  have hPr_le : ∀ u, Pr ≤ qChain u := fun u f hf ↦ by
    change ψ u f = 0
    have hφ0 : φ f = 0 := hf
    simp [ψ, hφ0]
  have hq_prime : ∀ u, (qChain u).IsPrime := fun u ↦ RingHom.ker_isPrime (ψ u).toRingHom
  have hkill_comp : ∀ u : Fin N, (kill u.succ).comp (kill u.castSucc) = kill u.succ :=
    clearParameters_succ_comp eIdx
  have hq_mono : ∀ u : Fin N, qChain u.castSucc ≤ qChain u.succ := fun u f hf ↦ by
    change ψ u.succ f = 0
    have hψ : ψ u.succ = (kill u.succ).comp (ψ u.castSucc) := by
      simp only [ψ, ← AlgHom.comp_assoc, hkill_comp u]
    have hf0 : ψ u.castSucc f = 0 := hf
    rw [hψ, AlgHom.comp_apply, hf0, map_zero]
  have hψ_top_left : ∀ (u : Fin (N + 1)) (i j : Fin r),
      ψ u (MvPolynomial.X (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)) =
        tVar * kill u (MvPolynomial.X (some (Sum.inr (Sum.inr (i, j))))) := fun u i j ↦ by
    simp only [ψ, AlgHom.comp_apply, φ, MvPolynomial.aeval_X, map_sum, map_mul, σ₀,
      show i.val < r from i.isLt, show j.val < r from j.isLt, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, kill, tVar, clearParameters, MvPolynomial.aeval_X]
    · intro k _ hki
      have hne : i.val ≠ k.val := fun h ↦ hki (Fin.ext h.symm)
      simp only [hne, ↓reduceIte, map_zero, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hψ_top_right : ∀ (u : Fin (N + 1)) (i : Fin r) (b : Fin (n - r)),
      ψ u (MvPolynomial.X (⟨i.val, by omega⟩, ⟨r + b.val, by omega⟩)) =
        tVar * kill u (MvPolynomial.X (some (Sum.inr (Sum.inl (i, b))))) := fun u i b ↦ by
    have hnot : ¬ r + b.val < r := by omega
    simp only [ψ, AlgHom.comp_apply, φ, MvPolynomial.aeval_X, map_sum, map_mul, σ₀,
      show i.val < r from i.isLt, hnot, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · have hb : (⟨r + b.val - r, by omega⟩ : Fin (n - r)) = b := Fin.ext (by simp)
      simp only [↓reduceIte, kill, tVar, clearParameters, MvPolynomial.aeval_X, hb]
    · intro k _ hki
      have hne : i.val ≠ k.val := fun h ↦ hki (Fin.ext h.symm)
      simp only [hne, ↓reduceIte, map_zero, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hψ_bot_left : ∀ (u : Fin (N + 1)) (a : Fin (m - r)) (j : Fin r),
      ψ u (MvPolynomial.X (⟨r + a.val, by omega⟩, ⟨j.val, by omega⟩)) =
        ∑ k : Fin r,
          kill u (MvPolynomial.X (some (Sum.inl (a, k)))) *
            kill u (MvPolynomial.X (some (Sum.inr (Sum.inr (k, j))))) := fun u a j ↦ by
    have hnot : ¬ r + a.val < r := by omega
    simp only [ψ, AlgHom.comp_apply, φ, MvPolynomial.aeval_X, map_sum, map_mul, σ₀,
      hnot, show j.val < r from j.isLt, ↓reduceDIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 3; ext; simp
  let Q₁ : Matrix (Fin r) (Fin r) (MvPolynomial (Option (ParamIdx m n r)) ℂ) :=
    Matrix.of fun k l ↦ MvPolynomial.X (some (Sum.inr (Sum.inr (k, l))))
  have hdet_tQ₁_ne : (tVar • Q₁).det ≠ 0 := by
    let ev : MvPolynomial (Option (ParamIdx m n r)) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval fun o ↦
      match o with
      | none => (1 : ℂ)
      | some (Sum.inr (Sum.inr (k, l))) => if k = l then (1 : ℂ) else 0
      | some _ => 0
    intro h0
    have hev0 : ev (tVar • Q₁).det = 0 := by rw [h0, map_zero]
    rw [AlgHom.map_det] at hev0
    have hmat : ev.mapMatrix (tVar • Q₁) = (1 : Matrix (Fin r) (Fin r) ℂ) := Matrix.ext fun k l ↦ by
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        ev, tVar, Q₁, Matrix.of_apply, MvPolynomial.aeval_X, one_mul, Matrix.one_apply]
    rw [hmat, Matrix.det_one] at hev0
    exact one_ne_zero hev0
  have heIdx_Y_lt : ∀ y : Fin (m - r) × Fin r, (eIdx (Sum.inl y)).val < (m - r) * r := fun y ↦ by
    simp only [eIdx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
    exact (finProdFinEquiv y).isLt
  have heIdx_Q1_ge : ∀ q1 : Fin r × Fin r,
      (m - r) * r ≤ (eIdx (Sum.inr (Sum.inr q1))).val := fun q1 ↦ by
    simp only [eIdx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right]
    exact Nat.le_add_right _ _
  have hq_strict : ∀ u : Fin N, qChain u.castSucc < qChain u.succ := fun u ↦ by
    refine lt_of_le_of_ne (hq_mono u) fun heq ↦ ?_
    let p : ParamIdx m n r := eIdx.symm u
    have hp_val : (eIdx p).val = u.val := congrArg Fin.val (eIdx.apply_symm_apply u)
    have hkill_cast : kill u.castSucc (MvPolynomial.X (some p)) = MvPolynomial.X (some p) := by
      simp only [kill, clearParameters, MvPolynomial.aeval_X, Fin.val_castSucc,
        hp_val, lt_irrefl, ↓reduceIte]
    have hkill_succ : kill u.succ (MvPolynomial.X (some p)) = 0 := by
      simp only [kill, clearParameters, MvPolynomial.aeval_X, Fin.val_succ,
        hp_val, Nat.lt_succ_self, ↓reduceIte]
    have hwitness : ∃ f : MvPolynomial (Fin m × Fin n) ℂ,
        f ∈ qChain u.succ ∧ f ∉ qChain u.castSucc := by
      rcases hp_def : p with ⟨a, k⟩ | (⟨k, b⟩ | ⟨k, l⟩)
      · have hu_lt : u.val < (m - r) * r := by
          rw [← hp_val, hp_def]; exact heIdx_Y_lt (a, k)
        let X₁₁ : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m × Fin n) ℂ) :=
          Matrix.of fun i j ↦ MvPolynomial.X (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
        let X₂₁ : Matrix (Fin (m - r)) (Fin r) (MvPolynomial (Fin m × Fin n) ℂ) :=
          Matrix.of fun a' j ↦ MvPolynomial.X (⟨r + a'.val, by omega⟩, ⟨j.val, by omega⟩)
        let f : MvPolynomial (Fin m × Fin n) ℂ := (X₂₁ * X₁₁.adjugate) a k
        have hmul_id : ∀ w : Fin (N + 1), w.val ≤ (m - r) * r →
            tVar * ψ w f =
              (tVar • Q₁).det * kill w (MvPolynomial.X (some (Sum.inl (a, k)))) := fun w hw ↦ by
          have hkill_Q1 : ∀ p' q' : Fin r,
              kill w (MvPolynomial.X (some (Sum.inr (Sum.inr (p', q'))))) = Q₁ p' q' :=
            fun p' q' ↦ by
              have hge : w.val ≤ (eIdx (Sum.inr (Sum.inr (p', q')))).val :=
                hw.trans (heIdx_Q1_ge (p', q'))
              simp only [kill, clearParameters, MvPolynomial.aeval_X, Q₁, Matrix.of_apply,
                show ¬ (eIdx (Sum.inr (Sum.inr (p', q')))).val < w.val by omega, ↓reduceIte]
          let Yw : Matrix (Fin (m - r)) (Fin r) (MvPolynomial (Option (ParamIdx m n r)) ℂ) :=
            Matrix.of fun a' s ↦ kill w (MvPolynomial.X (some (Sum.inl (a', s))))
          have hX11_map : (ψ w).mapMatrix X₁₁ = tVar • Q₁ := Matrix.ext fun i j ↦ by
            simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, X₁₁, Matrix.of_apply,
              Matrix.smul_apply, smul_eq_mul, hψ_top_left w i j, hkill_Q1 i j]
          have hX21_map : X₂₁.map (ψ w) = Yw * Q₁ := Matrix.ext fun a' j ↦ by
            simp only [Matrix.map_apply, X₂₁, Matrix.of_apply, hψ_bot_left w a' j,
              Matrix.mul_apply, Yw]
            exact Finset.sum_congr rfl fun s _ ↦ by rw [hkill_Q1 s j]
          have hmap_mul : (X₂₁ * X₁₁.adjugate).map (ψ w) =
              X₂₁.map (ψ w) * (ψ w).mapMatrix X₁₁.adjugate :=
            Matrix.ext fun a' j ↦ by
              simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum,
                map_mul]
          have hmat : tVar • (X₂₁ * X₁₁.adjugate).map (ψ w) = (tVar • Q₁).det • Yw := by
            rw [hmap_mul, AlgHom.map_adjugate, hX11_map, hX21_map, Matrix.mul_assoc,
              ← Matrix.mul_smul, ← Matrix.smul_mul, Matrix.mul_adjugate, Matrix.mul_smul,
              Matrix.mul_one]
          simpa only [f, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Yw, Matrix.of_apply]
            using congrFun (congrFun hmat a) k
        refine ⟨f, ?_, ?_⟩
        · change ψ u.succ f = 0
          have h0 : tVar * ψ u.succ f = 0 := by
            rw [hmul_id u.succ (by simp; omega), ← hp_def, hkill_succ, mul_zero]
          exact (mul_eq_zero.mp h0).resolve_left htVar_ne
        · intro hf_mem
          have hf0 : ψ u.castSucc f = 0 := hf_mem
          have h0 : (tVar • Q₁).det * MvPolynomial.X (some (Sum.inl (a, k))) = 0 := by
            have h1 := hmul_id u.castSucc (by simp; omega)
            rw [hf0, mul_zero, ← hp_def, hkill_cast, hp_def] at h1
            exact h1.symm
          exact mul_ne_zero hdet_tQ₁_ne (MvPolynomial.X_ne_zero _) h0
      · refine ⟨MvPolynomial.X (⟨k.val, by omega⟩, ⟨r + b.val, by omega⟩), ?_, ?_⟩
        · change ψ u.succ (MvPolynomial.X (⟨k.val, by omega⟩, ⟨r + b.val, by omega⟩)) = 0
          rw [hψ_top_right u.succ k b, ← hp_def, hkill_succ, mul_zero]
        · intro hf_mem
          have hf0 : ψ u.castSucc (MvPolynomial.X (⟨k.val, by omega⟩, ⟨r + b.val, by omega⟩)) = 0 :=
            hf_mem
          rw [hψ_top_right u.castSucc k b, ← hp_def, hkill_cast] at hf0
          exact mul_ne_zero htVar_ne (MvPolynomial.X_ne_zero (some p)) hf0
      · refine ⟨MvPolynomial.X (⟨k.val, by omega⟩, ⟨l.val, by omega⟩), ?_, ?_⟩
        · change ψ u.succ (MvPolynomial.X (⟨k.val, by omega⟩, ⟨l.val, by omega⟩)) = 0
          rw [hψ_top_left u.succ k l, ← hp_def, hkill_succ, mul_zero]
        · intro hf_mem
          have hf0 : ψ u.castSucc (MvPolynomial.X (⟨k.val, by omega⟩, ⟨l.val, by omega⟩)) = 0 :=
            hf_mem
          rw [hψ_top_left u.castSucc k l, ← hp_def, hkill_cast] at hf0
          exact mul_ne_zero htVar_ne (MvPolynomial.X_ne_zero (some p)) hf0
    obtain ⟨f, hf_succ, hf_not⟩ := hwitness
    exact hf_not (heq.symm ▸ hf_succ)
  have hlast_eq : qChain (Fin.last N) = m₀ := by
    apply vanishingIdeal_eq_ker_at_zero
    intro i j
    simp only [ψ, AlgHom.comp_apply, φ, MvPolynomial.aeval_X, map_sum, map_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hQ0 : kill (Fin.last N) (σ₀ (MvPolynomial.X (Sum.inr (k, j)))) = 0 := by
      simp only [σ₀, MvPolynomial.aeval_X]
      split_ifs <;> simp only [kill, clearParameters, MvPolynomial.aeval_X, Fin.val_last,
        Fin.is_lt, ↓reduceIte]
    rw [hQ0, mul_zero]
  simpa only [hlast_eq] using quotient_prime_chain_height_ge Pr qChain hPr_le hq_prime hq_strict

/-- **Sharp complex determinantal rank-avoiding subspace bound (Flanders 1962; Westwick 1987).**
Over \(\mathbb{C}\), for any \(m, n, r \in \mathbb{N}\) and any complex subspace
\(U \subseteq M_{m \times n}(\mathbb{C})\) whose nonzero elements all satisfy
\(\operatorname{rank}(M) > r\), \(\dim_{\mathbb{C}} U \le (m - r)(n - r)\) (with truncated
subtraction when \(r \ge m\) or \(r \ge n\), in which case \(U = \{0\}\)). -/
theorem finrank_le_mul_sub_of_forall_rank_gt {m n r : ℕ}
    (U : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ))
    (hU : ∀ M ∈ U, M ≠ 0 → r < M.rank) :
    Module.finrank ℂ U ≤ (m - r) * (n - r) := by
  classical
  by_cases hrm : m ≤ r
  · have hbot : U = ⊥ := by
      rw [eq_bot_iff]; intro M hM
      rw [Submodule.mem_bot]; by_contra hne
      have h1 := hU M hM hne
      have h2 : M.rank ≤ m := Matrix.rank_le_height M
      omega
    rw [hbot, finrank_bot]; exact Nat.zero_le _
  by_cases hrn : n ≤ r
  · have hbot : U = ⊥ := by
      rw [eq_bot_iff]; intro M hM
      rw [Submodule.mem_bot]; by_contra hne
      have h1 := hU M hM hne
      have h2 : M.rank ≤ n := Matrix.rank_le_width M
      omega
    rw [hbot, finrank_bot]; exact Nat.zero_le _
  push Not at hrm hrn
  let φ : MvPolynomial (Fin m × Fin n) ℂ →ₐ[ℂ]
      MvPolynomial ((Fin m × Fin r) ⊕ (Fin r × Fin n)) ℂ :=
    MvPolynomial.aeval fun p ↦
      ∑ k : Fin r, MvPolynomial.X (Sum.inl (p.1, k)) * MvPolynomial.X (Sum.inr (k, p.2))
  let Pr : Ideal (MvPolynomial (Fin m × Fin n) ℂ) := RingHom.ker φ.toRingHom
  let m₀ : Ideal (MvPolynomial (Fin m × Fin n) ℂ) :=
    MvPolynomial.vanishingIdeal ℂ ({0} : Set (Fin m × Fin n → ℂ))
  have hPr_le_m₀ : Pr ≤ m₀ := fun f hf ↦ by
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    have hcomp : (MvPolynomial.aeval (0 : (Fin m × Fin r) ⊕ (Fin r × Fin n) → ℂ)).comp φ =
        MvPolynomial.aeval (0 : Fin m × Fin n → ℂ) := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩
      simp [φ]
    have hφ0 : φ f = 0 := hf
    rw [← hcomp, AlgHom.comp_apply, hφ0, map_zero]
  let V := Matrix (Fin m) (Fin n) ℂ ⧸ U
  let s : ℕ := Module.finrank ℂ V
  have hs_add : s + Module.finrank ℂ U = m * n := by
    have h := Submodule.finrank_quotient_add_finrank U
    have htot : Module.finrank ℂ (Matrix (Fin m) (Fin n) ℂ) = m * n := by
      rw [Module.finrank_matrix]; simp
    exact h.trans htot
  let b : Module.Basis (Fin s) ℂ V := Module.finBasis ℂ V
  let L : Fin s → (Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] ℂ) := fun t ↦
    (FunLike.evalLinearMap _ _ t).comp (b.repr.toLinearMap.comp U.mkQ)
  let ℓ : Fin s → MvPolynomial (Fin m × Fin n) ℂ := fun t ↦
    ∑ i : Fin m, ∑ j : Fin n,
      MvPolynomial.C (L t (Matrix.single i j (1 : ℂ))) * MvPolynomial.X (i, j)
  have haeval_ℓ : ∀ (t : Fin s) (A : Matrix (Fin m) (Fin n) ℂ),
      MvPolynomial.aeval (Function.uncurry A) (ℓ t) = L t A := fun t A ↦ by
    have hdecomp : A = ∑ i : Fin m, ∑ j : Fin n, A i j • Matrix.single i j (1 : ℂ) := by
      ext a c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro j _ hj; simp [hj]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hi]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    conv_rhs => rw [hdecomp]
    simp only [ℓ, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply, LinearMap.map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hℓ_mem_m₀ : ∀ t : Fin s, ℓ t ∈ m₀ := fun t ↦ by
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    have h0 : (0 : Fin m × Fin n → ℂ) = Function.uncurry (0 : Matrix (Fin m) (Fin n) ℂ) := by
      funext ⟨i, j⟩; rfl
    rw [h0, haeval_ℓ t 0, map_zero]
  let J : Ideal (MvPolynomial (Fin m × Fin n) ℂ) := Pr ⊔ Ideal.span (Set.range ℓ)
  have hzeroLocus : MvPolynomial.zeroLocus ℂ J = {0} := by
    ext x
    simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      let A : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j ↦ x (i, j)
      have hxA : Function.uncurry A = x := by funext ⟨i, j⟩; rfl
      have hAU : A ∈ U := by
        rw [← Submodule.Quotient.mk_eq_zero]
        apply b.repr.injective
        rw [map_zero]
        ext t
        have hℓJ : ℓ t ∈ J := Ideal.mem_sup_right (Ideal.subset_span ⟨t, rfl⟩)
        have hval := hx (ℓ t) hℓJ
        rw [← hxA, haeval_ℓ t A] at hval
        exact hval
      have hrank_le : A.rank ≤ r := by
        by_contra hgt
        push Not at hgt
        obtain ⟨row, col, hdet_ne⟩ := exists_submatrix_det_ne_zero_of_lt_rank hgt
        let Xmat : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) ℂ) :=
          Matrix.of fun i j ↦ MvPolynomial.X (i, j)
        let minorP : MvPolynomial (Fin m × Fin n) ℂ := (Xmat.submatrix row col).det
        have hminor_mem : minorP ∈ Pr := by
          change φ minorP = 0
          rw [AlgHom.map_det]
          let Psub : Matrix (Fin (r + 1)) (Fin r)
              (MvPolynomial ((Fin m × Fin r) ⊕ (Fin r × Fin n)) ℂ) :=
            Matrix.of fun a k ↦ MvPolynomial.X (Sum.inl (row a, k))
          let Qsub : Matrix (Fin r) (Fin (r + 1))
              (MvPolynomial ((Fin m × Fin r) ⊕ (Fin r × Fin n)) ℂ) :=
            Matrix.of fun k c ↦ MvPolynomial.X (Sum.inr (k, col c))
          have hfac : φ.mapMatrix (Xmat.submatrix row col) = Psub * Qsub :=
            Matrix.ext fun a c ↦ by
              simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, Xmat,
                Matrix.of_apply, φ, MvPolynomial.aeval_X, Matrix.mul_apply, Psub, Qsub]
          rw [hfac]
          exact det_mul_eq_zero_of_lt Psub Qsub
        have heval_minor : MvPolynomial.aeval x minorP = (A.submatrix row col).det := by
          rw [AlgHom.map_det]
          congr 1; exact Matrix.ext fun a c ↦ by simp [Xmat, A]
        exact hdet_ne (heval_minor.symm.trans (hx minorP (Ideal.mem_sup_left hminor_mem)))
      have hA0 : A = 0 := by
        by_contra hAne
        exact absurd (hU A hAU hAne) (by omega)
      rw [← hxA, hA0]; funext ⟨i, j⟩; rfl
    · rintro rfl f hf
      have hJ_le : J ≤ m₀ := sup_le hPr_le_m₀ (Ideal.span_le.mpr <| by
        rintro _ ⟨t, rfl⟩; exact hℓ_mem_m₀ t)
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff 0 f).mp (hJ_le hf)
  have hrad : J.radical = m₀ := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J, hzeroLocus]
  let mk : MvPolynomial (Fin m × Fin n) ℂ →+* MvPolynomial (Fin m × Fin n) ℂ ⧸ Pr :=
    Ideal.Quotient.mk Pr
  have hmk_surj : Function.Surjective mk := Ideal.Quotient.mk_surjective
  let gens : Finset (MvPolynomial (Fin m × Fin n) ℂ ⧸ Pr) :=
    Finset.univ.image fun t : Fin s ↦ mk (ℓ t)
  have hbar_m₀_prime : (m₀.map mk).IsPrime :=
    Ideal.map_isPrime_of_surjective hmk_surj (by rw [Ideal.mk_ker]; exact hPr_le_m₀)
  have hmin : m₀.map mk ∈
      (Ideal.span (gens : Set (MvPolynomial (Fin m × Fin n) ℂ ⧸ Pr))).minimalPrimes := by
    refine ⟨⟨hbar_m₀_prime, ?_⟩, ?_⟩
    · rw [Ideal.span_le]
      intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨t, _, rfl⟩
      exact Ideal.mem_map_of_mem mk (hℓ_mem_m₀ t)
    · rintro P ⟨hP_prime, hgens_le⟩ _
      rw [Ideal.map_le_iff_le_comap]
      have hJ_le_comap : J ≤ P.comap mk := by
        refine sup_le ?_ ?_
        · intro f hf
          rw [Ideal.mem_comap]
          have h0 : mk f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
          rw [h0]; exact P.zero_mem
        · rw [Ideal.span_le]
          rintro _ ⟨t, rfl⟩
          exact hgens_le (Ideal.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
      have hrad_le : J.radical ≤ P.comap mk :=
        (hP_prime.comap mk).isRadical.radical_le_iff.mpr hJ_le_comap
      rwa [hrad] at hrad_le
  have hheight_le : (m₀.map mk).height ≤ (s : ENat) := by
    have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
    have hcard : gens.card ≤ s := (Finset.card_image_le).trans_eq (Fintype.card_fin s)
    exact h1.trans (Nat.cast_le.mpr hcard)
  have hheight_ge : (((m - r) * r + (r * (n - r) + r * r) : ℕ) : ENat) ≤ (m₀.map mk).height :=
    determinantal_prime_height_ge (le_of_lt hrm) (le_of_lt hrn)
  have hN_le_s : (m - r) * r + (r * (n - r) + r * r) ≤ s :=
    Nat.cast_le.mp (hheight_ge.trans hheight_le)
  have hN_add : (m - r) * r + (r * (n - r) + r * r) + (m - r) * (n - r) = m * n := by
    zify [le_of_lt hrm, le_of_lt hrn]
    ring
  omega

/-! ### Rank-preserving compression of two-sided matrix ranges -/

private lemma exists_rect_col_factor_of_rank {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) :
    ∃ (P : Matrix (Fin p) (Fin A.rank) ℂ) (PL : Matrix (Fin A.rank) (Fin p) ℂ),
      P * (PL * A) = A := by
  let R := LinearMap.range A.mulVecLin
  let b : Module.Basis (Fin A.rank) ℂ R :=
    Module.finBasisOfFinrankEq ℂ R (Matrix.finrank_range_mulVecLin A)
  let P : Matrix (Fin p) (Fin A.rank) ℂ := Matrix.of fun i α ↦ (b α : Fin p → ℂ) i
  have hP_mulVec : ∀ y : Fin A.rank → ℂ,
      P *ᵥ y = ∑ α : Fin A.rank, y α • (b α : Fin p → ℂ) := fun y ↦ by
    funext i
    simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  have hP_ker : LinearMap.ker P.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro y hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hP_mulVec] at hy
    have hsum : ∑ α : Fin A.rank, y α • b α = 0 := Subtype.ext (by simpa using hy)
    funext α
    exact Fintype.linearIndependent_iff.mp b.linearIndependent y hsum α
  obtain ⟨g, hg⟩ := P.mulVecLin.exists_leftInverse_of_injective hP_ker
  let PL : Matrix (Fin A.rank) (Fin p) ℂ := LinearMap.toMatrix' g
  have hPL_apply : ∀ v : Fin p → ℂ, PL *ᵥ v = g v := fun v ↦ by simp [PL]
  refine ⟨P, PL, ?_⟩
  ext i j
  let w : R := ⟨A *ᵥ Pi.single j (1 : ℂ), ⟨Pi.single j 1, rfl⟩⟩
  let y : Fin A.rank → ℂ := fun α ↦ b.repr w α
  have hPy : P *ᵥ y = A *ᵥ Pi.single j (1 : ℂ) := by
    rw [hP_mulVec]
    have hsum := congrArg Subtype.val (b.sum_repr w)
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, y, w] using hsum
  have hvec : (P * (PL * A)) *ᵥ Pi.single j (1 : ℂ) = A *ᵥ Pi.single j (1 : ℂ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hPy, hPL_apply]
    have hgy : g (P *ᵥ y) = y := congrArg (fun f ↦ f y) hg
    rw [hgy]
  simpa [Matrix.mulVec_single_one] using congrFun hvec i

/-- **Rank-preserving compression of rectangular two-sided matrix ranges.** Every complex subspace
\(U \subseteq \operatorname{ran}(C \mapsto A C B)\) of \(M_{p \times s}(\mathbb{C})\) whose
nonzero elements have rank exceeding \(t\) compresses injectively to a subspace
\(V \subseteq M_{\operatorname{rank}(A) \times \operatorname{rank}(B)}(\mathbb{C})\) of the same
dimension whose nonzero elements also have rank exceeding \(t\). -/
theorem exists_rank_preserving_submodule_of_le_range_rectTwoSidedMul {p q r s t : ℕ}
    {A : Matrix (Fin p) (Fin q) ℂ} {B : Matrix (Fin r) (Fin s) ℂ}
    {U : Submodule ℂ (Matrix (Fin p) (Fin s) ℂ)}
    (hU_le : U ≤ LinearMap.range (rectTwoSidedMul A B))
    (hU_rank : ∀ M ∈ U, M ≠ 0 → t < M.rank) :
    ∃ V : Submodule ℂ (Matrix (Fin A.rank) (Fin B.rank) ℂ),
      Module.finrank ℂ V = Module.finrank ℂ U ∧ ∀ M ∈ V, M ≠ 0 → t < M.rank := by
  obtain ⟨P, PL, hP⟩ := exists_rect_col_factor_of_rank A
  obtain ⟨Q, QL, hQ⟩ := exists_rect_col_factor_of_rank Bᵀ
  let eB : Fin B.rank ≃ Fin (Bᵀ).rank := finCongr (Matrix.rank_transpose B).symm
  let R : Matrix (Fin B.rank) (Fin s) ℂ := Qᵀ.submatrix eB id
  let RR : Matrix (Fin s) (Fin B.rank) ℂ := QLᵀ.submatrix id eB
  have hRR_mul : RR * R = (Q * QL)ᵀ := by
    ext i j
    simp only [RR, R, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    rw [eB.sum_comp fun β ↦ QL β i * Q j β]
    exact Finset.sum_congr rfl fun β _ ↦ mul_comm _ _
  have hB : B * (RR * R) = B := by
    rw [hRR_mul]
    have ht := congrArg Matrix.transpose hQ
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using ht
  let f : Matrix (Fin p) (Fin s) ℂ →ₗ[ℂ] Matrix (Fin A.rank) (Fin B.rank) ℂ :=
    rectTwoSidedMul PL RR
  have hrec : ∀ Z ∈ U, P * f Z * R = Z := fun Z hZU ↦ by
    obtain ⟨C, rfl⟩ := hU_le hZU
    change P * (PL * (A * C * B) * RR) * R = A * C * B
    calc P * (PL * (A * C * B) * RR) * R
        = (P * (PL * A)) * C * (B * (RR * R)) := by simp only [Matrix.mul_assoc]
      _ = A * C * B := by rw [hP, hB]
  refine ⟨U.map f, finrank_map_of_forall_eq_zero f U fun Z hZU h0 ↦ ?_, ?_⟩
  · rw [← hrec Z hZU, h0, Matrix.mul_zero, Matrix.zero_mul]
  · rintro _ ⟨Z, hZU, rfl⟩ hne
    have hZne : Z ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hle : Z.rank ≤ (f Z).rank := by
      have h := (Matrix.rank_mul_le_left (P * f Z) R).trans (Matrix.rank_mul_le_right P (f Z))
      rwa [hrec Z hZU] at h
    exact (hU_rank Z hZU hZne).trans_le hle

/-! ### Sharp rank-avoiding bound inside two-sided matrix ranges -/

/-- **Sharp rank-avoiding dimension bound inside a rectangular two-sided matrix range.**
If \(U \subseteq \operatorname{ran}(C \mapsto A C B)\) in \(M_{p \times s}(\mathbb{C})\) satisfies
\(\operatorname{rank}(M) > t\) for every nonzero \(M \in U\), then
\(\dim_{\mathbb{C}} U \le (\operatorname{rank}(A) - t)(\operatorname{rank}(B) - t)\). -/
theorem finrank_le_mul_sub_of_le_range_rectTwoSidedMul {p q r s t : ℕ}
    {A : Matrix (Fin p) (Fin q) ℂ} {B : Matrix (Fin r) (Fin s) ℂ}
    {U : Submodule ℂ (Matrix (Fin p) (Fin s) ℂ)}
    (hU_le : U ≤ LinearMap.range (rectTwoSidedMul A B))
    (hU_rank : ∀ M ∈ U, M ≠ 0 → t < M.rank) :
    Module.finrank ℂ U ≤ (A.rank - t) * (B.rank - t) := by
  obtain ⟨V, hVfin, hVrank⟩ :=
    exists_rank_preserving_submodule_of_le_range_rectTwoSidedMul hU_le hU_rank
  rw [← hVfin]
  exact finrank_le_mul_sub_of_forall_rank_gt V hVrank

/-- **Rank product bound from the two halves of a reshaped witness.** Let
\(X, Y \in M_{m \times n}(\mathbb{C})\) and \(S \subseteq M_m(\mathbb{C})\). If every nonzero
\(Y^\dagger A X\) with \(A \in S\) has rank greater than \(s\), and every nonzero element of
\(S^\perp\) of the form \(X C Y^\dagger\) has rank greater than \(t\), then
\(xy \le (x - s)(y - s) + (x - t)(y - t)\) for \(x = \operatorname{rank}(X)\) and
\(y = \operatorname{rank}(Y)\). -/
theorem rank_mul_rank_le_of_rank_gt {m n s t : ℕ}
    (S : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ)) (X Y : Matrix (Fin m) (Fin n) ℂ)
    (h₁ : ∀ A ∈ S, Yᴴ * A * X ≠ 0 → s < (Yᴴ * A * X).rank)
    (h₂ : ∀ Z ∈ (Matrix.traceBilinForm (Fin m)).orthogonal S,
      Z ∈ LinearMap.range (rectTwoSidedMul X Yᴴ) → Z ≠ 0 → t < Z.rank) :
    X.rank * Y.rank ≤ (X.rank - s) * (Y.rank - s) + (X.rank - t) * (Y.rank - t) := by
  have hsum := finrank_map_add_finrank_inf_range_rect_eq S X Y
  have hY : Yᴴ.rank = Y.rank := Matrix.rank_conjTranspose Y
  have hW₁ := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (t := s)
    (U := S.map (rectTwoSidedMul Yᴴ X)) (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
    (by rintro _ ⟨A, hA, rfl⟩ hne; exact h₁ A hA hne)
  have hW₂ := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (t := t) inf_le_right
    fun Z hZ hne ↦ h₂ Z hZ.1 hZ.2 hne
  rw [hY] at hW₁ hW₂
  simp only at hsum
  nlinarith [Nat.mul_comm (Y.rank - s) (X.rank - s)]

/-- **Low-rank elements of large rectangular slices.** A subspace of the matrices \(A C B\) of
dimension greater than \((\operatorname{rank}(A) - t)_+ (\operatorname{rank}(B) - t)_+\) contains
a nonzero matrix of rank at most \(t\). -/
theorem exists_rank_le_of_lt_finrank_of_le_range_rectTwoSidedMul {p q r s t : ℕ}
    {A : Matrix (Fin p) (Fin q) ℂ} {B : Matrix (Fin r) (Fin s) ℂ}
    {U : Submodule ℂ (Matrix (Fin p) (Fin s) ℂ)}
    (hU_le : U ≤ LinearMap.range (rectTwoSidedMul A B))
    (hU : (A.rank - t) * (B.rank - t) < Module.finrank ℂ U) :
    ∃ M ∈ U, M ≠ 0 ∧ M.rank ≤ t := by
  by_contra! h
  exact absurd (finrank_le_mul_sub_of_le_range_rectTwoSidedMul hU_le h) (not_le.mpr hU)

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- Exact rank-sum identity for a subspace \(S \subseteq M_D(\mathbb{C})\) and two-sided
multiplication \(\Phi(A) = Y^\dagger A X\) with trace adjoint \(\Psi(C) = X C Y^\dagger\):
\(\dim_{\mathbb{C}}(\Phi(S)) + \dim_{\mathbb{C}}(S^\perp \cap \operatorname{ran} \Psi) =
\operatorname{rank}(X)\operatorname{rank}(Y)\). -/
lemma finrank_map_add_finrank_inf_range_eq (S : Submodule ℂ Mat) (X Y : Mat) :
    let Φ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ Yᴴ).comp (LinearMap.mulRight ℂ X)
    let Ψ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ X).comp (LinearMap.mulRight ℂ Yᴴ)
    let W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal S
    Module.finrank ℂ (S.map Φ) + Module.finrank ℂ (W ⊓ LinearMap.range Ψ : Submodule ℂ Mat) =
      X.rank * Y.rank := by
  intro Φ Ψ W
  change Module.finrank ℂ (S.map ((LinearMap.mulLeft ℂ Yᴴ).comp (LinearMap.mulRight ℂ X))) +
      Module.finrank ℂ (W ⊓ LinearMap.range ((LinearMap.mulLeft ℂ X).comp
        (LinearMap.mulRight ℂ Yᴴ)) : Submodule ℂ Mat) = X.rank * Y.rank
  rw [mulLeft_comp_mulRight_eq_rectTwoSidedMul, mulLeft_comp_mulRight_eq_rectTwoSidedMul]
  exact finrank_map_add_finrank_inf_range_rect_eq S X Y

/-- The products \(A X\) with \(A\) in a subspace of \(M_D(\mathbb{C})\) span at most
\(D \operatorname{rank}(X)\) dimensions. -/
lemma finrank_map_mulRight_le (S : Submodule ℂ Mat) (X : Mat) :
    Module.finrank ℂ (S.map (LinearMap.mulRight ℂ X)) ≤ D * X.rank := by
  have h := finrank_range_rectTwoSidedMul (1 : Mat) X
  rw [rank_one_mat] at h
  rw [← h]
  exact Submodule.finrank_mono (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, by simp [rectTwoSidedMul]⟩)

/-- **Sharp rank-avoiding dimension bound inside a two-sided matrix range.** If
\(U \subseteq \operatorname{ran}(C \mapsto A C B)\) in \(M_D(\mathbb{C})\) satisfies
\(\operatorname{rank}(M) > r\) for every nonzero \(M \in U\), then
\(\dim_{\mathbb{C}} U \le (\operatorname{rank}(A) - r)(\operatorname{rank}(B) - r)\). -/
theorem finrank_le_mul_sub_of_le_range_mulLeft_mulRight {A B : Mat} {r : ℕ}
    {U : Submodule ℂ Mat}
    (hU_le : U ≤ LinearMap.range ((LinearMap.mulLeft ℂ A).comp (LinearMap.mulRight ℂ B)))
    (hU_rank : ∀ M ∈ U, M ≠ 0 → r < M.rank) :
    Module.finrank ℂ U ≤ (A.rank - r) * (B.rank - r) := by
  rw [mulLeft_comp_mulRight_eq_rectTwoSidedMul] at hU_le
  exact finrank_le_mul_sub_of_le_range_rectTwoSidedMul hU_le hU_rank

/-- **Large right kernels.** If every nonzero product \(A P\) with \(A\) in the subspace \(U\) has
rank greater than \(t\), then
\(\dim_{\mathbb{C}} U \le \dim_{\mathbb{C}}\{A \in U : A P = 0\} +
(D - t)_+ (\operatorname{rank}(P) - t)_+\). -/
theorem finrank_le_finrank_inf_ker_mulRight_add {P : Mat} {t : ℕ} (U : Submodule ℂ Mat)
    (hU : ∀ A ∈ U, A * P ≠ 0 → t < (A * P).rank) :
    Module.finrank ℂ U ≤
      Module.finrank ℂ (U ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) +
        (D - t) * (P.rank - t) := by
  have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat)) (B := P) (t := t)
    (U := U.map (LinearMap.mulRight ℂ P))
    (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, by simp [rectTwoSidedMul]⟩)
    (by rintro _ ⟨A, hA, rfl⟩ hne; exact hU A hA hne)
  rw [Matrix.rank_one, Fintype.card_fin] at h
  have := finrank_map_add_inf_ker U (LinearMap.mulRight ℂ P)
  omega

end Kraus

end
