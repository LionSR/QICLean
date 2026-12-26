/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Basic
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.ProjectionCompressionCfc
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# General operator convexity and positive-map Jensen inequalities

This module defines operator convexity, operator monotonicity, and operator anti-monotonicity for
real functions on subsets `I ⊆ ℝ`, and proves the general operator-convexity Jensen inequalities
of Wolf's *Quantum Channels & Operations*, Section 5.4:

* Wolf Theorem 5.12 (`Matrix.IsOperatorConvexOn.jensen_unital`): `f(T(A)) ≤ T(f(A))` for any
  operator-convex `f` on `I` and positive unital `T`, proved directly via the spectral isometric
  dilation and the reflection unitary `U = 2 P - 1` without integral representations or Arveson
  extension.
* Wolf Theorem 5.11 (`Matrix.IsOperatorConvexOn.cfc_proj_le`,
  `Matrix.IsOperatorConvexOn.jensen_subunital_add_defect`,
  `Matrix.IsOperatorConvexOn.jensen_subunital`): projection compression inequality (Equation
  (5.25)), subunital positive-map Jensen with explicit defect term (resolving the problem
  following Corollary 5.1), and subunital Jensen under `f 0 ≤ 0` (Equation (5.26)).
* Wolf Theorem 5.10 (`Matrix.eval_zero_nonpos_of_proj_le`,
  `Matrix.jensen_subunital_of_proj_le`, `Matrix.isOperatorConvexOn_of_proj_le`): converse from
  the projection inequality (Equation (5.22)) to `f 0 ≤ 0`, subunital positive-map Jensen
  (Equation (5.23)), and operator convexity.
* Wolf Corollary 5.3(2) (`Matrix.IsOperatorConvexOn.jensen_sum_subunital`): finite-family
  operator Jensen inequality (Equation (5.38)) for positive maps satisfying `∑ i, T i 1 ≤ 1`.

Shared spectral-dilation and block-diagonal lemmas are exported for the companion module
`QICLean.Channel.Convexity.OperatorMonotoneJensen`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace Matrix

/-! ### Definitions and index-type transport -/

/-- A function `f : ℝ → ℝ` is **operator convex** on `I ⊆ ℝ` if for every dimension `d`,
all Hermitian `A, B : Matrix (Fin d) (Fin d) ℂ` with real spectra in `I`, and `t ∈ [0, 1]`,
`cfc f (t • A + (1 - t) • B) ≤ t • cfc f A + (1 - t) • cfc f B`. -/
def IsOperatorConvexOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ),
    A.IsHermitian → B.IsHermitian →
    spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      cfc f (t • A + (1 - t) • B) ≤ t • cfc f A + (1 - t) • cfc f B

/-- A function `f : ℝ → ℝ` is **operator monotone** on `I ⊆ ℝ` if for every dimension `d`,
all Hermitian `A, B : Matrix (Fin d) (Fin d) ℂ` with real spectra in `I` and `A ≤ B`,
`cfc f A ≤ cfc f B`. -/
def IsOperatorMonotoneOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ),
    A.IsHermitian → B.IsHermitian →
    spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
    A ≤ B → cfc f A ≤ cfc f B

/-- A function `f : ℝ → ℝ` is **operator anti-monotone** on `I ⊆ ℝ` if for every finite
dimension `d` and all Hermitian `A, B : Matrix (Fin d) (Fin d) ℂ` with real spectra in `I` and
`A ≤ B`, `cfc f B ≤ cfc f A`. -/
def IsOperatorAntitoneOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ),
    A.IsHermitian → B.IsHermitian →
    spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
    A ≤ B → cfc f B ≤ cfc f A

/-- Operator anti-monotonicity of `f` is equivalent to operator monotonicity of `-f`. -/
theorem isOperatorAntitoneOn_iff_neg (I : Set ℝ) (f : ℝ → ℝ) :
    IsOperatorAntitoneOn I f ↔ IsOperatorMonotoneOn I (fun x ↦ -f x) := by
  constructor <;> intro hf d A B hA hB hspA hspB hAB
  · simpa only [cfc_neg] using neg_le_neg (hf d A B hA hB hspA hspB hAB)
  · have h := hf d A B hA hB hspA hspB hAB
    rw [cfc_neg, cfc_neg] at h
    exact le_of_neg_le_neg h

private lemma spectrum_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (e : m ≃ n) :
    spectrum ℝ (A.submatrix e.symm e.symm) = spectrum ℝ A := by
  let φ : Matrix m m ℂ ≃ₐ[ℝ] Matrix n n ℂ :=
    (Matrix.reindexAlgEquiv ℂ ℂ e).restrictScalars ℝ
  exact AlgEquiv.spectrum_eq φ A

/-- Transport operator convexity from `Fin d` to an arbitrary finite index type. -/
theorem IsOperatorConvexOn.apply {I : Set ℝ} {f : ℝ → ℝ} (hf : IsOperatorConvexOn I f)
    {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cfc f (t • A + (1 - t) • B) ≤ t • cfc f A + (1 - t) • cfc f B := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A' := A.submatrix e.symm e.symm
  let B' := B.submatrix e.symm e.symm
  have hC : (t • A + (1 - t) • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all t)).add (hB.smul (IsSelfAdjoint.all (1 - t)))
  have h := hf (Fintype.card n) A' B' (hA.submatrix e.symm) (hB.submatrix e.symm)
    (by rwa [spectrum_submatrix_equiv]) (by rwa [spectrum_submatrix_equiv]) t ht
  have hcomb : t • A' + (1 - t) • B' = (t • A + (1 - t) • B).submatrix e.symm e.symm := rfl
  rw [hcomb, cfc_submatrix_equiv hC f e, cfc_submatrix_equiv hA f e,
    cfc_submatrix_equiv hB f e] at h
  rw [Matrix.le_iff] at h ⊢
  exact (Matrix.posSemidef_submatrix_equiv e.symm).mp h

/-- Transport operator monotonicity from `Fin d` to an arbitrary finite index type. -/
theorem IsOperatorMonotoneOn.apply {I : Set ℝ} {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn I f)
    {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I) (hAB : A ≤ B) :
    cfc f A ≤ cfc f B := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  have h := hf (Fintype.card n) (A.submatrix e.symm e.symm) (B.submatrix e.symm e.symm)
    (hA.submatrix e.symm) (hB.submatrix e.symm)
    (by rwa [spectrum_submatrix_equiv]) (by rwa [spectrum_submatrix_equiv])
    (Matrix.le_iff.mpr ((Matrix.le_iff.mp hAB).submatrix e.symm))
  rw [cfc_submatrix_equiv hA f e, cfc_submatrix_equiv hB f e] at h
  rw [Matrix.le_iff] at h ⊢
  exact (Matrix.posSemidef_submatrix_equiv e.symm).mp h

/-- Transport operator anti-monotonicity from `Fin d` to an arbitrary finite index type. -/
theorem IsOperatorAntitoneOn.apply {I : Set ℝ} {f : ℝ → ℝ} (hf : IsOperatorAntitoneOn I f)
    {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I) (hAB : A ≤ B) :
    cfc f B ≤ cfc f A := by
  have h := ((isOperatorAntitoneOn_iff_neg I f).mp hf).apply hA hB hspA hspB hAB
  rw [cfc_neg, cfc_neg] at h
  exact le_of_neg_le_neg h

/-! ### Spectral isometric dilations for positive maps -/

/-- A real-valued diagonal matrix is Hermitian. -/
theorem isHermitian_diagonal_ofReal {n : Type*} [DecidableEq n] (g : n → ℝ) :
    (diagonal (fun i ↦ (g i : ℂ))).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]

/-- If an isometry `W` intertwines the Hermitian matrices `Y` and `X`, that is `Y W = W X`, then
compressing `f(Y)` by `W` gives `f(X)`. -/
theorem conjTranspose_mul_cfc_mul_of_intertwine {k n : Type*} [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] {W : Matrix k n ℂ} (hW : Wᴴ * W = 1)
    {Y : Matrix k k ℂ} {X : Matrix n n ℂ} (hY : Y.IsHermitian) (hX : X.IsHermitian)
    (h : Y * W = W * X) (f : ℝ → ℝ) : Wᴴ * cfc f Y * W = cfc f X := by
  rw [Matrix.mul_assoc, ConditionalMovement.QuantumSSA.cfc_intertwine hY hX W h f,
    ← Matrix.mul_assoc, hW, Matrix.one_mul]

private lemma exists_spectral_weights {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ∃ Q : m → Matrix m m ℂ, (∀ i, (Q i).PosSemidef) ∧
      ∀ f : ℝ → ℝ, cfc f A = ∑ i, f (hA.eigenvalues i) • Q i := by
  let U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
  refine ⟨fun i ↦ vecMulVec (U.col i) (star (U.col i)),
    fun i ↦ posSemidef_vecMulVec_self_star _, fun f ↦ ?_⟩
  rw [hA.cfc_eq, hA.cfc_form]
  ext r s
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    Matrix.star_apply, Pi.star_apply, Matrix.col_apply, Complex.real_smul, U]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Dilation of a positive subunital map at one Hermitian matrix, with an arbitrary value `c` of
the diagonal matrix on the defect space. -/
private lemma exists_spectral_dilation {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : IsPositiveMap T) (hSub : T 1 ≤ 1) {A : Matrix m m ℂ} (hA : A.IsHermitian) (c : ℝ) :
    ∃ (W : Matrix ((m × n) ⊕ n) n ℂ) (d : ((m × n) ⊕ n) → ℝ),
      Wᴴ * W = 1 ∧ (∀ k, d k ∈ spectrum ℝ A ∨ d k = c) ∧
      ∀ f : ℝ → ℝ, Wᴴ * cfc f (diagonal (fun k ↦ (d k : ℂ))) * W =
        T (cfc f A) + f c • (1 - T 1) := by
  obtain ⟨Q, hQ, hcfc⟩ := exists_spectral_weights hA
  choose C hC using fun i ↦ CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hT _ (hQ i)).nonneg
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hSub)
  let W : Matrix ((m × n) ⊕ n) n ℂ := of fun x q ↦
    Sum.elim (fun y ↦ C y.1 y.2 q) (fun j ↦ S j q) x
  let d : ((m × n) ⊕ n) → ℝ := Sum.elim (fun x ↦ hA.eigenvalues x.1) fun _ ↦ c
  have hW (f : ℝ → ℝ) : Wᴴ * cfc f (diagonal (fun k ↦ (d k : ℂ))) * W =
      T (cfc f A) + f c • (1 - T 1) := by
    rw [cfc_diagonal d f ((Set.finite_range d).continuousOn f), hcfc f, map_sum, hS]
    simp_rw [T.map_smul_of_tower, hC, Matrix.star_eq_conjTranspose]
    ext r s
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Matrix.mul_diagonal, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.mul_apply (M := (C _)ᴴ), Matrix.mul_apply (M := Sᴴ), Complex.real_smul,
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [W, d, conjTranspose_apply, of_apply, Sum.elim_inl]; ring
    · exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [W, d, conjTranspose_apply, of_apply, Sum.elim_inr]; ring
  refine ⟨W, d, ?_, ?_, hW⟩
  · have h := hW fun _ ↦ 1
    have h1 := cfc_const_one ℝ (diagonal fun k ↦ (d k : ℂ)) (isHermitian_diagonal_ofReal d)
    have h2 : cfc (fun _ : ℝ ↦ (1 : ℝ)) A = 1 := cfc_const_one ℝ A hA
    rwa [h1, h2, Matrix.mul_one, one_smul, add_sub_cancel] at h
  · rintro (x | x)
    · exact Or.inl (hA.eigenvalues_mem_spectrum_real x.1)
    · exact Or.inr rfl

/-- **Spectral isometric dilation for a positive subunital map.**
Given a positive subunital map `T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` and a Hermitian `A`,
there exist an isometry `W : Matrix ((m × n) ⊕ n) n ℂ` (`Wᴴ * W = 1`) and a real diagonal
vector `d` whose entries belong to `spectrum ℝ A ∪ {0}` such that
`Wᴴ * diagonal d * W = T A` and `Wᴴ * cfc f (diagonal d) * W = T (cfc f A) + f 0 • (1 - T 1)`
for every `f : ℝ → ℝ`. -/
theorem exists_subunital_spectral_dilation {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : IsPositiveMap T) (hSub : T 1 ≤ 1) {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ∃ (W : Matrix ((m × n) ⊕ n) n ℂ) (d : ((m × n) ⊕ n) → ℝ),
      Wᴴ * W = 1 ∧
      (∀ k, d k ∈ spectrum ℝ A ∨ d k = 0) ∧
      Wᴴ * diagonal (fun k ↦ (d k : ℂ)) * W = T A ∧
      ∀ f : ℝ → ℝ,
        Wᴴ * cfc f (diagonal (fun k ↦ (d k : ℂ))) * W =
          T (cfc f A) + f 0 • (1 - T 1) := by
  obtain ⟨W, d, hW, hd, h⟩ := exists_spectral_dilation hT hSub hA 0
  refine ⟨W, d, hW, hd, ?_, h⟩
  have h1 := h id
  rwa [cfc_id ℝ _ (isHermitian_diagonal_ofReal d).isSelfAdjoint, cfc_id ℝ A hA.isSelfAdjoint,
    id_eq, zero_smul, add_zero] at h1

/-- The projection inequality at the range projection of an isometry `W`, with a defect term `c`,
gives the inequality for the compression by `W`. -/
private lemma isometry_jensen_of_proj_le {k n : Type*} [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] {W : Matrix k n ℂ} (hW : Wᴴ * W = 1)
    {M : Matrix k k ℂ} (hM : M.IsHermitian) {f : ℝ → ℝ} {c : ℝ}
    (h : cfc f (W * Wᴴ * M * (W * Wᴴ)) ≤ W * Wᴴ * cfc f M * (W * Wᴴ) + c • (1 - W * Wᴴ)) :
    cfc f (Wᴴ * M * W) ≤ Wᴴ * cfc f M * W := by
  have h' := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same W
  rw [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul_cfc_mul_of_intertwine hW
    (by simpa using isHermitian_mul_mul_conjTranspose (W * Wᴴ) hM)
    (isHermitian_conjTranspose_mul_mul W hM)
    (by simp only [Matrix.mul_assoc, hW, Matrix.mul_one])] at h'
  have hc : Wᴴ * (W * Wᴴ * cfc f M * (W * Wᴴ) + c • (1 - W * Wᴴ)) * W = Wᴴ * cfc f M * W := by
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_assoc, hW,
      Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, sub_self, smul_zero, add_zero]
  rwa [hc, ← Matrix.le_iff] at h'

/-! ### Wolf Theorems 5.10, 5.11, and 5.12 -/

/-- **Wolf Theorem 5.11 (projection inequality from operator convexity, Equation (5.25)).**
If `f` is operator convex on `I ⊆ ℝ`, `P` is an orthogonal projection (`P.IsHermitian`,
`P * P = P`), and `A` is Hermitian with `spectrum ℝ A ⊆ I`, then
`cfc f (P * A * P) ≤ P * cfc f A * P + f 0 • (1 - P)`. The proof averages `A` with its reflection
through `P`. -/
theorem IsOperatorConvexOn.cfc_proj_le {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    (hA : A.IsHermitian) (hspA : spectrum ℝ A ⊆ I) :
    cfc f (P * A * P) ≤ P * cfc f A * P + f 0 • (1 - P) := by
  have hproj : IsStarProjection P := ⟨hPP, hP⟩
  let U : unitary (Matrix n n ℂ) := ⟨2 * P - 1, hproj.two_mul_sub_one_mem_unitary⟩
  have hUs : star (U : Matrix n n ℂ) = U := by
    simp [U, two_mul, hproj.isSelfAdjoint.star_eq]
  have hPU : P * (U : Matrix n n ℂ) = P := by
    simp only [U, two_mul, Matrix.mul_sub, Matrix.mul_add, hPP, Matrix.mul_one,
      add_sub_cancel_right]
  have hUP : (U : Matrix n n ℂ) * P = P := by
    simp only [U, two_mul, Matrix.sub_mul, Matrix.add_mul, hPP, Matrix.one_mul,
      add_sub_cancel_right]
  have hB : ((U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ)).IsHermitian :=
    isHermitian_mul_mul_conjTranspose _ hA
  set Y := (1 / 2 : ℝ) • A + (1 - 1 / 2 : ℝ) • ((U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ))
  have hYh : Y.IsHermitian := (hA.smul (IsSelfAdjoint.all _)).add (hB.smul (IsSelfAdjoint.all _))
  -- the average agrees with `P A P` on the range of `P`
  have havg (X : Matrix n n ℂ) : (1 / 2 : ℝ) • X +
      (1 - 1 / 2 : ℝ) • (X * (U : Matrix n n ℂ)) = X * P := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← smul_add]
    have : X + X * (U : Matrix n n ℂ) = (2 : ℝ) • (X * P) := by
      simp only [U, two_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, two_smul]
      abel
    rw [this, smul_smul]
    norm_num
  have hPY : P * Y = P * A * P := by
    rw [← havg (P * A)]
    simp only [Y, hUs, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hPU]
  have hYP : Y * P = P * A * P := by
    simpa [hYh.eq, hP.eq, hA.eq, Matrix.mul_assoc] using congrArg conjTranspose hPY
  have hcomm : Commute P Y := hPY.trans hYP.symm
  have hsplit := cfc_proj_mul_add hP hPP hYh isHermitian_zero hcomm (Commute.zero_right P) f
  rw [Matrix.mul_zero, add_zero, hPY, cfc_apply_zero, Algebra.algebraMap_eq_smul_one,
    Matrix.mul_smul, Matrix.mul_one] at hsplit
  have hcfc : P * cfc f Y = P * cfc f Y * P := by
    rw [Matrix.mul_assoc, ← (hcomm.symm.cfc_real f).symm.eq, ← Matrix.mul_assoc, hPP]
  have hconv := hf.apply hA hB hspA
    (by rwa [Unitary.spectrum_star_right_conjugate]) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [cfc_conj_unitary hA f U] at hconv
  have h := (Matrix.le_iff.mp hconv).conjTranspose_mul_mul_same P
  have hP2 : P * ((1 / 2 : ℝ) • cfc f A + (1 - 1 / 2 : ℝ) •
      ((U : Matrix n n ℂ) * cfc f A * star (U : Matrix n n ℂ))) * P = P * cfc f A * P := by
    simp only [hUs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [show P * ((U : Matrix n n ℂ) * cfc f A * U) * P = P * U * cfc f A * (U * P) by
      simp only [Matrix.mul_assoc], hPU, hUP, ← add_smul, add_sub_cancel, one_smul]
  rw [hP.eq, Matrix.mul_sub, Matrix.sub_mul, hP2, ← Matrix.le_iff] at h
  rw [hsplit, hcfc]
  exact add_le_add_left h _

private lemma isOperatorConvexOn_isometry_jensen {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) {k n : Type*} [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] {W : Matrix k n ℂ} (hW : Wᴴ * W = 1)
    {M : Matrix k k ℂ} (hM : M.IsHermitian) (hspM : spectrum ℝ M ⊆ I) :
    cfc f (Wᴴ * M * W) ≤ Wᴴ * cfc f M * W :=
  isometry_jensen_of_proj_le hW hM <| hf.cfc_proj_le (isHermitian_mul_conjTranspose_self W)
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]) hM hspM

/-- **Wolf Theorem 5.12 (operator convexity and unital positive maps, Equation (5.30)).**
If `f` is operator convex on `I ⊆ ℝ` and `T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` is
positive and unital (`T 1 = 1`), then `cfc f (T A) ≤ T (cfc f A)` for every Hermitian `A`
with `spectrum ℝ A ⊆ I`. Neither `0 ∈ I` nor `f 0 ≤ 0` is required. -/
theorem IsOperatorConvexOn.jensen_unital {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : IsPositiveMap T) (hUnit : T 1 = 1)
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hspA : spectrum ℝ A ⊆ I) :
    cfc f (T A) ≤ T (cfc f A) := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i⟩⟩
  · have h0 : (1 : Matrix n n ℂ) = 0 := by rw [← hUnit, Subsingleton.elim 1 0, map_zero]
    have := subsingleton_of_zero_eq_one h0.symm
    exact (Subsingleton.elim _ _).le
  obtain ⟨W, d, hW, hd, h⟩ := exists_spectral_dilation hT hUnit.le hA (hA.eigenvalues i)
  simp only [hUnit, sub_self, smul_zero, add_zero] at h
  have hD := isHermitian_diagonal_ofReal d
  have hTA := h id
  rw [cfc_id ℝ _ hD.isSelfAdjoint, cfc_id ℝ A hA.isSelfAdjoint] at hTA
  rw [← hTA, ← h f]
  refine isOperatorConvexOn_isometry_jensen hf hW hD ?_
  rw [spectrum_real_diagonal_ofReal]
  rintro _ ⟨k, rfl⟩
  exact hspA ((hd k).elim id fun hk ↦ hk ▸ hA.eigenvalues_mem_spectrum_real i)

/-- **Subunital operator Jensen with defect term** (resolving the problem following Wolf
Corollary 5.1): if `f` is operator convex on `I ∋ 0` and `T` is positive subunital (`T 1 ≤ 1`),
then `cfc f (T A) ≤ T (cfc f A) + f 0 • (1 - T 1)` without assuming `f 0 ≤ 0`. -/
theorem IsOperatorConvexOn.jensen_subunital_add_defect {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) (h0 : (0 : ℝ) ∈ I)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hspA : spectrum ℝ A ⊆ I) :
    cfc f (T A) ≤ T (cfc f A) + f 0 • (1 - T 1) := by
  obtain ⟨W, d, hW, hd, hTA, hTcfc⟩ := exists_subunital_spectral_dilation hT hSub hA
  have hspD : spectrum ℝ (diagonal (fun k ↦ (d k : ℂ))) ⊆ I := by
    rw [spectrum_real_diagonal_ofReal]
    rintro _ ⟨k, rfl⟩
    rcases hd k with hk | hk
    · exact hspA hk
    · rwa [hk]
  rw [← hTA, ← hTcfc f]
  exact isOperatorConvexOn_isometry_jensen hf hW (isHermitian_diagonal_ofReal d) hspD

/-- **Wolf Theorem 5.11 (operator Jensen for positive subunital maps, Equation (5.26)).**
If `f` is operator convex on `I ∋ 0` with `f 0 ≤ 0`, and `T` is positive subunital,
then `cfc f (T A) ≤ T (cfc f A)` for every Hermitian `A` with `spectrum ℝ A ⊆ I`. -/
theorem IsOperatorConvexOn.jensen_subunital {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) (h0 : (0 : ℝ) ∈ I) (hf0 : f 0 ≤ 0)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hspA : spectrum ℝ A ⊆ I) :
    cfc f (T A) ≤ T (cfc f A) := by
  have h := hf.jensen_subunital_add_defect h0 hT hSub hA hspA
  have hdef : f 0 • (1 - T 1) ≤ 0 := by
    have hneg : 0 ≤ (-f 0) • (1 - T 1) :=
      ((Matrix.le_iff.mp hSub).smul (neg_nonneg.mpr hf0)).nonneg
    simpa [neg_smul] using neg_nonpos.mpr hneg
  exact h.trans (add_le_of_nonpos_right hdef)

/-- **Wolf Theorem 5.10(1):** if `cfc f (P * A * P) ≤ P * cfc f A * P` holds for all Hermitian
projections `P` and Hermitian `A` with spectrum in `I ∋ 0`, then `f 0 ≤ 0`. -/
theorem eval_zero_nonpos_of_proj_le {I : Set ℝ} {f : ℝ → ℝ} (h0 : (0 : ℝ) ∈ I)
    (hproj : ∀ (d : ℕ) (P A : Matrix (Fin d) (Fin d) ℂ),
      P.IsHermitian → P * P = P → A.IsHermitian → spectrum ℝ A ⊆ I →
      cfc f (P * A * P) ≤ P * cfc f A * P) :
    f 0 ≤ 0 := by
  have hsp0 : spectrum ℝ (0 : Matrix (Fin 1) (Fin 1) ℂ) ⊆ I := by
    intro x hx
    rw [show (0 : Matrix (Fin 1) (Fin 1) ℂ) = diagonal (fun _ ↦ ((0 : ℝ) : ℂ)) from
      (diagonal_zero).symm, spectrum_real_diagonal_ofReal] at hx
    rcases hx with ⟨_, rfl⟩
    exact h0
  have h := hproj 1 0 0 isHermitian_zero (Matrix.zero_mul _) isHermitian_zero hsp0
  simp only [Matrix.zero_mul, cfc_apply_zero, Algebra.algebraMap_eq_smul_one] at h
  have hq := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℂ))
  have hval : star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ
      ((0 - f 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ fun _ ↦ (1 : ℂ)) =
        (-(f 0) : ℂ) := by
    simp [dotProduct, Matrix.mulVec, Complex.real_smul]
  rw [hval, Complex.le_def] at hq
  simpa using hq.1

/-- **Wolf Theorem 5.10(3) (Equation (5.23)):** the projection inequality
`cfc f (P * A * P) ≤ P * cfc f A * P` on `I ∋ 0` implies `cfc f (T A) ≤ T (cfc f A)` for every
positive subunital map `T` and every Hermitian `A` with `spectrum ℝ A ⊆ I`. -/
theorem jensen_subunital_of_proj_le {I : Set ℝ} {f : ℝ → ℝ} (h0 : (0 : ℝ) ∈ I)
    (hproj : ∀ (d : ℕ) (P A : Matrix (Fin d) (Fin d) ℂ),
      P.IsHermitian → P * P = P → A.IsHermitian → spectrum ℝ A ⊆ I →
      cfc f (P * A * P) ≤ P * cfc f A * P)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hspA : spectrum ℝ A ⊆ I) :
    cfc f (T A) ≤ T (cfc f A) := by
  have hf0 : f 0 ≤ 0 := eval_zero_nonpos_of_proj_le h0 hproj
  obtain ⟨W, d, hW, hd, hTA, hTcfc⟩ := exists_subunital_spectral_dilation hT hSub hA
  let k := (m × n) ⊕ n
  have hM := isHermitian_diagonal_ofReal d
  set M : Matrix k k ℂ := diagonal (fun x ↦ (d x : ℂ))
  have hspM : spectrum ℝ M ⊆ I := by
    rw [spectrum_real_diagonal_ofReal]
    rintro _ ⟨x, rfl⟩
    exact (hd x).elim (fun hx ↦ hspA hx) fun hx ↦ hx ▸ h0
  have hP := isHermitian_mul_conjTranspose_self W
  have hPP : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  let e : k ≃ Fin (Fintype.card k) := Fintype.equivFin k
  have h := hproj (Fintype.card k) ((W * Wᴴ).submatrix e.symm e.symm) (M.submatrix e.symm e.symm)
    (hP.submatrix e.symm) (by rw [Matrix.submatrix_mul_equiv, hPP]) (hM.submatrix e.symm)
    (by rwa [spectrum_submatrix_equiv])
  rw [cfc_submatrix_equiv hM f e] at h
  simp only [Matrix.submatrix_mul_equiv] at h
  rw [cfc_submatrix_equiv (by simpa using isHermitian_mul_mul_conjTranspose (W * Wᴴ) hM) f e,
    Matrix.le_iff] at h
  rw [← hTA]
  refine (isometry_jensen_of_proj_le hW hM (c := 0) ?_).trans ?_
  · rw [zero_smul, add_zero, Matrix.le_iff]
    exact (Matrix.posSemidef_submatrix_equiv e.symm).mp h
  · rw [hTcfc f]
    exact add_le_of_nonpos_right (smul_nonpos_of_nonpos_of_nonneg hf0
      (Matrix.le_iff.mp hSub).nonneg)

/-! ### Block-diagonal assembly and Wolf Corollary 5.3(2) -/

/-- The positive linear map `X ↦ ∑ i, T i (X_{ii})` assembling a finite family of maps on
diagonal blocks of `Matrix (m × ι) (m × ι) ℂ`. -/
def sumBlockMap {ι m n : Type*} [Fintype ι]
    (T : ι → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (m × ι) (m × ι) ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := ∑ i, T i (X.submatrix (fun p ↦ (p, i)) (fun q ↦ (q, i)))
  map_add' X Y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_add]; rfl
  map_smul' c X := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← LinearMap.map_smul]; rfl

/-- `sumBlockMap T` is positive whenever every `T i` is positive. -/
theorem sumBlockMap_isPositive {ι m n : Type*} [Fintype ι]
    {T : ι → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : ∀ i, IsPositiveMap (T i)) :
    IsPositiveMap (sumBlockMap T) := fun _ hX ↦
  posSemidef_sum Finset.univ fun i _ ↦ hT i _ (hX.submatrix (fun p ↦ (p, i)))

/-- `sumBlockMap T 1 = ∑ i, T i 1`. -/
theorem sumBlockMap_one {ι m n : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq m]
    (T : ι → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    sumBlockMap T 1 = ∑ i, T i 1 := by
  change ∑ i, T i _ = ∑ i, T i 1
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (T i) ?_
  ext p q; simp [Matrix.one_apply]

/-- `Matrix.blockDiagonal` as a homomorphism of star algebras. -/
private def blockDiagonalStarAlgHom (ι m : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] : (ι → Matrix m m ℂ) →⋆ₐ[ℂ] Matrix (m × ι) (m × ι) ℂ where
  __ := Matrix.blockDiagonalRingHom m ι ℂ
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.blockDiagonal_smul c 1).trans (by rw [Matrix.blockDiagonal_one])
  map_star' A := (Matrix.blockDiagonal_conjTranspose A).symm

/-- Functional calculus acts blockwise on `Matrix.blockDiagonal A`. -/
theorem cfc_blockDiagonal {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {A : ι → Matrix m m ℂ} (hA : ∀ i, (A i).IsHermitian)
    (f : ℝ → ℝ) :
    cfc f (Matrix.blockDiagonal A) = Matrix.blockDiagonal (fun i ↦ cfc f (A i)) := by
  ext x ⟨q, i⟩
  -- the inclusion of the block `i` intertwines `Matrix.blockDiagonal A` and `A i`
  have hmul (B : Matrix (m × ι) (m × ι) ℂ) :
      B * (1 : Matrix (m × ι) (m × ι) ℂ).submatrix id (fun p ↦ (p, i)) =
        B.submatrix id fun p ↦ (p, i) := by
    ext y p
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hblock (B : ι → Matrix m m ℂ) :
      (Matrix.blockDiagonal B).submatrix id (fun p ↦ (p, i)) =
        (1 : Matrix (m × ι) (m × ι) ℂ).submatrix id (fun p ↦ (p, i)) * B i := by
    ext ⟨y, j⟩ p
    by_cases hij : j = i
    · subst hij; simp [Matrix.mul_apply, Matrix.one_apply, Matrix.blockDiagonal_apply]
    · simp [Matrix.mul_apply, Matrix.blockDiagonal_apply, hij]
  have h := ConditionalMovement.QuantumSSA.cfc_intertwine (isHermitian_blockDiagonal_iff.mpr hA)
    (hA i) _ ((hmul _).trans (hblock A)) f
  rw [hmul, ← hblock fun i ↦ cfc f (A i)] at h
  exact congrFun₂ h x q

/-- If every `spectrum ℝ (A i) ⊆ I`, then `spectrum ℝ (Matrix.blockDiagonal A) ⊆ I`. -/
theorem spectrum_blockDiagonal_subset {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {I : Set ℝ} {A : ι → Matrix m m ℂ}
    (hsp : ∀ i, spectrum ℝ (A i) ⊆ I) :
    spectrum ℝ (Matrix.blockDiagonal A) ⊆ I :=
  (AlgHom.spectrum_apply_subset ((blockDiagonalStarAlgHom ι m).restrictScalars ℝ) A).trans
    (by rw [Pi.spectrum_eq]; exact Set.iUnion_subset hsp)

/-- `sumBlockMap T (Matrix.blockDiagonal A) = ∑ i, T i (A i)`. -/
theorem sumBlockMap_blockDiagonal {ι m n : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (A : ι → Matrix m m ℂ) :
    sumBlockMap T (Matrix.blockDiagonal A) = ∑ i, T i (A i) := by
  change ∑ i, T i _ = ∑ i, T i (A i)
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (T i) ?_
  ext p q; simp [Matrix.blockDiagonal_apply]

/-- **Wolf Theorem 5.10(2):** the projection inequality `cfc f (P * A * P) ≤ P * cfc f A * P`
on `I ∋ 0` implies that `f` is operator convex on `I`. -/
theorem isOperatorConvexOn_of_proj_le {I : Set ℝ} {f : ℝ → ℝ} (h0 : (0 : ℝ) ∈ I)
    (hproj : ∀ (d : ℕ) (P A : Matrix (Fin d) (Fin d) ℂ),
      P.IsHermitian → P * P = P → A.IsHermitian → spectrum ℝ A ⊆ I →
      cfc f (P * A * P) ≤ P * cfc f A * P) :
    IsOperatorConvexOn I f := by
  intro d A B hA hB hspA hspB t ht
  let T : Bool → Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    fun i ↦ (cond i t (1 - t)) • LinearMap.id
  have hT (i) : IsPositiveMap (T i) := fun X hX ↦ by
    cases i
    exacts [hX.smul (sub_nonneg.mpr ht.2), hX.smul ht.1]
  have hA' (i : Bool) : (cond i A B).IsHermitian := by cases i <;> assumption
  have h := jensen_subunital_of_proj_le h0 hproj (sumBlockMap_isPositive hT)
    (by simp [sumBlockMap_one, T, ← add_smul]) (isHermitian_blockDiagonal_iff.mpr hA')
    (spectrum_blockDiagonal_subset fun i ↦ by cases i <;> assumption)
  rw [cfc_blockDiagonal hA' f, sumBlockMap_blockDiagonal, sumBlockMap_blockDiagonal] at h
  simpa [T] using h

/-- **Wolf Corollary 5.3(2) (Equation (5.38)).**
For operator-convex `f` on `I ∋ 0` with `f 0 ≤ 0`, positive `T_i` with `∑ i, T i 1 ≤ 1`,
and Hermitian `A_i` with spectra in `I`, `cfc f (∑ i, T i (A i)) ≤ ∑ i, T i (cfc f (A i))`. -/
theorem IsOperatorConvexOn.jensen_sum_subunital {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) (h0 : (0 : ℝ) ∈ I) (hf0 : f 0 ≤ 0)
    {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {T : ι → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : ∀ i, IsPositiveMap (T i)) (hSub : ∑ i, T i 1 ≤ 1)
    {A : ι → Matrix m m ℂ} (hA : ∀ i, (A i).IsHermitian)
    (hspA : ∀ i, spectrum ℝ (A i) ⊆ I) :
    cfc f (∑ i, T i (A i)) ≤ ∑ i, T i (cfc f (A i)) := by
  classical
  have h := hf.jensen_subunital h0 hf0 (sumBlockMap_isPositive hT)
    (by rwa [sumBlockMap_one]) (isHermitian_blockDiagonal_iff.mpr hA)
    (spectrum_blockDiagonal_subset hspA)
  rwa [cfc_blockDiagonal hA f, sumBlockMap_blockDiagonal, sumBlockMap_blockDiagonal] at h

end Matrix
