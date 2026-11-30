/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Algebra.Matrix.InvariantBlocks
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.ProjectionCompressionCfc
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Channel.Basic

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

Shared spectral-dilation and block-diagonal helpers are exported for the companion module
`QICLean.Channel.Convexity.OperatorMonotoneJensen`.
-/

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
    { (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv with
      commutes' := fun r ↦ by
        change (algebraMap ℝ (Matrix m m ℂ) r).submatrix e.symm e.symm =
          algebraMap ℝ (Matrix n n ℂ) r
        ext i j
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply] }
  exact AlgEquiv.spectrum_eq φ A

private lemma spectrum_conj_unitary {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℂ) (U : unitary (Matrix k k ℂ)) :
    spectrum ℝ ((U : Matrix k k ℂ) * A * star (U : Matrix k k ℂ)) = spectrum ℝ A := by
  let φ : Matrix k k ℂ ≃ₐ[ℝ] Matrix k k ℂ :=
    { (Unitary.conjStarAlgAut ℂ (Matrix k k ℂ) U).toRingEquiv with
      commutes' := fun r ↦ by
        change (U : Matrix k k ℂ) * algebraMap ℝ (Matrix k k ℂ) r *
            star (U : Matrix k k ℂ) =
          algebraMap ℝ (Matrix k k ℂ) r
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          Unitary.mul_star_self_of_mem U.prop] }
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

/-- The real spectrum of a real-valued diagonal matrix is the range of its diagonal entries. -/
theorem spectrum_real_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n] (g : n → ℝ) :
    spectrum ℝ (diagonal (fun i ↦ (g i : ℂ))) = Set.range g := by
  ext x
  rw [← spectrum.algebraMap_mem_iff (S := ℂ), Complex.coe_algebraMap, spectrum_diagonal]
  simp only [Set.mem_range, Complex.ofReal_inj]

/-- A real-valued diagonal matrix is Hermitian. -/
theorem isHermitian_diagonal_ofReal {n : Type*} [DecidableEq n] (g : n → ℝ) :
    (diagonal (fun i ↦ (g i : ℂ))).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]

private lemma conj_cfc_isometry {k n : Type*} [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] {W : Matrix k n ℂ} (hW : Wᴴ * W = 1)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    Wᴴ * cfc f (W * X * Wᴴ) * W = cfc f X := by
  have hWXW : (W * X * Wᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hX.eq, Matrix.mul_assoc]
  have hint : (W * X * Wᴴ) * W = W * X := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hW, Matrix.mul_one]
  have hcfc := ConditionalMovement.QuantumSSA.cfc_intertwine hWXW hX W hint f
  calc Wᴴ * cfc f (W * X * Wᴴ) * W
      = Wᴴ * (cfc f (W * X * Wᴴ) * W) := Matrix.mul_assoc _ _ _
    _ = Wᴴ * (W * cfc f X) := by rw [hcfc]
    _ = (Wᴴ * W) * cfc f X := (Matrix.mul_assoc _ _ _).symm
    _ = cfc f X := by rw [hW, Matrix.one_mul]

private lemma spectral_rankOne_sum {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    let U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
    let Q : m → Matrix m m ℂ := fun i ↦ U * single i i 1 * Uᴴ
    (∀ i, (Q i).PosSemidef) ∧
    (∑ i, Q i = 1) ∧
    (A = ∑ i, hA.eigenvalues i • Q i) ∧
    (∀ f : ℝ → ℝ, cfc f A = ∑ i, f (hA.eigenvalues i) • Q i) := by
  intro U Q
  have hU_mem := hA.eigenvectorUnitary.prop
  have hU_mul : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU_mem
  have hdiag_sum : ∀ d : m → ℝ,
      U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ = ∑ i, d i • Q i := by
    intro d
    have hdiag :
        diagonal (fun i ↦ (d i : ℂ)) = ∑ i, (d i : ℂ) • single i i (1 : ℂ) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, single, of_apply,
        diagonal_apply]
      by_cases hrs : r = s
      · subst hrs
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single r]
        · simp
        · intro b _ hbr; simp [hbr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · simp only [hrs, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hbr : b = r
        · subst hbr; simp [hrs]
        · simp [hbr]
    rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Q, Matrix.mul_smul, Matrix.smul_mul, Complex.coe_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hsingle : (single i i (1 : ℂ) : Matrix m m ℂ).PosSemidef := by
      have hEq : (single i i (1 : ℂ) : Matrix m m ℂ) =
          (single i i (1 : ℂ))ᴴ * single i i (1 : ℂ) := by
        ext r s
        simp only [single, of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        by_cases hri : i = r <;> by_cases hsi : i = s
        · subst hri; subst hsi
          simp only [↓reduceIte, and_self]
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hbi; simp [Ne.symm hbi]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · subst hri
          simp only [hsi, and_false, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun b _ ↦ by simp
        · subst hsi
          simp only [hri, false_and, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun b _ ↦ by simp
        · simp only [hri, false_and, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun b _ ↦ by simp
      rw [hEq]
      exact posSemidef_conjTranspose_mul_self _
    have h := hsingle.conjTranspose_mul_mul_same Uᴴ
    simpa [Q, conjTranspose_conjTranspose] using h
  · have h1 := hdiag_sum (fun _ ↦ (1 : ℝ))
    simp only [Complex.ofReal_one, one_smul] at h1
    rw [← h1, diagonal_one, Matrix.mul_one, hU_mul]
  · have hspec := hA.spectral_form
    rw [Matrix.star_eq_conjTranspose] at hspec
    simpa only [U] using hspec.trans (hdiag_sum hA.eigenvalues)
  · intro f
    have hcfc : cfc f A = U * diagonal (fun i ↦ (f (hA.eigenvalues i) : ℂ)) * Uᴴ := by
      rw [hA.cfc_eq, hA.cfc_form, Matrix.star_eq_conjTranspose]
    exact hcfc.trans (hdiag_sum (fun i ↦ f (hA.eigenvalues i)))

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
  obtain ⟨hQpsd, hQsum, hAeq, hAcfc⟩ := spectral_rankOne_sum hA
  let U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
  let Q : m → Matrix m m ℂ := fun i ↦ U * single i i 1 * Uᴴ
  let C : m → Matrix n n ℂ := fun i ↦ CFC.sqrt (T (Q i))
  let S : Matrix n n ℂ := CFC.sqrt (1 - T 1)
  have hCsq (i : m) : C i * (C i)ᴴ = T (Q i) := by
    have hE := hT _ (hQpsd i)
    have hCh : (C i).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (CFC.sqrt_nonneg _).isSelfAdjoint
    rw [hCh.eq]
    exact CFC.sqrt_mul_sqrt_self _ hE.nonneg
  have hSsq : S * Sᴴ = 1 - T 1 := by
    have hD : (1 - T 1).PosSemidef := Matrix.le_iff.mp hSub
    have hSh : S.IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (CFC.sqrt_nonneg _).isSelfAdjoint
    rw [hSh.eq]
    exact CFC.sqrt_mul_sqrt_self _ hD.nonneg
  let W : Matrix ((m × n) ⊕ n) n ℂ := fun
    | Sum.inl ⟨i, p⟩, q => star (C i q p)
    | Sum.inr p, q => star (S q p)
  let d : ((m × n) ⊕ n) → ℝ := fun
    | Sum.inl ⟨i, _⟩ => hA.eigenvalues i
    | Sum.inr _ => 0
  have hWcomp (g : ℝ → ℝ) :
      Wᴴ * diagonal (fun k ↦ (g (d k) : ℂ)) * W =
        (∑ i, g (hA.eigenvalues i) • T (Q i)) + g 0 • (1 - T 1) := by
    rw [Matrix.mul_assoc]
    ext r s
    rw [Matrix.mul_apply]
    simp only [Matrix.diagonal_mul, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Complex.real_smul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hCsq i, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [W, d, Matrix.conjTranspose_apply, star_star]
      ring
    · rw [← hSsq, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [W, d, Matrix.conjTranspose_apply, star_star]
      ring
  refine ⟨W, d, ?_, ?_, ?_, ?_⟩
  · have h1 := hWcomp (fun _ ↦ 1)
    simp only [Complex.ofReal_one, one_smul] at h1
    have hd1 : diagonal (fun _ : (m × n) ⊕ n ↦ (1 : ℂ)) = 1 := diagonal_one
    rw [hd1, Matrix.mul_one, ← map_sum, hQsum, add_sub_cancel] at h1
    exact h1
  · intro k
    cases k with
    | inl ip => exact Or.inl (hA.eigenvalues_mem_spectrum_real ip.1)
    | inr p => exact Or.inr rfl
  · have h1 := hWcomp id
    simp only [id_eq, zero_smul, add_zero] at h1
    rw [h1]
    conv_rhs => rw [hAeq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (T.map_smul_of_tower _ _).symm
  · intro f
    have hcfcD : cfc f (diagonal (fun k ↦ (d k : ℂ))) = diagonal (fun k ↦ (f (d k) : ℂ)) :=
      cfc_diagonal d f ((Set.finite_range d).continuousOn f)
    rw [hcfcD, hWcomp f]
    conv_rhs => rw [hAcfc f]
    rw [map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ (T.map_smul_of_tower _ _).symm

private lemma exists_unital_spectral_dilation {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : IsPositiveMap T) (hUnit : T 1 = 1) {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ∃ (W : Matrix (m × n) n ℂ) (d : m × n → ℝ),
      Wᴴ * W = 1 ∧
      (∀ k, d k ∈ spectrum ℝ A) ∧
      Wᴴ * diagonal (fun k ↦ (d k : ℂ)) * W = T A ∧
      ∀ f : ℝ → ℝ,
        Wᴴ * cfc f (diagonal (fun k ↦ (d k : ℂ))) * W = T (cfc f A) := by
  obtain ⟨hQpsd, hQsum, hAeq, hAcfc⟩ := spectral_rankOne_sum hA
  let U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
  let Q : m → Matrix m m ℂ := fun i ↦ U * single i i 1 * Uᴴ
  let C : m → Matrix n n ℂ := fun i ↦ CFC.sqrt (T (Q i))
  have hCsq (i : m) : C i * (C i)ᴴ = T (Q i) := by
    have hE := hT _ (hQpsd i)
    have hCh : (C i).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (CFC.sqrt_nonneg _).isSelfAdjoint
    rw [hCh.eq]
    exact CFC.sqrt_mul_sqrt_self _ hE.nonneg
  let W : Matrix (m × n) n ℂ := fun ⟨i, p⟩ q ↦ star (C i q p)
  let d : m × n → ℝ := fun ⟨i, _⟩ ↦ hA.eigenvalues i
  have hWcomp (g : ℝ → ℝ) :
      Wᴴ * diagonal (fun k ↦ (g (d k) : ℂ)) * W =
        ∑ i, g (hA.eigenvalues i) • T (Q i) := by
    rw [Matrix.mul_assoc]
    ext r s
    rw [Matrix.mul_apply]
    simp only [Matrix.diagonal_mul, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hCsq i, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [W, d, Matrix.conjTranspose_apply, star_star]
    ring
  refine ⟨W, d, ?_, ?_, ?_, ?_⟩
  · have h1 := hWcomp (fun _ ↦ 1)
    simp only [Complex.ofReal_one, one_smul] at h1
    have hd1 : diagonal (fun _ : m × n ↦ (1 : ℂ)) = 1 := diagonal_one
    rw [hd1, Matrix.mul_one, ← map_sum, hQsum, hUnit] at h1
    exact h1
  · intro ⟨i, _⟩
    exact hA.eigenvalues_mem_spectrum_real i
  · have h1 := hWcomp id
    simp only [id_eq] at h1
    rw [h1]
    conv_rhs => rw [hAeq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (T.map_smul_of_tower _ _).symm
  · intro f
    have hcfcD : cfc f (diagonal (fun k ↦ (d k : ℂ))) = diagonal (fun k ↦ (f (d k) : ℂ)) :=
      cfc_diagonal d f ((Set.finite_range d).continuousOn f)
    rw [hcfcD, hWcomp f]
    conv_rhs => rw [hAcfc f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (T.map_smul_of_tower _ _).symm

private lemma isOperatorConvexOn_isometry_jensen {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) {k n : Type*} [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] {W : Matrix k n ℂ} (hW : Wᴴ * W = 1)
    {M : Matrix k k ℂ} (hM : M.IsHermitian) (hspM : spectrum ℝ M ⊆ I) :
    cfc f (Wᴴ * M * W) ≤ Wᴴ * cfc f M * W := by
  let P : Matrix k k ℂ := W * Wᴴ
  have hPh : P.IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hPP : P * P = P := by
    calc P * P = W * (Wᴴ * W) * Wᴴ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hW, Matrix.mul_one]
  let U : Matrix k k ℂ := (2 : ℝ) • P - 1
  have hUh : U.IsHermitian := (hPh.smul (IsSelfAdjoint.all (2 : ℝ))).sub isHermitian_one
  have hUU : U * U = 1 := by
    have h2 : ((2 : ℝ) • P) * ((2 : ℝ) • P) = (4 : ℝ) • P := by
      rw [smul_mul_smul_comm, hPP]; norm_num
    calc U * U = ((2 : ℝ) • P) * ((2 : ℝ) • P) - (2 : ℝ) • P - (2 : ℝ) • P + 1 := by
          simp only [U, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
          abel
      _ = (4 : ℝ) • P - (2 : ℝ) • P - (2 : ℝ) • P + 1 := by rw [h2]
      _ = 1 := by
          have : (4 : ℝ) • P - (2 : ℝ) • P - (2 : ℝ) • P = 0 := by
            rw [← sub_smul, ← sub_smul]; norm_num
          rw [this, zero_add]
  have hUmem : U ∈ unitary (Matrix k k ℂ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hUh.eq, hUU]
    exact ⟨rfl, rfl⟩
  let Uu : unitary (Matrix k k ℂ) := ⟨U, hUmem⟩
  have hUW : U * W = W := by
    have hPW : P * W = W := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
    calc U * W = (2 : ℝ) • (P * W) - W := by
          simp only [U, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = (2 : ℝ) • W - W := by rw [hPW]
      _ = W := by rw [two_smul, add_sub_cancel_right]
  have hWhU : Wᴴ * U = Wᴴ := by
    have := congrArg Matrix.conjTranspose hUW
    rwa [conjTranspose_mul, hUh.eq] at this
  let UM : Matrix k k ℂ := U * M * star U
  have hUM_eq : UM = U * M * U := by
    simp only [UM, Matrix.star_eq_conjTranspose, hUh.eq]
  have hUMh : UM.IsHermitian := by
    rw [hUM_eq, IsHermitian, conjTranspose_mul, conjTranspose_mul, hUh.eq, hM.eq, Matrix.mul_assoc]
  have hspUM : spectrum ℝ UM ⊆ I := by
    simpa only [UM] using (spectrum_conj_unitary M Uu).symm ▸ hspM
  let Y : Matrix k k ℂ := (1 / 2 : ℝ) • M + (1 - 1 / 2 : ℝ) • UM
  have hYh : Y.IsHermitian :=
    (hM.smul (IsSelfAdjoint.all _)).add (hUMh.smul (IsSelfAdjoint.all _))
  have hXh : (Wᴴ * M * W).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq,
      Matrix.mul_assoc]
  have hYW : Y * W = W * (Wᴴ * M * W) := by
    have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    have hUMW : UM * W = U * (M * W) := by
      rw [hUM_eq, Matrix.mul_assoc, Matrix.mul_assoc, hUW]
    have h1U : (1 / 2 : ℝ) • (1 + U) = P := by
      have : (1 : Matrix k k ℂ) + U = (2 : ℝ) • P := by simp only [U]; abel
      rw [this, smul_smul]; norm_num
    calc Y * W = (1 / 2 : ℝ) • (M * W) + (1 / 2 : ℝ) • (U * (M * W)) := by
          simp only [Y, h12, Matrix.add_mul, Matrix.smul_mul, hUMW]
      _ = ((1 / 2 : ℝ) • (1 + U)) * (M * W) := by
          rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, smul_add]
      _ = P * (M * W) := by rw [h1U]
      _ = W * (Wᴴ * M * W) := by simp only [P, Matrix.mul_assoc]
  have hcfc_YW : Wᴴ * cfc f Y * W = cfc f (Wᴴ * M * W) := by
    have hint := ConditionalMovement.QuantumSSA.cfc_intertwine hYh hXh W hYW f
    calc Wᴴ * cfc f Y * W = Wᴴ * (cfc f Y * W) := Matrix.mul_assoc _ _ _
      _ = Wᴴ * (W * cfc f (Wᴴ * M * W)) := by rw [hint]
      _ = (Wᴴ * W) * cfc f (Wᴴ * M * W) := (Matrix.mul_assoc _ _ _).symm
      _ = cfc f (Wᴴ * M * W) := by rw [hW, Matrix.one_mul]
  have hconv := hf.apply hM hUMh hspM hspUM (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [cfc_conj_unitary hM f Uu] at hconv
  have hconj : Wᴴ * cfc f Y * W ≤
      Wᴴ * ((1 / 2 : ℝ) • cfc f M + (1 - 1 / 2 : ℝ) • (U * cfc f M * star U)) * W := by
    rw [Matrix.le_iff] at hconv ⊢
    have h := hconv.conjTranspose_mul_mul_same W
    rwa [Matrix.mul_sub, Matrix.sub_mul] at h
  have hrhs :
      Wᴴ * ((1 / 2 : ℝ) • cfc f M + (1 - 1 / 2 : ℝ) • (U * cfc f M * star U)) * W =
        Wᴴ * cfc f M * W := by
    have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [h12, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.star_eq_conjTranspose, hUh.eq]
    have hterm : Wᴴ * (U * cfc f M * U) * W = Wᴴ * cfc f M * W := by
      calc Wᴴ * (U * cfc f M * U) * W
          = (Wᴴ * U) * cfc f M * (U * W) := by simp only [Matrix.mul_assoc]
        _ = Wᴴ * cfc f M * W := by rw [hWhU, hUW]
    rw [hterm, ← add_smul]
    norm_num
  rwa [hcfc_YW, hrhs] at hconj

/-! ### Wolf Theorems 5.10, 5.11, and 5.12 -/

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
  obtain ⟨W, d, hW, hd, hTA, hTcfc⟩ := exists_unital_spectral_dilation hT hUnit hA
  have hspD : spectrum ℝ (diagonal (fun k ↦ (d k : ℂ))) ⊆ I := by
    rw [spectrum_real_diagonal_ofReal]
    rintro _ ⟨k, rfl⟩
    exact hspA (hd k)
  rw [← hTA, ← hTcfc f]
  exact isOperatorConvexOn_isometry_jensen hf hW (isHermitian_diagonal_ofReal d) hspD

/-- **Wolf Theorem 5.11 (projection inequality from operator convexity, Equation (5.25)).**
If `f` is operator convex on `I ⊆ ℝ`, `P` is an orthogonal projection (`P.IsHermitian`,
`P * P = P`), and `A` is Hermitian with `spectrum ℝ A ⊆ I`, then
`cfc f (P * A * P) ≤ P * cfc f A * P + f 0 • (1 - P)`. -/
theorem IsOperatorConvexOn.cfc_proj_le {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    (hA : A.IsHermitian) (hspA : spectrum ℝ A ⊆ I) :
    cfc f (P * A * P) ≤ P * cfc f A * P + f 0 • (1 - P) := by
  let U : Matrix n n ℂ := (2 : ℝ) • P - 1
  have hUh : U.IsHermitian := (hP.smul (IsSelfAdjoint.all (2 : ℝ))).sub isHermitian_one
  have hUU : U * U = 1 := by
    have h2 : ((2 : ℝ) • P) * ((2 : ℝ) • P) = (4 : ℝ) • P := by
      rw [smul_mul_smul_comm, hPP]; norm_num
    calc U * U = ((2 : ℝ) • P) * ((2 : ℝ) • P) - (2 : ℝ) • P - (2 : ℝ) • P + 1 := by
          simp only [U, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
          abel
      _ = (4 : ℝ) • P - (2 : ℝ) • P - (2 : ℝ) • P + 1 := by rw [h2]
      _ = 1 := by
          have : (4 : ℝ) • P - (2 : ℝ) • P - (2 : ℝ) • P = 0 := by
            rw [← sub_smul, ← sub_smul]; norm_num
          rw [this, zero_add]
  have hUmem : U ∈ unitary (Matrix n n ℂ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hUh.eq, hUU]
    exact ⟨rfl, rfl⟩
  let Uu : unitary (Matrix n n ℂ) := ⟨U, hUmem⟩
  have hPU : P * U = P := by
    calc P * U = (2 : ℝ) • (P * P) - P := by
          simp only [U, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      _ = (2 : ℝ) • P - P := by rw [hPP]
      _ = P := by rw [two_smul, add_sub_cancel_right]
  have hUP : U * P = P := by
    have := congrArg Matrix.conjTranspose hPU
    rwa [conjTranspose_mul, hUh.eq, hP.eq] at this
  let UA : Matrix n n ℂ := U * A * star U
  have hUA_eq : UA = U * A * U := by
    simp only [UA, Matrix.star_eq_conjTranspose, hUh.eq]
  have hUAh : UA.IsHermitian := by
    rw [hUA_eq, IsHermitian, conjTranspose_mul, conjTranspose_mul, hUh.eq, hA.eq, Matrix.mul_assoc]
  have hspUA : spectrum ℝ UA ⊆ I := by
    simpa only [UA] using (spectrum_conj_unitary A Uu).symm ▸ hspA
  let Y : Matrix n n ℂ := (1 / 2 : ℝ) • A + (1 - 1 / 2 : ℝ) • UA
  have hYh : Y.IsHermitian :=
    (hA.smul (IsSelfAdjoint.all _)).add (hUAh.smul (IsSelfAdjoint.all _))
  have hPAPh : (P * A * P).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hP.eq, hA.eq, Matrix.mul_assoc]
  have h1U : (1 / 2 : ℝ) • (1 + U) = P := by
    have : (1 : Matrix n n ℂ) + U = (2 : ℝ) • P := by simp only [U]; abel
    rw [this, smul_smul]; norm_num
  have hPY : P * Y = P * A * P := by
    have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    calc P * Y = (1 / 2 : ℝ) • (P * A) + (1 / 2 : ℝ) • (P * (U * A * U)) := by
          simp only [Y, h12, hUA_eq, Matrix.mul_add, Matrix.mul_smul]
      _ = (1 / 2 : ℝ) • (P * A) + (1 / 2 : ℝ) • ((P * A) * U) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPU]
      _ = (P * A) * ((1 / 2 : ℝ) • (1 + U)) := by
          rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, smul_add]
      _ = P * A * P := by rw [h1U]
  have hYP : Y * P = P * A * P := by
    have := congrArg Matrix.conjTranspose hPY
    rwa [conjTranspose_mul, hYh.eq, hP.eq, hPAPh.eq] at this
  have hPcommPAP : Commute P (P * A * P) := by
    change P * (P * A * P) = (P * A * P) * P
    calc P * (P * A * P) = (P * P) * A * P := by simp only [Matrix.mul_assoc]
      _ = P * A * P := by rw [hPP]
      _ = P * A * (P * P) := by rw [hPP]
      _ = (P * A * P) * P := by simp only [Matrix.mul_assoc]
  have hPcommY : Commute P Y := by rw [Commute, SemiconjBy, hPY, hYP]
  have hPcfc : P * cfc f (P * A * P) * P = P * cfc f Y * P := by
    have heq := mul_cfc_eq_mul_cfc_of_mul_eq hPAPh hYh hPcommY
      (by rw [hPY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]) f
    rw [heq]
  have hdecomp : cfc f (P * A * P) = P * cfc f (P * A * P) * P + f 0 • (1 - P) := by
    have hEq : P * (P * A * P) + (1 - P) * 0 = P * A * P := by
      rw [Matrix.mul_zero, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
    have hblock := cfc_proj_mul_add hP hPP hPAPh isHermitian_zero hPcommPAP
      (Commute.zero_right P) f
    have hcfc0 : cfc f (0 : Matrix n n ℂ) = f 0 • (1 : Matrix n n ℂ) := by
      have hz : (0 : Matrix n n ℂ) = diagonal (fun _ ↦ ((0 : ℝ) : ℂ)) := diagonal_zero.symm
      rw [hz, cfc_diagonal _ f ((Set.finite_range _).continuousOn f)]
      ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
    rw [hEq, hcfc0, Matrix.mul_smul, Matrix.mul_one] at hblock
    have hPcommCfc : Commute P (cfc f (P * A * P)) := (hPcommPAP.symm.cfc_real f).symm
    have hleft : P * cfc f (P * A * P) = P * cfc f (P * A * P) * P := by
      calc P * cfc f (P * A * P) = (P * P) * cfc f (P * A * P) := by rw [hPP]
        _ = P * (P * cfc f (P * A * P)) := Matrix.mul_assoc _ _ _
        _ = P * (cfc f (P * A * P) * P) := by rw [hPcommCfc.eq]
        _ = P * cfc f (P * A * P) * P := (Matrix.mul_assoc _ _ _).symm
    exact hblock.trans (congrArg (· + f 0 • (1 - P)) hleft)
  have hconv := hf.apply hA hUAh hspA hspUA (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [cfc_conj_unitary hA f Uu] at hconv
  have hPconj : P * cfc f Y * P ≤ P * cfc f A * P := by
    have hrhs : P * ((1 / 2 : ℝ) • cfc f A + (1 - 1 / 2 : ℝ) • (U * cfc f A * star U)) * P =
        P * cfc f A * P := by
      have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [h12, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.star_eq_conjTranspose, hUh.eq]
      have hterm : P * (U * cfc f A * U) * P = P * cfc f A * P := by
        calc P * (U * cfc f A * U) * P
            = (P * U) * cfc f A * (U * P) := by simp only [Matrix.mul_assoc]
          _ = P * cfc f A * P := by rw [hPU, hUP]
      rw [hterm, ← add_smul]
      norm_num
    rw [← hrhs, Matrix.le_iff]
    rw [Matrix.le_iff] at hconv
    have h := hconv.conjTranspose_mul_mul_same P
    rwa [hP.eq, Matrix.mul_sub, Matrix.sub_mul] at h
  rw [hdecomp, hPcfc]
  exact add_le_add_left hPconj _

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
  let M : Matrix k k ℂ := diagonal (fun x ↦ (d x : ℂ))
  have hM : M.IsHermitian := isHermitian_diagonal_ofReal d
  have hspM : spectrum ℝ M ⊆ I := by
    rw [spectrum_real_diagonal_ofReal]
    rintro _ ⟨x, rfl⟩
    rcases hd x with hx | hx
    · exact hspA hx
    · rwa [hx]
  let P : Matrix k k ℂ := W * Wᴴ
  have hP : P.IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hPP : P * P = P := by
    calc P * P = W * (Wᴴ * W) * Wᴴ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hW, Matrix.mul_one]
  let e : k ≃ Fin (Fintype.card k) := Fintype.equivFin k
  have hsub_mul (X Y : Matrix k k ℂ) :
      X.submatrix e.symm e.symm * Y.submatrix e.symm e.symm = (X * Y).submatrix e.symm e.symm :=
    Matrix.submatrix_mul_equiv X Y _ e.symm _
  have hproj_k : cfc f (P * M * P) ≤ P * cfc f M * P := by
    have h := hproj (Fintype.card k) (P.submatrix e.symm e.symm) (M.submatrix e.symm e.symm)
      (hP.submatrix e.symm) (by rw [hsub_mul, hPP]) (hM.submatrix e.symm)
      (by rwa [spectrum_submatrix_equiv])
    have hPMP : (P * M * P).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul (P * M) P, conjTranspose_mul P M, hP.eq, hM.eq]
      simp only [Matrix.mul_assoc]
    have h1 : P.submatrix e.symm e.symm * M.submatrix e.symm e.symm *
        P.submatrix e.symm e.symm = (P * M * P).submatrix e.symm e.symm := by
      rw [hsub_mul P M, hsub_mul (P * M) P]
    have h2 : P.submatrix e.symm e.symm * (cfc f M).submatrix e.symm e.symm *
        P.submatrix e.symm e.symm = (P * cfc f M * P).submatrix e.symm e.symm := by
      rw [hsub_mul P (cfc f M), hsub_mul (P * cfc f M) P]
    rw [h1, cfc_submatrix_equiv hPMP f e, cfc_submatrix_equiv hM f e, h2] at h
    rw [Matrix.le_iff] at h ⊢
    exact (Matrix.posSemidef_submatrix_equiv e.symm).mp h
  have hPMP_eq : P * M * P = W * (Wᴴ * M * W) * Wᴴ := by simp only [P, Matrix.mul_assoc]
  have hTAh : (Wᴴ * M * W).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq,
      Matrix.mul_assoc]
  have hconj : Wᴴ * cfc f (P * M * P) * W ≤ Wᴴ * (P * cfc f M * P) * W := by
    rw [Matrix.le_iff] at hproj_k ⊢
    have h := hproj_k.conjTranspose_mul_mul_same W
    rwa [Matrix.mul_sub, Matrix.sub_mul] at h
  have hlhs : Wᴴ * cfc f (P * M * P) * W = cfc f (T A) := by
    rw [hPMP_eq, conj_cfc_isometry hW hTAh f, hTA]
  have hrhs : Wᴴ * (P * cfc f M * P) * W = T (cfc f A) + f 0 • (1 - T 1) := by
    calc Wᴴ * (P * cfc f M * P) * W
        = (Wᴴ * W) * Wᴴ * cfc f M * W * (Wᴴ * W) := by simp only [P, Matrix.mul_assoc]
      _ = Wᴴ * cfc f M * W := by rw [hW, Matrix.one_mul, Matrix.mul_one]
      _ = T (cfc f A) + f 0 • (1 - T 1) := hTcfc f
  rw [hlhs, hrhs] at hconj
  have hdef : f 0 • (1 - T 1) ≤ 0 := by
    have hneg : 0 ≤ (-f 0) • (1 - T 1) :=
      ((Matrix.le_iff.mp hSub).smul (neg_nonneg.mpr hf0)).nonneg
    simpa [neg_smul] using neg_nonpos.mpr hneg
  exact hconj.trans (add_le_of_nonpos_right hdef)

/-- **Wolf Theorem 5.10(2):** the projection inequality `cfc f (P * A * P) ≤ P * cfc f A * P`
on `I ∋ 0` implies that `f` is operator convex on `I`. -/
theorem isOperatorConvexOn_of_proj_le {I : Set ℝ} {f : ℝ → ℝ} (h0 : (0 : ℝ) ∈ I)
    (hproj : ∀ (d : ℕ) (P A : Matrix (Fin d) (Fin d) ℂ),
      P.IsHermitian → P * P = P → A.IsHermitian → spectrum ℝ A ⊆ I →
      cfc f (P * A * P) ≤ P * cfc f A * P) :
    IsOperatorConvexOn I f := by
  intro d A B hA hB hspA hspB t ht
  let T : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun X ↦ t • X.toBlocks₁₁ + (1 - t) • X.toBlocks₂₂
      map_add' := fun X Y ↦ by
        ext i j; simp only [toBlocks₁₁, toBlocks₂₂, of_apply, Matrix.add_apply,
          Matrix.smul_apply, Complex.real_smul]; ring
      map_smul' := fun c X ↦ by
        ext i j; simp only [RingHom.id_apply, toBlocks₁₁, toBlocks₂₂, of_apply,
          Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; ring }
  have hT : IsPositiveMap T := fun X hX ↦
    ((hX.submatrix Sum.inl).smul ht.1).add ((hX.submatrix Sum.inr).smul (sub_nonneg.mpr ht.2))
  have hT1 : T 1 ≤ 1 := by
    have h1 : T 1 = 1 := by
      have h11 : (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ).toBlocks₁₁ = 1 := by
        ext i j; simp [toBlocks₁₁, Matrix.one_apply]
      have h22 : (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ).toBlocks₂₂ = 1 := by
        ext i j; simp [toBlocks₂₂, Matrix.one_apply]
      change t • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ).toBlocks₁₁ +
        (1 - t) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ).toBlocks₂₂ = 1
      rw [h11, h22, ← add_smul, add_sub_cancel, one_smul]
    rw [h1]
  let M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ := fromBlocks A 0 0 B
  have hM : M.IsHermitian := by
    rw [IsHermitian, fromBlocks_conjTranspose, hA.eq, hB.eq, conjTranspose_zero]
  have hspM : spectrum ℝ M ⊆ I := by
    intro x hx
    rw [← spectrum.algebraMap_mem_iff (S := ℂ), Complex.coe_algebraMap,
      spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hx
    have hEq : (x : ℂ) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ) - M =
        fromBlocks ((x : ℂ) • 1 - A) 0 0 ((x : ℂ) • 1 - B) := by
      ext i j; cases i <;> cases j <;> simp [M, Matrix.one_apply]
    rw [hEq, isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, IsUnit.mul_iff,
      ← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det] at hx
    push Not at hx
    by_cases hAunit : IsUnit ((x : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)
    · have hBnu := hx hAunit
      have hxB : x ∈ spectrum ℝ B := by
        rw [← spectrum.algebraMap_mem_iff (S := ℂ), Complex.coe_algebraMap,
          spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
        exact hBnu
      exact hspB hxB
    · have hxA : x ∈ spectrum ℝ A := by
        rw [← spectrum.algebraMap_mem_iff (S := ℂ), Complex.coe_algebraMap,
          spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
        exact hAunit
      exact hspA hxA
  have h := jensen_subunital_of_proj_le h0 hproj hT hT1 hM hspM
  have hTM : T M = t • A + (1 - t) • B := by simp [T, M]
  have hTcfc : T (cfc f M) = t • cfc f A + (1 - t) • cfc f B := by
    rw [cfc_fromBlocks_diag hA hB f]
    simp [T]
  rwa [hTM, hTcfc] at h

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

/-- `Matrix.blockDiagonal A` is Hermitian when every `A i` is Hermitian. -/
theorem isHermitian_blockDiagonal {ι m : Type*} [DecidableEq ι]
    {A : ι → Matrix m m ℂ} (hA : ∀ i, (A i).IsHermitian) :
    (Matrix.blockDiagonal A).IsHermitian := by
  rw [IsHermitian, Matrix.blockDiagonal_conjTranspose]
  exact congrArg Matrix.blockDiagonal (funext fun i ↦ (hA i).eq)

/-- Functional calculus acts blockwise on `Matrix.blockDiagonal A`. -/
theorem cfc_blockDiagonal {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {A : ι → Matrix m m ℂ} (hA : ∀ i, (A i).IsHermitian)
    (f : ℝ → ℝ) :
    cfc f (Matrix.blockDiagonal A) = Matrix.blockDiagonal (fun i ↦ cfc f (A i)) := by
  let U : Matrix (m × ι) (m × ι) ℂ :=
    Matrix.blockDiagonal (fun i ↦ ((hA i).eigenvectorUnitary : Matrix m m ℂ))
  let ev : m × ι → ℝ := fun p ↦ (hA p.2).eigenvalues p.1
  have hUmem : U ∈ unitary (Matrix (m × ι) (m × ι) ℂ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose,
      ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    constructor
    · have h1 : (fun i : ι ↦ ((hA i).eigenvectorUnitary : Matrix m m ℂ)ᴴ *
          ((hA i).eigenvectorUnitary : Matrix m m ℂ)) = 1 := funext fun i ↦ by
        simpa [Matrix.star_eq_conjTranspose] using
          Unitary.star_mul_self_of_mem (hA i).eigenvectorUnitary.prop
      rw [h1, Matrix.blockDiagonal_one]
    · have h1 : (fun i : ι ↦ ((hA i).eigenvectorUnitary : Matrix m m ℂ) *
          ((hA i).eigenvectorUnitary : Matrix m m ℂ)ᴴ) = 1 := funext fun i ↦ by
        simpa [Matrix.star_eq_conjTranspose] using
          Unitary.mul_star_self_of_mem (hA i).eigenvectorUnitary.prop
      rw [h1, Matrix.blockDiagonal_one]
  let Uu : unitary (Matrix (m × ι) (m × ι) ℂ) := ⟨U, hUmem⟩
  have hbd_diag (g : m × ι → ℝ) :
      Matrix.blockDiagonal (fun i ↦ diagonal (fun p ↦ (g (p, i) : ℂ))) =
        diagonal (fun x ↦ (g x : ℂ)) := by
    ext ⟨p, i⟩ ⟨q, j⟩
    by_cases hij : i = j
    · subst hij; simp [Matrix.blockDiagonal_apply, diagonal_apply]
    · simp [Matrix.blockDiagonal_apply, hij]
  have hAeq : Matrix.blockDiagonal A = U * diagonal (fun x ↦ (ev x : ℂ)) * star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose, ← hbd_diag ev,
      ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    congr 1; funext i
    simpa [Matrix.star_eq_conjTranspose] using (hA i).spectral_form
  rw [hAeq, cfc_conj_unitary (isHermitian_diagonal_ofReal ev) f Uu,
    cfc_diagonal ev f ((Set.finite_range ev).continuousOn f)]
  change U * diagonal (fun x ↦ (f (ev x) : ℂ)) * star U =
    Matrix.blockDiagonal (fun i ↦ cfc f (A i))
  rw [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose,
    ← hbd_diag (fun x ↦ f (ev x)), ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  congr 1; funext i
  rw [(hA i).cfc_eq, (hA i).cfc_form, Matrix.star_eq_conjTranspose]

/-- If every `spectrum ℝ (A i) ⊆ I`, then `spectrum ℝ (Matrix.blockDiagonal A) ⊆ I`. -/
theorem spectrum_blockDiagonal_subset {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {I : Set ℝ} {A : ι → Matrix m m ℂ}
    (hsp : ∀ i, spectrum ℝ (A i) ⊆ I) :
    spectrum ℝ (Matrix.blockDiagonal A) ⊆ I := by
  intro x hx
  by_contra hnot
  have hunit (i : ι) : IsUnit (algebraMap ℝ (Matrix m m ℂ) x - A i) := by
    by_contra hnu; exact hnot (hsp i hnu)
  choose u hu using hunit
  have hdiff : algebraMap ℝ (Matrix (m × ι) (m × ι) ℂ) x - Matrix.blockDiagonal A =
      Matrix.blockDiagonal (fun i ↦ algebraMap ℝ (Matrix m m ℂ) x - A i) := by
    rw [Algebra.algebraMap_eq_smul_one, ← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_smul,
      ← Matrix.blockDiagonal_sub]
    congr 1; funext i; simp [Algebra.algebraMap_eq_smul_one]
  have hinv :
      IsUnit (algebraMap ℝ (Matrix (m × ι) (m × ι) ℂ) x - Matrix.blockDiagonal A) := by
    rw [hdiff]
    refine ⟨⟨Matrix.blockDiagonal (fun i ↦ algebraMap ℝ (Matrix m m ℂ) x - A i),
      Matrix.blockDiagonal (fun i ↦ ((u i)⁻¹ : (Matrix m m ℂ)ˣ).1), ?_, ?_⟩, rfl⟩
    · rw [← Matrix.blockDiagonal_mul]
      have h1 : (fun i ↦ (algebraMap ℝ (Matrix m m ℂ) x - A i) *
          ((u i)⁻¹ : (Matrix m m ℂ)ˣ).1) = 1 := funext fun i ↦ by
        rw [← hu i]; exact Units.mul_inv (u i)
      rw [h1, Matrix.blockDiagonal_one]
    · rw [← Matrix.blockDiagonal_mul]
      have h1 : (fun i ↦ ((u i)⁻¹ : (Matrix m m ℂ)ˣ).1 *
          (algebraMap ℝ (Matrix m m ℂ) x - A i)) = 1 := funext fun i ↦ by
        rw [← hu i]; exact Units.inv_mul (u i)
      rw [h1, Matrix.blockDiagonal_one]
  exact hx hinv

/-- `sumBlockMap T (Matrix.blockDiagonal A) = ∑ i, T i (A i)`. -/
theorem sumBlockMap_blockDiagonal {ι m n : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (A : ι → Matrix m m ℂ) :
    sumBlockMap T (Matrix.blockDiagonal A) = ∑ i, T i (A i) := by
  change ∑ i, T i _ = ∑ i, T i (A i)
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (T i) ?_
  ext p q; simp [Matrix.blockDiagonal_apply]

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
    (by rwa [sumBlockMap_one]) (isHermitian_blockDiagonal hA)
    (spectrum_blockDiagonal_subset hspA)
  rwa [cfc_blockDiagonal hA f, sumBlockMap_blockDiagonal, sumBlockMap_blockDiagonal] at h

end Matrix
