/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import QICLean.Analysis.TensorProduct.ProductSource
public import QICLean.Channel.Schmidt.Rank

/-!
# Schmidt decomposition of bipartite vectors (Wolf Chapter 1, Proposition 1.1)

This file proves the Schmidt decomposition of a vector in a finite bipartite
Hilbert space, Proposition 1.1 of Wolf's *Quantum Channels & Operations*
(`Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`, lines 195–205).

A bipartite vector `ψ : Fin dA × Fin dB → ℂ` is read as its coefficient matrix
`Matrix.schmidtCoeffMatrix ψ`.  With `d = min dA dB`, the proposition provides
orthonormal bases `e` of `ℂ^dA` and `f` of `ℂ^dB` and nonnegative real
coefficients `λ j`, `j : Fin d`, such that
`ψ (a, b) = ∑ j, √(λ j) * e j a * f j b` and `∑ j, λ j = ∑ p, ‖ψ p‖ ^ 2`.
The number of nonzero `λ j` is the Schmidt rank of `ψ`, identified here with
the matrix rank of the coefficient matrix (`Matrix.schmidtRank`).

The proof applies the spectral theorem to the positive semidefinite matrix
`C * Cᴴ` (and to the transposed coefficient matrix when `dB < dA`), whose
eigenvector basis supplies one Schmidt basis; the normalized images of the
eigenvectors under `Cᴴ`, conjugated and completed to an orthonormal basis,
supply the other.  This is the singular value decomposition carried out for a
rectangular, possibly singular coefficient matrix, which is the generality of Wolf's
Proposition 1.1.

For a Schmidt decomposition `Ψ = ∑ α, a α ψ_L(α) ⊗ ψ_R(α)` with orthonormal families
`ψ_L` and `ψ_R` and any function `O`, the operators
`B_L = ∑ α, O α |ψ_L(α)⟩⟨ψ_L(α)| ⊗ 1` and `B_R = 1 ⊗ ∑ α, O α |ψ_R(α)⟩⟨ψ_R(α)|`
satisfy `B_L Ψ = B_R Ψ`; Hastings uses this identity in the proof of Lemma 3 of
*An area law for one-dimensional quantum systems*, arXiv:0705.2024v4, `law16.tex`,
lines 627–692 (at line 672).

## Main definitions

* `Matrix.IsSchmidtDecomposition`: orthonormal bases and nonnegative
  coefficients satisfying the decomposition and normalization of Wolf's
  Proposition 1.1 (lines 195–203).

## Main statements

* `Matrix.exists_schmidtDecomposition_of_le`: the `dA ≤ dB` case of the
  Schmidt decomposition.
* `Matrix.exists_isSchmidtDecomposition`: Wolf Chapter 1, Proposition 1.1
  (Schmidt decomposition), lines 195–203.
* `Matrix.IsSchmidtDecomposition.schmidtRank_eq_card_ne_zero`: the number of
  nonzero Schmidt coefficients is the Schmidt rank (line 204).
* `Matrix.sum_smul_vecMulVec_mulVec_of_orthonormal`: an operator diagonal in an orthonormal
  family acts on it by its eigenvalues.
* `Matrix.kronecker_one_mulVec_schmidt_eq_one_kronecker_mulVec`: Schmidt-diagonal operators
  act equally on both sides of the cut.
* `Matrix.exists_schmidtFrames`, `Matrix.exists_schmidtFrames_of_norm_eq_one`: schmidt frames of a
  bipartite vector.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 1,
  Proposition 1.1][Wolf2012QChannels]
-/

@[expose] public section

section Decomposition

open scoped Matrix InnerProductSpace ComplexOrder

namespace Matrix

variable {dA dB : ℕ}

private theorem orthonormal_conjugate_rescale {ι n : Type*} [DecidableEq ι] [Fintype n]
    (lam : ι → ℝ) (w : ι → EuclideanSpace ℂ n) (hlam0 : ∀ k, 0 ≤ lam k)
    (hgram : ∀ k l, lam k ≠ 0 → lam l ≠ 0 →
      ⟪w k, w l⟫_ℂ = if k = l then (lam k : ℂ) else 0) :
    let v : ι → EuclideanSpace ℂ n := fun k ↦
      WithLp.toLp 2 (star ((Real.sqrt (lam k) : ℂ)⁻¹ • ⇑(w k)))
    Orthonormal ℂ (({k | lam k ≠ 0} : Set ι).domRestrict v) := by
  intro v
  rw [orthonormal_iff_ite]
  rintro ⟨k, hk⟩ ⟨l, hl⟩
  have hk' : lam k ≠ 0 := hk
  have hl' : lam l ≠ 0 := hl
  have hstar (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hinner : ⟪v k, v l⟫_ℂ =
      (Real.sqrt (lam l) : ℂ)⁻¹ * (Real.sqrt (lam k) : ℂ)⁻¹ * ⟪w l, w k⟫_ℂ := by
    dsimp only [v]
    rw [EuclideanSpace.inner_toLp_toLp, star_star, star_smul, smul_dotProduct,
      dotProduct_smul, star_inv₀, hstar, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  change ⟪v k, v l⟫_ℂ = _
  rw [hinner, hgram l k hl' hk']
  rcases eq_or_ne k l with rfl | hkl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    have hsqrt : (Real.sqrt (lam k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ((hlam0 k).lt_of_ne hk'.symm)).ne'
    field_simp
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hlam0 k)]
  · rw [ite_eq_right hkl.symm, ite_eq_right (by simpa [Subtype.ext_iff] using hkl), mul_zero]

private theorem exists_conjugate_rescale_basis {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] (hcard : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card ι)
    (lam : ι → ℝ) (w : ι → EuclideanSpace ℂ n) (hlam0 : ∀ j, 0 ≤ lam j)
    (hgram : ∀ j k, ⟪w j, w k⟫_ℂ = if j = k then (lam j : ℂ) else 0) :
    ∃ f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n), ∀ (j : ι) (b : n),
      star ((w j).ofLp b) = (Real.sqrt (lam j) : ℂ) * (f j).ofLp b := by
  classical
  let v : ι → EuclideanSpace ℂ n :=
    fun k ↦ WithLp.toLp 2 (star ((Real.sqrt (lam k) : ℂ)⁻¹ • ⇑(w k)))
  let support : Set ι := {k | lam k ≠ 0}
  have hvortho : Orthonormal ℂ (support.domRestrict v) :=
    orthonormal_conjugate_rescale lam w hlam0 (fun j k _ _ ↦ hgram j k)
  obtain ⟨f, hf⟩ := hvortho.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨f, ?_⟩
  intro j b
  by_cases hj : lam j = 0
  · have hwj : w j = 0 := by
      have hjj := hgram j j
      rw [ite_eq_left rfl, hj, Complex.ofReal_zero] at hjj
      exact inner_self_eq_zero.mp hjj
    simp [hwj, hj]
  · have hsqrtne : (Real.sqrt (lam j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ((hlam0 j).lt_of_ne (Ne.symm hj))).ne'
    have hsr : star ((Real.sqrt (lam j) : ℂ)) = (Real.sqrt (lam j) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hf j (show j ∈ support from hj)]
    simp only [v, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      star_mul, star_inv₀, hsr, mul_comm (star ((w j).ofLp b)), mul_inv_cancel_left₀ hsqrtne]

private theorem exists_schmidt_right_basis (h : dA ≤ dB) (lam : Fin dA → ℝ)
    (w : Fin dA → EuclideanSpace ℂ (Fin dB)) (hlam0 : ∀ j, 0 ≤ lam j)
    (hgram : ∀ j k, ⟪w j, w k⟫_ℂ = if j = k then (lam j : ℂ) else 0) :
    ∃ f : OrthonormalBasis (Fin dB) ℂ (EuclideanSpace ℂ (Fin dB)), ∀ (j : Fin dA) (b : Fin dB),
      star ((w j).ofLp b) = (Real.sqrt (lam j) : ℂ) * (f (j.castLE h)).ofLp b := by
  classical
  -- Complete the family after padding the orthogonal vectors with zeros.
  let lamP (k : Fin dB) : ℝ := if hk : k.val < dA then lam ⟨k.val, hk⟩ else 0
  let wP (k : Fin dB) : EuclideanSpace ℂ (Fin dB) :=
    if hk : k.val < dA then w ⟨k.val, hk⟩ else 0
  have hpos (k : Fin dB) : 0 ≤ lamP k := by
    simp only [lamP]
    split_ifs with hk
    · exact hlam0 ⟨k.val, hk⟩
    · exact le_rfl
  have hgramP (k l : Fin dB) : ⟪wP k, wP l⟫_ℂ = if k = l then (lamP k : ℂ) else 0 := by
    by_cases hk : k.val < dA <;> by_cases hl : l.val < dA
    · have hkl : (⟨k.val, hk⟩ : Fin dA) = ⟨l.val, hl⟩ ↔ k = l := by
        rw [Fin.ext_iff, Fin.ext_iff]
      simp only [wP, lamP, dite_eq_left hk, dite_eq_left hl, hgram, hkl]
    · have hkl : k ≠ l := fun heq ↦ hl (heq ▸ hk)
      simp [wP, hk, hl, hkl]
    · simp [wP, lamP, hk]
    · simp [wP, lamP, hk]
  obtain ⟨f, hf⟩ := exists_conjugate_rescale_basis finrank_euclideanSpace lamP wP hpos hgramP
  refine ⟨f, fun j b ↦ ?_⟩
  have hlamP : lamP (j.castLE h) = lam j := dite_eq_left j.isLt
  have hwP : wP (j.castLE h) = w j := dite_eq_left j.isLt
  simpa only [hlamP, hwP] using hf (j.castLE h) b

/-- **Schmidt decomposition when the left factor is the smaller one.**
For `dA ≤ dB`, every `ψ : Fin dA × Fin dB → ℂ` decomposes as
`ψ (a, b) = ∑ j, √(λ j) * e j a * f j b` with orthonormal bases `e` of
`ℂ^dA` and `f` of `ℂ^dB`, nonnegative coefficients `λ`, and normalization
`∑ j, λ j = ∑ p, ‖ψ p‖ ^ 2`.

This is the `dA ≤ dB` case of Wolf Chapter 1, Proposition 1.1
(`Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`, lines 195–203).
The spectral theorem applied to `C * Cᴴ` supplies the eigenbasis `e` and the
eigenvalues `λ`; the normalized images of the eigenvectors under `Cᴴ`,
conjugated and completed to an orthonormal basis, supply `f`. -/
theorem exists_schmidtDecomposition_of_le (h : dA ≤ dB) (ψ : Fin dA × Fin dB → ℂ) :
    ∃ (e : OrthonormalBasis (Fin dA) ℂ (EuclideanSpace ℂ (Fin dA)))
      (f : OrthonormalBasis (Fin dB) ℂ (EuclideanSpace ℂ (Fin dB)))
      (lam : Fin dA → ℝ),
      (∀ j, 0 ≤ lam j) ∧
        (∀ a b, ψ (a, b) =
          ∑ j : Fin dA, (Real.sqrt (lam j) : ℂ) * e j a * f (j.castLE h) b) ∧
        ∑ j : Fin dA, lam j = ∑ p : Fin dA × Fin dB, ‖ψ p‖ ^ 2 := by
  classical
  set C : Matrix (Fin dA) (Fin dB) ℂ := schmidtCoeffMatrix ψ with hC
  have hM : (C * Cᴴ).PosSemidef := posSemidef_self_mul_conjTranspose C
  set e := hM.isHermitian.eigenvectorBasis with he
  set lam : Fin dA → ℝ := hM.isHermitian.eigenvalues with hlam
  have hlam0 : ∀ j, 0 ≤ lam j := fun j ↦ hM.eigenvalues_nonneg j
  -- the images `w j = Cᴴ *ᵥ e j` are orthogonal with squared norms `lam j`
  set w : Fin dA → EuclideanSpace ℂ (Fin dB) := fun j ↦ WithLp.toLp 2 (Cᴴ *ᵥ ⇑(e j)) with hw
  have hgram : ∀ j k, ⟪w j, w k⟫_ℂ = if j = k then (lam j : ℂ) else 0 := by
    intro j k
    have hstep : ⟪w j, w k⟫_ℂ = (lam k : ℂ) * ⟪e j, e k⟫_ℂ := by
      simp only [hw]
      rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        hM.isHermitian.mulVec_eigenvectorBasis k, RCLike.real_smul_eq_coe_smul (K := ℂ),
        dotProduct_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm]
      rfl
    rw [hstep, orthonormal_iff_ite.mp e.orthonormal j k]
    by_cases hjk : j = k <;> simp [hjk]
  obtain ⟨f, hf⟩ := exists_schmidt_right_basis h lam w hlam0 hgram
  -- the `b`-th Fourier coefficient of `C *ᵥ single b` in the basis `e`
  have hstar : ∀ x : Fin dA → ℂ, star (Cᴴ *ᵥ x) = star x ᵥ* C := fun x ↦ by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hcoeff : ∀ (j : Fin dA) (b : Fin dB),
      ⟪e j, WithLp.toLp 2 (C *ᵥ Pi.single b 1)⟫_ℂ =
        (Real.sqrt (lam j) : ℂ) * (f (j.castLE h)).ofLp b := by
    intro j b
    have h1 : ⟪e j, WithLp.toLp 2 (C *ᵥ Pi.single b 1)⟫_ℂ = star ((w j).ofLp b) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct_comm,
        Matrix.dotProduct_mulVec, ← hstar, dotProduct_single_one]
      simp only [hw, WithLp.ofLp_toLp, Pi.star_apply]
    rw [h1]
    exact hf j b
  -- assemble the entrywise decomposition
  have hpsi : ∀ a b, ψ (a, b) =
      ∑ j : Fin dA, (Real.sqrt (lam j) : ℂ) * e j a * (f (j.castLE h)).ofLp b := by
    intro a b
    have htoLp : WithLp.toLp 2 (C *ᵥ Pi.single b 1) =
        ∑ j : Fin dA, ((Real.sqrt (lam j) : ℂ) * (f (j.castLE h)).ofLp b) • e j := by
      rw [← e.sum_repr' (WithLp.toLp 2 (C *ᵥ Pi.single b 1))]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j b]
    have hfun : (C *ᵥ Pi.single b 1) =
        ∑ j : Fin dA, ((Real.sqrt (lam j) : ℂ) * (f (j.castLE h)).ofLp b) • ⇑(e j) := by
      have h2 := congrArg (WithLp.addEquiv 2 (Fin dA → ℂ)) htoLp
      rw [map_sum, WithLp.coe_addEquiv, WithLp.ofLp_toLp] at h2
      rw [h2]
      exact Finset.sum_congr rfl fun j _ ↦ WithLp.ofLp_smul _ _ _
    have happ := congrFun hfun a
    rw [Finset.sum_apply] at happ
    simp only [Pi.smul_apply, smul_eq_mul] at happ
    have hCa : C a b = (C *ᵥ Pi.single b 1) a := by
      rw [Matrix.mulVec_single_one]
      rfl
    rw [show ψ (a, b) = C a b by rw [hC, schmidtCoeffMatrix_apply], hCa, happ]
    exact Finset.sum_congr rfl fun j _ ↦ mul_right_comm _ _ _
  -- normalization: the eigenvalues sum to the squared norm of `ψ`
  have htrace : (C * Cᴴ).trace = ∑ j : Fin dA, (lam j : ℂ) :=
    hM.isHermitian.trace_eq_sum_eigenvalues
  have htrace2 : (C * Cᴴ).trace = ((∑ p : Fin dA × Fin dB, ‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (C * Cᴴ).trace = ∑ a : Fin dA, ∑ b : Fin dB, C a b * star (C a b) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, ← Finset.sum_product']
    push_cast
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ _
    rw [hC, schmidtCoeffMatrix_apply, mul_comm, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
  have hsum : ∑ j : Fin dA, lam j = ∑ p : Fin dA × Fin dB, ‖ψ p‖ ^ 2 := by
    have h3 : (∑ j : Fin dA, (lam j : ℂ)) = ((∑ p : Fin dA × Fin dB, ‖ψ p‖ ^ 2 : ℝ) : ℂ) :=
      htrace.symm.trans htrace2
    exact_mod_cast h3
  exact ⟨e, f, lam, hlam0, hpsi, hsum⟩

/-- The data of Wolf's Schmidt decomposition, Proposition 1.1
(`Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`, lines 195–203):
orthonormal bases `e` of `ℂ^dA` and `f` of `ℂ^dB` and nonnegative real
coefficients `λ j` indexed by `j : Fin (min dA dB)`, with
`ψ (a, b) = ∑ j, √(λ j) * e j a * f j b` and `∑ j, λ j = ∑ p, ‖ψ p‖ ^ 2`.
The coefficients `√(λ j)` are the Schmidt coefficients of `ψ`. -/
def IsSchmidtDecomposition {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (e : OrthonormalBasis (Fin dA) ℂ (EuclideanSpace ℂ (Fin dA)))
    (f : OrthonormalBasis (Fin dB) ℂ (EuclideanSpace ℂ (Fin dB)))
    (lam : Fin (min dA dB) → ℝ) : Prop :=
  (∀ j, 0 ≤ lam j) ∧
    (∀ a b, ψ (a, b) =
      ∑ j : Fin (min dA dB), (Real.sqrt (lam j) : ℂ) *
        e (j.castLE (min_le_left dA dB)) a * f (j.castLE (min_le_right dA dB)) b) ∧
    ∑ j : Fin (min dA dB), lam j = ∑ p : Fin dA × Fin dB, ‖ψ p‖ ^ 2

/-- **Schmidt decomposition** (Wolf Chapter 1, Proposition 1.1;
`Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`, lines 195–203).
For every vector `ψ` in a finite bipartite Hilbert space, with
`d = min dA dB`, there exist orthonormal bases `e` of `ℂ^dA` and `f` of
`ℂ^dB` and nonnegative coefficients `λ j`, `j : Fin d`, with
`ψ (a, b) = ∑ j, √(λ j) * e j a * f j b` and `∑ j, λ j = ∑ p, ‖ψ p‖ ^ 2`.

The case `dB < dA` is the case `dA ≤ dB` applied to the transposed
coefficient matrix, as in Wolf's proof sketch at line 207. -/
theorem exists_isSchmidtDecomposition (ψ : Fin dA × Fin dB → ℂ) :
    ∃ (e : OrthonormalBasis (Fin dA) ℂ (EuclideanSpace ℂ (Fin dA)))
      (f : OrthonormalBasis (Fin dB) ℂ (EuclideanSpace ℂ (Fin dB)))
      (lam : Fin (min dA dB) → ℝ), IsSchmidtDecomposition ψ e f lam := by
  rcases le_total dA dB with h | h
  · obtain ⟨e, f, lam, h0, heq, hnorm⟩ := exists_schmidtDecomposition_of_le h ψ
    refine ⟨e, f, fun j ↦ lam (j.cast (min_eq_left h)), fun j ↦ h0 _, ?_, ?_⟩
    · intro a b
      rw [heq a b]
      refine Fintype.sum_equiv (finCongr (min_eq_left h).symm) _ _ (fun j ↦ ?_)
      have e1 : (finCongr (min_eq_left h).symm j).cast (min_eq_left h) = j := Fin.ext rfl
      have e2 : (finCongr (min_eq_left h).symm j).castLE (min_le_left dA dB) = j :=
        Fin.ext rfl
      have e3 : (finCongr (min_eq_left h).symm j).castLE (min_le_right dA dB) =
          j.castLE h := Fin.ext rfl
      simp only [e1, e2, e3]
    · rw [← hnorm]
      refine Fintype.sum_equiv (finCongr (min_eq_left h)) _ _ (fun j ↦ ?_)
      rw [show j.cast (min_eq_left h) = finCongr (min_eq_left h) j from Fin.ext rfl]
  · obtain ⟨e', f', lam', h0, heq, hnorm⟩ :=
      exists_schmidtDecomposition_of_le h (fun p ↦ ψ p.swap)
    refine ⟨f', e', fun j ↦ lam' (j.cast (min_eq_right h)), fun j ↦ h0 _, ?_, ?_⟩
    · intro a b
      have h1 : ψ (a, b) =
          ∑ j : Fin dB, (Real.sqrt (lam' j) : ℂ) * e' j b * f' (j.castLE h) a :=
        heq b a
      rw [h1]
      refine Fintype.sum_equiv (finCongr (min_eq_right h).symm) _ _ (fun j ↦ ?_)
      have e1 : (finCongr (min_eq_right h).symm j).cast (min_eq_right h) = j :=
        Fin.ext rfl
      have e2 : (finCongr (min_eq_right h).symm j).castLE (min_le_left dA dB) =
          j.castLE h := Fin.ext rfl
      have e3 : (finCongr (min_eq_right h).symm j).castLE (min_le_right dA dB) = j :=
        Fin.ext rfl
      simp only [e1, e2, e3]
      rw [mul_right_comm]
    · have hsum : ∑ p : Fin dB × Fin dA, ‖(fun q ↦ ψ q.swap) p‖ ^ 2 =
          ∑ p : Fin dA × Fin dB, ‖ψ p‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.prodComm (Fin dB) (Fin dA)) _ _ (fun p ↦ rfl)
      rw [← hsum, ← hnorm]
      refine Fintype.sum_equiv (finCongr (min_eq_right h)) _ _ (fun j ↦ ?_)
      rw [show j.cast (min_eq_right h) = finCongr (min_eq_right h) j from Fin.ext rfl]

/-- **The number of nonzero Schmidt coefficients is the Schmidt rank**
(`Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`, line 204).
For any Schmidt decomposition of `ψ` with coefficients `λ`, the number of
nonzero `λ j` equals `Matrix.schmidtRank ψ`, the matrix rank of the
coefficient matrix. -/
theorem IsSchmidtDecomposition.schmidtRank_eq_card_ne_zero {dA dB : ℕ}
    {ψ : Fin dA × Fin dB → ℂ}
    {e : OrthonormalBasis (Fin dA) ℂ (EuclideanSpace ℂ (Fin dA))}
    {f : OrthonormalBasis (Fin dB) ℂ (EuclideanSpace ℂ (Fin dB))}
    {lam : Fin (min dA dB) → ℝ} (h : IsSchmidtDecomposition ψ e f lam) :
    schmidtRank ψ = Fintype.card {j // lam j ≠ 0} := by
  classical
  obtain ⟨h0, heq, _⟩ := h
  set C : Matrix (Fin dA) (Fin dB) ℂ := schmidtCoeffMatrix ψ with hC
  set E : Matrix (Fin dA) (Fin (min dA dB)) ℂ :=
    Matrix.of fun a j ↦ e (j.castLE (min_le_left dA dB)) a with hE
  set F : Matrix (Fin dB) (Fin (min dA dB)) ℂ :=
    Matrix.of fun b j ↦ f (j.castLE (min_le_right dA dB)) b with hF
  set σ : Fin (min dA dB) → ℂ := fun j ↦ (Real.sqrt (lam j) : ℂ) with hσ
  -- the decomposition in matrix form: `C = E * diagonal σ * Fᵀ`
  have hCE : C = E * Matrix.diagonal σ * Fᵀ := by
    ext a b
    rw [show C a b = ψ (a, b) by rw [hC, schmidtCoeffMatrix_apply], heq a b]
    simp only [hE, hF, hσ, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq']
    apply Finset.sum_congr rfl
    intro j _
    rw [ite_eq_left (Finset.mem_univ j)]
    ring
  have hE1 : Eᴴ * E = 1 := by
    calc
      Eᴴ * E = Matrix.gram ℂ
          (fun j : Fin (min dA dB) ↦ e (j.castLE (min_le_left dA dB))) := by
        rw [hE]
        simpa only [EuclideanSpace.basisFun_repr] using
          (Matrix.gram_eq_conjTranspose_mul
            (EuclideanSpace.basisFun (Fin dA) ℂ)
            (fun j : Fin (min dA dB) ↦ e (j.castLE (min_le_left dA dB)))).symm
      _ = 1 := Matrix.gram_eq_one_iff_orthonormal.mpr
        (e.orthonormal.comp _ (Fin.castLE_injective _))
  have hFcol : Fᴴ * F = 1 := by
    calc
      Fᴴ * F = Matrix.gram ℂ
          (fun j : Fin (min dA dB) ↦ f (j.castLE (min_le_right dA dB))) := by
        rw [hF]
        simpa only [EuclideanSpace.basisFun_repr] using
          (Matrix.gram_eq_conjTranspose_mul
            (EuclideanSpace.basisFun (Fin dB) ℂ)
            (fun j : Fin (min dA dB) ↦ f (j.castLE (min_le_right dA dB)))).symm
      _ = 1 := Matrix.gram_eq_one_iff_orthonormal.mpr
        (f.orthonormal.comp _ (Fin.castLE_injective _))
  have hF1 : Fᵀ * Fᵀᴴ = 1 := by
    simpa [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, Matrix.transpose_mul]
      using congrArg Matrix.transpose hFcol
  have hsr : ∀ j, star (σ j) = σ j := fun j ↦ by
    rw [hσ, Complex.star_def, Complex.conj_ofReal]
  -- `C * Cᴴ = E * diagonal λ * Eᴴ`
  have hD : Matrix.diagonal σ * (Matrix.diagonal σ)ᴴ =
      Matrix.diagonal fun j ↦ (lam j : ℂ) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    change σ j * star (σ j) = (lam j : ℂ)
    rw [hsr j, hσ, ← Complex.ofReal_mul, Real.mul_self_sqrt (h0 j)]
  have hCC : C * Cᴴ = E * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Eᴴ := by
    calc C * Cᴴ = (E * Matrix.diagonal σ * Fᵀ) * (Fᵀᴴ * ((Matrix.diagonal σ)ᴴ * Eᴴ)) := by
          rw [hCE, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      _ = E * Matrix.diagonal σ * (Fᵀ * Fᵀᴴ) * (Matrix.diagonal σ)ᴴ * Eᴴ := by
          simp only [Matrix.mul_assoc]
      _ = E * Matrix.diagonal σ * (Matrix.diagonal σ)ᴴ * Eᴴ := by
          rw [hF1, Matrix.mul_one]
      _ = E * (Matrix.diagonal σ * (Matrix.diagonal σ)ᴴ) * Eᴴ := by
          simp only [Matrix.mul_assoc]
      _ = E * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Eᴴ := by rw [hD]
  -- rank comparison through the isometry `E`
  have hle1 : (E * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Eᴴ).rank ≤
      (Matrix.diagonal fun j ↦ (lam j : ℂ)).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hexpand : Eᴴ * (E * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Eᴴ) * E =
      Matrix.diagonal fun j ↦ (lam j : ℂ) := by
    rw [show Eᴴ * (E * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Eᴴ) * E =
        (Eᴴ * E) * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * (Eᴴ * E) by
      simp only [Matrix.mul_assoc], hE1, Matrix.one_mul, Matrix.mul_one]
  have hle2 : (Matrix.diagonal fun j ↦ (lam j : ℂ)).rank ≤
      (E * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Eᴴ).rank := by
    have h2 := (Matrix.rank_mul_le_left
        (Eᴴ * (E * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Eᴴ)) E).trans
      (Matrix.rank_mul_le_right Eᴴ (E * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Eᴴ))
    rwa [hexpand] at h2
  have hcard : Fintype.card {j // (lam j : ℂ) ≠ 0} = Fintype.card {j // lam j ≠ 0} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight fun j ↦ Complex.ofReal_ne_zero
  calc schmidtRank ψ = C.rank := by rw [schmidtRank, hC]
    _ = (C * Cᴴ).rank := (Matrix.rank_self_mul_conjTranspose C).symm
    _ = (E * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Eᴴ).rank := by rw [hCC]
    _ = (Matrix.diagonal fun j ↦ (lam j : ℂ)).rank := le_antisymm hle1 hle2
    _ = Fintype.card {j // (lam j : ℂ) ≠ 0} := Matrix.rank_diagonal _
    _ = Fintype.card {j // lam j ≠ 0} := hcard

section SchmidtDiagonal

open scoped Kronecker

variable {l r κ : Type*} [Fintype l] [Fintype r] [Fintype κ]

/-- An operator diagonal in an orthonormal family `ψ`, with eigenvalue `O β` on `ψ β`,
maps `ψ α` to `O α • ψ α`. -/
theorem sum_smul_vecMulVec_mulVec_of_orthonormal [DecidableEq κ] {n : Type*} [Fintype n]
    (O : κ → ℂ) (ψ : κ → n → ℂ)
    (hψ : ∀ α β, star (ψ α) ⬝ᵥ ψ β = if α = β then 1 else 0) (α : κ) :
    (∑ β, O β • vecMulVec (ψ β) (star (ψ β))) *ᵥ ψ α = O α • ψ α := by
  simp [sum_mulVec, smul_mulVec, vecMulVec_mulVec, hψ]

/-- Hastings, arXiv:0705.2024v4, Lemma 3, `law16.tex` lines 627–692, the identity used at
line 672: for a Schmidt
decomposition `Ψ = ∑ α, a α ψL α ⊗ ψR α` with orthonormal families `ψL` and `ψR`,
the operator `∑ α, O α |ψL α⟩⟨ψL α| ⊗ 1` and the operator
`1 ⊗ ∑ α, O α |ψR α⟩⟨ψR α|` agree on `Ψ`, both giving `∑ α, a α O α ψL α ⊗ ψR α`. -/
theorem kronecker_one_mulVec_schmidt_eq_one_kronecker_mulVec
    [DecidableEq l] [DecidableEq r] [DecidableEq κ]
    (a O : κ → ℂ) (ψL : κ → l → ℂ) (ψR : κ → r → ℂ)
    (hL : ∀ α β, star (ψL α) ⬝ᵥ ψL β = if α = β then 1 else 0)
    (hR : ∀ α β, star (ψR α) ⬝ᵥ ψR β = if α = β then 1 else 0) :
    ((∑ α, O α • vecMulVec (ψL α) (star (ψL α))) ⊗ₖ (1 : Matrix r r ℂ)) *ᵥ
        (fun p => ∑ α, a α * (ψL α p.1 * ψR α p.2)) =
      ((1 : Matrix l l ℂ) ⊗ₖ (∑ α, O α • vecMulVec (ψR α) (star (ψR α)))) *ᵥ
        (fun p => ∑ α, a α * (ψL α p.1 * ψR α p.2)) := by
  ext ⟨i, k⟩
  have hLC := congrFun (congrFun (schmidtCoeffMatrix_kronecker_one_mulVec
    (∑ α, O α • vecMulVec (ψL α) (star (ψL α)))
    (fun p : l × r => ∑ α, a α * (ψL α p.1 * ψR α p.2))) i) k
  have hRC := congrFun (congrFun (schmidtCoeffMatrix_one_kronecker_mulVec
    (∑ α, O α • vecMulVec (ψR α) (star (ψR α)))
    (fun p : l × r => ∑ α, a α * (ψL α p.1 * ψR α p.2))) i) k
  rw [schmidtCoeffMatrix_apply] at hLC hRC
  rw [hLC, hRC]
  have hC : schmidtCoeffMatrix (fun p : l × r => ∑ α, a α * (ψL α p.1 * ψR α p.2)) =
      ∑ α, a α • vecMulVec (ψL α) (ψR α) := by
    ext x y
    simp [vecMulVec_apply, Matrix.sum_apply]
  rw [hC, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose,
    sum_smul_vecMulVec_mulVec_of_orthonormal O ψL hL,
    sum_smul_vecMulVec_mulVec_of_orthonormal O ψR hR]
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun α _ => by ring

end SchmidtDiagonal

end Matrix

end Decomposition

section SchmidtFrames

/-!
## Schmidt frames of a bipartite vector

A vector `ψ` on `L × R` with finite `L` and `R` is written as
`ψ (l, r) = ∑_a √λ_a E l a F r a` with nonnegative weights `λ_a` of total mass `‖ψ‖²` and two
rectangular isometries `E`, `F` (`Eᴴ E = 1`, `Fᴴ F = 1`) with `min (|L|, |R|)` columns:
Schmidt's theorem with its bases read as matrices on arbitrary finite types. A unit vector
gives probability weights.

### Main results

* `Matrix.exists_schmidtFrames`: Schmidt frames with weights of mass `‖ψ‖²`.
* `Matrix.exists_schmidtFrames_of_norm_eq_one`: probability weights for a unit vector.

### References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*,
  September 24, 2026, `04-compression.tex:279–309`, `eq:compression-random-source`.
* Wolf, *Quantum Channels & Operations*, Chapter 1, Proposition 1.1 (Schmidt decomposition).
-/

open Matrix
open scoped BigOperators ComplexConjugate

namespace Matrix

noncomputable section

/-- The matrix whose columns are an orthonormal family has orthonormal columns. -/
private theorem column_isometry_of_orthonormal {L I : Type*} [Fintype L] [DecidableEq I]
    (v : I → EuclideanSpace ℂ L) (hv : Orthonormal ℂ v) :
    (Matrix.of (fun l i ↦ v i l)).conjTranspose * Matrix.of (fun l i ↦ v i l) = 1 := by
  classical
  calc
    _ = Matrix.gram ℂ v := by
      simpa only [EuclideanSpace.basisFun_repr] using
        (Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun L ℂ) v).symm
    _ = 1 := Matrix.gram_eq_one_iff_orthonormal.mpr hv

/-- Schmidt frames for an arbitrary finite bipartite Euclidean vector: nonnegative weights of
mass `‖ψ‖²`, including for the zero vector, and two matrices with orthonormal columns.
Source: `eq:compression-random-source`, `04-compression.tex:281–289`;
Schmidt existence is supplied by Wolf Proposition 1.1 through
`Matrix.exists_isSchmidtDecomposition`. -/
theorem exists_schmidtFrames {L R : Type*} [Fintype L] [Fintype R]
    (ψ : EuclideanSpace ℂ (L × R)) :
    ∃ (lam : Fin (min (Fintype.card L) (Fintype.card R)) → ℝ)
      (E : Matrix L (Fin (min (Fintype.card L) (Fintype.card R))) ℂ)
      (F : Matrix R (Fin (min (Fintype.card L) (Fintype.card R))) ℂ),
      (∀ a, 0 ≤ lam a) ∧ E.conjTranspose * E = 1 ∧ F.conjTranspose * F = 1 ∧
        schmidtFrameVector lam E F = ψ.ofLp ∧ ∑ a, lam a = ‖ψ‖ ^ 2 := by
  classical
  let eL : L ≃ Fin (Fintype.card L) := Fintype.equivFin L
  let eR : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  let ψFin : Fin (Fintype.card L) × Fin (Fintype.card R) → ℂ :=
    fun p ↦ ψ (eL.symm p.1, eR.symm p.2)
  obtain ⟨e, f, lam, hnonneg, hrepr, hmass⟩ := Matrix.exists_isSchmidtDecomposition ψFin
  let tL := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eL.symm
  let tR := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eR.symm
  let vL : Fin (min (Fintype.card L) (Fintype.card R)) → EuclideanSpace ℂ L :=
    fun a ↦ tL (e (a.castLE (min_le_left _ _)))
  let vR : Fin (min (Fintype.card L) (Fintype.card R)) → EuclideanSpace ℂ R :=
    fun a ↦ tR (f (a.castLE (min_le_right _ _)))
  let E : Matrix L (Fin (min (Fintype.card L) (Fintype.card R))) ℂ :=
    Matrix.of fun l a ↦ vL a l
  let F : Matrix R (Fin (min (Fintype.card L) (Fintype.card R))) ℂ :=
    Matrix.of fun r a ↦ vR a r
  have hvL : Orthonormal ℂ vL :=
    (e.orthonormal.comp _ (Fin.castLE_injective _)).comp_linearIsometryEquiv tL
  have hvR : Orthonormal ℂ vR :=
    (f.orthonormal.comp _ (Fin.castLE_injective _)).comp_linearIsometryEquiv tR
  refine ⟨lam, E, F, hnonneg, column_isometry_of_orthonormal vL hvL,
    column_isometry_of_orthonormal vR hvR, ?_, ?_⟩
  · funext p
    have h := hrepr (eL p.1) (eR p.2)
    simpa only [ψFin, Equiv.symm_apply_apply, E, F, Matrix.of_apply,
      vL, vR, tL, tR, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, Equiv.symm_symm, schmidtFrameVector] using h.symm
  · rw [hmass, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (eL.symm.prodCongr eR.symm) _ _ (fun p ↦ rfl)

/-- A unit vector has Schmidt frames whose weights are probabilities.
Source: `eq:compression-random-source`, `04-compression.tex:281–290`. -/
theorem exists_schmidtFrames_of_norm_eq_one {L R : Type*} [Fintype L] [Fintype R]
    (ψ : EuclideanSpace ℂ (L × R)) (hψ : ‖ψ‖ = 1) :
    ∃ (lam : Fin (min (Fintype.card L) (Fintype.card R)) → ℝ)
      (E : Matrix L (Fin (min (Fintype.card L) (Fintype.card R))) ℂ)
      (F : Matrix R (Fin (min (Fintype.card L) (Fintype.card R))) ℂ),
      (∀ a, 0 ≤ lam a) ∧ ∑ a, lam a = 1 ∧ E.conjTranspose * E = 1 ∧
        F.conjTranspose * F = 1 ∧ schmidtFrameVector lam E F = ψ.ofLp := by
  obtain ⟨lam, E, F, hnonneg, hE, hF, hrepr, hmass⟩ := exists_schmidtFrames ψ
  exact ⟨lam, E, F, hnonneg, by simpa [hψ] using hmass, hE, hF, hrepr⟩

end

end Matrix

end SchmidtFrames
