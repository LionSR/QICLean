/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixCongruence
public import QICLean.Analysis.Norm.MatrixOperatorSpace
public import QICLean.Channel.Irreducible.CollatzWielandt
public import QICLean.Channel.Irreducible.Similarity
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Algebra.Hermitian.FrameOperator
import QICLean.Spectral.Radius.SpectralRadius
import QICLean.Channel.FixedPoint.Stationary.StationaryStates
import QICLean.Channel.KrausMap.SupportCompletion
import QICLean.Channel.Schwarz.RussoDye
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Spectral-radius Perron--Frobenius theorems (Wolf Theorems 6.3(4) and 6.5)

This module proves Wolf's spectral-radius Perron--Frobenius theorems for
positive maps on `M_D(ℂ)`:

## Main results

* `spectralRadius_similarityMap_eq`: the spectral radius is invariant under the
  positive-congruence similarity used for Perron gauges.
* `spectralRadius_eq_of_posDef_eigenvector_of_positive`:
  if `E ρ = r • ρ` with `ρ > 0` and `r > 0`, then the spectral radius of `E`
  is `r`.
* `exists_wolfTheorem63_of_irreducible_positive`: the corrected `r ≥ 0`
  form of all four conclusions of Wolf Theorem 6.3.
* `exists_wolfTheorem63_of_irreducible_positive_of_ne_zero`: Wolf's printed
  `r > 0` form under the necessary explicit nonzero-map hypothesis.
* `spectralRadius_le_of_upperCollatzWielandtFeasible_of_posDef`: an upper
  Collatz--Wielandt pair with a positive-definite matrix bounds the spectral
  radius.
* `exists_density_eigenvector_spectralRadius`: Wolf Theorem 6.5, proving that
  the spectral radius of every positive map on a nonzero matrix algebra is an
  eigenvalue with a density-matrix eigenvector.

The invariance of the peripheral eigenvalues and of primitivity under the same
similarity is in `QICLean.Channel.Peripheral.Spectrum.Conjugation`.

## Approach

For Theorem 6.3(4) (Wolf lines 671--680), the positive-definite Perron
eigenvector is used to conjugate and rescale the map to a positive unital map.
Wolf Proposition 6.1 gives spectral radius one there; similarity invariance and
the scalar spectral-radius identity transport the result back.

For Theorem 6.5 (stated without proof at Wolf lines 743--747), we regularize
the map by a positive trace-and-prepare term.  The regularized maps have
positive-definite density eigenvectors by the density-matrix fixed-point
theorem.  Compactness gives a limiting density eigenvector for the original
map, and the upper Collatz--Wielandt bound identifies the limiting eigenvalue
with the spectral radius.  No Kraus or complete-positivity hypothesis enters
either argument.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 6.2,
  Theorems 6.3 and 6.5][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix MatrixOrder Pointwise ComplexOrder BigOperators NNReal ENNReal TNOperatorSpace
open Matrix Finset

variable {D : ℕ}

/-! ## Spectral radius identity (Wolf 6.3(4)) -/

section SimilarityCLM

/-- Spectral radius is invariant under the congruence similarity
`X ↦ C⁻¹ * E (C * X * Cᴴ) * (Cᴴ)⁻¹`.

Source context: arXiv:1606.00608, lines 214--235, fixes the transfer-map
spectral radius when passing to normal blocks.  The equality here is the
finite-dimensional similarity identity used to transport that normalization
through a bond-space gauge.  See also M. Wolf, *Quantum Channels & Operations:
Guided Tour*, Section 6.2, the similarity step in the proof of Theorem 6.3
[Wolf2012QChannels]. -/
theorem spectralRadius_similarityMap_eq
    (C : Matrix (Fin D) (Fin D) ℂ) (hC : C.det ≠ 0)
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
        (similarityMap (D := D) C E)) =
      spectralRadius ℂ
        ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) E) := by
  let Φ : (Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) ≃ₐ[ℂ]
      MatrixCLM (Fin D) :=
    Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)
  have hsim_alg :
      similarityMap (D := D) C E =
        (Matrix.congruenceLinearEquiv C hC).symm.conjAlgEquiv ℂ E := by
    apply LinearMap.ext
    intro X
    ext i j
    simp [similarityMap, LinearEquiv.conjAlgEquiv_apply, Matrix.mul_assoc]
  have hspec_left :
      spectrum ℂ (Φ (similarityMap (D := D) C E)) =
        spectrum ℂ (similarityMap (D := D) C E) :=
    AlgEquiv.spectrum_eq Φ (similarityMap (D := D) C E)
  have hspec_alg :
      spectrum ℂ (similarityMap (D := D) C E) = spectrum ℂ E := by
    rw [hsim_alg]
    exact AlgEquiv.spectrum_eq
      ((Matrix.congruenceLinearEquiv C hC).symm.conjAlgEquiv ℂ) E
  have hspec_right :
      spectrum ℂ (Φ E) = spectrum ℂ E :=
    AlgEquiv.spectrum_eq Φ E
  have hspec :
      spectrum ℂ (Φ (similarityMap (D := D) C E)) = spectrum ℂ (Φ E) := by
    rw [hspec_left, hspec_alg, hspec_right]
  change spectralRadius ℂ (Φ (similarityMap (D := D) C E)) = spectralRadius ℂ (Φ E)
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]

end SimilarityCLM

/-- **Perron eigenvalue equals spectral radius for a positive map**
(Wolf Theorem 6.3(4)).

If `T X = r X` with `X > 0` and `r > 0`, conjugation by `X¹⁄²` and
rescaling by `r⁻¹` give the positive unital map
`A ↦ r⁻¹ X⁻¹⁄² T(X¹⁄² A X¹⁄²) X⁻¹⁄²`.
Wolf Proposition 6.1 gives spectral radius one for that map.  Spectral-radius
invariance under similarity and its scalar rule then give `ρ(T) = r`.

Irreducibility and complete positivity are not needed once the
positive-definite Perron pair has been supplied. -/
theorem spectralRadius_eq_of_posDef_eigenvector_of_positive
    [NeZero D]
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hT : IsPositiveMap T)
    (X : Matrix (Fin D) (Fin D) ℂ) (r : ℝ)
    (hX : X.PosDef) (hr : 0 < r)
    (hEig : T X = (r : ℂ) • X) :
    spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) T) =
      ENNReal.ofReal r := by
  let S : Matrix (Fin D) (Fin D) ℂ := CFC.sqrt X
  have hS_herm : Sᴴ = S := by
    simpa [S] using Matrix.conjTranspose_cfc_sqrt (ρ := X)
  have hS_det : S.det ≠ 0 := by
    exact (by simpa [S] using hX.isUnit_det_cfc_sqrt.ne_zero)
  have hS_inv_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (Ne.isUnit hS_det)
  have hS_mul_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S (Ne.isUnit hS_det)
  have hS_sq : S * S = X := by
    change CFC.sqrt X * CFC.sqrt X = X
    exact CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hr_complex : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let T' : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    (r : ℂ)⁻¹ • similarityMap (D := D) S T
  have hscale_nonneg : (0 : ℂ) ≤ (r : ℂ)⁻¹ := by
    exact inv_nonneg.mpr (by exact_mod_cast hr.le)
  have hT'_pos : IsPositiveMap T' := by
    intro A hA
    have hsim := hT.similarityMap S A hA
    simpa only [T', LinearMap.smul_apply] using hsim.smul hscale_nonneg
  have hT'_one : T' 1 = 1 := by
    change (r : ℂ)⁻¹ •
      (S⁻¹ * T (S * (1 : Matrix (Fin D) (Fin D) ℂ) * Sᴴ) * (Sᴴ)⁻¹) = 1
    rw [Matrix.mul_one, hS_herm, hS_sq, hEig]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hr_complex,
      one_smul]
    calc
      S⁻¹ * X * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hS_sq]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_inv_mul, hS_mul_inv, Matrix.one_mul]
  have hrad_T' : spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) T') = 1 :=
    hT'_pos.spectralRadius_eq_one_of_map_one_eq_one hT'_one
  have hsim : spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
        (similarityMap (D := D) S T)) =
      spectralRadius ℂ
        ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) T) :=
    spectralRadius_similarityMap_eq (D := D) S hS_det T
  have hscale : spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) T') =
      (‖((r : ℂ)⁻¹)‖₊ : ℝ≥0∞) *
        spectralRadius ℂ
          ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
            (similarityMap (D := D) S T)) := by
    have hT'_clm :
        ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) T') =
          (r : ℂ)⁻¹ •
            ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
              (similarityMap (D := D) S T)) := by
      rfl
    rw [hT'_clm]
    simpa only [eNorm_eq_nnNorm] using spectralRadius_smul (r : ℂ)⁻¹
      ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
        (similarityMap (D := D) S T))
  have hnorm_inv : (‖((r : ℂ)⁻¹)‖₊ : ℝ≥0∞) = (ENNReal.ofReal r)⁻¹ := by
    let rInvNN : ℝ≥0 := ⟨r⁻¹, by positivity⟩
    have hnorm_cast : ‖(r : ℂ)‖ = r := by
      simp [abs_of_pos hr]
    have hnorm_nnn : ‖((r : ℂ)⁻¹)‖₊ = rInvNN := by
      apply Subtype.ext
      change ‖((r : ℂ)⁻¹)‖ = (rInvNN : ℝ)
      rw [show (rInvNN : ℝ) = r⁻¹ by rfl, norm_inv]
      simpa using congrArg Inv.inv hnorm_cast
    calc
      (‖((r : ℂ)⁻¹)‖₊ : ℝ≥0∞) = (rInvNN : ℝ≥0∞) :=
        congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hnorm_nnn
      _ = ENNReal.ofReal (r⁻¹) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        rfl
      _ = (ENNReal.ofReal r)⁻¹ := by rw [ENNReal.ofReal_inv_of_pos hr]
  have hscaled_one : (ENNReal.ofReal r)⁻¹ *
      spectralRadius ℂ
        ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) T) = 1 := by
    calc
      (ENNReal.ofReal r)⁻¹ *
          spectralRadius ℂ
            ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) T)
          = (‖((r : ℂ)⁻¹)‖₊ : ℝ≥0∞) *
              spectralRadius ℂ
                ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
                  (similarityMap (D := D) S T)) := by rw [hnorm_inv, hsim]
      _ = spectralRadius ℂ
            ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) T') :=
              hscale.symm
      _ = 1 := hrad_T'
  have hr_enn_ne_zero : ENNReal.ofReal r ≠ 0 := by
    intro hzero
    have hr_nonpos : r ≤ 0 := by
      simpa [ENNReal.ofReal_eq_zero] using hzero
    exact (not_le_of_gt hr) hr_nonpos
  have hr_enn_ne_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    spectralRadius ℂ
        ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) T)
        = ENNReal.ofReal r * ((ENNReal.ofReal r)⁻¹ *
            spectralRadius ℂ
              ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) T)) := by
                symm
                rw [← mul_assoc, ENNReal.mul_inv_cancel hr_enn_ne_zero hr_enn_ne_top,
                  one_mul]
    _ = ENNReal.ofReal r * 1 := by rw [hscaled_one]
    _ = ENNReal.ofReal r := by rw [mul_one]

/-- Nonnegative boundary form of the positive-map Perron spectral-radius
identity.  If `r = 0`, positivity and the positive-definite eigenvector force
`T = 0`; otherwise this is
`spectralRadius_eq_of_posDef_eigenvector_of_positive`. -/
theorem spectralRadius_eq_of_posDef_eigenvector_of_positive_of_nonneg
    [NeZero D]
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hT : IsPositiveMap T)
    (X : Matrix (Fin D) (Fin D) ℂ) (r : ℝ)
    (hX : X.PosDef) (hr : 0 ≤ r)
    (hEig : T X = (r : ℂ) • X) :
    spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) T) =
      ENNReal.ofReal r := by
  rcases hr.eq_or_lt with hrzero | hrpos
  · have hrzero' : r = 0 := hrzero.symm
    have hTzero : T = 0 := by
      apply hT.eq_zero_of_map_posDef_eq_zero hX
      simpa [hrzero'] using hEig
    subst T
    simp [hrzero']
  · exact spectralRadius_eq_of_posDef_eigenvector_of_positive
      T hT X r hX hrpos hEig

/-- **Wolf Theorem 6.3, corrected boundary form.**  An irreducible positive
map on a nonzero full matrix algebra has a common lower/upper
Collatz--Wielandt value `r ≥ 0`, attained at a positive-definite density
matrix `X` with `T X = r X`.  Its ordinary `r`-eigenspace is one-dimensional,
every positive eigenvalue with a nonzero positive semidefinite eigenvector
equals `r`, and `r` is the spectral radius.

The value is allowed to be zero exactly to retain the one-dimensional zero-map
boundary case omitted in Wolf's original statement. -/
theorem exists_wolfTheorem63_of_irreducible_positive [NeZero D]
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hT : IsPositiveMap T) (hIrr : IsIrreducibleMap T) :
    ∃ X : Matrix (Fin D) (Fin D) ℂ, ∃ r : ℝ,
      X ∈ densityMatrices D ∧ 0 ≤ r ∧ X.PosDef ∧
        T X = (r : ℂ) • X ∧
        LowerCollatzWielandtFeasible T X r ∧
        UpperCollatzWielandtFeasible T X r ∧
        (∀ Y, ∀ a : ℝ, LowerCollatzWielandtFeasible T Y a → a ≤ r) ∧
        (∀ Y, ∀ a : ℝ, UpperCollatzWielandtFeasible T Y a → r ≤ a) ∧
        Module.finrank ℂ (Module.End.eigenspace T (r : ℂ)) = 1 ∧
        (∀ (Y : Matrix (Fin D) (Fin D) ℂ) (lam : ℝ),
          0 < lam → Y.PosSemidef → Y ≠ 0 →
            T Y = (lam : ℂ) • Y → lam = r) ∧
        spectralRadius ℂ
          ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) T) =
            ENNReal.ofReal r := by
  obtain ⟨X, r, hXdensity, hr, hX, hX_eig, hLowerAtX, hUpperAtX,
      hLowerMax, hUpperMin⟩ :=
    exists_posDef_common_collatzWielandt_value_of_irreducible_positive
      T hT hIrr
  have hfinrank :
      Module.finrank ℂ (Module.End.eigenspace T (r : ℂ)) = 1 :=
    finrank_eigenspace_eq_one_of_irreducible_positive
      T hT hIrr hr hX hX_eig
  have hpositive_eigenvalue :
      ∀ (Y : Matrix (Fin D) (Fin D) ℂ) (lam : ℝ),
        0 < lam → Y.PosSemidef → Y ≠ 0 →
          T Y = (lam : ℂ) • Y → lam = r := by
    intro Y lam hlam hY hY_ne hY_eig
    by_cases hrzero : r = 0
    · have hTzero : T = 0 := by
        apply hT.eq_zero_of_map_posDef_eq_zero hX
        simpa [hrzero] using hX_eig
      have hlam_complex : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
      have hsmul : (lam : ℂ) • Y = 0 := by
        rw [← hY_eig, hTzero, LinearMap.zero_apply]
      exact (hY_ne ((smul_eq_zero.mp hsmul).resolve_left hlam_complex)).elim
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hrzero)
      exact positive_eigenvalue_eq_perron_of_irreducible_positive
        T hT hIrr hrpos hX hX_eig hlam hY hY_ne hY_eig
  have hradius :=
    spectralRadius_eq_of_posDef_eigenvector_of_positive_of_nonneg
      T hT X r hX hr hX_eig
  exact ⟨X, r, hXdensity, hr, hX, hX_eig, hLowerAtX, hUpperAtX,
    hLowerMax, hUpperMin, hfinrank, hpositive_eigenvalue, hradius⟩

/-- **Wolf Theorem 6.3, source form.**  If the irreducible positive map is
nonzero, the common Collatz--Wielandt value in
`exists_wolfTheorem63_of_irreducible_positive` is strictly positive.  This is
Wolf's original statement with the necessary one-dimensional zero-map boundary
excluded explicitly. -/
theorem exists_wolfTheorem63_of_irreducible_positive_of_ne_zero [NeZero D]
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hT : IsPositiveMap T) (hIrr : IsIrreducibleMap T) (hT_ne : T ≠ 0) :
    ∃ X : Matrix (Fin D) (Fin D) ℂ, ∃ r : ℝ,
      X ∈ densityMatrices D ∧ 0 < r ∧ X.PosDef ∧
        T X = (r : ℂ) • X ∧
        LowerCollatzWielandtFeasible T X r ∧
        UpperCollatzWielandtFeasible T X r ∧
        (∀ Y, ∀ a : ℝ, LowerCollatzWielandtFeasible T Y a → a ≤ r) ∧
        (∀ Y, ∀ a : ℝ, UpperCollatzWielandtFeasible T Y a → r ≤ a) ∧
        Module.finrank ℂ (Module.End.eigenspace T (r : ℂ)) = 1 ∧
        (∀ (Y : Matrix (Fin D) (Fin D) ℂ) (lam : ℝ),
          0 < lam → Y.PosSemidef → Y ≠ 0 →
            T Y = (lam : ℂ) • Y → lam = r) ∧
        spectralRadius ℂ
          ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) T) =
            ENNReal.ofReal r := by
  obtain ⟨X, r, hXdensity, hr, hX, hX_eig, hLowerAtX, hUpperAtX,
      hLowerMax, hUpperMin, hfinrank, hpositive_eigenvalue, hradius⟩ :=
    exists_wolfTheorem63_of_irreducible_positive T hT hIrr
  have hr_ne : r ≠ 0 := by
    intro hrzero
    apply hT_ne
    apply hT.eq_zero_of_map_posDef_eq_zero hX
    simpa [hrzero] using hX_eig
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr_ne)
  exact ⟨X, r, hXdensity, hrpos, hX, hX_eig, hLowerAtX, hUpperAtX,
    hLowerMax, hUpperMin, hfinrank, hpositive_eigenvalue, hradius⟩

/-! ## Upper Collatz--Wielandt spectral bound and Wolf Theorem 6.5 -/

section SpectralRadiusEigenvector

open scoped Matrix.Norms.L2Operator

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- A positive map satisfying `T X ≤ a X` at a positive-definite density
matrix has spectral radius at most `a`.

This is a reusable upper Collatz--Wielandt bound in the terminology of Wolf
Equation (6.30).  Conjugating by `X¹⁄²` makes the comparison vector the
identity.  The positive-similarity invariance of the spectrum and the
Russo--Dye estimate of Wolf Proposition 6.1 then give the result. -/
theorem spectralRadius_le_of_upperCollatzWielandtFeasible_of_posDef [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T)
    {X : Mat} {a : ℝ} (hX : X.PosDef)
    (hUpper : UpperCollatzWielandtFeasible T X a) :
    spectralRadius ℂ (Module.End.toContinuousLinearMap Mat T) ≤ ENNReal.ofReal a := by
  let S : Mat := CFC.sqrt X
  have hS_herm : Sᴴ = S := by
    simpa [S] using Matrix.conjTranspose_cfc_sqrt (ρ := X)
  have hS_det : S.det ≠ 0 := by
    simpa [S] using hX.isUnit_det_cfc_sqrt.ne_zero
  have hS_inv_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (Ne.isUnit hS_det)
  have hS_mul_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S (Ne.isUnit hS_det)
  have hS_sq : S * S = X := by
    change CFC.sqrt X * CFC.sqrt X = X
    exact CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hSinv_X_Sinv : S⁻¹ * X * S⁻¹ = 1 := by
    calc
      S⁻¹ * X * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hS_sq]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_inv_mul, hS_mul_inv, Matrix.one_mul]
  let U : Mat →ₗ[ℂ] Mat := similarityMap (D := D) S T
  have hU : IsPositiveMap U := hT.similarityMap S
  have ha : 0 ≤ a := upperCollatzWielandtFeasible_nonneg T hT hUpper
  have hgap : (((a : ℂ) • (1 : Mat)) - U 1).PosSemidef := by
    have hcongr := hUpper.2.mul_mul_conjTranspose_same S⁻¹
    have hSinv_herm : (S⁻¹)ᴴ = S⁻¹ := by
      rw [Matrix.conjTranspose_nonsing_inv, hS_herm]
    rw [hSinv_herm] at hcongr
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      hSinv_X_Sinv] at hcongr
    have hUone : U 1 = S⁻¹ * T X * S⁻¹ := by
      simp [U, similarityMap, hS_herm, hS_sq]
    simpa only [hUone] using hcongr
  have hUone_nonneg : 0 ≤ U 1 := (hU 1 Matrix.PosSemidef.one).nonneg
  have hUone_le : U 1 ≤ (a : ℂ) • (1 : Mat) := by
    rw [Matrix.le_iff]
    exact hgap
  have hnorm : ‖U 1‖ ≤ a := by
    have hmono : ‖U 1‖ ≤ ‖(a : ℂ) • (1 : Mat)‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (A := Mat) hUone_le hUone_nonneg
    simpa [norm_smul, abs_of_nonneg ha] using hmono
  have hsim_alg :
      U = (Matrix.congruenceLinearEquiv S hS_det).symm.conjAlgEquiv ℂ T := by
    apply LinearMap.ext
    intro A
    ext i j
    simp [U, similarityMap, LinearEquiv.conjAlgEquiv_apply, Matrix.mul_assoc]
  have hspec : spectrum ℂ U = spectrum ℂ T := by
    rw [hsim_alg]
    exact AlgEquiv.spectrum_eq
      ((Matrix.congruenceLinearEquiv S hS_det).symm.conjAlgEquiv ℂ) T
  let aNN : ℝ≥0 := ⟨a, ha⟩
  have hrad := spectralRadius_le_of_forall_eigenvalue_nnnorm_le
    T aNN (fun μ hμ ↦ by
      have hμU : Module.End.HasEigenvalue U μ := by
        rw [Module.End.hasEigenvalue_iff_mem_spectrum, hspec]
        exact Module.End.hasEigenvalue_iff_mem_spectrum.mp hμ
      have hμnorm : ‖μ‖ ≤ a :=
        (hU.eigenvalue_norm_le_norm_map_one μ hμU).trans hnorm
      exact_mod_cast hμnorm)
  calc
    spectralRadius ℂ (Module.End.toContinuousLinearMap Mat T) ≤
        (aNN : ℝ≥0∞) := hrad
    _ = ENNReal.ofReal a := by rw [ENNReal.coe_nnreal_eq]; rfl

/-- Add a positive trace-and-prepare term to a positive map. -/
private noncomputable def positiveTraceRegularization
    (T : Mat →ₗ[ℂ] Mat) (ε : ℝ) : Mat →ₗ[ℂ] Mat :=
  T + (ε : ℂ) • Matrix.tracePrepareMap (Matrix.maximallyMixedOn (dA := D))

private theorem positiveTraceRegularization_apply_density
    (T : Mat →ₗ[ℂ] Mat) (ε : ℝ) {X : Mat} (hX : X ∈ densityMatrices D) :
    positiveTraceRegularization T ε X =
      T X + (ε : ℂ) • Matrix.maximallyMixedOn := by
  simp [positiveTraceRegularization, Matrix.tracePrepareMap_apply, hX.2]

private theorem positiveTraceRegularization_isPositive
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsPositiveMap (positiveTraceRegularization T ε) := by
  have hprepare : IsPositiveMap
      (Matrix.tracePrepareMap (Matrix.maximallyMixedOn (dA := D)) : Mat →ₗ[ℂ] Mat) :=
    (Matrix.tracePrepareMap_isCPMap
      Matrix.maximallyMixedOn Matrix.maximallyMixedOn_posSemidef).isPositiveMap
  intro X hX
  exact (hT X hX).add ((hprepare X hX).smul (by exact_mod_cast hε))

/-- The regularized map has a positive-definite density eigenvector.  Its
eigenvalue is an upper Collatz--Wielandt feasible value for the original map
and is given by the trace formula used in the limiting argument. -/
private theorem exists_positiveTraceRegularization_eigenpair [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X ∈ densityMatrices D, ∃ r : ℝ,
      0 < r ∧ X.PosDef ∧
        positiveTraceRegularization T ε X = (r : ℂ) • X ∧
        UpperCollatzWielandtFeasible T X r ∧
        r = (Matrix.trace (T X)).re + ε := by
  have hregPos : IsPositiveMap (positiveTraceRegularization T ε) :=
    positiveTraceRegularization_isPositive T hT hε.le
  have hεmixed :
      ((ε : ℂ) • Matrix.maximallyMixedOn (dA := D)).PosDef := by
    simpa only [Complex.coe_smul] using
      (Matrix.maximallyMixedOn_posDef (dA := D)).smul hε
  have hregPd : ∀ X ∈ densityMatrices D,
      (positiveTraceRegularization T ε X).PosDef := by
    intro X hX
    rw [positiveTraceRegularization_apply_density T ε hX]
    exact Matrix.PosDef.posSemidef_add (hT X hX.1) hεmixed
  have hregNe : ∀ X ∈ densityMatrices D,
      positiveTraceRegularization T ε X ≠ 0 := by
    intro X hX
    exact (Matrix.PosDef.isUnit (hregPd X hX)).ne_zero
  obtain ⟨X, hX, r, hr, hEig⟩ :=
    exists_density_eigenvector_of_positive_of_nonvanishing
      (positiveTraceRegularization T ε) hregPos hregNe
  have hXpd : X.PosDef := by
    have hscaled := (hregPd X hX).smul (inv_pos.mpr hr)
    simpa [hEig, smul_smul, hr.ne'] using hscaled
  refine ⟨X, hX, r, hr, hXpd, hEig, ?_, ?_⟩
  · refine ⟨hX, ?_⟩
    rw [← hEig, positiveTraceRegularization_apply_density T ε hX]
    simpa only [add_sub_cancel_left] using hεmixed.posSemidef
  · have htrace := congrArg Matrix.trace hEig
    rw [positiveTraceRegularization_apply_density T ε hX, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.maximallyMixedOn_trace, hX.2,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at htrace
    have hre := congrArg Complex.re htrace
    simpa using hre.symm

/-- **Wolf Theorem 6.5 (spectral radius and positive eigenvectors).**
For a positive map `T` on `M_D(ℂ)` with `D > 0`, the spectral radius `ϱ` of
`T` is an eigenvalue, with a positive-semidefinite eigenvector `X`
normalized to unit trace: `T X = ϱ X`.

Source: Wolf, *Quantum Channels & Operations*, Theorem 6.5
(`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 743--747).
The source states the theorem without proof.  The proof here passes to the
limit of the positive-definite eigenvectors of the regularized maps
`T + ε tr(·) 𝟙/D`, using the upper Collatz--Wielandt bound for the
spectral-radius comparison. -/
theorem exists_density_eigenvector_spectralRadius [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T) :
    ∃ X ∈ densityMatrices D, ∃ r : ℝ, 0 ≤ r ∧ T X = (r : ℂ) • X ∧
      spectralRadius ℂ (Module.End.toContinuousLinearMap Mat T) = ENNReal.ofReal r := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n ↦ Nat.one_div_pos_of_nat
  have hε0 : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose Xs hXs rs _ hXpd hEig hUpper hrs using
    fun n ↦ exists_positiveTraceRegularization_eigenpair T hT (hε n)
  obtain ⟨X, hX, φ, hφ, hlim⟩ := densityMatrices_isCompact.tendsto_subseq hXs
  have hTcont : Continuous T := LinearMap.continuous_of_finiteDimensional T
  let r : ℝ := (Matrix.trace (T X)).re
  have hεφ : Filter.Tendsto (ε ∘ φ) Filter.atTop (nhds 0) :=
    hε0.comp hφ.tendsto_atTop
  have hrlim : Filter.Tendsto (rs ∘ φ) Filter.atTop (nhds r) := by
    have hcont : Continuous fun Y : Mat ↦ (Matrix.trace (T Y)).re :=
      Complex.continuous_re.comp (continuous_id.matrix_trace.comp hTcont)
    have h := ((hcont.tendsto X).comp hlim).add hεφ
    rw [add_zero] at h
    refine h.congr fun n ↦ ?_
    simp [Function.comp, hrs]
  have hr : 0 ≤ r := ge_of_tendsto' hrlim fun n ↦ by
    rw [Function.comp_apply, hrs]
    exact add_nonneg (by simpa using (RCLike.nonneg_iff.mp
      (hT _ (hXs (φ n)).1).trace_nonneg).1) (hε _).le
  have hTX : T X = (r : ℂ) • X := by
    have hleft : Filter.Tendsto
        (fun n ↦ positiveTraceRegularization T (ε (φ n)) (Xs (φ n)))
        Filter.atTop (nhds (T X + ((0 : ℝ) : ℂ) • Matrix.maximallyMixedOn)) := by
      refine (((hTcont.tendsto X).comp hlim).add
        (((Complex.continuous_ofReal.tendsto 0).comp hεφ).smul_const _)).congr fun n ↦ ?_
      rw [positiveTraceRegularization_apply_density T _ (hXs (φ n))]
      rfl
    have hright : Filter.Tendsto
        (fun n ↦ positiveTraceRegularization T (ε (φ n)) (Xs (φ n)))
        Filter.atTop (nhds ((r : ℂ) • X)) := by
      refine (((Complex.continuous_ofReal.tendsto r).comp hrlim).smul hlim).congr fun n ↦ ?_
      rw [hEig]
      rfl
    simpa using tendsto_nhds_unique hleft hright
  refine ⟨X, hX, r, hr, hTX, le_antisymm ?_ ?_⟩
  · refine ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto r).comp hrlim) fun n ↦ ?_
    exact spectralRadius_le_of_upperCollatzWielandtFeasible_of_posDef T hT
      (hXpd (φ n)) (hUpper (φ n))
  · have hXne : X ≠ 0 := by
      rintro rfl
      simpa using hX.2
    have hEigval : Module.End.HasEigenvalue T (r : ℂ) := by
      apply Module.End.hasEigenvalue_of_hasEigenvector
      exact ⟨Module.End.mem_eigenspace_iff.mpr hTX, hXne⟩
    have hSpec : (r : ℂ) ∈ spectrum ℂ (Module.End.toContinuousLinearMap Mat T) := by
      rw [AlgEquiv.spectrum_eq (Module.End.toContinuousLinearMap Mat) T]
      exact Module.End.hasEigenvalue_iff_mem_spectrum.mp hEigval
    rw [spectralRadius_eq_of_unital]
    calc
      ENNReal.ofReal r = (‖(r : ℂ)‖₊ : ℝ≥0∞) := by
        rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hr]
        congr 1
        ext
        simp [abs_of_nonneg hr]
      _ ≤ ⨆ μ ∈ spectrum ℂ (Module.End.toContinuousLinearMap Mat T), (‖μ‖₊ : ℝ≥0∞) :=
        le_iSup₂ (f := fun μ _ ↦ (‖μ‖₊ : ℝ≥0∞)) (r : ℂ) hSpec

end SpectralRadiusEigenvector
