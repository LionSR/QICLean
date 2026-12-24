/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Irreducible.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import QICLean.Analysis.Norm.MatrixOperatorSpace
public import QICLean.Channel.Basic
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Channel.FixedPoint.MeanErgodic.Cesaro
import QICLean.Channel.Irreducible.SpectralRadius

/-!
# Wolf Theorem 6.4: spectral characterization of irreducibility

This module proves that, for a nonzero positive map `T` on a nonzero full
matrix algebra, Wolf Theorem 6.4 characterizes irreducibility by three
spectral facts: the spectral radius is an ordinary nondegenerate eigenvalue,
and it has positive-definite right and left eigenvectors.  The left eigenvector
is stated for
`Matrix.traceAdjointMap T`, the adjoint with respect to Wolf's bilinear trace
pairing.

The reverse implication follows Wolf's proof.  If `Y > 0` is the left Perron
eigenvector and `S = sqrt Y`, then

`T' = r⁻¹ • similarityMap S⁻¹ T`

is positive and trace preserving, and `S * X * S > 0` is fixed by `T'`.  A
proper invariant corner for `T'` contains a stationary density matrix.  Pulling
that matrix back through the similarity gives a positive-semidefinite
`r`-eigenvector of `T`, contradicting uniqueness of positive-semidefinite
`r`-eigenvectors (in particular, contradicting one-dimensionality of the
ordinary `r`-eigenspace).

The hypothesis `T ≠ 0` is a necessary boundary correction to the printed
statement: on `M₁(ℂ)`, the zero map is irreducible, but its spectral radius is
zero and hence it cannot satisfy the printed strict-positive condition
`T(X) = r X > 0`.

## Main declarations

* `IsPositiveMap.isIrreducibleMap_of_forall_fixed_density_posDef`: a positive trace-preserving
  map whose stationary density matrices are all positive definite is irreducible.
* `isIrreducibleMap_of_positive_tracePreserving_posDef_fixedPoint_unique`:
  a positive trace-preserving map with a positive-definite fixed point and no
  independent positive-semidefinite fixed point is irreducible.
* `isIrreducibleMap_of_positive_posDef_eigenvectors_unique`:
  the reverse spectral criterion assuming only positive-definite right and
  trace-adjoint left eigenvectors for `r > 0` and PSD eigenvector uniqueness.
* `HasWolfSpectralProperties`: the exact source-facing spectral condition.
* `hasWolfSpectralProperties_of_irreducible_positive`: the forward implication.
* `isIrreducibleMap_of_hasWolfSpectralProperties`: the reverse implication.
* `wolf_theorem_6_4`: Wolf Theorem 6.4 with the necessary nonzero-map boundary.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem 6.4; local
  source `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 698--721.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder NNReal ENNReal TNOperatorSpace
open Matrix

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ## Positive trace-preserving fixed-point criterion -/

/-- A positive trace-preserving map whose stationary density matrices are all positive definite is
irreducible.

This is the fixed-point contradiction at the heart of Wolf's proof of Theorem 6.4. If an invariant
projection `P ≠ 0` existed, the Cesàro mean inside the corner `P M_D P` would produce a stationary
density matrix supported in that corner; as this matrix is invertible, so is `P`, hence `P = 1`. -/
theorem IsPositiveMap.isIrreducibleMap_of_forall_fixed_density_posDef
    {E : Mat →ₗ[ℂ] Mat} (hE : IsPositiveMap E) (hTP : IsTracePreservingMap E)
    (hfixed : ∀ ρ ∈ densityMatrices D, E ρ = ρ → ρ.PosDef) :
    IsIrreducibleMap E := by
  refine fun P hP hpres ↦ or_iff_not_imp_left.2 fun hP0 ↦ ?_
  obtain ⟨ρ, hρ, hcorner, hfix⟩ :=
    IsPositiveMap.exists_fixed_density_of_preserves_compression E hE hTP hP hP0 hpres
  refine (IsIdempotentElem.iff_eq_one_of_isUnit ?_).1 hP.2
  have hunit := (hfixed ρ hρ hfix).isUnit
  rw [← hcorner, mul_assoc] at hunit
  exact isUnit_of_mul_isUnit_left hunit

/-- A positive trace-preserving map with a positive-definite fixed point and no
other PSD fixed points except scalar multiples of it is irreducible (Wolf, Theorem 6.4). -/
theorem isIrreducibleMap_of_positive_tracePreserving_posDef_fixedPoint_unique
    [NeZero D]
    (E : Mat →ₗ[ℂ] Mat)
    (hE : IsPositiveMap E) (hTP : IsTracePreservingMap E)
    (ρ : Mat)
    (hρ_pd : ρ.PosDef)
    (_hρ_fix : E ρ = ρ)
    (huniq : ∀ σ : Mat,
      σ.PosSemidef → E σ = σ → ∃ c : ℂ, σ = c • ρ) :
    IsIrreducibleMap E := by
  refine hE.isIrreducibleMap_of_forall_fixed_density_posDef hTP fun σ hσ hfix ↦ ?_
  obtain ⟨c, rfl⟩ := huniq σ hσ.1 hfix
  have hc : c = ρ.trace⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [Matrix.trace_smul, smul_eq_mul] using hσ.2)
  exact hρ_pd.smul (hc ▸ inv_pos.2 hρ_pd.trace_pos)

/-! ## Reverse spectral criterion from positive-definite right and left eigenvectors -/

/-- A positive map with positive-definite right and trace-adjoint left eigenvectors
for a common eigenvalue `r > 0`, and with every positive-semidefinite right
`r`-eigenvector proportional to `X`, is irreducible.

This factors out the similarity and invariant-corner argument of Wolf Theorem 6.4
(local source lines 712--720) without requiring the spectral-radius identity or full
complex nondegeneracy in advance.  No Kraus representation or complete positivity
is assumed. -/
theorem isIrreducibleMap_of_positive_posDef_eigenvectors_unique [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T)
    {r : ℝ} (hr : 0 < r)
    {X Y : Mat} (hX : X.PosDef) (hX_eig : T X = (r : ℂ) • X)
    (hY : Y.PosDef) (hY_eig : Matrix.traceAdjointMap T Y = (r : ℂ) • Y)
    (huniq : ∀ Z : Mat, Z.PosSemidef → T Z = (r : ℂ) • Z → ∃ c : ℂ, Z = c • X) :
    IsIrreducibleMap T := by
  let S : Mat := CFC.sqrt Y
  have hS_herm : Sᴴ = S := by
    simpa [S] using Matrix.conjTranspose_cfc_sqrt (ρ := Y)
  have hS_det : IsUnit S.det := by
    simpa [S] using hY.isUnit_det_cfc_sqrt
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hS_unit : IsUnit S := by
    simpa [S] using
      (CFC.isUnit_sqrt_iff Y hY.posSemidef.nonneg).2 (Matrix.PosDef.isUnit hY)
  have hS_inv_inv : S⁻¹⁻¹ = S := by
    let := hS_unit.invertible
    exact Matrix.inv_inv_of_invertible S
  have hS_inv_herm : (S⁻¹)ᴴ = S⁻¹ := by
    simpa [hS_herm] using Matrix.conjTranspose_nonsing_inv S
  have hS_sq : S * S = Y := by
    exact CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg
  have hr_complex : (r : ℂ) ≠ 0 := by
    exact_mod_cast hr.ne'
  let T' : Mat →ₗ[ℂ] Mat :=
    (r : ℂ)⁻¹ • similarityMap (D := D) S⁻¹ T
  have hT'_pos : IsPositiveMap T' := by
    intro A hA
    have hsim := hT.similarityMap S⁻¹ A hA
    have hr_inv_nonneg : (0 : ℂ) ≤ (r : ℂ)⁻¹ :=
      inv_nonneg.mpr (by exact_mod_cast hr.le)
    simpa only [T', LinearMap.smul_apply] using hsim.smul hr_inv_nonneg
  have hT'_tp : IsTracePreservingMap T' := by
    intro A
    let Z : Mat := S⁻¹ * A * S⁻¹
    calc
      Matrix.trace (T' A) =
          (r : ℂ)⁻¹ * Matrix.trace (S * T Z * S) := by
        simp [T', similarityMap, Z, hS_inv_inv, hS_inv_herm]
      _ = (r : ℂ)⁻¹ * Matrix.trace (Y * T Z) := by
        rw [← hS_sq]
        congr 1
        exact Matrix.trace_mul_cycle S (T Z) S
      _ = (r : ℂ)⁻¹ *
          Matrix.trace (Matrix.traceAdjointMap T Y * Z) := by
        rw [Matrix.trace_traceAdjointMap_mul]
      _ = (r : ℂ)⁻¹ *
          Matrix.trace (((r : ℂ) • Y) * Z) := by
        rw [hY_eig]
      _ = (r : ℂ)⁻¹ *
          ((r : ℂ) * Matrix.trace (Y * Z)) := by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = Matrix.trace (Y * Z) := by
        rw [← mul_assoc, inv_mul_cancel₀ hr_complex, one_mul]
      _ = Matrix.trace A := by
        rw [← hS_sq]
        change Matrix.trace ((S * S) * (S⁻¹ * A * S⁻¹)) = Matrix.trace A
        rw [show (S * S) * (S⁻¹ * A * S⁻¹) = S * A * S⁻¹ by
          calc
            (S * S) * (S⁻¹ * A * S⁻¹) = S * ((S * S⁻¹) * A) * S⁻¹ := by
              simp only [Matrix.mul_assoc]
            _ = S * A * S⁻¹ := by rw [hS_mul_inv, Matrix.one_mul]]
        rw [Matrix.trace_mul_cycle S A S⁻¹, hS_inv_mul, Matrix.one_mul]
  have hS_vecMul_inj : Function.Injective fun v : Fin D → ℂ => Matrix.vecMul v S := by
    intro v w hvw
    have h' := congrArg (fun x => Matrix.vecMul x S⁻¹) hvw
    simpa [Matrix.vecMul_vecMul, hS_mul_inv] using h'
  let X' : Mat := S * X * S
  have hX'_pd : X'.PosDef := by
    simpa [X', hS_herm] using hX.mul_mul_conjTranspose_same hS_vecMul_inj
  have hX'_fix : T' X' = X' := by
    calc
      T' X' = (r : ℂ)⁻¹ •
          (S * T (((S⁻¹ * S) * X) * (S * S⁻¹)) * S) := by
        simp [T', X', similarityMap, hS_inv_inv, hS_inv_herm, Matrix.mul_assoc]
      _ = (r : ℂ)⁻¹ • (S * T X * S) := by
        rw [hS_inv_mul, Matrix.one_mul, hS_mul_inv, Matrix.mul_one]
      _ = (r : ℂ)⁻¹ • (S * ((r : ℂ) • X) * S) := by
        rw [hX_eig]
      _ = X' := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          inv_mul_cancel₀ hr_complex, one_smul]
  have huniq' : ∀ τ : Mat, τ.PosSemidef → T' τ = τ →
      ∃ c : ℂ, τ = c • X' := by
    intro τ hτ hτ_fix
    let Z : Mat := S⁻¹ * τ * S⁻¹
    have hZ_psd : Z.PosSemidef := by
      simpa [Z, hS_inv_herm, Matrix.mul_assoc] using hτ.mul_mul_conjTranspose_same S⁻¹
    have hZ_eig : T Z = (r : ℂ) • Z := by
      have hscaled' : S⁻¹ * T' τ * S⁻¹ = (r : ℂ)⁻¹ • T Z := by
        calc
          S⁻¹ * T' τ * S⁻¹ =
              S⁻¹ * ((r : ℂ)⁻¹ • (S * T Z * S)) * S⁻¹ := by
            simp [T', Z, similarityMap, hS_inv_inv, hS_inv_herm, Matrix.mul_assoc]
          _ = (r : ℂ)⁻¹ • ((S⁻¹ * S) * T Z * (S * S⁻¹)) := by
            simp [Matrix.mul_assoc]
          _ = (r : ℂ)⁻¹ • T Z := by
            rw [hS_inv_mul, Matrix.one_mul, hS_mul_inv, Matrix.mul_one]
      have hscaled : (r : ℂ)⁻¹ • T Z = Z := by
        rw [← hscaled', hτ_fix]
      have h := congrArg (fun M => (r : ℂ) • M) hscaled
      simpa [smul_smul, hr_complex, Matrix.mul_assoc] using h
    obtain ⟨c, hc⟩ := huniq Z hZ_psd hZ_eig
    refine ⟨c, ?_⟩
    calc
      τ = (S * S⁻¹) * τ * (S⁻¹ * S) := by
        rw [hS_mul_inv, Matrix.one_mul, hS_inv_mul, Matrix.mul_one]
      _ = S * Z * S := by simp [Z, Matrix.mul_assoc]
      _ = S * (c • X) * S := by rw [hc]
      _ = c • X' := by simp [X', Matrix.mul_assoc]
  have hT'_irr : IsIrreducibleMap T' :=
    isIrreducibleMap_of_positive_tracePreserving_posDef_fixedPoint_unique
      T' hT'_pos hT'_tp X' hX'_pd hX'_fix huniq'
  have hsimilarity_irr : IsIrreducibleMap (similarityMap (D := D) S⁻¹ T) := by
    have hscaled := isIrreducibleMap_smul hr_complex hT'_irr
    simpa [T', smul_smul, hr_complex] using hscaled
  have hS_inv_det : (S⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hS_det.ne_zero
  exact (isIrreducibleMap_similarity_iff (D := D) hS_inv_det).mp hsimilarity_irr

/-! ## Wolf Theorem 6.4 -/

/-- A witness for the spectral condition in Wolf Theorem 6.4.

The real number `r` represents the spectral radius through
`spectralRadius_eq`.  The field `finrank_eigenspace_eq_one` is ordinary
geometric nondegeneracy over `ℂ`; it is not restricted to positive
semidefinite eigenvectors and makes no assertion about algebraic multiplicity.
The left eigenvector is expressed through the trace-pairing adjoint, without a
Kraus or complete-positivity hypothesis. -/
structure WolfSpectralProperties (T : Mat →ₗ[ℂ] Mat) where
  r : ℝ
  r_pos : 0 < r
  spectralRadius_eq :
    spectralRadius ℂ ((Module.End.toContinuousLinearMap Mat) T) = ENNReal.ofReal r
  X : Mat
  X_posDef : X.PosDef
  right_eigenvector : T X = (r : ℂ) • X
  Y : Mat
  Y_posDef : Y.PosDef
  left_eigenvector : Matrix.traceAdjointMap T Y = (r : ℂ) • Y
  finrank_eigenspace_eq_one :
    Module.finrank ℂ (Module.End.eigenspace T (r : ℂ)) = 1

/-- `HasWolfSpectralProperties T` asserts the existence of the right and left
Perron data in `WolfSpectralProperties T`. -/
def HasWolfSpectralProperties (T : Mat →ₗ[ℂ] Mat) : Prop :=
  Nonempty (WolfSpectralProperties T)

/-- Wolf Theorem 6.4, forward implication, for an arbitrary nonzero positive
map.  Wolf Theorem 6.3 supplies the ordinary simple right Perron eigenspace;
its trace-adjoint consequence supplies a positive-definite left eigenvector at
the same eigenvalue. -/
theorem hasWolfSpectralProperties_of_irreducible_positive [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T)
    (hIrr : IsIrreducibleMap T) (hT_ne : T ≠ 0) :
    HasWolfSpectralProperties T := by
  obtain ⟨X, r, _hXdensity, hr, hX, hX_eig, _hLowerAtX, _hUpperAtX,
      _hLowerMax, _hUpperMin, hfinrank, _hpositive_eigenvalue, hradius⟩ :=
    exists_wolfTheorem63_of_irreducible_positive_of_ne_zero T hT hIrr hT_ne
  obtain ⟨Y, hY, hY_eig⟩ :=
    exists_posDef_traceAdjointMap_eigenvector_at_perron T hT hIrr hr hX hX_eig
  exact ⟨
    { r := r
      r_pos := hr
      spectralRadius_eq := hradius
      X := X
      X_posDef := hX
      right_eigenvector := hX_eig
      Y := Y
      Y_posDef := hY
      left_eigenvector := hY_eig
      finrank_eigenspace_eq_one := hfinrank }⟩

/-- If an eigenspace has dimension one and contains the nonzero vector `X`,
then every eigenvector in it is a scalar multiple of `X`. -/
private theorem eigenvector_eq_smul_of_finrank_eigenspace_eq_one
    {T : Mat →ₗ[ℂ] Mat} {r : ℝ} {X Z : Mat}
    (hX_ne : X ≠ 0) (hX_eig : T X = (r : ℂ) • X)
    (hfinrank : Module.finrank ℂ (Module.End.eigenspace T (r : ℂ)) = 1)
    (hZ_eig : T Z = (r : ℂ) • Z) :
    ∃ c : ℂ, Z = c • X := by
  let x : Module.End.eigenspace T (r : ℂ) :=
    ⟨X, Module.End.mem_eigenspace_iff.mpr hX_eig⟩
  have hx_ne : x ≠ 0 := by
    intro hx
    apply hX_ne
    exact congrArg Subtype.val hx
  let z : Module.End.eigenspace T (r : ℂ) :=
    ⟨Z, Module.End.mem_eigenspace_iff.mpr hZ_eig⟩
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' x hx_ne).mp hfinrank z
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Wolf Theorem 6.4, reverse implication, for an arbitrary positive map.

The proof is the similarity and invariant-corner proof at source lines
712--720.  No Kraus representation or complete positivity is used. -/
theorem isIrreducibleMap_of_hasWolfSpectralProperties [NeZero D]
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hSpec : HasWolfSpectralProperties T) :
    IsIrreducibleMap T := by
  rcases hSpec with ⟨hSpec⟩
  exact isIrreducibleMap_of_positive_posDef_eigenvectors_unique T hT hSpec.r_pos
    hSpec.X_posDef hSpec.right_eigenvector hSpec.Y_posDef hSpec.left_eigenvector
    fun _ _ hZ_eig => eigenvector_eq_smul_of_finrank_eigenspace_eq_one
      hSpec.X_posDef.isUnit.ne_zero hSpec.right_eigenvector hSpec.finrank_eigenspace_eq_one hZ_eig

/-- **Wolf Theorem 6.4**, with the necessary zero-map boundary correction.

Let `T` be a nonzero positive map on `M_D(ℂ)`, with `D > 0`.  Then `T` is
irreducible if and only if its spectral radius is an ordinary nondegenerate
eigenvalue having positive-definite right and trace-adjoint left eigenvectors.
No Kraus representation or complete positivity is assumed. -/
theorem wolf_theorem_6_4 [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T) (hT_ne : T ≠ 0) :
    IsIrreducibleMap T ↔ HasWolfSpectralProperties T := by
  constructor
  · exact fun hIrr =>
      hasWolfSpectralProperties_of_irreducible_positive T hT hIrr hT_ne
  · exact isIrreducibleMap_of_hasWolfSpectralProperties hT

end
