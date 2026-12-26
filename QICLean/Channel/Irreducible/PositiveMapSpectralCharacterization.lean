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
  have hS_herm : Sᴴ = S := Matrix.conjTranspose_cfc_sqrt (ρ := Y)
  have hS_det : IsUnit S.det := hY.isUnit_det_cfc_sqrt
  have hS₁ : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS₂ : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hS_sq : S * S = Y := CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg
  have hS_inv_herm : (S⁻¹)ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hS_herm]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hS_inv_det : (S⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hS_det.ne_zero
  -- The map `A ↦ S (r⁻¹ T (S⁻¹ A S⁻¹)) S` is positive and trace preserving.
  let T₁ : Mat →ₗ[ℂ] Mat := (r : ℂ)⁻¹ • T
  have hT₁ : IsPositiveMap T₁ := fun A hA ↦
    (hT A hA).smul (inv_nonneg.mpr (by exact_mod_cast hr.le) : (0 : ℂ) ≤ (r : ℂ)⁻¹)
  let T' : Mat →ₗ[ℂ] Mat := similarityMap S⁻¹ T₁
  have hT' (A : Mat) : T' A = S * T₁ (S⁻¹ * A * S⁻¹) * S := by
    simp only [T', similarityMap, LinearMap.coe_mk, AddHom.coe_mk, hS_inv_herm,
      Matrix.nonsing_inv_nonsing_inv S hS_det]
  have hcancel (A : Mat) : S⁻¹ * (S * A * S) * S⁻¹ = A := by
    calc _ = (S⁻¹ * S) * A * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hS₁, hS₂, Matrix.one_mul, Matrix.mul_one]
  have hcancel' (A : Mat) : S * (S⁻¹ * A * S⁻¹) * S = A := by
    calc _ = (S * S⁻¹) * A * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hS₁, hS₂, Matrix.one_mul, Matrix.mul_one]
  have htrace (A : Mat) : (S * A * S).trace = (Y * A).trace := by
    rw [Matrix.trace_mul_cycle, hS_sq]
  have hTP : IsTracePreservingMap T' := fun A ↦ by
    rw [hT', htrace]
    change (Y * ((r : ℂ)⁻¹ • T _)).trace = _
    rw [Matrix.mul_smul, Matrix.trace_smul, ← Matrix.trace_traceAdjointMap_mul, hY_eig,
      Matrix.smul_mul, Matrix.trace_smul, inv_smul_smul₀ hr', ← htrace, hcancel']
  have hirr : IsIrreducibleMap T' := by
    refine isIrreducibleMap_of_positive_tracePreserving_posDef_fixedPoint_unique T'
      (hT₁.similarityMap S⁻¹) hTP (S * X * S) ?_ ?_ fun τ hτ hfix ↦ ?_
    · have h := hX.conjTranspose_mul_mul_same (B := S)
        (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det S).2 hS_det))
      rwa [hS_herm] at h
    · rw [hT', hcancel]
      change S * ((r : ℂ)⁻¹ • T X) * S = _
      rw [hX_eig, inv_smul_smul₀ hr']
    · have hZ : (S⁻¹ * τ * S⁻¹).PosSemidef := by
        simpa only [hS_inv_herm] using hτ.mul_mul_conjTranspose_same S⁻¹
      have hZfix : (r : ℂ)⁻¹ • T (S⁻¹ * τ * S⁻¹) = S⁻¹ * τ * S⁻¹ := by
        rw [← hcancel ((r : ℂ)⁻¹ • T (S⁻¹ * τ * S⁻¹))]
        exact congrArg (S⁻¹ * · * S⁻¹) ((hT' τ).symm.trans hfix)
      obtain ⟨c, hc⟩ := huniq _ hZ ((inv_smul_eq_iff₀ hr').1 hZfix)
      exact ⟨c, by rw [← hcancel' τ, hc, Matrix.mul_smul, Matrix.smul_mul]⟩
  have h := isIrreducibleMap_smul hr' ((isIrreducibleMap_similarity_iff hS_inv_det).1 hirr)
  rwa [smul_inv_smul₀ hr'] at h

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
