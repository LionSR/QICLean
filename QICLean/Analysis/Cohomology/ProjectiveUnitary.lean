/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.UnitaryGroup
public import QICLean.Algebra.Cohomology.ProjectiveRepresentation
public import QICLean.Algebra.Unitary.MatrixCoordinateInclusion
public import QICLean.Analysis.Cohomology.CircleCohomology
import QICLean.Algebra.Unitary.MatrixUnitaryBetween

/-!
# Direct sums with a common projective factor system

The virtual direct sum in Schuch–Pérez-García–Cirac, arXiv:1010.3732,
Section II.F.2, equation `eq:1d-sym:jointsym`, is projective when its two
summands have the same factor system. This is the algebraic step following
rephasing and preceding the interpolation of the bond state.

## Inclusions of the virtual symmetry summands

The coordinate inclusions of the two bond summands intertwine their
projective representations with the common-factor direct sum.
Source: arXiv:1010.3732, Section II.F.2, `eq:1d-sym:jointsym`.

Moved from TNLean, `TNLean/MPS/Symmetry/Projective/ProjectiveDirectSum.lean`,
`TNLean/MPS/Symmetry/Projective/ProjectiveRephasing.lean`,
`TNLean/MPS/Symmetry/Projective/UnitModulusProjectiveFactor.lean`,
`TNLean/MPS/Symmetry/ContinuousFamily/VaryingSupportPhaseInvariance.lean`,
`TNLean/MPS/Symmetry/OnSite/ProjectiveGaugeTransport.lean`,
`TNLean/MPS/Symmetry/SPTClassification/CohomologousFixedPointPath.lean` at commit `021ba0bd19`
(Apache-2.0).
-/

@[expose] public section

section

open scoped Matrix

/-- The block-diagonal direct sum of two invertible matrices. -/
def sumGL {D₀ D₁ : ℕ} (X : GL (Fin D₀) ℂ) (Y : GL (Fin D₁) ℂ) :
    GL (Fin D₀ ⊕ Fin D₁) ℂ where
  val := Matrix.fromBlocks X.val 0 0 Y.val
  inv := Matrix.fromBlocks X.inv 0 0 Y.inv
  val_inv := by
    simp [Matrix.fromBlocks_multiply]
  inv_val := by
    simp [Matrix.fromBlocks_multiply]

/-- The direct sum of two virtual representations with the same factor
system has that factor system. Schuch–Pérez-García–Cirac,
arXiv:1010.3732, Section II.F.2, equation `eq:1d-sym:jointsym`. -/
def ProjectiveRepresentation.directSum {G : Type} [Group G]
    {D₀ D₁ : ℕ} {ω : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω) :
    ProjectiveRepresentation (D := D₀ + D₁) ω where
  X g := Units.map (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv).toMonoidHom
    (sumGL (ρ₀.X g) (ρ₁.X g))
  map_mul' g h := by
    change (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv) _ *
      (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv) _ =
      (ω (g, h) : ℂ) • (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv) _
    rw [← _root_.map_mul, ← map_smul]
    congr 1
    simp [sumGL, Matrix.fromBlocks_multiply, ρ₀.map_mul, ρ₁.map_mul,
      Matrix.fromBlocks_smul]

/-- The common-factor-system direct sum preserves unitarity. This supplies
the unitary virtual action in Schuch–Pérez-García–Cirac, arXiv:1010.3732,
Section II.F.2, equation `eq:1d-sym:jointsym`. -/
theorem ProjectiveRepresentation.directSum_mem_unitaryGroup
    {G : Type} [Group G] {D₀ D₁ : ℕ} {ω : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω) (g : G)
    (h₀ : (ρ₀.X g : Matrix (Fin D₀) (Fin D₀) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
    (h₁ : (ρ₁.X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈ Matrix.unitaryGroup _ ℂ) :
    ((ρ₀.directSum ρ₁).X g : Matrix (Fin (D₀ + D₁)) (Fin (D₀ + D₁)) ℂ) ∈
      Matrix.unitaryGroup _ ℂ := by
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (ρ₀.X g).val 0 0 (ρ₁.X g).val) ∈ _
  apply Matrix.reindex_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp h₀,
    Matrix.mem_unitaryGroup_iff.mp h₁]

end

section

open scoped Matrix

/-- The first coordinate inclusion intertwines the projective direct sum
with its first summand. Source: arXiv:1010.3732, Section II.F.2,
`eq:1d-sym:jointsym`. -/
theorem ProjectiveRepresentation.directSum_coordinateInclusion_left
    {G : Type} [Group G] {D₀ D₁ : ℕ} {ω : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω) (g : G) :
    ((ρ₀.directSum ρ₁).X g : Matrix (Fin (D₀ + D₁)) (Fin (D₀ + D₁)) ℂ) *
      Matrix.coordinateInclusion (Fin.castAddEmb D₁) =
    Matrix.coordinateInclusion (Fin.castAddEmb D₁) *
      (ρ₀.X g : Matrix (Fin D₀) (Fin D₀) ℂ) := by
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (ρ₀.X g).val 0 0 (ρ₁.X g).val) *
      Matrix.coordinateInclusion (Fin.castAddEmb D₁) =
    Matrix.coordinateInclusion (Fin.castAddEmb D₁) * (ρ₀.X g).val
  rw [Matrix.mul_coordinateInclusion]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp [Matrix.coordinateInclusion, Matrix.mul_apply,
    Matrix.reindex_apply, Matrix.fromBlocks,
    ← finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right,
    finSumFinEquiv.injective.eq_iff]

/-- The second coordinate inclusion intertwines the projective direct sum
with its second summand. Source: arXiv:1010.3732, Section II.F.2,
`eq:1d-sym:jointsym`. -/
theorem ProjectiveRepresentation.directSum_coordinateInclusion_right
    {G : Type} [Group G] {D₀ D₁ : ℕ} {ω : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω) (g : G) :
    ((ρ₀.directSum ρ₁).X g : Matrix (Fin (D₀ + D₁)) (Fin (D₀ + D₁)) ℂ) *
      Matrix.coordinateInclusion (Fin.natAddEmb D₀) =
    Matrix.coordinateInclusion (Fin.natAddEmb D₀) *
      (ρ₁.X g : Matrix (Fin D₁) (Fin D₁) ℂ) := by
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (ρ₀.X g).val 0 0 (ρ₁.X g).val) *
      Matrix.coordinateInclusion (Fin.natAddEmb D₀) =
    Matrix.coordinateInclusion (Fin.natAddEmb D₀) * (ρ₁.X g).val
  rw [Matrix.mul_coordinateInclusion]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp [Matrix.coordinateInclusion, Matrix.mul_apply,
    Matrix.reindex_apply, Matrix.fromBlocks,
    ← finSumFinEquiv_apply_right, -finSumFinEquiv_apply_left,
    finSumFinEquiv.injective.eq_iff]

end

section

open scoped Matrix ScalarCohomology

variable {G : Type} [Group G] {D : ℕ}

/-- Multiplying each virtual matrix by a scalar unit changes its factor system
by the corresponding coboundary. Schuch–Pérez-García–Cirac, arXiv:1010.3732,
Section II.F.2, lines 886–929. -/
def ProjectiveRepresentation.rephase {ω : ScalarCocycle G}
    (ρ : ProjectiveRepresentation (D := D) ω) (φ : G → Units ℂ) :
    ProjectiveRepresentation (D := D)
      (fun p => φ p.1 * φ p.2 * (φ (p.1 * p.2))⁻¹ * ω p) where
  X g := Matrix.GeneralLinearGroup.scalar (Fin D) (φ g) * ρ.X g
  map_mul' := by
    intro g h
    simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      ← Matrix.smul_eq_diagonal_mul, Units.val_mul,
      Units.val_inv_eq_inv_val]
    calc
      ((φ g : ℂ) • (ρ.X g : Matrix (Fin D) (Fin D) ℂ)) *
          ((φ h : ℂ) • (ρ.X h : Matrix (Fin D) (Fin D) ℂ))
          = ((φ g : ℂ) * (φ h : ℂ)) •
              ((ρ.X g : Matrix (Fin D) (Fin D) ℂ) *
                (ρ.X h : Matrix (Fin D) (Fin D) ℂ)) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      _ = ((φ g : ℂ) * (φ h : ℂ) * (φ (g * h) : ℂ)⁻¹ * (ω (g, h) : ℂ)) •
          ((φ (g * h) : ℂ) •
            (ρ.X (g * h) : Matrix (Fin D) (Fin D) ℂ)) := by
          rw [ρ.map_mul]
          simp [smul_smul, mul_assoc, mul_comm, mul_left_comm]

end

section

open scoped Matrix Matrix.Norms.L2Operator ScalarCohomology

namespace ProjectiveRepresentation

variable {G : Type} [Group G] {D : ℕ}

variable {ω : ScalarCocycle G}

/-- The factor of a unitary projective representation has unit modulus.
Source: arXiv:1010.3732, Section II.F.2, lines 886--921. -/
theorem norm_factor_eq_one_of_unitary [NeZero D]
    (ρ : ProjectiveRepresentation (D := D) ω)
    (hρ : ∀ g, (ρ.X g : Matrix (Fin D) (Fin D) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
    (g h : G) : ‖(ω (g, h) : ℂ)‖ = 1 := by
  have hnorm := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => ‖M‖) (ρ.map_mul g h)
  rw [CStarRing.norm_mem_unitary_mul _ (hρ g), CStarRing.norm_of_mem_unitary (hρ h),
    norm_smul, CStarRing.norm_of_mem_unitary (hρ (g * h)), mul_one] at hnorm
  exact hnorm.symm

/-- The circle-phase inclusion preserves the actual factor system of a
unitary projective representation.
Source: arXiv:1010.3732, Section II.F.2, lines 886--921. -/
theorem circlePhaseInclusion_eq_of_unitary [NeZero D]
    (ρ : ProjectiveRepresentation (D := D) ω)
    (hρ : ∀ g, (ρ.X g : Matrix (Fin D) (Fin D) ℂ) ∈ Matrix.unitaryGroup _ ℂ) :
    ω.circlePhaseInclusion = ω := by
  funext ⟨g, h⟩
  apply Units.ext
  change (ω (g, h) : ℂ) / ‖(ω (g, h) : ℂ)‖ = (ω (g, h) : ℂ)
  simp only [ρ.norm_factor_eq_one_of_unitary hρ g h, Complex.ofReal_one, div_one]

end ProjectiveRepresentation

end

section

open scoped Matrix

/-- A continuous projective matrix family of positive fixed dimension has
continuous factors. Source context: arXiv:1010.3732, Section II.F.2,
lines 1000–1029. -/
theorem ProjectiveRepresentation.continuous_factor_family
    {T : Type*} {G : Type} [TopologicalSpace T] [Group G] {D : ℕ} (hD : 0 < D)
    (ω : T → ScalarCocycle G) (ρ : ∀ t, ProjectiveRepresentation (D := D) (ω t))
    (hρ : ∀ g, Continuous fun t => ((ρ t).X g : Matrix (Fin D) (Fin D) ℂ))
    (g h : G) : Continuous fun t => (ω t (g, h) : ℂ) := by
  let i : Fin D := ⟨0, hD⟩
  have hformula (t : T) : (ω t (g, h) : ℂ) =
      ((((ρ t).X g : Matrix (Fin D) (Fin D) ℂ) * (ρ t).X h *
        ((ρ t).X (g * h) : Matrix (Fin D) (Fin D) ℂ).adjugate) i i) /
          ((ρ t).X (g * h) : Matrix (Fin D) (Fin D) ℂ).det := by
    rw [(ρ t).map_mul, Matrix.smul_mul, Matrix.mul_adjugate]
    simp [Matrix.smul_apply, ((ρ t).X (g * h)).det_ne_zero]
  have hc := ((((hρ g).matrix_mul (hρ h)).matrix_mul
    (hρ (g * h)).matrix_adjugate).matrix_elem i i).div
      (hρ (g * h)).matrix_det (fun t => ((ρ t).X (g * h)).det_ne_zero)
  exact hc.congr (fun t => (hformula t).symm)

end

section

open scoped Matrix ScalarCohomology

namespace ProjectiveRepresentation

variable {G : Type} [Group G] {D : ℕ} {ω : ScalarCocycle G}

/-- Conjugating the virtual matrices retains the factor system. Source:
arXiv:1010.3732, Section II.C, virtual gauge preparation. -/
def conjugate (ρ : ProjectiveRepresentation (D := D) ω) (Y : GL (Fin D) ℂ) :
    ProjectiveRepresentation (D := D) ω where
  X g := Y * ρ.X g * Y⁻¹
  map_mul' := by
    intro g h
    have hY : ((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
        (Y : Matrix (Fin D) (Fin D) ℂ) = 1 := by simp
    simp only [Matrix.GeneralLinearGroup.coe_mul]
    calc
      _ = (Y : Matrix (Fin D) (Fin D) ℂ) *
          ((ρ.X g : Matrix (Fin D) (Fin D) ℂ) * (ρ.X h : Matrix (Fin D) (Fin D) ℂ)) *
          ((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc
              ((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ), hY, Matrix.one_mul]
      _ = _ := by rw [ρ.map_mul, Matrix.mul_smul, Matrix.smul_mul]

end ProjectiveRepresentation

end
