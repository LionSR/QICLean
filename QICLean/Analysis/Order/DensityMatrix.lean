/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-!
# Density matrices

The set of density matrices, positive semidefinite matrices of trace one, is compact and
convex. This is used for the fixed-point theorems of Wolf, Chapter 6.

## Main results

* `densityMatrices`: positive semidefinite matrices of trace one
* `densityMatrices_isCompact`: the set of density matrices is compact
* `densityMatrices_isConvex`: the set of density matrices is convex
* `Matrix.pureStateProj`: the rank-one projector $|\psi\rangle\langle\psi|$ of a vector, and
  `Matrix.IsUnitVector`, `Matrix.AreOrthogonal`: unit and orthogonal vectors
* `Matrix.PosSemidef.l2_opNorm_le_trace_re`: the operator norm of a positive semidefinite
  matrix is at most its trace
* `Matrix.norm_star_dotProduct_mulVec_le`: `|⟨v, M v⟩| ≤ ‖M‖ ‖v‖²`
* `Matrix.PosSemidef.norm_trace_mul_le`: `|Tr(ρ M)| ≤ Tr ρ · ‖M‖` for `ρ ≥ 0`, used for the
  coherent-measure estimates of the area-law paper (*A two-dimensional area law from a global
  spectral gap*, `05-replicas.tex`, lines 712–747)
* `Matrix.linearMap_ext_of_posSemidef`, `Matrix.linearMap_ext_of_density`: a linear map is
  determined by its values on positive semidefinite matrices, or on density matrices

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 6][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Finset

section OperatorNorm

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

-- The matrix functional calculus behind `CFC.abs` needs `DecidableEq n`.
set_option linter.unusedDecidableInType false in
/-- The absolute value `|A| = √(A†A)` is positive semidefinite. -/
theorem abs_posSemidef (A : Matrix n n ℂ) : (CFC.abs A).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.abs_nonneg A)

/-- Cauchy–Schwarz for a quadratic form: `|⟨v, M v⟩| ≤ ‖M‖ ‖v‖²`. -/
theorem norm_star_dotProduct_mulVec_le (M : Matrix n n ℂ) (v : n → ℂ) :
    ‖star v ⬝ᵥ (M *ᵥ v)‖ ≤ ‖M‖ * ∑ i, ‖v i‖ ^ 2 := by
  set e := (EuclideanSpace.equiv n ℂ).symm
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (e v) (e (M *ᵥ v))
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hcs
  have hM : ‖e (M *ᵥ v)‖ ≤ ‖M‖ * ‖e v‖ := by simpa [e] using M.l2_opNorm_mulVec (e v)
  have hv : ‖e v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    rfl
  calc ‖star v ⬝ᵥ (M *ᵥ v)‖ ≤ ‖e v‖ * ‖e (M *ᵥ v)‖ := by simpa [e] using hcs
    _ ≤ ‖e v‖ * (‖M‖ * ‖e v‖) := by gcongr
    _ = ‖M‖ * ∑ i, ‖v i‖ ^ 2 := by rw [← hv]; ring

/-- For positive semidefinite `ρ`, `|Tr(ρ M)| ≤ Tr ρ · ‖M‖`. -/
theorem PosSemidef.norm_trace_mul_le {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (M : Matrix n n ℂ) :
    ‖(ρ * M).trace‖ ≤ ρ.trace.re * ‖M‖ := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  set v : n → n → ℂ := fun i l => star (B i l)
  have htr : (star B * B * M).trace = ∑ i, star (v i) ⬝ᵥ (M *ᵥ v i) := by
    rw [Matrix.mul_assoc, trace_mul_comm]
    simp only [trace, diag_apply, Matrix.mul_apply, dotProduct, mulVec, v, Pi.star_apply, star_star,
      Finset.sum_mul, Finset.mul_sum, star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hre : (star B * B).trace.re = ∑ i, ∑ l, ‖v i l‖ ^ 2 := by
    simp only [trace, diag_apply, Matrix.mul_apply, star_apply, Complex.re_sum, v, norm_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr, hre, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_comm]
  exact norm_star_dotProduct_mulVec_le M (v i)

/-- The operator norm of a positive semidefinite matrix is at most its real trace. -/
theorem PosSemidef.l2_opNorm_le_trace_re {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ‖A‖ ≤ A.trace.re := by
  have ht : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    simp
  conv_lhs => rw [hA.isHermitian.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  rw [ht]
  refine (pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i)).2 ?_
  intro i
  simp only [Function.comp_apply, RCLike.norm_ofReal, abs_of_nonneg (hA.eigenvalues_nonneg i)]
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

end Matrix

end OperatorNorm

/-! ## Density matrices: compactness and convexity -/

section DensityMatrices

variable {D : ℕ}

open scoped Matrix.Norms.Frobenius

/-- The set of density matrices: PSD matrices with trace 1. -/
def densityMatrices (D : ℕ) : Set (Matrix (Fin D) (Fin D) ℂ) :=
  {ρ | ρ.PosSemidef ∧ trace ρ = 1}

@[simp] lemma mem_densityMatrices {ρ : Matrix (Fin D) (Fin D) ℂ} :
    ρ ∈ densityMatrices D ↔ ρ.PosSemidef ∧ trace ρ = 1 := Iff.rfl

/-- PSD matrices with trace ≤ c form a bounded set (in the Frobenius norm).

For PSD `X`, every entry is at most the operator norm, which is at most `trace X`. -/
theorem posSemidef_trace_bounded_isBounded (c : ℝ) :
    Bornology.IsBounded
      {X : Matrix (Fin D) (Fin D) ℂ | X.PosSemidef ∧ ‖trace X‖ ≤ c} := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨D * c, fun X ⟨hX_psd, hX_tr⟩ => ?_⟩
  have hc : 0 ≤ c := (norm_nonneg _).trans hX_tr
  have hentry : ∀ i j, ‖X i j‖ ≤ c :=
    fun i j => (norm_apply_le_l2_opNorm X i j).trans
      (hX_psd.l2_opNorm_le_trace_re.trans ((Complex.re_le_norm _).trans hX_tr))
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_sq (by positivity : 0 ≤ (D : ℝ) * c)]
  apply Real.sqrt_le_sqrt
  simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
  calc ∑ i : Fin D, ∑ j : Fin D, ‖X i j‖ ^ 2
      ≤ ∑ _i : Fin D, ∑ _j : Fin D, c ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
    _ = (↑D * c) ^ 2 := by simp [sum_const]; ring

/-- The set of density matrices is compact (Heine-Borel).

Closed: intersection of the closed PSD cone and the closed set `{trace = 1}`.
Bounded: PSD matrices with unit trace have bounded entries. -/
theorem densityMatrices_isCompact :
    IsCompact (densityMatrices D) := by
  have : ProperSpace (Matrix (Fin D) (Fin D) ℂ) := FiniteDimensional.proper_rclike ℂ _
  exact Metric.isCompact_of_isClosed_isBounded
    (isClosed_setOfPred_posSemidef.inter (isClosed_eq continuous_id.matrix_trace continuous_const))
    ((posSemidef_trace_bounded_isBounded 1).subset fun _ ⟨h1, h2⟩ => ⟨h1, by rw [h2]; simp⟩)

/-- The set of density matrices is convex.

PSD cone is convex: `a • ρ + b • σ` is PSD when `ρ, σ` are PSD and `a, b ≥ 0`.
Trace is linear: `trace(a • ρ + b • σ) = a * 1 + b * 1 = 1` when `a + b = 1`. -/
theorem densityMatrices_isConvex :
    Convex ℝ (densityMatrices D) := by
  intro ρ ⟨hρ_psd, hρ_tr⟩ σ ⟨hσ_psd, hσ_tr⟩ a b ha hb hab
  have haC : (0 : ℂ) ≤ a := by exact_mod_cast ha
  have hbC : (0 : ℂ) ≤ b := by exact_mod_cast hb
  have htraceρ : (a • ρ).trace = a • ρ.trace := Matrix.trace_smul a ρ
  have htraceσ : (b • σ).trace = b • σ.trace := Matrix.trace_smul b σ
  have hpsd : (((a : ℂ) • ρ) + ((b : ℂ) • σ)).PosSemidef :=
    (hρ_psd.smul haC).add (hσ_psd.smul hbC)
  exact ⟨by simpa using hpsd,
    by
      rw [trace_add, htraceρ, htraceσ, hρ_tr, hσ_tr]
      simpa [smul_eq_mul] using congrArg (fun t : ℝ => (t : ℂ)) hab⟩

/-- A nonzero positive semidefinite matrix divided by its trace is a density matrix. -/
theorem Matrix.PosSemidef.inv_trace_smul_mem_densityMatrices {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.PosSemidef) (h0 : A ≠ 0) : A.trace⁻¹ • A ∈ densityMatrices D :=
  ⟨hA.smul (inv_nonneg.mpr hA.trace_nonneg), by
    rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ (mt hA.trace_eq_zero_iff.mp h0)]⟩

/-- The set of density matrices is nonempty when D > 0.

The matrix `(1/D) • I` is a density matrix. -/
theorem densityMatrices_nonempty (hD : 0 < D) :
    (densityMatrices D).Nonempty :=
  ⟨(D : ℂ)⁻¹ • 1, PosSemidef.one.smul (by positivity), by
    simp only [trace_smul, trace_one, Fintype.card_fin]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD.ne')⟩

end DensityMatrices

section PureStates

noncomputable section

namespace Matrix

variable {D : ℕ}

open scoped InnerProductSpace

/-- The rank-one projector $|\psi\rangle\langle\psi|$. -/
def pureStateProj (ψ : Fin D → ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  vecMulVec ψ (fun p => star (ψ p))

/-- A vector has unit Euclidean norm, in the unbundled matrix-vector form. -/
def IsUnitVector (ψ : Fin D → ℂ) : Prop :=
  (fun p => star (ψ p)) ⬝ᵥ ψ = 1

/-- Two vectors are orthogonal, in the unbundled matrix-vector form. -/
def AreOrthogonal (ψ φ : Fin D → ℂ) : Prop :=
  (fun p => star (ψ p)) ⬝ᵥ φ = 0

/-- The trace of a pure-state projector is the squared Euclidean norm of its vector. -/
@[simp] lemma trace_pureStateProj (ψ : Fin D → ℂ) :
    (pureStateProj ψ).trace = ψ ⬝ᵥ (fun p => star (ψ p)) := by
  simp [pureStateProj, trace_vecMulVec]

/-- The projector onto a unit vector is a density matrix. -/
lemma pureStateProj_mem_densityMatrices {ψ : Fin D → ℂ} (hψ : IsUnitVector ψ) :
    pureStateProj ψ ∈ densityMatrices D := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
  rw [trace_pureStateProj, dotProduct_comm]
  exact hψ

/-- The projector onto a unit vector is idempotent. -/
lemma IsUnitVector.pureStateProj_mul_self {ψ : Fin D → ℂ} (hψ : IsUnitVector ψ) :
    pureStateProj ψ * pureStateProj ψ = pureStateProj ψ := by
  rw [pureStateProj, vecMulVec_mul_vecMulVec, hψ, one_smul]

/-- The projectors onto orthogonal vectors have product zero. -/
lemma AreOrthogonal.pureStateProj_mul {ψ φ : Fin D → ℂ} (h : AreOrthogonal ψ φ) :
    pureStateProj ψ * pureStateProj φ = 0 := by
  rw [pureStateProj, pureStateProj, vecMulVec_mul_vecMulVec, h, zero_smul, vecMulVec_zero]

/-- Every column of the eigenvector unitary of a Hermitian matrix is a unit vector. -/
lemma eigenvectorUnitary_isUnitVector {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.IsHermitian) (i : Fin D) :
    IsUnitVector (fun p => hA.eigenvectorUnitary p i) := by
  rw [IsUnitVector, dotProduct_comm]
  have hi := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i i
  rw [ite_eq_left rfl] at hi
  change (fun p => hA.eigenvectorBasis i p) ⬝ᵥ
    (fun p => star (hA.eigenvectorBasis i p)) = 1
  have hleft : (fun p => hA.eigenvectorBasis i p) = ⇑(hA.eigenvectorBasis i) := rfl
  have hright : (fun p => star (hA.eigenvectorBasis i p)) =
      star ⇑(hA.eigenvectorBasis i) := by ext p; rfl
  rw [hleft, hright]
  exact hi

end Matrix

end

end PureStates

section Span

namespace Matrix

variable {n M : Type*} [Finite n] [AddCommMonoid M] [Module ℂ M]

open scoped Matrix.Norms.L2Operator in
/-- The positive semidefinite matrices span the full matrix algebra. -/
theorem span_posSemidef : Submodule.span ℂ {A : Matrix n n ℂ | A.PosSemidef} = ⊤ := by
  classical
  let := Fintype.ofFinite n
  simpa only [nonneg_iff_posSemidef] using CStarAlgebra.span_nonneg (A := Matrix n n ℂ)

/-- Two linear maps that agree on the positive semidefinite matrices are equal. -/
theorem linearMap_ext_of_posSemidef {f g : Matrix n n ℂ →ₗ[ℂ] M}
    (h : ∀ A : Matrix n n ℂ, A.PosSemidef → f A = g A) : f = g :=
  LinearMap.ext_on span_posSemidef h

/-- Two linear maps that agree on the density matrices are equal. -/
theorem linearMap_ext_of_density {D : ℕ} {f g : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] M}
    (h : ∀ ρ ∈ densityMatrices D, f ρ = g ρ) : f = g := by
  refine linearMap_ext_of_posSemidef fun A hA => ?_
  rcases eq_or_ne A 0 with rfl | h0
  · simp
  · have := congrArg (A.trace • ·) (h _ (hA.inv_trace_smul_mem_densityMatrices h0))
    simpa only [map_smul, smul_smul, mul_inv_cancel₀ (mt hA.trace_eq_zero_iff.mp h0),
      one_smul] using this

end Matrix

end Span
