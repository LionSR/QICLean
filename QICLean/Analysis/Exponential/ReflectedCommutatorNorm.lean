/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.Matrix
public import QICLean.Analysis.Exponential.MatrixCommutator
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Matrix.KroneckerEmbed
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Reflection certificates for commutator norms

A unit vector gives an explicit Hermitian unitary which detects the component
of its image perpendicular to the vector. A norming vector with zero centered
expectation therefore certifies both the optimal scalar approximation and
the norm of the matrix derivation, with the same norm after adjoining any
nonempty finite identity. The existence of such a vector is not proved in
this layer; it is established unconditionally in
`QICLean/Spectral/Eigenvalue/StampfliDerivationNorm.lean`.

The reflection estimate is the finite-dimensional form of the construction
in Stampfli, *The norm of a derivation*, Lemma 3 and Theorem 4.

**Scope restriction (centered norming vector; resolved):**
`norm_commutatorCLM_eq_of_centered_norming` and `norm_commutatorCLM_kronecker_one_attained`
take a centered norming unit vector `(c, v)` as an explicit hypothesis here.
Unconditional existence of `(c, v)` and Stampfli's unconditional Theorem 4 are proved
in `QICLean/Spectral/Eigenvalue/StampfliDerivationNorm.lean`
(`Matrix.exists_centered_norming_pair`, `Matrix.norm_commutatorCLM_eq_two_mul_inf_shift`),
resolving `docs/paper-gaps/stampfli70_centered_norming.tex`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Reflection fixing the specified line and negating its perpendicular space,
when the given vector has unit Euclidean norm. -/
def unitLineReflection (v : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  (2 : ℂ) • vecMulVec v.ofLp (star v.ofLp) - 1

/-- The reflection about the line of a unit vector is Hermitian and unitary. -/
theorem unitLineReflection_hermitian_unitary {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) :
    (unitLineReflection v).IsHermitian ∧ unitLineReflection v ∈ unitaryGroup n ℂ := by
  let P := vecMulVec v.ofLp (star v.ofLp)
  have hP : P * P = P := by
    simp [P, vecMulVec_mul_vecMulVec, EuclideanSpace.star_dotProduct_self_eq_one_of_norm_eq_one hv]
  have hPstar : star P = P := by
    simp only [P, star_eq_conjTranspose, conjTranspose_vecMulVec, star_star]
  have hJ : star (unitLineReflection v) = unitLineReflection v := by
    change star ((2 : ℂ) • P - 1) = _
    simp [unitLineReflection, P, star_sub, star_smul, hPstar]
  refine ⟨hJ, mem_unitaryGroup_iff.mpr ?_⟩
  rw [hJ]
  change ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1) = 1
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hP]
  module

private theorem unitLineReflection_mulVec (v : EuclideanSpace ℂ n) (w : n → ℂ) :
    unitLineReflection v *ᵥ w = (2 * (star v.ofLp ⬝ᵥ w)) • v.ofLp - w := by
  simp [unitLineReflection, sub_mulVec, smul_mulVec, vecMulVec_mulVec, smul_smul]

/-- The reflection fixes the chosen unit vector and reverses each orthogonal vector. -/
theorem unitLineReflection_mulVec_unit_and_orthogonal {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1)
    {w : n → ℂ} (hw : star v.ofLp ⬝ᵥ w = 0) :
    unitLineReflection v *ᵥ v.ofLp = v.ofLp ∧ unitLineReflection v *ᵥ w = -w := by
  rw [unitLineReflection_mulVec v v.ofLp, unitLineReflection_mulVec v w,
    EuclideanSpace.star_dotProduct_self_eq_one_of_norm_eq_one hv, hw]
  simp [two_smul]

/-- Scalar translation leaves the commutator unchanged. -/
theorem commutatorCLM_sub_smul_one (A : Matrix n n ℂ) (c : ℂ) :
    GaussianFilter.commutatorCLM (A - c • 1) = GaussianFilter.commutatorCLM A := by
  ext X : 1
  simp [sub_mul, mul_sub]

/-- Every scalar translate bounds the commutator in the Euclidean operator norm. -/
theorem norm_commutatorCLM_le_two_mul (A : Matrix n n ℂ) (c : ℂ) :
    ‖GaussianFilter.commutatorCLM A‖ ≤ 2 * ‖A - c • 1‖ := by
  rw [← commutatorCLM_sub_smul_one A c]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  rw [GaussianFilter.commutatorCLM_apply]
  calc
    ‖(A - c • 1) * X - X * (A - c • 1)‖ ≤ ‖(A - c • 1) * X‖ + ‖X * (A - c • 1)‖ :=
      norm_sub_le _ _
    _ ≤ ‖A - c • 1‖ * ‖X‖ + ‖X‖ * ‖A - c • 1‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = (2 * ‖A - c • 1‖) * ‖X‖ := by ring

/-- On the reflected vector, the commutator is twice its image minus
the component of that image along the vector. -/
theorem commutatorCLM_unitLineReflection_mulVec (A : Matrix n n ℂ) {v : EuclideanSpace ℂ n}
    (hv : ‖v‖ = 1) :
    GaussianFilter.commutatorCLM A (unitLineReflection v) *ᵥ v.ofLp =
      (2 : ℂ) • (A *ᵥ v.ofLp - (star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) • v.ofLp) := by
  have hfix := (unitLineReflection_mulVec_unit_and_orthogonal hv (w := 0) (by simp)).1
  rw [GaussianFilter.commutatorCLM_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hfix,
    unitLineReflection_mulVec]
  rw [smul_sub, ← smul_smul, two_smul]
  module

/-- The reflected commutator has norm at least twice the perpendicular residual. -/
theorem two_mul_perpendicular_residual_le_norm_commutator (A : Matrix n n ℂ)
    {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) :
    2 * ‖(WithLp.toLp 2 (A *ᵥ v.ofLp - (star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) • v.ofLp) :
      EuclideanSpace ℂ n)‖ ≤ ‖GaussianFilter.commutatorCLM A (unitLineReflection v)‖ := by
  have h := l2_opNorm_mulVec (GaussianFilter.commutatorCLM A (unitLineReflection v)) v
  change ‖(WithLp.toLp 2 (GaussianFilter.commutatorCLM A (unitLineReflection v) *ᵥ v.ofLp) :
    EuclideanSpace ℂ n)‖ ≤ _ at h
  rw [commutatorCLM_unitLineReflection_mulVec A hv, hv, mul_one] at h
  simpa only [WithLp.toLp_smul, norm_smul, Complex.norm_two] using h

/-- The square of the norm of the derivation bounds four times the energy
minus the squared expectation at every unit vector. No norming or
orthogonality assumption on its image is needed. -/
theorem four_mul_centered_vector_energy_le_norm_commutatorCLM_sq [Nonempty n]
    (A : Matrix n n ℂ) {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) :
    4 * (‖(WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℂ n)‖ ^ 2 -
      ‖star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)‖ ^ 2) ≤ ‖GaussianFilter.commutatorCLM A‖ ^ 2 := by
  let w : EuclideanSpace ℂ n := WithLp.toLp 2 (A *ᵥ v.ofLp)
  let a := star v.ofLp ⬝ᵥ w.ofLp
  let u := w - a • v
  have hva : ⟪v, w⟫_ℂ = a := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hvu : ⟪v, u⟫_ℂ = 0 := by
    simp [u, inner_sub_right, inner_smul_right, hva, inner_self_eq_norm_sq_to_K, hv]
  have hu : u + a • v = w := sub_add_cancel _ _
  have hor : ⟪u, a • v⟫_ℂ = 0 := by
    rw [inner_smul_right, ← inner_conj_symm, hvu, map_zero, mul_zero]
  have henergy : ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖a‖ ^ 2 := by
    rw [← hu, norm_add_sq (𝕜 := ℂ), hor, map_zero, norm_smul, hv, mul_one]
    ring
  have hj : ‖unitLineReflection v‖ = 1 :=
    CStarRing.norm_coe_unitary ⟨_, (unitLineReflection_hermitian_unitary hv).2⟩
  have htest := (GaussianFilter.commutatorCLM A).le_opNorm (unitLineReflection v)
  rw [hj, mul_one] at htest
  have hlo : 2 * ‖u‖ ≤ ‖GaussianFilter.commutatorCLM A‖ :=
    (two_mul_perpendicular_residual_le_norm_commutator A hv).trans htest
  change 4 * (‖w‖ ^ 2 - ‖a‖ ^ 2) ≤ _
  rw [henergy]
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖u‖) hlo 2]

/-- Exact ordinary norm and scalar optimality from a centered norming vector. -/
theorem norm_commutatorCLM_eq_of_centered_norming (A : Matrix n n ℂ) (c : ℂ)
    [Nonempty n] {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1)
    (hzero : star v.ofLp ⬝ᵥ ((A - c • 1) *ᵥ v.ofLp) = 0)
    (hnorm : ‖(WithLp.toLp 2 ((A - c • 1) *ᵥ v.ofLp) : EuclideanSpace ℂ n)‖ = ‖A - c • 1‖) :
    ‖GaussianFilter.commutatorCLM A (unitLineReflection v)‖ =
        2 * ‖A - c • 1‖ ∧
      ‖GaussianFilter.commutatorCLM A‖ = 2 * ‖A - c • 1‖ ∧
      ∀ d : ℂ, ‖A - c • 1‖ ≤ ‖A - d • 1‖ := by
  have hj : ‖unitLineReflection v‖ = 1 :=
    CStarRing.norm_coe_unitary ⟨_, (unitLineReflection_hermitian_unitary hv).2⟩
  have htest := (GaussianFilter.commutatorCLM A).le_opNorm (unitLineReflection v)
  rw [hj, mul_one] at htest
  have hlo := two_mul_perpendicular_residual_le_norm_commutator (A - c • 1) hv
  rw [hzero, zero_smul, sub_zero, hnorm, commutatorCLM_sub_smul_one] at hlo
  have hhi := norm_commutatorCLM_le_two_mul A c
  have heq := le_antisymm hhi (hlo.trans htest)
  refine ⟨le_antisymm (htest.trans hhi) hlo, heq, fun d ↦ ?_⟩
  have hd := norm_commutatorCLM_le_two_mul A d
  rw [heq] at hd
  linarith

section TensorIdentity

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Taking a commutator commutes with tensoring both inputs by an identity. -/
theorem commutatorCLM_kronecker_one_apply (A X : Matrix n n ℂ) :
    GaussianFilter.commutatorCLM (A ⊗ₖ (1 : Matrix k k ℂ)) (X ⊗ₖ (1 : Matrix k k ℂ)) =
      (GaussianFilter.commutatorCLM A X) ⊗ₖ (1 : Matrix k k ℂ) := by
  let f := leftKroneckerEmbed (m := n) (n := k)
  change f A * f X - f X * f A = f (A * X - X * A)
  rw [map_sub, map_mul, map_mul]

/-- Every scalar bound also bounds the derivation against arbitrary matrices
on the larger system, not just matrices that are tensored with the identity. -/
theorem norm_commutatorCLM_kronecker_one_le_two_mul [Nonempty k]
    (A : Matrix n n ℂ) (c : ℂ) :
    ‖GaussianFilter.commutatorCLM (A ⊗ₖ (1 : Matrix k k ℂ))‖ ≤ 2 * ‖A - c • 1‖ := by
  have h := norm_commutatorCLM_le_two_mul (A ⊗ₖ (1 : Matrix k k ℂ)) c
  have hshift : (A - c • 1) ⊗ₖ (1 : Matrix k k ℂ) =
      A ⊗ₖ (1 : Matrix k k ℂ) - c • 1 := by
    change leftKroneckerEmbed (n := k) (A - c • 1) =
      leftKroneckerEmbed (n := k) A - c • 1
    rw [map_sub, map_smul, map_one]
  rw [← hshift, l2_opNorm_kronecker_one] at h
  exact h

/-- Adjoining a nonempty finite identity cannot decrease the norm of the
commutator map, with no hypothesis about an attained scalar bound. -/
theorem norm_commutatorCLM_le_kronecker_one [Nonempty k] (A : Matrix n n ℂ) :
    ‖GaussianFilter.commutatorCLM A‖ ≤
      ‖GaussianFilter.commutatorCLM (A ⊗ₖ (1 : Matrix k k ℂ))‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro X
  have h := (GaussianFilter.commutatorCLM (A ⊗ₖ (1 : Matrix k k ℂ))).le_opNorm
    (X ⊗ₖ (1 : Matrix k k ℂ))
  rwa [commutatorCLM_kronecker_one_apply, l2_opNorm_kronecker_one, l2_opNorm_kronecker_one] at h

/-- If the ordinary derivation reaches a scalar bound, every finite enlargement
also reaches it, without a new norming vector or an entangled witness. -/
theorem norm_commutatorCLM_kronecker_one_eq_of_scalar_bound [Nonempty k] (A : Matrix n n ℂ)
    (c : ℂ) (hsharp : ‖GaussianFilter.commutatorCLM A‖ = 2 * ‖A - c • 1‖) :
    ‖GaussianFilter.commutatorCLM (A ⊗ₖ (1 : Matrix k k ℂ))‖ =
      ‖GaussianFilter.commutatorCLM A‖ := by
  apply le_antisymm _ (norm_commutatorCLM_le_kronecker_one A)
  rw [hsharp]
  exact norm_commutatorCLM_kronecker_one_le_two_mul A c

/-- The same explicit reflection, tensored with the reference identity,
is an attaining Hermitian unitary for the enlarged derivation. -/
theorem norm_commutatorCLM_kronecker_one_attained [Nonempty n] [Nonempty k]
    (A : Matrix n n ℂ) (c : ℂ) {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1)
    (hzero : star v.ofLp ⬝ᵥ ((A - c • 1) *ᵥ v.ofLp) = 0)
    (hnorm : ‖(WithLp.toLp 2 ((A - c • 1) *ᵥ v.ofLp) : EuclideanSpace ℂ n)‖ = ‖A - c • 1‖) :
    let J := unitLineReflection v ⊗ₖ (1 : Matrix k k ℂ)
    let D := GaussianFilter.commutatorCLM (A ⊗ₖ (1 : Matrix k k ℂ))
    J.IsHermitian ∧ J ∈ unitaryGroup (n × k) ℂ ∧ ‖D J‖ = ‖D‖ ∧
      ‖D‖ = 2 * ‖A - c • 1‖ := by
  dsimp only
  obtain ⟨hH, hU⟩ := unitLineReflection_hermitian_unitary hv
  obtain ⟨htest, hnormD, _⟩ := norm_commutatorCLM_eq_of_centered_norming A c hv hzero hnorm
  have hD := norm_commutatorCLM_kronecker_one_eq_of_scalar_bound (k := k) A c hnormD
  refine ⟨?_, ?_, ?_, hD.trans hnormD⟩
  · rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hH.eq]
  · exact Unitary.map_mem (leftKroneckerEmbed (n := k)) hU
  · rw [commutatorCLM_kronecker_one_apply, l2_opNorm_kronecker_one, htest, hD, hnormD]

end TensorIdentity
end Matrix
