/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QICLean.Algebra.Kronecker.TensorMap
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Maximally entangled state and SWAP operator

This file defines the maximally entangled state vector `Ω` and the outer product
`Ω_proj = |Ω⟩⟨Ω|`, as well as the SWAP operator `F` on the tensor product space,
as needed for the Choi–Jamiolkowski isomorphism (Wolf Chapter 2).

## Main definitions

* `Matrix.omegaVec d`: the maximally entangled vector `|Ω⟩ = (1/√d) Σⱼ |j,j⟩`
  as a function `Fin d × Fin d → ℂ`
* `Matrix.omegaProj d`: the projector `|Ω⟩⟨Ω|` as a matrix on `Fin d × Fin d`
* `Matrix.swapMatrix d`: the SWAP operator `F` on `ℂ^d ⊗ ℂ^d`
* `Matrix.finTwoAntisymmVec`: the antisymmetric vector `|01⟩ - |10⟩`

## Main results

* `Matrix.omegaVec_apply`: elementwise formula for `omegaVec`
* `Matrix.omegaProj_apply`, `Matrix.omegaProj_apply_ite`: elementwise formulas for `omegaProj`
* `Matrix.bipartiteSlice_omegaProj`: the slices of `|Ω⟩⟨Ω|` are the matrix units divided by `d`
* `Matrix.swapMatrix_apply`: elementwise formula for `swapMatrix`
* `Matrix.swapMatrix_mul`, `Matrix.mul_swapMatrix`: multiplication by `F` exchanges labels
* `Matrix.swapMatrix_mul_self`: `F² = 1`
* `Matrix.swapMatrix_conjTranspose`: `F† = F`
* `Matrix.swapMatrix_mem_unitaryGroup`: `F` is unitary
* `Matrix.trace_swapMatrix`: the trace of the swap is the factor dimension
* `Matrix.one_add_swapMatrix_posSemidef`: `1 + F` is positive semidefinite
* `Matrix.one_sub_swapMatrix_posSemidef`: `1 - F` is positive semidefinite
* `Matrix.trace_omegaProj`: `tr(|Ω⟩⟨Ω|) = 1` when `d > 0`

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 2, Example 1.2][Wolf2012QChannels]

Moved from TNLean, `TNLean/MPS/Examples/Shift/SwapPath.lean`,
`TNLean/MPS/Examples/Shift/ShiftTildeSymmetricPhases.lean` at commit `021ba0bd19` (Apache-2.0).
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix Finset BigOperators

namespace Matrix

variable {d : ℕ}

/-! ### Maximally entangled vector and projector -/

/-- The maximally entangled vector `|Ω⟩ = (1/√d) Σⱼ |j,j⟩` as a function
`Fin d × Fin d → ℂ`. Entry `(i, j)` is `1/√d` if `i = j` and `0` otherwise. -/
noncomputable def omegaVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun ⟨i, j⟩ => if i = j then (1 : ℂ) / ((d : ℝ).sqrt : ℂ) else 0

/-- The outer product `|Ω⟩⟨Ω|` as a matrix on `(Fin d × Fin d)`. -/
noncomputable def omegaProj (d : ℕ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.vecMulVec (omegaVec d) (star (omegaVec d))

theorem omegaVec_apply (i j : Fin d) :
    omegaVec d (i, j) = if i = j then (1 : ℂ) / ((d : ℝ).sqrt : ℂ) else 0 := rfl

theorem omegaProj_apply (i₁ i₂ j₁ j₂ : Fin d) :
    omegaProj d (i₁, i₂) (j₁, j₂) =
      omegaVec d (i₁, i₂) * star (omegaVec d (j₁, j₂)) := by
  simp only [omegaProj, vecMulVec_apply, Pi.star_apply]

end Matrix

namespace MaximallyEntangled

variable {d : ℕ}

theorem inv_sqrt_mul_inv_sqrt (d : ℕ) :
    ((d : ℝ).sqrt : ℂ)⁻¹ * ((d : ℝ).sqrt : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt d.cast_nonneg, Complex.ofReal_natCast]

/-- The squared maximally-entangled normalization coefficient is `1 / d`. -/
theorem omegaCoeff_eq_inv (_hd : 0 < d) :
    (((1 : ℂ) / ((d : ℝ).sqrt : ℂ)) *
      star ((1 : ℂ) / ((d : ℝ).sqrt : ℂ))) =
      1 / (d : ℂ) := by
  simp [inv_sqrt_mul_inv_sqrt]

end MaximallyEntangled

namespace Matrix

variable {d : ℕ}

/-- The entries of `|Ω⟩⟨Ω|`: `1 / d` at the pairs of diagonal labels and zero elsewhere. -/
theorem omegaProj_apply_ite (i₁ i₂ j₁ j₂ : Fin d) :
    omegaProj d (i₁, i₂) (j₁, j₂) = if i₁ = i₂ ∧ j₁ = j₂ then (d : ℂ)⁻¹ else 0 := by
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
    simp [omegaProj_apply, omegaVec_apply, hi, hj, MaximallyEntangled.inv_sqrt_mul_inv_sqrt]

/-- The `(i, j)`-slice of `|Ω⟩⟨Ω|` is the matrix unit `E_{ij}` divided by `d`. This is the identity
`d |Ω⟩⟨Ω| = F^{T_B}` of Wolf, Example 1.2. -/
theorem bipartiteSlice_omegaProj (i j : Fin d) :
    bipartiteSlice (omegaProj d) i j = (d : ℂ)⁻¹ • single i j 1 := by
  ext a b
  simp [omegaProj_apply_ite, single_apply, eq_comm]

end Matrix

namespace MaximallyEntangled

variable {d : ℕ}

/-- The `(i₂, j₂)`-slice of `|Ω⟩⟨Ω|` is the corresponding matrix unit,
scaled by the squared maximally-entangled normalization coefficient. -/
theorem omegaSlice_eq_single (i₂ j₂ : Fin d) :
    Matrix.bipartiteSlice (Matrix.omegaProj d) i₂ j₂ =
      Matrix.single i₂ j₂
        (((1 : ℂ) / ((d : ℝ).sqrt : ℂ)) *
          star ((1 : ℂ) / ((d : ℝ).sqrt : ℂ))) := by
  rw [Matrix.bipartiteSlice_omegaProj, omegaCoeff_eq_inv (Fin.pos i₂), Matrix.smul_single, one_div,
    smul_eq_mul, mul_one]

end MaximallyEntangled

namespace Matrix

variable {d : ℕ}

/-- The entries of `omegaVec` are real, so complex conjugation fixes it. -/
theorem star_omegaVec :
    star (omegaVec d) = omegaVec d := by
  ext ⟨i, j⟩
  by_cases hij : i = j <;> simp [omegaVec, hij]

/-! ### The SWAP operator -/

/-- The SWAP operator `F` on `ℂ^d ⊗ ℂ^d`, defined by `F|i,j⟩ = |j,i⟩`.

  `(swapMatrix d) (i₁, i₂) (j₁, j₂) = δ_{i₁,j₂} · δ_{i₂,j₁}` -/
noncomputable def swapMatrix (d : ℕ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ => if i₁ = j₂ ∧ i₂ = j₁ then 1 else 0

@[simp]
theorem swapMatrix_apply (i₁ i₂ j₁ j₂ : Fin d) :
    swapMatrix d (i₁, i₂) (j₁, j₂) = if i₁ = j₂ ∧ i₂ = j₁ then 1 else 0 := rfl

/-- The antisymmetric vector `|01⟩ - |10⟩` in `ℂ^2 ⊗ ℂ^2`. -/
def finTwoAntisymmVec : Fin 2 × Fin 2 → ℂ :=
  fun
    | (0, 1) => 1
    | (1, 0) => -1
    | _ => 0

/-- Multiplication by `F` on the left exchanges the two labels of a row. -/
theorem swapMatrix_mul {n : Type*} (M : Matrix (Fin d × Fin d) n ℂ) :
    swapMatrix d * M = M.submatrix Prod.swap id := by
  ext ⟨i, j⟩ k
  simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_and]

/-- Multiplication by `F` on the right exchanges the two labels of a column. -/
theorem mul_swapMatrix {n : Type*} (M : Matrix n (Fin d × Fin d) ℂ) :
    M * swapMatrix d = M.submatrix id Prod.swap := by
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_and]

/-- `F² = 1`: the SWAP operator is an involution. -/
theorem swapMatrix_mul_self :
    swapMatrix d * swapMatrix d = (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [swapMatrix_mul, Matrix.one_apply, and_comm]

/-- `F` is Hermitian (self-adjoint): `F† = F`. -/
theorem swapMatrix_conjTranspose :
    (swapMatrix d)ᴴ = swapMatrix d := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.conjTranspose_apply, apply_ite, and_comm, eq_comm]

/-- `F` is unitary. -/
theorem swapMatrix_mem_unitaryGroup : swapMatrix d ∈ unitaryGroup (Fin d × Fin d) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, swapMatrix_conjTranspose, swapMatrix_mul_self]

/-- `Tr(F) = d`: the SWAP operator has trace equal to the factor dimension. -/
theorem trace_swapMatrix (d : ℕ) : (Matrix.swapMatrix d).trace = (d : ℂ) := by
  simp [Matrix.trace, Fintype.sum_prod_type, ite_and]

private theorem one_add_posSemidef_of_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℂ} (hF : Fᴴ = F) (hFF : F * F = 1) : (1 + F).PosSemidef := by
  have h : 1 + F = (2 : ℂ)⁻¹ • ((1 + F)ᴴ * (1 + F)) := by
    rw [conjTranspose_add, conjTranspose_one, hF, add_mul, mul_add, mul_add, hFF, one_mul, mul_one,
      one_mul]
    module
  rw [h]
  exact (posSemidef_conjTranspose_mul_self _).smul (by positivity)

/-- `1 + F` is positive semidefinite, where `F` is the SWAP operator: it is twice the
orthogonal projector onto the symmetric subspace. Its quadratic form at `w` is
`(1/2) ∑ (i,j), ‖w (i,j) + w (j,i)‖²`. -/
theorem one_add_swapMatrix_posSemidef (d : ℕ) :
    ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapMatrix d).PosSemidef :=
  one_add_posSemidef_of_mul_self swapMatrix_conjTranspose swapMatrix_mul_self

/-- `1 - F` is positive semidefinite, where `F` is the SWAP operator: it is twice the
orthogonal projector onto the antisymmetric subspace. -/
theorem one_sub_swapMatrix_posSemidef (d : ℕ) :
    ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - swapMatrix d).PosSemidef := by
  rw [sub_eq_add_neg]
  exact one_add_posSemidef_of_mul_self (by rw [conjTranspose_neg, swapMatrix_conjTranspose])
    (by rw [neg_mul_neg, swapMatrix_mul_self])

/-- `tr(|Ω⟩⟨Ω|) = 1` when `d > 0`. -/
theorem trace_omegaProj (hd : 0 < d) :
    (omegaProj d).trace = 1 := by
  simp [Matrix.trace, Fintype.sum_prod_type, omegaProj_apply_ite, hd.ne']

/-- The maximally entangled projector `|Ω_d⟩⟨Ω_d|` is positive semidefinite. -/
theorem omegaProj_posSemidef (d : ℕ) : (omegaProj d).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem omegaVec_dotProduct_self (hd : 0 < d) :
    omegaVec d ⬝ᵥ omegaVec d = 1 := by
  simpa [omegaProj, star_omegaVec (d := d)] using trace_omegaProj (d := d) hd

theorem omegaProj_conjTranspose :
    (omegaProj d)ᴴ = omegaProj d := by
  simp [omegaProj, Matrix.conjTranspose_vecMulVec, star_omegaVec]

theorem omegaProj_mulVec_omegaVec :
    omegaProj d *ᵥ omegaVec d = omegaVec d := by
  rcases d.eq_zero_or_pos with rfl | hd
  · exact Subsingleton.elim _ _
  · simp [omegaProj, star_omegaVec, vecMulVec_mulVec, omegaVec_dotProduct_self hd]

theorem omegaVec_vecMul_omegaProj :
    omegaVec d ᵥ* omegaProj d = omegaVec d := by
  rcases d.eq_zero_or_pos with rfl | hd
  · exact Subsingleton.elim _ _
  · simp [omegaProj, star_omegaVec, vecMul_vecMulVec, omegaVec_dotProduct_self hd]

theorem omegaProj_mul_self :
    omegaProj d * omegaProj d = omegaProj d := by
  have h := omegaVec_vecMul_omegaProj (d := d)
  rw [omegaProj, star_omegaVec] at h ⊢
  rw [vecMulVec_mul, h]

theorem one_sub_omegaProj_mulVec_omegaVec :
    ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - omegaProj d) *ᵥ omegaVec d = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, omegaProj_mulVec_omegaVec, sub_self]

theorem omegaVec_vecMul_one_sub_omegaProj :
    omegaVec d ᵥ* ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - omegaProj d) = 0 := by
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, omegaVec_vecMul_omegaProj, sub_self]

end Matrix

section SwapTrace

/-!
# Trace contraction with the swap matrix

This file proves the trace identity used to contract a swap operator against a
Kronecker product.

## Main results

* `Matrix.trace_swapMatrix_mul_kronecker`: the swap contraction equals the trace of the
  product of the two factors.
* `Matrix.trace_swapMatrix_mul_kronecker_conjTranspose_of_mem_unitaryGroup`: the
  contraction of a unitary with its conjugate transpose equals its dimension.
* `Matrix.swapMatrix_mul_kronecker`, `Matrix.kronecker_mul_swapMatrix`: the swap matrix
  exchanges the two factors of a Kronecker product.
* `Matrix.trace_swapMatrix_mul_of_eq_smul_kronecker_conjTranspose`: contracting the swap
  matrix against a scalar multiple of `x ⊗ x†` for unitary `x` returns the scalar times the
  factor dimension.
* `Matrix.swapMatrix_isUnitaryBetween`: the swap matrix is unitary between its source and
  target product-coordinate orders.

The last three groups were moved from TNLean, `TNLean/Algebra/SwapKronecker.lean` and
`TNLean/Algebra/SwapMatrix.lean` at commit `49b78ed821` (Apache-2.0).

## References

* [J. I. Cirac et al., *Matrix product unitaries: structure, symmetries, and topological
  invariants*, arXiv:1703.09188, lines 1316--1319, 1608--1610, 1624--1630, and
  2009--2034][Cirac2017MPU]
-/

open scoped Matrix Kronecker BigOperators

namespace Matrix

variable {n : ℕ}

/-- Contracting the swap matrix with a Kronecker product gives the trace of the product,
with the factor order used in arXiv:1703.09188, lines 1608--1610. -/
theorem trace_swapMatrix_mul_kronecker
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    (swapMatrix n * (A ⊗ₖ B)).trace = (A * B).trace := by
  rw [swapMatrix_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, submatrix_apply,
    Prod.swap_prod_mk, id, kroneckerMap_apply]
  exact Finset.sum_comm

/-- For a unitary matrix, contracting the swap matrix with the Kronecker product of the
matrix and its conjugate transpose gives the matrix dimension. -/
theorem trace_swapMatrix_mul_kronecker_conjTranspose_of_mem_unitaryGroup
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ unitaryGroup (Fin n) ℂ) :
    (swapMatrix n * (A ⊗ₖ Aᴴ)).trace = (n : ℂ) := by
  rw [trace_swapMatrix_mul_kronecker]
  have hunit : A * Aᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hA
  rw [hunit, Matrix.trace_one, Fintype.card_fin]

/-- The swap matrix intertwines the two orders of a Kronecker
product: `𝕊(A ⊗ B) = (B ⊗ A)𝕊`.

This is one side of the exchange identity in arXiv:1703.09188,
`paper_v2.tex` lines 1316--1319, and is the algebraic step behind the gauge
invariance asserted at lines 1624--1630. -/
theorem swapMatrix_mul_kronecker (A B : Matrix (Fin n) (Fin n) ℂ) :
    swapMatrix n * (A ⊗ₖ B) = (B ⊗ₖ A) * swapMatrix n := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [swapMatrix_mul, mul_swapMatrix, mul_comm]

/-- The swap matrix read from the other side:
`(A ⊗ B)𝕊 = 𝕊(B ⊗ A)`. -/
theorem kronecker_mul_swapMatrix (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A ⊗ₖ B) * swapMatrix n = swapMatrix n * (B ⊗ₖ A) :=
  (swapMatrix_mul_kronecker B A).symm

/-- Contracting the swap matrix against a scalar multiple of
`x ⊗ x†`, for a unitary `x`, returns the scalar times the factor dimension.

The general identity gives `tr[𝕊(x ⊗ x†)] = n`; for `x` acting on a space of dimension `d²`
this is the value `d²` in arXiv:1703.09188, `paper_v2.tex` lines 1608--1610. -/
theorem trace_swapMatrix_mul_of_eq_smul_kronecker_conjTranspose
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} {x : Matrix (Fin n) (Fin n) ℂ}
    (σ : ℂ) (hx : x ∈ unitaryGroup (Fin n) ℂ) (hM : M = σ • (x ⊗ₖ xᴴ)) :
    (swapMatrix n * M).trace = σ * n := by
  rw [hM, Matrix.mul_smul, Matrix.trace_smul,
    trace_swapMatrix_mul_kronecker_conjTranspose_of_mem_unitaryGroup x hx, smul_eq_mul]

/-- The swap matrix is unitary between its product-coordinate spaces.

With columns as source coordinates and rows as target coordinates, `swapMatrix d` sends the
source coordinate `(i, j)` to the target coordinate `(j, i)`. This is the exchange matrix
of arXiv:1703.09188, equations `eq:SF_u1_u3`, `eq:uv2_U2`, and `eq:uv2_U3`
(lines 2009--2034), and the endpoint of the unitary interpolation at lines 2148--2150. -/
theorem swapMatrix_isUnitaryBetween (d : ℕ) :
    (swapMatrix d).IsUnitaryBetween := by
  rw [IsUnitaryBetween, IsIsometry, IsCoisometry, swapMatrix_conjTranspose]
  exact ⟨swapMatrix_mul_self, swapMatrix_mul_self⟩

end Matrix

end SwapTrace

section

open scoped ComplexConjugate Matrix

namespace Matrix

variable (d : ℕ)

/-- The orthogonal projection onto the symmetric subspace of the tensor square. -/
noncomputable def swapSymmetricProjection :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (2 : ℂ)⁻¹ • (1 + swapMatrix d)

/-- The orthogonal projection onto the antisymmetric subspace of the tensor square. -/
noncomputable def swapAntisymmetricProjection :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  1 - swapSymmetricProjection d

/-- The symmetric-subspace projection is self-adjoint and idempotent. -/
theorem isStarProjection_swapSymmetricProjection :
    IsStarProjection (swapSymmetricProjection d) := by
  rw [isStarProjection_iff']
  constructor
  · unfold swapSymmetricProjection
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, one_mul, mul_add, mul_one,
      swapMatrix_mul_self]
    module
  · change (swapSymmetricProjection d)ᴴ = swapSymmetricProjection d
    simp [swapSymmetricProjection, swapMatrix_conjTranspose]

/-- The unit complex phase used on the antisymmetric subspace. -/
noncomputable def swapPhase (x : ℝ) : ℂ :=
  Complex.exp ((Real.pi * x : ℝ) * Complex.I)

/-- The swap phase times its complex conjugate is one. -/
theorem swapPhase_mul_star (x : ℝ) :
    swapPhase x * star (swapPhase x) = 1 := by
  change Complex.exp ((Real.pi * x : ℝ) * Complex.I) *
    conj (Complex.exp ((Real.pi * x : ℝ) * Complex.I)) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- A concrete path from the identity to the factor swap.

It acts as the identity on the symmetric subspace and by `exp (π x I)` on the
antisymmetric subspace. This realizes the interpolation required in
arXiv:1703.09188, lines 2148--2151 and 2229--2234. -/
noncomputable def swapPath (x : ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  swapSymmetricProjection d + swapPhase x • swapAntisymmetricProjection d

/-- Applying a unit-modulus phase to the complement of a star projection is unitary. -/
private theorem projection_add_phase_complement_mem_unitaryGroup
    {n : Type*} [Fintype n] [DecidableEq n]
    (p : Matrix n n ℂ) (hp : IsStarProjection p) (c : ℂ)
    (hc : c * star c = 1) :
    p + c • (1 - p) ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff]
  have hq := hp.one_sub
  have hpH : pᴴ = p := by
    rw [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq]
  have hqH : (1 - p)ᴴ = 1 - p := by
    rw [← Matrix.star_eq_conjTranspose, hq.isSelfAdjoint.star_eq]
  rw [Matrix.star_eq_conjTranspose, conjTranspose_add, conjTranspose_smul,
    hpH, hqH]
  rw [mul_add, add_mul, hp.isIdempotentElem.eq,
    Matrix.smul_mul, hp.one_sub_mul_self, smul_zero,
    Matrix.mul_smul, add_mul, hp.mul_one_sub_self,
    Matrix.smul_mul, hq.isIdempotentElem.eq, zero_add,
    smul_smul, mul_comm (star c) c, hc, one_smul]
  module

/-- Every matrix on the swap path is unitary. -/
theorem swapPath_mem_unitaryGroup (x : ℝ) :
    swapPath d x ∈ unitaryGroup (Fin d × Fin d) ℂ := by
  exact projection_add_phase_complement_mem_unitaryGroup
    (swapSymmetricProjection d) (isStarProjection_swapSymmetricProjection d)
    (swapPhase x) (swapPhase_mul_star x)

/-- The path starts at the identity matrix. -/
@[simp] theorem swapPath_zero : swapPath d 0 = 1 := by
  simp [swapPath, swapPhase, swapAntisymmetricProjection]

/-- The path ends at the factor-swap matrix. -/
@[simp] theorem swapPath_one : swapPath d 1 = swapMatrix d := by
  rw [swapPath, swapPhase, show (Real.pi * (1 : ℝ) : ℝ) = Real.pi by ring,
    Complex.exp_pi_mul_I]
  simp only [neg_smul, one_smul, swapAntisymmetricProjection,
    swapSymmetricProjection]
  module

/-- The explicit matrix-valued swap path is continuous. -/
theorem continuous_swapPath : Continuous (swapPath d) := by
  apply continuous_const.add
  exact (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
      continuous_const)).smul continuous_const

/-- There is a continuous unitary path from the identity to the factor swap.

This supplies the operator $\mathbb S(x)$ required in arXiv:1703.09188,
Proposition `prop:U2-U3-trivial-tr-transpose`, lines 2148--2151, and reused in
Proposition `prop:U1-U2-equiv-ancillatrick`, lines 2229--2234. -/
theorem exists_continuous_unitary_swapPath :
    ∃ S : ℝ → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      Continuous S ∧ S 0 = 1 ∧ S 1 = swapMatrix d ∧
        ∀ x : ℝ, S x ∈ unitaryGroup (Fin d × Fin d) ℂ := by
  exact ⟨swapPath d, continuous_swapPath d, swapPath_zero d,
    swapPath_one d, swapPath_mem_unitaryGroup d⟩

end Matrix

end

section

open scoped Matrix

open Matrix

namespace Matrix

variable (d : ℕ)

/-- The swap commutes with every point of the swap path, which is a polynomial in the swap. -/
theorem swapMatrix_mul_swapPath (x : ℝ) :
    swapMatrix d * swapPath d x = swapPath d x * swapMatrix d := by
  simp only [swapPath, swapAntisymmetricProjection, swapSymmetricProjection, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- Every point of the swap path is a symmetric matrix. -/
theorem transpose_swapPath (x : ℝ) : (swapPath d x)ᵀ = swapPath d x := by
  have hS : (swapMatrix d)ᵀ = swapMatrix d := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp [and_comm, eq_comm]
  simp only [swapPath, swapAntisymmetricProjection, swapSymmetricProjection, transpose_add,
    transpose_smul, transpose_sub, transpose_one, hS]

end Matrix

end
