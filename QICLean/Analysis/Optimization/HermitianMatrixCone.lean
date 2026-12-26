/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import QICLean.Analysis.Norm.FrobeniusHilbert
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import QICLean.Algebra.Matrix.MatrixAux

/-!
# The positive-semidefinite cone of Hermitian matrices

This file equips Hermitian matrices with Wolf's real trace pairing and realizes the
positive-semidefinite matrices as a self-dual proper cone.  Its interior is the
positive-definite locus, including when the index type is empty.

Moved from TNLean, `TNLean/MPS/Tensor/CutGram/DeterminantStationarity.lean` at commit `021ba0bd19`
(Apache-2.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace RealInnerProductSpace
  Matrix.Norms.Frobenius

namespace SemidefiniteProgram

variable (n : Type*) [Fintype n]

noncomputable def matrixRealLinearEquiv :
    EuclideanSpace ℂ (n × n) ≃ₗ[ℝ] Matrix n n ℂ :=
  (Matrix.frobeniusEquivEuclidean n n).symm.toLinearEquiv.restrictScalars ℝ

noncomputable def hermitianSubmodule : Submodule ℝ (EuclideanSpace ℂ (n × n)) where
  carrier := {x | (matrixRealLinearEquiv n x).IsHermitian}
  zero_mem' := by simp [matrixRealLinearEquiv]
  add_mem' hx hy := by
    change (matrixRealLinearEquiv n (_ + _)).IsHermitian
    rw [map_add]
    exact hx.add hy
  smul_mem' r x hx := by
    change (matrixRealLinearEquiv n (_ • _)).IsHermitian
    rw [map_smul]
    exact hx.smul (IsSelfAdjoint.all r)

abbrev HermitianMatrix := hermitianSubmodule n

namespace HermitianMatrix

noncomputable instance : CompleteSpace (HermitianMatrix n) :=
  FiniteDimensional.completeSpace ℝ (HermitianMatrix n)

noncomputable def toMatrix (A : HermitianMatrix n) : Matrix n n ℂ :=
  matrixRealLinearEquiv n A.val

/-- The matrix representation is injective on the Hermitian real space. -/
theorem toMatrix_injective {n : Type*} [Fintype n] : Function.Injective (toMatrix n) :=
  fun _ _ h ↦ Subtype.ext ((matrixRealLinearEquiv n).injective h)

theorem toMatrix_isHermitian (A : HermitianMatrix n) : (toMatrix n A).IsHermitian := A.property

noncomputable def ofMatrix (A : Matrix n n ℂ) (hA : A.IsHermitian) : HermitianMatrix n :=
  ⟨Matrix.frobeniusEquivEuclidean n n A, by
    change ((Matrix.frobeniusEquivEuclidean n n).symm
      (Matrix.frobeniusEquivEuclidean n n A)).IsHermitian
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hA⟩

@[simp] theorem toMatrix_ofMatrix (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    toMatrix n (ofMatrix n A hA) = A := by
  change (Matrix.frobeniusEquivEuclidean n n).symm
    (Matrix.frobeniusEquivEuclidean n n A) = A
  exact LinearIsometryEquiv.symm_apply_apply _ _

@[simp] theorem toMatrix_zero : toMatrix n (0 : HermitianMatrix n) = 0 := by
  simp [toMatrix, matrixRealLinearEquiv]

@[simp] theorem toMatrix_add (A B : HermitianMatrix n) :
    toMatrix n (A + B) = toMatrix n A + toMatrix n B := by
  simp [toMatrix, matrixRealLinearEquiv]

@[simp] theorem toMatrix_sub (A B : HermitianMatrix n) :
    toMatrix n (A - B) = toMatrix n A - toMatrix n B := by
  simp [toMatrix, matrixRealLinearEquiv]

@[simp] theorem toMatrix_smul (r : ℝ) (A : HermitianMatrix n) :
    toMatrix n (r • A) = (r : ℂ) • toMatrix n A := by
  simp [toMatrix, matrixRealLinearEquiv]

private theorem continuous_toMatrix : Continuous (toMatrix n) := by
  exact (Matrix.frobeniusEquivEuclidean n n).symm.continuous.comp continuous_subtypeVal

/-- The real Frobenius inner product on Hermitian matrices is Wolf's real trace pairing. -/
theorem inner_eq_re_trace_mul (A B : HermitianMatrix n) :
    inner ℝ A B = (Matrix.trace (toMatrix n A * toMatrix n B)).re := by
  change inner ℝ (A : EuclideanSpace ℂ (n × n))
      (B : EuclideanSpace ℂ (n × n)) = _
  rw [EuclideanSpace.real_inner_eq_re_inner]
  have hA : Matrix.frobeniusEquivEuclidean n n (toMatrix n A) = A := by
    exact LinearIsometryEquiv.apply_symm_apply _ _
  have hB : Matrix.frobeniusEquivEuclidean n n (toMatrix n B) = B := by
    exact LinearIsometryEquiv.apply_symm_apply _ _
  rw [← hA, ← hB, Matrix.inner_frobeniusEquivEuclidean,
    (toMatrix_isHermitian n A).eq]

/-- The trace of a product of Hermitian matrices is real and equals the real Frobenius pairing. -/
theorem trace_mul_eq_ofReal_inner (A B : HermitianMatrix n) :
    Matrix.trace (toMatrix n A * toMatrix n B) = (inner ℝ A B : ℂ) := by
  apply Complex.ext
  · exact (inner_eq_re_trace_mul n A B).symm
  · rw [Complex.ofReal_im]
    apply (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
    rw [isSelfAdjoint_iff, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      (toMatrix_isHermitian n A).eq, (toMatrix_isHermitian n B).eq, Matrix.trace_mul_comm]

noncomputable def psdCone : ProperCone ℝ (HermitianMatrix n) where
  carrier := {A | (toMatrix n A).PosSemidef}
  zero_mem' := by
    change (toMatrix n (0 : HermitianMatrix n)).PosSemidef
    rw [toMatrix_zero]
    exact Matrix.PosSemidef.zero
  add_mem' hA hB := by simpa using hA.add hB
  smul_mem' := by
    intro r A hA
    change (toMatrix n ((r : ℝ) • A)).PosSemidef
    rw [toMatrix_smul]
    exact hA.smul (a := (r : ℝ)) r.val_nonneg
  isClosed' := isClosed_setOfPred_posSemidef.preimage (by exact continuous_toMatrix n)

@[simp] theorem mem_psdCone_iff (A : HermitianMatrix n) :
    A ∈ psdCone n ↔ (toMatrix n A).PosSemidef := Iff.rfl

/-- The positive-semidefinite cone of Hermitian matrices is self-dual for the real Frobenius
inner product. -/
theorem mem_innerDual_psdCone_iff (A : HermitianMatrix n) :
    A ∈ ProperCone.innerDual (psdCone n : Set (HermitianMatrix n)) ↔ A ∈ psdCone n := by
  constructor
  · intro hA
    apply Matrix.PosSemidef.of_forall_trace_mul_nonneg (toMatrix_isHermitian n A)
    intro B hB
    let B' : HermitianMatrix n := ofMatrix n B hB.isHermitian
    have hinner : 0 ≤ inner ℝ B' A := ProperCone.mem_innerDual.mp hA hB
    have hre : 0 ≤ (Matrix.trace (toMatrix n A * B)).re := by
      rw [inner_eq_re_trace_mul, toMatrix_ofMatrix, Matrix.trace_mul_comm] at hinner
      exact hinner
    have hself : IsSelfAdjoint (Matrix.trace (toMatrix n A * B)) := by
      rw [isSelfAdjoint_iff, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        (toMatrix_isHermitian n A).eq, hB.isHermitian.eq, Matrix.trace_mul_comm]
    exact (Complex.re_nonneg_iff_nonneg hself).mp hre
  · intro hA
    apply ProperCone.mem_innerDual.mpr
    intro B hB
    rw [inner_eq_re_trace_mul]
    exact (Complex.nonneg_iff.mp (hB.trace_mul_nonneg hA)).1

theorem innerDual_psdCone :
    ProperCone.innerDual (psdCone n : Set (HermitianMatrix n)) = psdCone n := by
  ext A
  exact mem_innerDual_psdCone_iff n A

/-- Positive definiteness is strict positivity of the trace pairing against every nonzero
positive-semidefinite Hermitian matrix. -/
theorem posDef_iff_forall_inner_pos (A : HermitianMatrix n) :
    (toMatrix n A).PosDef ↔
      ∀ B : HermitianMatrix n, B ∈ psdCone n → B ≠ 0 → 0 < inner ℝ B A := by
  constructor
  · intro hA B hB hBne
    rw [inner_eq_re_trace_mul]
    have hnonneg := hB.trace_mul_nonneg hA.posSemidef
    have htrace_ne : Matrix.trace (toMatrix n B * toMatrix n A) ≠ 0 := by
      intro htrace
      apply hBne
      apply Subtype.ext
      apply (matrixRealLinearEquiv n).injective
      change toMatrix n B = toMatrix n (0 : HermitianMatrix n)
      rw [toMatrix_zero]
      apply Matrix.posSemidef_eq_zero_of_posDef_trace_mul_eq_zero hB hA
      rw [Matrix.trace_mul_comm]
      exact htrace
    have hre_nonneg : 0 ≤ (Matrix.trace (toMatrix n B * toMatrix n A)).re :=
      (Complex.nonneg_iff.mp hnonneg).1
    exact lt_of_le_of_ne hre_nonneg fun hre_eq ↦ htrace_ne <|
      Complex.ext hre_eq.symm (by simpa using (Complex.nonneg_iff.mp hnonneg).2.symm)
  · intro h
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (toMatrix_isHermitian n A)
    intro x hx
    let P : Matrix n n ℂ := Matrix.vecMulVec x (star x)
    have hP : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
    let P' : HermitianMatrix n := ofMatrix n P hP.isHermitian
    have hPne : P' ≠ 0 := by
      intro hzero
      have hmatrix' := congrArg (toMatrix n) hzero
      have hmatrix : P = 0 := by
        simpa [P', toMatrix_ofMatrix, toMatrix_zero] using hmatrix'
      exact (Matrix.vecMulVec_ne_zero hx (star_ne_zero.mpr hx)) hmatrix
    have hpos := h P' hP hPne
    rw [inner_eq_re_trace_mul, toMatrix_ofMatrix] at hpos
    have hre : 0 < (star x ⬝ᵥ (toMatrix n A).mulVec x).re := by
      rw [Matrix.trace_mul_comm] at hpos
      change 0 < (Matrix.trace
        (toMatrix n A * Matrix.vecMulVec x (star x))).re at hpos
      rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at hpos
      exact hpos
    rw [Complex.pos_iff]
    exact ⟨hre, (toMatrix_isHermitian n A).im_star_dotProduct_mulVec_self x |>.symm⟩

private theorem forall_inner_pos_of_mem_interior {A : HermitianMatrix n}
    (hA : A ∈ interior (psdCone n : Set (HermitianMatrix n))) :
    ∀ B : HermitianMatrix n, B ∈ psdCone n → B ≠ 0 → 0 < inner ℝ B A := by
  intro B hB hBne
  -- For small `δ > 0` the matrix `A - δ B` stays in the cone.
  have hev : ∀ᶠ δ : ℝ in nhds 0, A - δ • B ∈ psdCone n :=
    (show Continuous fun δ : ℝ ↦ A - δ • B by fun_prop).tendsto' 0 A (by simp)
      (mem_interior_iff_mem_nhds.1 hA)
  obtain ⟨δ, hδA, hδ⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have h := ProperCone.mem_innerDual.mp ((mem_innerDual_psdCone_iff n B).mpr hB) hδA
  have h1 : inner ℝ B (δ • B) = δ * inner ℝ B B := real_inner_smul_right B B δ
  rw [real_inner_comm, inner_sub_right, h1] at h
  linarith [mul_pos (Set.mem_Ioi.1 hδ) (real_inner_self_pos.mpr hBne)]

private theorem mem_interior_of_forall_inner_pos {A : HermitianMatrix n}
    (hA : ∀ B : HermitianMatrix n, B ∈ psdCone n → B ≠ 0 → 0 < inner ℝ B A) :
    A ∈ interior (psdCone n : Set (HermitianMatrix n)) := by
  have : ProperSpace (HermitianMatrix n) := FiniteDimensional.proper ℝ _
  -- Near `A` the inner products with the compact set of unit vectors of the cone stay positive.
  have h := ((isCompact_sphere (0 : HermitianMatrix n) 1).inter_right
    (psdCone n).isClosed).eventually_forall_of_forall_eventually (x₀ := A)
    (P := fun X B ↦ 0 < inner ℝ B X) fun B hB ↦
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds
        (hA B hB.2 (ne_zero_of_mem_unit_sphere ⟨B, hB.1⟩))
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [h] with X hX
  refine (mem_innerDual_psdCone_iff n X).mp (ProperCone.mem_innerDual.mpr fun B hB ↦ ?_)
  rcases eq_or_ne B 0 with rfl | hB₀
  · simp
  have hn : 0 < ‖B‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hB₀)
  have h1 := hX (‖B‖⁻¹ • B) ⟨by simp [norm_smul, hB₀], (psdCone n).smul_mem hB hn.le⟩
  exact (pos_of_mul_pos_right (h1.trans_eq (real_inner_smul_left B X _)) hn.le).le

/-- The interior of the positive-semidefinite cone is exactly the positive-definite locus,
including the zero-dimensional Hermitian matrix space. -/
theorem interior_psdCone_eq_posDef :
    interior (psdCone n : Set (HermitianMatrix n)) =
      {A | (toMatrix n A).PosDef} := by
  ext A
  change A ∈ interior (psdCone n : Set (HermitianMatrix n)) ↔ (toMatrix n A).PosDef
  rw [posDef_iff_forall_inner_pos]
  exact ⟨forall_inner_pos_of_mem_interior n, mem_interior_of_forall_inner_pos n⟩

theorem mem_interior_psdCone_iff_posDef (A : HermitianMatrix n) :
    A ∈ interior (psdCone n : Set (HermitianMatrix n)) ↔ (toMatrix n A).PosDef := by
  rw [interior_psdCone_eq_posDef]
  rfl

end HermitianMatrix
end SemidefiniteProgram

section

open scoped Matrix ComplexOrder Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma eval_det_one_add_X_smul (M : Matrix n n ℂ) (z : ℂ) :
    (det (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)).eval z =
      (1 + z • M).det := by
  change (Polynomial.evalRingHom z) (det _) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  simp [apply_ite, mul_comm]

/-- The directional determinant derivative at the identity.

This is the first derivative identity used in
TNLean `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Section 5. -/
theorem hasDerivAt_det_one_add_smul (M : Matrix n n ℂ) :
    HasDerivAt (fun z : ℂ => (1 + z • M).det) M.trace 0 := by
  convert (Polynomial.hasDerivAt
    (det (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)) 0) using 1
  · exact funext fun z => (eval_det_one_add_X_smul M z).symm
  · exact (derivative_det_one_add_X_smul M).symm

private lemma det_add_smul_eq (P H : Matrix n n ℂ) (hP : IsUnit P.det) (z : ℂ) :
    (P + z • H).det = P.det * (1 + z • (P⁻¹ * H)).det := by
  rw [← det_mul]
  simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    mul_nonsing_inv_cancel_left P H hP]

/-- Jacobi's directional determinant formula at a nonsingular complex matrix.

Source: TNLean `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Section 5. -/
theorem hasDerivAt_det_add_smul (P H : Matrix n n ℂ) (hP : IsUnit P.det) :
    HasDerivAt (fun z : ℂ => (P + z • H).det)
      (P.det * (P⁻¹ * H).trace) 0 := by
  convert (hasDerivAt_det_one_add_smul (P⁻¹ * H)).const_mul P.det using 1
  exact funext (det_add_smul_eq P H hP)

omit [DecidableEq n] in
/-- The trace pairing of two Hermitian matrices is real.

Source: TNLean `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Section 5. -/
theorem IsHermitian.star_trace_mul_eq {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    star (A * B).trace = (A * B).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]

/-- A local determinant maximum in a Hermitian direction has zero inverse-trace pairing.

Source: TNLean `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Section 5. -/
theorem trace_nonsing_inv_mul_eq_zero_of_isLocalMax_det
    (P H : Matrix n n ℂ) (hP : P.IsHermitian) (hdet : IsUnit P.det)
    (hH : H.IsHermitian)
    (hmax : IsLocalMax (fun t : ℝ => (P + (t : ℂ) • H).det.re) 0) :
    (P⁻¹ * H).trace = 0 := by
  have hder : HasDerivAt (fun t : ℝ => (P + (t : ℂ) • H).det.re)
      (P.det * (P⁻¹ * H).trace).re 0 := by
    simpa using (hasDerivAt_det_add_smul P H hdet).real_of_complex (z := 0)
  have hzero : (P.det * (P⁻¹ * H).trace).re = 0 := hmax.hasDerivAt_eq_zero hder
  have hstar : star (P.det * (P⁻¹ * H).trace) = P.det * (P⁻¹ * H).trace := by
    rw [star_mul, ← det_conjTranspose, hP.eq, hP.inv.star_trace_mul_eq hH, mul_comm]
  have hprod : P.det * (P⁻¹ * H).trace = 0 := by
    simpa only [hzero, Complex.ofReal_zero] using (Complex.conj_eq_iff_re.mp hstar).symm
  exact (mul_eq_zero.mp hprod).resolve_left (isUnit_iff_ne_zero.mp hdet)

open SemidefiniteProgram.HermitianMatrix

omit [Fintype n] [DecidableEq n] in variable [Finite n] in
/-- Positive definiteness persists under sufficiently small real Hermitian perturbations.

Source: TNLean `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Section 5. -/
theorem PosDef.eventually_posDef_add_real_smul {P H : Matrix n n ℂ}
    (hP : P.PosDef) (hH : H.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, (P + (t : ℂ) • H).PosDef := by
  let := Fintype.ofFinite n
  have hcont : Continuous (fun t : ℝ =>
      ofMatrix n P hP.isHermitian + t • ofMatrix n H hH) := by
    fun_prop
  have hmem : ofMatrix n P hP.isHermitian ∈
      interior (psdCone n : Set (SemidefiniteProgram.HermitianMatrix n)) :=
    (mem_interior_psdCone_iff_posDef n _).mpr
      (by simpa only [toMatrix_ofMatrix] using hP)
  have htendsto : Filter.Tendsto (fun t : ℝ =>
      ofMatrix n P hP.isHermitian + t • ofMatrix n H hH)
      (𝓝 0) (𝓝 (ofMatrix n P hP.isHermitian)) := by
    simpa only [zero_smul, add_zero] using hcont.tendsto 0
  filter_upwards [htendsto.eventually (isOpen_interior.eventually_mem hmem)] with t ht
  simpa only [toMatrix_add, toMatrix_smul, toMatrix_ofMatrix] using
    (mem_interior_psdCone_iff_posDef n _).mp ht

/-- A positive-definite determinant maximizer on the positive-semidefinite part of a real
Hermitian affine slice annihilates every affine tangent direction under the inverse-trace pairing.

Source: TNLean `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Section 5. -/
theorem PosDef.trace_nonsing_inv_mul_sub_eq_zero_of_isMaxOn_det
    {P : Matrix n n ℂ} (hP : P.PosDef)
    (C : AffineSubspace ℝ (Matrix n n ℂ)) (hPC : P ∈ C)
    (hC : ∀ X ∈ C, X.IsHermitian)
    (hmax : IsMaxOn (fun X : Matrix n n ℂ => X.det.re)
      {X | X ∈ C ∧ X.PosSemidef} P) :
    ∀ X ∈ C, (P⁻¹ * (X - P)).trace = 0 := by
  intro X hX
  have hH : (X - P).IsHermitian := (hC X hX).sub hP.isHermitian
  apply trace_nonsing_inv_mul_eq_zero_of_isLocalMax_det P (X - P) hP.isHermitian
    ((isUnit_iff_isUnit_det P).mp hP.isUnit) hH
  filter_upwards [hP.eventually_posDef_add_real_smul hH] with t ht
  have hline : P + (t : ℂ) • (X - P) ∈ C := by
    simpa only [vsub_eq_sub, vadd_eq_add, add_comm,
      RCLike.real_smul_eq_coe_smul (K := ℂ)] using!
      C.smul_vsub_vadd_mem t hX hPC hPC
  simpa only [Complex.ofReal_zero, zero_smul, add_zero] using
    (isMaxOn_iff.mp hmax _ ⟨hline, ht.posSemidef⟩)

end Matrix

end
