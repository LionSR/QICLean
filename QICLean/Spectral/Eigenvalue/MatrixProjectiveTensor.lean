/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixReindex
public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
public import QICLean.Analysis.Optimization.HermitianMatrixCone
public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
import QICLean.Analysis.Optimization.MatrixProjectiveDistance
import QICLean.Analysis.Order.FiniteKroneckerOrder
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Analysis.Support.ProjectiveUpperScale

/-!
# Tensor products of matrix order scales

The least nonnegative order scale with a positive definite reference
is attained in a quadratic form. Tensor products multiply the optimal
scales, and therefore add the projective distances of positive definite pairs.
-/

@[expose] public section

open Matrix
open scoped Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable [Nonempty m]

omit [DecidableEq m] [Nonempty m] in
private theorem eq_zero_of_posDef_mulVec_eq_zero {A : Matrix m m ℂ} (ha : A.PosDef)
    {x : m → ℂ} (hx : A *ᵥ x = 0) : x = 0 :=
  ha.mulVec_injective (hx.trans (mulVec_zero _).symm)

/-- The support-normalized upper scale for a nonzero numerator and a positive
definite reference is strictly positive and is attained by a nonzero vector. -/
theorem PosSemidef.exists_upperScale_rayleigh_eq {A B : Matrix m m ℂ}
    (hA : A.PosSemidef) (hA₀ : A ≠ 0) (hB : B.PosDef) :
    let q := ‖hB.posSemidef.supportInvSqrt * A * hB.posSemidef.supportInvSqrt‖
    0 < q ∧ ∃ x : m → ℂ, x ≠ 0 ∧ A *ᵥ x = q • (B *ᵥ x) := by
  let q := ‖hB.posSemidef.supportInvSqrt * A * hB.posSemidef.supportInvSqrt‖
  have hk (x : m → ℂ) (hx : B *ᵥ x = 0) : A *ᵥ x = 0 := by
    simp [eq_zero_of_posDef_mulVec_eq_zero hB hx]
  have hmin := hA.isLeast_upperScale_norm_supportInvSqrt hB.posSemidef hk
  change IsLeast _ q at hmin
  have hq : 0 < q := by
    by_contra! h
    have hz : q = 0 := le_antisymm h hmin.1.1
    exact hA₀ (le_antisymm (by simpa only [hz, zero_smul] using hmin.1.2) hA.nonneg)
  refine ⟨hq, ?_⟩
  let R := q • B - A
  have hR : R.PosSemidef := Matrix.le_iff.mp hmin.1.2
  have hs : ¬R.PosDef := by
    intro hp
    let a := minEigenvalue hp.isHermitian
    let b := maxEigenvalue hB.isHermitian
    have ha : 0 < a := minEigenvalue_pos_of_posDef hp.isHermitian hp
    have hb : B ≤ b • (1 : Matrix m m ℂ) :=
      Matrix.le_iff.mpr (maxEigenvalue_smul_one_sub_posSemidef hB.isHermitian)
    have hRlo : a • (1 : Matrix m m ℂ) ≤ R :=
      Matrix.le_iff.mpr (sub_minEigenvalue_smul_one_posSemidef hp.isHermitian)
    let e := min (q / 2) (a / (|b| + 1))
    have he : 0 < e := lt_min (by positivity) (div_pos ha (by positivity))
    have heq : e ≤ q := (min_le_left _ _).trans (by linarith)
    have hea : e * b ≤ a := by
      have hh := min_le_right (q / 2) (a / (|b| + 1))
      have hc := (le_div_iff₀ (by positivity : 0 < |b| + 1)).1 hh
      have hd := mul_le_mul_of_nonneg_left (le_abs_self b) he.le
      dsimp only [e]
      linarith
    have hsub : e • B ≤ R := calc
      e • B ≤ e • (b • (1 : Matrix m m ℂ)) := smul_le_smul_of_nonneg_left hb he.le
      _ = (e * b) • (1 : Matrix m m ℂ) := smul_smul _ _ _
      _ ≤ a • (1 : Matrix m m ℂ) := smul_le_smul_of_nonneg_right hea (PosSemidef.one.nonneg)
      _ ≤ R := hRlo
    have hdom : A ≤ (q - e) • B := by
      rw [sub_smul, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
      exact hsub
    have hc : q ≤ q - e := hmin.2 ⟨sub_nonneg.mpr heq, hdom⟩
    linarith
  have hdet : R.det = 0 := by
    by_contra h
    exact hs (hR.posDef_iff_mulVec_injective.mpr (mulVec_injective_of_det_ne_zero h))
  obtain ⟨x, hx, hRx⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have heq : q • (B *ᵥ x) - A *ᵥ x = 0 := by
    simpa only [R, sub_mulVec, smul_mulVec] using hRx
  exact ⟨x, hx, (sub_eq_zero.mp heq).symm⟩

omit [DecidableEq m] [Nonempty m] in
private theorem re_quadratic_smul (A : Matrix m m ℂ) (r : ℝ) (x : m → ℂ) :
    (star x ⬝ᵥ (r • A) *ᵥ x).re = r * (star x ⬝ᵥ A *ᵥ x).re := by
  rw [smul_mulVec, ← Complex.coe_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re]
  simp

/-- Least upper order scales multiply on Kronecker products with positive
definite references and nonzero positive semidefinite numerators. -/
theorem PosSemidef.isLeast_upperScale_kronecker [Nonempty n]
    {A C : Matrix m m ℂ} {B D : Matrix n n ℂ}
    (hA : A.PosSemidef) (hA₀ : A ≠ 0) (hB : B.PosSemidef) (hB₀ : B ≠ 0)
    (hC : C.PosDef) (hD : D.PosDef) :
    IsLeast {r : ℝ | 0 ≤ r ∧ A ⊗ₖ B ≤ r • (C ⊗ₖ D)}
      (‖hC.posSemidef.supportInvSqrt * A * hC.posSemidef.supportInvSqrt‖ *
        ‖hD.posSemidef.supportInvSqrt * B * hD.posSemidef.supportInvSqrt‖) := by
  let a := ‖hC.posSemidef.supportInvSqrt * A * hC.posSemidef.supportInvSqrt‖
  let b := ‖hD.posSemidef.supportInvSqrt * B * hD.posSemidef.supportInvSqrt‖
  have hA' : A ≤ a • C := (hA.isLeast_upperScale_norm_supportInvSqrt hC.posSemidef
    (fun x hx ↦ by simp [eq_zero_of_posDef_mulVec_eq_zero hC hx])).1.2
  have hB' : B ≤ b • D := (hB.isLeast_upperScale_norm_supportInvSqrt hD.posSemidef
    (fun y hy ↦ by simp [eq_zero_of_posDef_mulVec_eq_zero hD hy])).1.2
  obtain ⟨ha, x, hx, hxa⟩ := hA.exists_upperScale_rayleigh_eq hA₀ hC
  obtain ⟨hb, y, hy, hyb⟩ := hB.exists_upperScale_rayleigh_eq hB₀ hD
  change IsLeast _ (a * b)
  constructor
  · have hh := kronecker_mono_of_posSemidef hA' hB' (hC.posSemidef.smul ha.le) hB
    refine ⟨mul_nonneg ha.le hb.le, hh.trans_eq ?_⟩
    change (a • C) ⊗ₖ (b • D) = (a * b) • (C ⊗ₖ D)
    rw [smul_kronecker, kronecker_smul, smul_smul]
  · rintro r ⟨_, hr⟩
    let z : m × n → ℂ := fun p ↦ x p.1 * y p.2
    have hq := (Matrix.le_iff.mp hr).dotProduct_mulVec_nonneg z
    have hle : (star z ⬝ᵥ (A ⊗ₖ B) *ᵥ z).re ≤
        (star z ⬝ᵥ (r • (C ⊗ₖ D)) *ᵥ z).re := by
      have hh := (Complex.nonneg_iff.mp hq).1
      rwa [sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at hh
    have hcx := hC.dotProduct_mulVec_pos hx
    have hdy := hD.dotProduct_mulVec_pos hy
    have hc := Complex.pos_iff.mp hcx
    have hd := Complex.pos_iff.mp hdy
    rw [re_quadratic_smul] at hle
    dsimp only [z] at hle
    rw [star_dotProduct_kronecker_mulVec_prod, star_dotProduct_kronecker_mulVec_prod,
      hxa, hyb, ← Complex.coe_smul, dotProduct_smul, ← Complex.coe_smul, dotProduct_smul] at hle
    simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      ← hc.2, ← hd.2, mul_zero, zero_mul, sub_zero, add_zero] at hle
    apply le_of_mul_le_mul_right ?_ (mul_pos hc.1 hd.1)
    linarith only [hle]

/-- The support-normalized norm at a product reference is the product of the
two individual support-normalized norms. -/
theorem PosSemidef.norm_supportInvSqrt_kronecker [Nonempty n] {A C : Matrix m m ℂ}
    {B D : Matrix n n ℂ} (hA : A.PosSemidef) (hA₀ : A ≠ 0) (hB : B.PosSemidef)
    (hB₀ : B ≠ 0) (hC : C.PosDef) (hD : D.PosDef) :
    let K := (hC.kronecker hD).posSemidef.supportInvSqrt
    ‖K * (A ⊗ₖ B) * K‖ =
      ‖hC.posSemidef.supportInvSqrt * A * hC.posSemidef.supportInvSqrt‖ *
        ‖hD.posSemidef.supportInvSqrt * B * hD.posSemidef.supportInvSqrt‖ := by
  exact (hA.kronecker hB).isLeast_upperScale_norm_supportInvSqrt
    (hC.kronecker hD).posSemidef
    (fun z hz ↦ by simp [eq_zero_of_posDef_mulVec_eq_zero (hC.kronecker hD) hz]) |>.unique
    (hA.isLeast_upperScale_kronecker hA₀ hB hB₀ hC hD)

end Matrix

namespace Matrix

variable {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
variable [DecidableEq m] [DecidableEq n] [DecidableEq o]

omit [Fintype m] [Fintype o] [DecidableEq m] [DecidableEq o] in
private theorem reindex_le_smul_iff (e : m ≃ o) (A B : Matrix m m ℂ) (r : ℝ) :
    reindex e e A ≤ r • reindex e e B ↔ A ≤ r • B := by
  rw [Matrix.le_iff, Matrix.le_iff]
  change ((r • B - A).submatrix e.symm e.symm).PosSemidef ↔ (r • B - A).PosSemidef
  exact posSemidef_submatrix_equiv e.symm

private theorem norm_supportInvSqrt_reindex (e : m ≃ o)
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosDef) :
    let K := (hB.reindex e).posSemidef.supportInvSqrt
    ‖K * reindex e e A * K‖ =
      ‖hB.posSemidef.supportInvSqrt * A * hB.posSemidef.supportInvSqrt‖ := by
  have ha : (reindex e e A).PosSemidef := hA.submatrix e.symm
  have hb : (reindex e e B).PosDef := hB.reindex e
  have hscale := hA.isLeast_upperScale_norm_supportInvSqrt hB.posSemidef
    (fun x hx ↦ by simp [eq_zero_of_posDef_mulVec_eq_zero hB hx])
  have hs := ha.isLeast_upperScale_norm_supportInvSqrt hb.posSemidef
    (fun x hx ↦ by simp [eq_zero_of_posDef_mulVec_eq_zero hb hx])
  simp only [reindex_le_smul_iff] at hs
  exact hs.unique hscale

end Matrix

namespace SemidefiniteProgram.HermitianMatrix

variable {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
variable [DecidableEq m] [DecidableEq n] [DecidableEq o]
variable [Nonempty m]

local notation "dist[" t "; " A ", " B "; " hA ", " hB "]" =>
  ProperCone.projectiveEDist (psdCone t) (ofMatrix t A hA) (ofMatrix t B hB)

private theorem projectiveEDist_posDef_formula {A B : Matrix m m ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    dist[m; A, B; hA.isHermitian, hB.isHermitian] = ENNReal.ofReal
      (Real.log (‖hA.posSemidef.supportInvSqrt * B * hA.posSemidef.supportInvSqrt‖ *
        ‖hB.posSemidef.supportInvSqrt * A * hB.posSemidef.supportInvSqrt‖)) := by
  classical
  have hker (v : m → ℂ) : A *ᵥ v = 0 ↔ B *ᵥ v = 0 := by
    constructor <;> intro hv
    · simp [Matrix.eq_zero_of_posDef_mulVec_eq_zero hA hv]
    · simp [Matrix.eq_zero_of_posDef_mulVec_eq_zero hB hv]
  rw [projectiveEDist_eq_log_norm_supportInvSqrt_or_top
    (A := ofMatrix _ A hA.isHermitian) (B := ofMatrix _ B hB.isHermitian)
    hA.posSemidef hB.posSemidef
    hA.isUnit.ne_zero hB.isUnit.ne_zero]
  exact ite_eq_left hker

omit [DecidableEq m] [DecidableEq n] [DecidableEq o] in
/-- Hilbert distances add on Kronecker products of positive definite pairs,
also when the product coordinates are enumerated by a different index type. -/
theorem projectiveEDist_reindex_kronecker_of_posDef [Nonempty n]
    (e : m × n ≃ o) {A C : Matrix m m ℂ} {B D : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) (hD : D.PosDef) :
    dist[o; reindex e e (A ⊗ₖ B), reindex e e (C ⊗ₖ D);
      ((hA.kronecker hB).reindex e).isHermitian,
      ((hC.kronecker hD).reindex e).isHermitian] =
      dist[m; A, C; hA.isHermitian, hC.isHermitian] +
        dist[n; B, D; hB.isHermitian, hD.isHermitian] := by
  classical
  let : Nonempty o := ⟨e (Classical.choice inferInstance)⟩
  rw [projectiveEDist_posDef_formula ((hA.kronecker hB).reindex e) ((hC.kronecker hD).reindex e),
    projectiveEDist_posDef_formula hA hC, projectiveEDist_posDef_formula hB hD]
  rw [Matrix.norm_supportInvSqrt_reindex e (hC.kronecker hD).posSemidef (hA.kronecker hB),
    Matrix.norm_supportInvSqrt_reindex e (hA.kronecker hB).posSemidef (hC.kronecker hD),
    hC.posSemidef.norm_supportInvSqrt_kronecker hC.isUnit.ne_zero hD.posSemidef
      hD.isUnit.ne_zero hA hB,
    hA.posSemidef.norm_supportInvSqrt_kronecker hA.isUnit.ne_zero hB.posSemidef
      hB.isUnit.ne_zero hC hD, mul_mul_mul_comm]
  have hleft := one_le_mul_norm_supportInvSqrt_of_kernel_eq
    (A := ofMatrix _ A hA.isHermitian) (B := ofMatrix _ C hC.isHermitian)
    hA.posSemidef hC.posSemidef hA.isUnit.ne_zero hC.isUnit.ne_zero
    (fun v ↦ ⟨fun hv ↦ by simp [Matrix.eq_zero_of_posDef_mulVec_eq_zero hA hv],
      fun hv ↦ by simp [Matrix.eq_zero_of_posDef_mulVec_eq_zero hC hv]⟩)
  have hright := one_le_mul_norm_supportInvSqrt_of_kernel_eq
    (A := ofMatrix _ B hB.isHermitian) (B := ofMatrix _ D hD.isHermitian)
    hB.posSemidef hD.posSemidef hB.isUnit.ne_zero hD.isUnit.ne_zero
    (fun v ↦ ⟨fun hv ↦ by simp [Matrix.eq_zero_of_posDef_mulVec_eq_zero hB hv],
      fun hv ↦ by simp [Matrix.eq_zero_of_posDef_mulVec_eq_zero hD hv]⟩)
  let u := ‖hA.posSemidef.supportInvSqrt * C * hA.posSemidef.supportInvSqrt‖ *
    ‖hC.posSemidef.supportInvSqrt * A * hC.posSemidef.supportInvSqrt‖
  let v := ‖hB.posSemidef.supportInvSqrt * D * hB.posSemidef.supportInvSqrt‖ *
    ‖hD.posSemidef.supportInvSqrt * B * hD.posSemidef.supportInvSqrt‖
  change 1 ≤ u at hleft
  change 1 ≤ v at hright
  change ENNReal.ofReal (Real.log (u * v)) = ENNReal.ofReal (Real.log u) +
    ENNReal.ofReal (Real.log v)
  rw [Real.log_mul ((zero_lt_one.trans_le hleft).ne') ((zero_lt_one.trans_le hright).ne'),
    ENNReal.ofReal_add (Real.log_nonneg hleft) (Real.log_nonneg hright)]

end SemidefiniteProgram.HermitianMatrix
