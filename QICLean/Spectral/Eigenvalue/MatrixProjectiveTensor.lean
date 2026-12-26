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
import QICLean.Analysis.Optimization.ProjectiveTraceGeometry
import QICLean.Analysis.Order.FiniteKroneckerOrder
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import QICLean.Analysis.Support.ProjectiveUpperScale
import QICLean.Analysis.Convexity.TraceConvexFunctions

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
    rw [re_dotProduct_smul_mulVec] at hle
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

end Matrix

namespace SemidefiniteProgram.HermitianMatrix

variable {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
variable [DecidableEq m] [DecidableEq n] [DecidableEq o]

local notation "dist[" t "; " A ", " B "; " hA ", " hB "]" =>
  ProperCone.projectiveEDist (psdCone t) (ofMatrix t A hA) (ofMatrix t B hB)

/-! ### Pairs of positive semidefinite matrices -/

omit [DecidableEq m] in
private theorem psdCone_nonneg_iff {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : ofMatrix m A hA - t • ofMatrix m B hB ∈ psdCone m ↔ (A - t • B).PosSemidef := by
  rw [mem_psdCone_iff, toMatrix_sub, toMatrix_smul, toMatrix_ofMatrix, toMatrix_ofMatrix,
    Complex.coe_smul]

omit [DecidableEq m] in
/-- A scale above the lower ratio fails on some vector. -/
private theorem exists_vector_of_lowerRatio_lt {A B : Matrix m m ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hB₀ : B ≠ 0) {t : ℝ}
    (ht : (psdCone m).lowerRatio (ofMatrix m A hA.isHermitian)
      (ofMatrix m B hB.isHermitian) < t) :
    ∃ x : m → ℂ, 0 < (star x ⬝ᵥ B *ᵥ x).re ∧
      (star x ⬝ᵥ A *ᵥ x).re < t * (star x ⬝ᵥ B *ᵥ x).re := by
  classical
  have hs := psdCone_salient (n := m)
  have hBm : ofMatrix m B hB.isHermitian ∈ psdCone m := by simpa using hB
  have hAm : ofMatrix m A hA.isHermitian ∈ psdCone m := by simpa using hA
  have hB' : ofMatrix m B hB.isHermitian ≠ 0 := fun h ↦ hB₀ (by
    simpa using congrArg (toMatrix m) h)
  have h₀ := (ProperCone.lowerRatio_mem_of_salient hs hAm hBm hB').1
  have hnot : ¬(A - t • B).PosSemidef := fun h ↦ ht.not_ge
    (le_csSup (ProperCone.lowerRatio_bddAbove_of_salient hs hBm hB')
      ⟨h₀.trans ht.le, (psdCone_nonneg_iff _ _ t).2 h⟩)
  have hH : (A - t • B).IsHermitian := hA.isHermitian.sub (hB.isHermitian.smul (star_trivial t))
  obtain ⟨x, hx⟩ : ∃ x : m → ℂ, (star x ⬝ᵥ (A - t • B) *ᵥ x).re < 0 := by
    by_contra! h
    refine hnot (PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_)
    refine Complex.nonneg_iff.2 ⟨h x, ?_⟩
    exact (hH.im_star_dotProduct_mulVec_self x).symm
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, re_dotProduct_smul_mulVec] at hx
  have ha : 0 ≤ (star x ⬝ᵥ A *ᵥ x).re := (Complex.nonneg_iff.1 (hA.dotProduct_mulVec_nonneg x)).1
  have hb : 0 ≤ (star x ⬝ᵥ B *ᵥ x).re := (Complex.nonneg_iff.1 (hB.dotProduct_mulVec_nonneg x)).1
  have ht0 := h₀.trans_lt ht
  exact ⟨x, by by_contra! h; nlinarith, by linarith⟩

omit [DecidableEq m] in
private theorem ofMatrix_ne_zero {X : Matrix m m ℂ} (hX : X.IsHermitian) (hX₀ : X ≠ 0) :
    ofMatrix m X hX ≠ 0 := fun h ↦ hX₀ (by simpa using congrArg (toMatrix m) h)

omit [DecidableEq m] in
private theorem ofMatrix_mem {X : Matrix m m ℂ} (hX : X.PosSemidef) :
    ofMatrix m X hX.isHermitian ∈ psdCone m := by simpa using hX

omit [Fintype m] [Fintype n] [Fintype o] [DecidableEq m] [DecidableEq n] [DecidableEq o] in
private theorem reindex_kronecker_ne_zero (e : m × n ≃ o) {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) : reindex e e (A ⊗ₖ B) ≠ 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hA (Matrix.ext h)
  obtain ⟨k, l, hkl⟩ : ∃ k l, B k l ≠ 0 := by
    by_contra! h
    exact hB (Matrix.ext h)
  intro h
  have h' := congrFun (congrFun h (e (i, k))) (e (j, l))
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply,
    Matrix.zero_apply] at h'
  exact mul_ne_zero hij hkl h'

omit [DecidableEq m] [DecidableEq n] in
private theorem scale_le_mul_of_kronecker {A C : Matrix m m ℂ} {B D : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) {r s t : ℝ}
    (hr : (A ⊗ₖ B - r • (C ⊗ₖ D)).PosSemidef) {x : m → ℂ} {y : n → ℂ}
    (hCx : 0 < (star x ⬝ᵥ C *ᵥ x).re)
    (hAx : (star x ⬝ᵥ A *ᵥ x).re < s * (star x ⬝ᵥ C *ᵥ x).re)
    (hDy : 0 < (star y ⬝ᵥ D *ᵥ y).re)
    (hBy : (star y ⬝ᵥ B *ᵥ y).re < t * (star y ⬝ᵥ D *ᵥ y).re) : r ≤ s * t := by
  have hq := (Complex.nonneg_iff.1 (hr.dotProduct_mulVec_nonneg fun p ↦ x p.1 * y p.2)).1
  have hAx₀ := Complex.nonneg_iff.1 (hA.dotProduct_mulVec_nonneg x)
  have hBy₀ := (Complex.nonneg_iff.1 (hB.dotProduct_mulVec_nonneg y)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, re_dotProduct_smul_mulVec,
    star_dotProduct_kronecker_mulVec_prod, star_dotProduct_kronecker_mulVec_prod,
    Complex.mul_re, Complex.mul_re, ← hAx₀.2,
    ← (Complex.nonneg_iff.1 (hC.dotProduct_mulVec_nonneg x)).2, zero_mul, zero_mul, sub_zero,
    sub_zero] at hq
  refine le_of_mul_le_mul_right ?_ (mul_pos hCx hDy)
  have h := mul_le_mul hAx.le hBy.le hBy₀ (hAx₀.1.trans hAx.le)
  linarith

omit [Fintype m] [Fintype n] [Fintype o] [DecidableEq m] [DecidableEq n] [DecidableEq o] in
/-- Reindexed Kronecker products of positive semidefinite matrices are positive semidefinite. -/
theorem posSemidef_reindex_kronecker (e : m × n ≃ o) {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (reindex e e (A ⊗ₖ B)).PosSemidef :=
  (hA.kronecker hB).submatrix e.symm

omit [Fintype m] [Fintype n] [Fintype o] [DecidableEq m] [DecidableEq n] [DecidableEq o] in
private theorem posSemidef_reindex_sub_iff (e : m × n ≃ o) (X Y : Matrix (m × n) (m × n) ℂ)
    (r : ℝ) : (reindex e e X - r • reindex e e Y).PosSemidef ↔ (X - r • Y).PosSemidef :=
  posSemidef_submatrix_equiv (M := X - r • Y) e.symm

omit [DecidableEq m] [DecidableEq n] [DecidableEq o] in
/- The matrices `P` and `Q` stand for the reindexed Kronecker products `A ⊗ B` and `C ⊗ D`. -/
private theorem lowerRatio_eq_mul {A C : Matrix m m ℂ} {B D : Matrix n n ℂ} {P Q : Matrix o o ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) (hD : D.PosSemidef)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hC₀ : C ≠ 0) (hD₀ : D ≠ 0) (hQ₀ : Q ≠ 0)
    (h : ∀ r : ℝ, (P - r • Q).PosSemidef ↔ (A ⊗ₖ B - r • (C ⊗ₖ D)).PosSemidef) :
    (psdCone o).lowerRatio (ofMatrix o P hP.isHermitian) (ofMatrix o Q hQ.isHermitian) =
      (psdCone m).lowerRatio (ofMatrix m A hA.isHermitian) (ofMatrix m C hC.isHermitian) *
        (psdCone n).lowerRatio (ofMatrix n B hB.isHermitian) (ofMatrix n D hD.isHermitian) := by
  classical
  have hsm := psdCone_salient (n := m)
  have hsn := psdCone_salient (n := n)
  have hso := psdCone_salient (n := o)
  obtain ⟨ha₀, ha⟩ := ProperCone.lowerRatio_mem_of_salient hsm (ofMatrix_mem hA)
    (ofMatrix_mem hC) (ofMatrix_ne_zero hC.isHermitian hC₀)
  obtain ⟨hb₀, hb⟩ := ProperCone.lowerRatio_mem_of_salient hsn (ofMatrix_mem hB)
    (ofMatrix_mem hD) (ofMatrix_ne_zero hD.isHermitian hD₀)
  have hQo := ofMatrix_ne_zero hQ.isHermitian hQ₀
  refine le_antisymm (le_mul_of_forall_lt₀ fun s hs t ht ↦ ?_) ?_
  · obtain ⟨x, hCx, hAx⟩ := exists_vector_of_lowerRatio_lt hA hC hC₀ hs
    obtain ⟨y, hDy, hBy⟩ := exists_vector_of_lowerRatio_lt hB hD hD₀ ht
    have hr := (ProperCone.lowerRatio_mem_of_salient hso (ofMatrix_mem hP)
      (ofMatrix_mem hQ) hQo).2
    exact scale_le_mul_of_kronecker hA hB hC ((h _).1 ((psdCone_nonneg_iff _ _ _).1 hr))
      hCx hAx hDy hBy
  · refine le_csSup (ProperCone.lowerRatio_bddAbove_of_salient hso
      (ofMatrix_mem hQ) hQo) ⟨mul_nonneg ha₀ hb₀, (psdCone_nonneg_iff _ _ _).2 ((h _).2 ?_)⟩
    have h' := kronecker_mono_of_posSemidef (Matrix.le_iff.2 ((psdCone_nonneg_iff _ _ _).1 ha))
      (Matrix.le_iff.2 ((psdCone_nonneg_iff _ _ _).1 hb)) hA (hD.smul hb₀)
    change (_ • C) ⊗ₖ (_ • D) ≤ A ⊗ₖ B at h'
    rw [smul_kronecker, kronecker_smul, smul_smul] at h'
    exact Matrix.le_iff.1 h'

omit [DecidableEq m] [DecidableEq n] [DecidableEq o] in
private theorem projectiveEDist_eq_add {A C : Matrix m m ℂ} {B D : Matrix n n ℂ}
    {P Q : Matrix o o ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hA₀ : A ≠ 0) (hB₀ : B ≠ 0)
    (hC₀ : C ≠ 0) (hD₀ : D ≠ 0) (hP₀ : P ≠ 0) (hQ₀ : Q ≠ 0)
    (h₁ : ∀ r : ℝ, (P - r • Q).PosSemidef ↔ (A ⊗ₖ B - r • (C ⊗ₖ D)).PosSemidef)
    (h₂ : ∀ r : ℝ, (Q - r • P).PosSemidef ↔ (C ⊗ₖ D - r • (A ⊗ₖ B)).PosSemidef) :
    dist[o; P, Q; hP.isHermitian, hQ.isHermitian] =
      dist[m; A, C; hA.isHermitian, hC.isHermitian] +
        dist[n; B, D; hB.isHermitian, hD.isHermitian] := by
  classical
  have hsm := psdCone_salient (n := m)
  have hsn := psdCone_salient (n := n)
  exact ProperCone.projectiveEDist_eq_add_of_lowerRatio_eq_mul hsm hsn
    (ofMatrix_mem hA) (ofMatrix_mem hC) (ofMatrix_ne_zero _ hA₀) (ofMatrix_ne_zero _ hC₀)
    (ofMatrix_mem hB) (ofMatrix_mem hD) (ofMatrix_ne_zero _ hB₀) (ofMatrix_ne_zero _ hD₀)
    (ofMatrix_ne_zero _ hP₀) (ofMatrix_ne_zero _ hQ₀)
    (lowerRatio_eq_mul hA hB hC hD hP hQ hC₀ hD₀ hQ₀ h₁)
    (lowerRatio_eq_mul hC hD hA hB hQ hP hA₀ hB₀ hP₀ h₂)

omit [DecidableEq m] [DecidableEq n] [DecidableEq o] in
/-- **Additivity on tensor products** (arXiv:1102.5170, Corollary 2). Hilbert distances of
nonzero positive semidefinite matrices add on Kronecker products, in any enumeration of the
product coordinates; the value \(\infty\) is allowed. -/
theorem projectiveEDist_reindex_kronecker (e : m × n ≃ o) {A C : Matrix m m ℂ}
    {B D : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hD : D.PosSemidef) (hA₀ : A ≠ 0) (hB₀ : B ≠ 0) (hC₀ : C ≠ 0) (hD₀ : D ≠ 0) :
    dist[o; reindex e e (A ⊗ₖ B), reindex e e (C ⊗ₖ D);
      (posSemidef_reindex_kronecker e hA hB).isHermitian,
      (posSemidef_reindex_kronecker e hC hD).isHermitian] =
      dist[m; A, C; hA.isHermitian, hC.isHermitian] +
        dist[n; B, D; hB.isHermitian, hD.isHermitian] := by
  classical
  exact projectiveEDist_eq_add hA hB hC hD (posSemidef_reindex_kronecker e hA hB)
    (posSemidef_reindex_kronecker e hC hD) hA₀ hB₀ hC₀ hD₀
    (reindex_kronecker_ne_zero e hA₀ hB₀) (reindex_kronecker_ne_zero e hC₀ hD₀)
    (posSemidef_reindex_sub_iff e _ _) (posSemidef_reindex_sub_iff e _ _)

omit [DecidableEq m] [DecidableEq n] [DecidableEq o] in
/-- Hilbert distances add on Kronecker products of positive definite pairs,
also when the product coordinates are enumerated by a different index type. -/
theorem projectiveEDist_reindex_kronecker_of_posDef [Nonempty m] [Nonempty n]
    (e : m × n ≃ o) {A C : Matrix m m ℂ} {B D : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) (hD : D.PosDef) :
    dist[o; reindex e e (A ⊗ₖ B), reindex e e (C ⊗ₖ D);
      ((hA.kronecker hB).reindex e).isHermitian,
      ((hC.kronecker hD).reindex e).isHermitian] =
      dist[m; A, C; hA.isHermitian, hC.isHermitian] +
        dist[n; B, D; hB.isHermitian, hD.isHermitian] := by
  classical
  exact projectiveEDist_reindex_kronecker e hA.posSemidef hB.posSemidef hC.posSemidef
    hD.posSemidef hA.isUnit.ne_zero hB.isUnit.ne_zero hC.isUnit.ne_zero hD.isUnit.ne_zero

end SemidefiniteProgram.HermitianMatrix
