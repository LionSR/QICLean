/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import QICLean.Init.EmptyIndex
import QICLean.Spectral.Gap.SeparatedQuadraticForms
import QICLean.Spectral.Perturbation.GapPerturbation

/-!
# Sharp Sylvester inverse for ordered quadratic forms

If the real quadratic forms of two operators are bounded below by u and
above by e, respectively, and e < u, the Sylvester map on the rectangular
operator space is invertible. Its inverse has norm at most 1/(u-e).
When both boundary values have unit right and left eigenvectors, the
bound is attained on rank-one data. For self-adjoint operators in finite
positive dimension, strictly ordered spectra give an exact inverse norm.

This is the ordered case of the Sylvester estimate of Bhatia and Rosenthal
(Bull. London Math. Soc. 29 (1997), §10, DOI: 10.1112/S0024609396001828),
not the case of arbitrary disjoint spectra.

## Main results

* `sylvesterEquivOfQuadraticGap`: invertibility from separated real quadratic forms.
* `norm_symm_sylvesterEquivOfQuadraticGap_le`: the inverse norm bound.
* `sylvesterOperator_rankOne_of_eigenvectors`: a boundary eigenvector of the Sylvester map.
* `isLeast_norm_sylvesterOperator_of_unit_endpoints`: sharp minimum gain, including a zero gap.
* `exists_exact_sylvester_inverse_of_selfAdjoint`: exact inverse norm for strictly ordered
  self-adjoint operators.
-/

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- The Sylvester operator on the rectangular space with the operator norm. -/
noncomputable def sylvesterOperator (A : F →L[ℂ] F) (B : E →L[ℂ] E) :
    (E →L[ℂ] F) →L[ℂ] (E →L[ℂ] F) :=
  compL ℂ E F F A - (compL ℂ E E F).flip B

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
@[simp]
theorem sylvesterOperator_apply (A : F →L[ℂ] F) (B : E →L[ℂ] E) (X : E →L[ℂ] F) :
    sylvesterOperator A B X = A ∘L X - X ∘L B := rfl

variable (A : F →L[ℂ] F) (B : E →L[ℂ] E) {u e : ℝ}

/-- Positive separation of the real quadratic forms gives a bijective
Sylvester map in finite dimension. -/
theorem sylvesterOperator_bijective_of_quadratic_gap
    (hA : ∀ y : F, u * ‖y‖ ^ 2 ≤ (inner ℂ y (A y)).re)
    (hB : ∀ x : E, (inner ℂ x (B x)).re ≤ e * ‖x‖ ^ 2) (hgap : e < u) :
    Function.Bijective (sylvesterOperator A B) := by
  have hi : Function.Injective (sylvesterOperator A B) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro X hX
    have h := mul_norm_le_norm_sylvester_of_quadratic_bounds A B X u e hA hB
    rw [← sylvesterOperator_apply, hX, norm_zero] at h
    by_contra hn
    exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hgap) (norm_pos_iff.mpr hn))
  exact ⟨hi, LinearMap.surjective_of_injective (f := (sylvesterOperator A B).toLinearMap) hi⟩

/-- The Sylvester map and its bounded inverse for a positive quadratic-form gap. -/
noncomputable def sylvesterEquivOfQuadraticGap
    (hA : ∀ y : F, u * ‖y‖ ^ 2 ≤ (inner ℂ y (A y)).re)
    (hB : ∀ x : E, (inner ℂ x (B x)).re ≤ e * ‖x‖ ^ 2) (hgap : e < u) :
    (E →L[ℂ] F) ≃L[ℂ] (E →L[ℂ] F) :=
  (LinearEquiv.ofBijective (sylvesterOperator A B).toLinearMap
    (sylvesterOperator_bijective_of_quadratic_gap A B hA hB hgap)).toContinuousLinearEquiv

@[simp]
theorem sylvesterEquivOfQuadraticGap_apply
    (hA : ∀ y : F, u * ‖y‖ ^ 2 ≤ (inner ℂ y (A y)).re)
    (hB : ∀ x : E, (inner ℂ x (B x)).re ≤ e * ‖x‖ ^ 2) (hgap : e < u)
    (X : E →L[ℂ] F) :
    sylvesterEquivOfQuadraticGap A B hA hB hgap X = sylvesterOperator A B X :=
  rfl

/-- The Sylvester equation has a unique solution for every right-hand side
under the positive quadratic-form gap. -/
theorem existsUnique_sylvester_solution_of_quadratic_gap
    (hA : ∀ y : F, u * ‖y‖ ^ 2 ≤ (inner ℂ y (A y)).re)
    (hB : ∀ x : E, (inner ℂ x (B x)).re ≤ e * ‖x‖ ^ 2) (hgap : e < u)
    (Y : E →L[ℂ] F) :
    ∃! X : E →L[ℂ] F, A ∘L X - X ∘L B = Y := by
  let L := sylvesterEquivOfQuadraticGap A B hA hB hgap
  refine ⟨L.symm Y, L.apply_symm_apply Y, ?_⟩
  intro X hx
  exact L.injective (hx.trans (L.apply_symm_apply Y).symm)

/-- Every solution is bounded by the data norm divided by the separation.
The bound applies even when either space is zero-dimensional. -/
theorem norm_symm_sylvesterEquivOfQuadraticGap_apply_le
    (hA : ∀ y : F, u * ‖y‖ ^ 2 ≤ (inner ℂ y (A y)).re)
    (hB : ∀ x : E, (inner ℂ x (B x)).re ≤ e * ‖x‖ ^ 2) (hgap : e < u)
    (Y : E →L[ℂ] F) :
    ‖(sylvesterEquivOfQuadraticGap A B hA hB hgap).symm Y‖ ≤ ‖Y‖ / (u - e) := by
  let L := sylvesterEquivOfQuadraticGap A B hA hB hgap
  have h := mul_norm_le_norm_sylvester_of_quadratic_bounds A B (L.symm Y) u e hA hB
  have he : sylvesterOperator A B (L.symm Y) = Y := L.apply_symm_apply Y
  rw [← sylvesterOperator_apply, he, mul_comm (u - e)] at h
  exact (le_div_iff₀ (sub_pos.mpr hgap)).mpr h

/-- The operator norm of the solution map is at most the reciprocal of the gap. -/
theorem norm_symm_sylvesterEquivOfQuadraticGap_le
    (hA : ∀ y : F, u * ‖y‖ ^ 2 ≤ (inner ℂ y (A y)).re)
    (hB : ∀ x : E, (inner ℂ x (B x)).re ≤ e * ‖x‖ ^ 2) (hgap : e < u) :
    ‖(sylvesterEquivOfQuadraticGap A B hA hB hgap).symm.toContinuousLinearMap‖ ≤ (u - e)⁻¹ := by
  apply opNorm_le_bound _ (inv_nonneg.mpr (sub_nonneg.mpr hgap.le))
  intro Y
  change ‖(sylvesterEquivOfQuadraticGap A B hA hB hgap).symm Y‖ ≤ (u - e)⁻¹ * ‖Y‖
  simpa only [div_eq_mul_inv, mul_comm ‖Y‖] using
    norm_symm_sylvesterEquivOfQuadraticGap_apply_le A B hA hB hgap Y

omit [FiniteDimensional ℂ F] in
/-- The rank-one map associated with a left eigenvector of B and a right
eigenvector of A is a Sylvester eigenvector. The eigenvalues here are real. -/
theorem sylvesterOperator_rankOne_of_eigenvectors
    {x : E} {y : F} (hy : A y = (u : ℂ) • y)
    (hx : B.adjoint x = (e : ℂ) • x) :
    sylvesterOperator A B (InnerProductSpace.rankOne ℂ y x) =
      ((u - e : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ y x := by
  ext z
  change A (inner ℂ x z • y) - inner ℂ x (B z) • y = ((u - e : ℝ) : ℂ) •
    (inner ℂ x z • y)
  rw [map_smul, hy, ← adjoint_inner_left, hx, inner_smul_left, Complex.conj_ofReal,
    smul_smul, smul_smul, ← sub_smul, Complex.ofReal_sub]
  congr 1
  ring

omit [FiniteDimensional ℂ F] in
/-- Unit eigenvectors give a norm-one rank-one witness whose image has
norm equal to the difference of the ordered endpoints. -/
theorem norm_sylvesterOperator_rankOne_of_unit_endpoints
    {x : E} {y : F} (hx₁ : ‖x‖ = 1) (hy₁ : ‖y‖ = 1)
    (hy : A y = (u : ℂ) • y) (hx : B.adjoint x = (e : ℂ) • x) (hgap : e ≤ u) :
    ‖InnerProductSpace.rankOne ℂ y x‖ = 1 ∧
      ‖sylvesterOperator A B (InnerProductSpace.rankOne ℂ y x)‖ = u - e := by
  have hn : ‖InnerProductSpace.rankOne ℂ y x‖ = 1 := by
    rw [InnerProductSpace.norm_rankOne, hx₁, hy₁, mul_one]
  refine ⟨hn, ?_⟩
  rw [sylvesterOperator_rankOne_of_eigenvectors A B hy hx, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hgap), hn, mul_one]

/-- The gap is the minimum output norm over unit rectangular operators when
both endpoints have unit eigenvectors. Zero gap is allowed. -/
theorem isLeast_norm_sylvesterOperator_of_unit_endpoints
    (hA : ∀ y : F, u * ‖y‖ ^ 2 ≤ (inner ℂ y (A y)).re)
    (hB : ∀ x : E, (inner ℂ x (B x)).re ≤ e * ‖x‖ ^ 2) (hgap : e ≤ u)
    {x : E} {y : F} (hx₁ : ‖x‖ = 1) (hy₁ : ‖y‖ = 1)
    (hy : A y = (u : ℂ) • y) (hx : B.adjoint x = (e : ℂ) • x) :
    IsLeast (Set.range (fun T : {T : E →L[ℂ] F // ‖T‖ = 1} ↦
      ‖sylvesterOperator A B T.val‖)) (u - e) := by
  obtain ⟨hT, hST⟩ := norm_sylvesterOperator_rankOne_of_unit_endpoints A B hx₁ hy₁ hy hx hgap
  refine ⟨⟨⟨InnerProductSpace.rankOne ℂ y x, hT⟩, hST⟩, ?_⟩
  rintro _ ⟨⟨T, hT'⟩, rfl⟩
  simpa only [sylvesterOperator_apply, hT', mul_one] using
    mul_norm_le_norm_sylvester_of_quadratic_bounds A B T u e hA hB

omit [FiniteDimensional ℂ F] in
/-- A common real eigenvalue on the required sides gives a nonzero
rank-one kernel element, so the Sylvester map is not injective. -/
theorem not_injective_sylvesterOperator_of_common_endpoint
    {x : E} {y : F} (hx₁ : ‖x‖ = 1) (hy₁ : ‖y‖ = 1)
    (hy : A y = (u : ℂ) • y) (hx : B.adjoint x = (u : ℂ) • x) :
    ¬ Function.Injective (sylvesterOperator A B) := by
  intro hi
  obtain ⟨hT, hST⟩ :=
    norm_sylvesterOperator_rankOne_of_unit_endpoints A B hx₁ hy₁ hy hx le_rfl
  have hzero : sylvesterOperator A B (InnerProductSpace.rankOne ℂ y x) = 0 :=
    norm_eq_zero.mp (hST.trans (sub_self u))
  have hz : InnerProductSpace.rankOne ℂ y x = 0 :=
    hi (hzero.trans (map_zero _).symm)
  simp [hz] at hT

/-- The inverse scales the rank-one endpoint datum by the reciprocal gap.
For unit endpoint eigenvectors this datum has norm one. -/
theorem symm_sylvesterEquivOfQuadraticGap_rankOne
    (hA : ∀ y : F, u * ‖y‖ ^ 2 ≤ (inner ℂ y (A y)).re)
    (hB : ∀ x : E, (inner ℂ x (B x)).re ≤ e * ‖x‖ ^ 2) (hgap : e < u)
    {x : E} {y : F} (hy : A y = (u : ℂ) • y) (hx : B.adjoint x = (e : ℂ) • x) :
    (sylvesterEquivOfQuadraticGap A B hA hB hgap).symm (InnerProductSpace.rankOne ℂ y x) =
      (((u - e : ℝ) : ℂ)⁻¹) • InnerProductSpace.rankOne ℂ y x := by
  let L := sylvesterEquivOfQuadraticGap A B hA hB hgap
  let T := InnerProductSpace.rankOne ℂ y x
  have he : L T = ((u - e : ℝ) : ℂ) • T :=
    sylvesterOperator_rankOne_of_eigenvectors A B hy hx
  have hne : ((u - e : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hgap).ne'
  apply L.injective
  change L (L.symm T) = L ((((u - e : ℝ) : ℂ)⁻¹) • T)
  rw [L.apply_symm_apply, map_smul, he, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- When both boundary quadratic values have unit eigenvectors on the
required sides, the inverse norm bound is exact. -/
theorem norm_symm_sylvesterEquivOfQuadraticGap_eq
    (hA : ∀ y : F, u * ‖y‖ ^ 2 ≤ (inner ℂ y (A y)).re)
    (hB : ∀ x : E, (inner ℂ x (B x)).re ≤ e * ‖x‖ ^ 2) (hgap : e < u)
    {x : E} {y : F} (hx₁ : ‖x‖ = 1) (hy₁ : ‖y‖ = 1)
    (hy : A y = (u : ℂ) • y) (hx : B.adjoint x = (e : ℂ) • x) :
    ‖(sylvesterEquivOfQuadraticGap A B hA hB hgap).symm.toContinuousLinearMap‖ = (u - e)⁻¹ := by
  apply le_antisymm (norm_symm_sylvesterEquivOfQuadraticGap_le A B hA hB hgap)
  let L := sylvesterEquivOfQuadraticGap A B hA hB hgap
  obtain ⟨hX, hY⟩ := norm_sylvesterOperator_rankOne_of_unit_endpoints A B hx₁ hy₁ hy hx hgap.le
  let X := InnerProductSpace.rankOne ℂ y x
  have hYn : ‖L X‖ = u - e := hY
  have h := L.symm.toContinuousLinearMap.le_opNorm (L X)
  change ‖L.symm (L X)‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L X‖ at h
  rw [L.symm_apply_apply, hX, hYn] at h
  rw [← one_div]
  exact (div_le_iff₀ (sub_pos.mpr hgap)).mpr h

/-- For nonzero finite-dimensional spaces, strictly ordered self-adjoint
quadratic forms admit boundary eigenvectors and the exact inverse norm.
The values u and e are the minimum and maximum unit expectations. -/
theorem exists_exact_sylvester_inverse_of_selfAdjoint [Nontrivial E] [Nontrivial F]
    (hAs : A.toLinearMap.IsSymmetric) (hBs : B.toLinearMap.IsSymmetric)
    (hsep : ∀ (x : E) (y : F), ‖x‖ = 1 → ‖y‖ = 1 →
      (inner ℂ x (B x)).re < (inner ℂ y (A y)).re) :
    ∃ (u e : ℝ) (L : (E →L[ℂ] F) ≃L[ℂ] (E →L[ℂ] F)),
      (∀ X, L X = A ∘L X - X ∘L B) ∧ e < u ∧
      IsLeast (Set.range (fun y : {y : F // ‖y‖ = 1} ↦ (inner ℂ y.val (A y.val)).re)) u ∧
      IsGreatest (Set.range (fun x : {x : E // ‖x‖ = 1} ↦ (inner ℂ x.val (B x.val)).re)) e ∧
      ‖L.symm.toContinuousLinearMap‖ = (u - e)⁻¹ := by
  obtain ⟨y, hy, hAy, hA⟩ := exists_unit_eigenvector_re_inner_le (T := A) hAs
  have hBs' : ((-B : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := by
    intro x z
    change inner ℂ (-B x) z = inner ℂ x (-B z)
    rw [inner_neg_left, inner_neg_right]
    exact congrArg Neg.neg (hBs x z)
  obtain ⟨x, hx, hBx, hB⟩ := exists_unit_eigenvector_re_inner_le (T := -B) hBs'
  let u := (inner ℂ y (A y)).re
  let e := (inner ℂ x (B x)).re
  have ha (z : F) : u * ‖z‖ ^ 2 ≤ (inner ℂ z (A z)).re := hA z
  have hb (z : E) : (inner ℂ z (B z)).re ≤ e * ‖z‖ ^ 2 := by
    have h := hB z
    simp only [neg_apply, inner_neg_right, Complex.neg_re, neg_mul] at h
    exact neg_le_neg_iff.mp h
  have hBa : B.adjoint = B := hBs.clm_adjoint_eq
  have hex : B.adjoint x = (e : ℂ) • x := by
    rw [hBa]
    simpa only [neg_apply, inner_neg_right, Complex.neg_re, Complex.ofReal_neg, neg_smul,
      neg_inj] using hBx
  have hg : e < u := hsep x y hx hy
  refine ⟨u, e, sylvesterEquivOfQuadraticGap A B ha hb hg, fun X ↦ rfl, hg,
    ⟨⟨⟨y, hy⟩, rfl⟩, ?_⟩, ⟨⟨⟨x, hx⟩, rfl⟩, ?_⟩,
    norm_symm_sylvesterEquivOfQuadraticGap_eq A B ha hb hg hx hy hAy hex⟩
  · rintro _ ⟨⟨z, hz⟩, rfl⟩
    simpa only [hz, one_pow, mul_one] using ha z
  · rintro _ ⟨⟨z, hz⟩, rfl⟩
    simpa only [hz, one_pow, mul_one] using hb z

end ContinuousLinearMap
