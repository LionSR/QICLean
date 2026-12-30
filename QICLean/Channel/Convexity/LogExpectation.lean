/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.PowerJensen
import QICLean.Channel.Convexity.OperatorMonotoneDual
import QICLean.Analysis.Exponential.CubicRemainder
import QICLean.Analysis.Exponential.ExpConjugation
import QICLean.Analysis.Exponential.TraceExponentialPerturbation
import QICLean.Analysis.TraceInequality.NormalizedTrace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Logarithmic weights under positive unital maps

For a positive unital map `T` and Hermitian `A` put `Y = log T(exp A)`.
Both `T A` and `Y` stay in the original spectral interval. Jensen
controls the sign of the difference, and the error in the linear
Taylor formula for `exp` gives a quantitative upper bound.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace IsPositiveMap

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} {A : Matrix m m ℂ}
    (hT : IsPositiveMap T) (hu : T 1 = 1) (hA : A.IsHermitian)

include hT hu hA

omit hT hA [Fintype m] [Fintype n] in
/-- A unital complex linear map fixes real scalar matrices. -/
theorem map_real_smul_one (r : ℝ) : T (r • 1) = r • 1 := by
  rw [← Complex.coe_smul, map_smul, hu, Complex.coe_smul]

/-- Kadison's inequality on the Hermitian part. The input need not
be positive, and the map need not be completely positive. -/
theorem sq_map_le_map_sq : T A ^ 2 ≤ T (A ^ 2) := by
  have h := (Matrix.isOperatorConvexOn_sq Set.univ).jensen_unital hT hu hA
    (Set.subset_univ _)
  rw [cfc_pow_id (R := ℝ) (T A) 2 (hT.map_isHermitian hA).isSelfAdjoint,
    cfc_pow_id (R := ℝ) A 2 hA.isSelfAdjoint] at h
  exact h

/-- Order contractivity on Hermitian inputs. -/
theorem norm_map_le_of_unital : ‖T A‖ ≤ ‖A‖ := by
  have h₁ := hT.map_le_map (hA.le_smul_one_of_norm_le le_rfl)
  have h₂ := hT.map_le_map (hA.neg_smul_one_le_of_norm_le le_rfl)
  rw [map_real_smul_one hu] at h₁
  rw [map_real_smul_one hu, neg_smul] at h₂
  exact norm_le_of_abs_le (norm_nonneg _) h₁ h₂

omit hT hu hA in
private theorem exp_scalar (r : ℝ) :
    exp (r • (1 : Matrix n n ℂ)) = Real.exp r • (1 : Matrix n n ℂ) := by
  simpa using exp_add_smul_one (0 : Matrix n n ℂ) r

omit [Fintype n] in
/-- Positive unital maps preserve spectral bounds on exponential weights. -/
theorem exp_bounds_of_unital [Finite n] :
    T (exp A) ∈ Set.Icc (Real.exp (-‖A‖) • 1) (Real.exp ‖A‖ • 1) := by
  have h₁ := hA.exp_le_exp_of_commute (isHermitian_one.smul (IsSelfAdjoint.all ‖A‖))
    ((Commute.one_right _).smul_right _) (hA.le_smul_one_of_norm_le le_rfl)
  have h₂ := (isHermitian_one.smul (IsSelfAdjoint.all (-‖A‖))).exp_le_exp_of_commute hA
    ((Commute.one_left _).smul_left _) (hA.neg_smul_one_le_of_norm_le le_rfl)
  rw [exp_scalar] at h₁ h₂
  simpa only [Set.mem_Icc, map_real_smul_one hu] using
    And.intro (hT.map_le_map h₂) (hT.map_le_map h₁)

omit hT hu hA in
private theorem strict_exp (hA : A.IsHermitian) : IsStrictlyPositive (exp A) := by
  rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]
  exact (cfc_isStrictlyPositive_iff Real.exp A Real.continuous_exp.continuousOn
    hA.isSelfAdjoint).mpr fun x _ ↦ Real.exp_pos x

omit hT hu hA in
private theorem strict_scalar (r : ℝ) :
    IsStrictlyPositive (Real.exp r • (1 : Matrix n n ℂ)) :=
  (PosDef.one.smul (Real.exp_pos r)).isStrictlyPositive

private theorem strict_map_exp : IsStrictlyPositive (T (exp A)) := by
  have h := (hT.exp_bounds_of_unital hu hA).1
  exact IsStrictlyPositive.of_le (strict_scalar (n := n) (-‖A‖)) h

/-- The logarithm recovers a Hermitian exponent after a positive
unital map, without any dimension restrictions. -/
theorem exp_log_map_exp : exp (CFC.log (T (exp A))) = T (exp A) :=
  CFC.exp_log _ (hT.strict_map_exp hu hA)

/-- The map `A ↦ log T(exp A)` preserves the operator-norm ball. -/
theorem norm_log_map_exp_le : ‖CFC.log (T (exp A))‖ ≤ ‖A‖ := by
  obtain ⟨h₁, h₂⟩ := hT.exp_bounds_of_unital hu hA
  have h₃ := CFC.log_le_log h₁ (strict_scalar (n := n) (-‖A‖))
  have h₄ := CFC.log_le_log h₂ (hT.strict_map_exp hu hA)
  have he (r : ℝ) : CFC.log (Real.exp r • (1 : Matrix n n ℂ)) = r • (1 : Matrix n n ℂ) := by
    rw [← exp_scalar, CFC.log_exp _ (isHermitian_one.smul (IsSelfAdjoint.all r)).isSelfAdjoint]
  rw [he, neg_smul] at h₃
  rw [he] at h₄
  exact norm_le_of_abs_le (norm_nonneg _) h₄ h₃

/-- The logarithmic correction is positive, with an upper bound
given by the linear remainder under the map. -/
theorem log_map_exp_sub_bounds :
    CFC.log (T (exp A)) - T A ∈ Set.Icc 0 (T (exp A - (1 + A))) := by
  constructor
  · have h := posMap_log_concave_jensen hT hu
      (Matrix.isStrictlyPositive_iff_posDef.mp (strict_exp hA))
    rwa [CFC.log_exp _ hA.isSelfAdjoint, ← sub_nonneg] at h
  · have h : (CFC.log (T (exp A))).IsHermitian := IsSelfAdjoint.log
    have he := h.one_add_le_exp
    rw [hT.exp_log_map_exp hu hA] at he
    rw [map_sub, map_add, hu, sub_add_eq_sub_sub]
    exact sub_le_sub_right (le_sub_iff_add_le'.mpr he) _

end IsPositiveMap
