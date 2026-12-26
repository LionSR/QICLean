/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The exponential series in a complex Banach algebra

Consequences of `exp x = ∑ x ^ k / k!` in a complete normed `ℂ`-algebra: the bound of the norm of
the exponential by the scalar exponential of the norm, and the value of a continuous linear
functional of `exp x` when its values on the powers of `x` form a geometric sequence. The latter
gives the action of the exponential of an operator on an eigenvector.

## Main results

* `norm_exp_le_real_exp_norm`: `‖exp x‖ ≤ exp ‖x‖`.
* `exp_algebraMap_add`: `exp (c + x) = exp c • exp x` for a scalar `c`.
* `ContinuousLinearMap.map_exp_of_map_pow_eq_smul`: if `L (x ^ k) = c ^ k • v` for all `k`, then
  `L (exp x) = exp c • v`.
* `ContinuousLinearMap.exp_apply_of_apply_eq_smul`: `T v = c • v` implies `exp T v = exp c • v`.
* `ContinuousLinearMap.apply_exp_of_forall_apply_eq_smul`: `L ∘ T = c • L` implies
  `L ∘ exp T = exp c • L`.
* `ContinuousLinearMap.hasSum_exp_apply`: `exp T v = ∑ T ^ n v / n!`.
* `ContinuousLinearMap.exp_apply_mem_of_forall_apply_mem`: closed `T`-invariant subspaces are
  invariant under `exp T`.
* `Matrix.continuous_exp`: the matrix exponential is continuous.
-/

@[expose] public section

open NormedSpace

/-- The norm of an exponential is bounded by the scalar exponential of the norm. -/
theorem norm_exp_le_real_exp_norm {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormOneClass A] (x : A) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  have hr := expSeries_div_hasSum_exp ‖x‖
  rw [← Real.exp_eq_exp_ℝ] at hr
  refine (exp_series_hasSum_exp' (𝕂 := ℂ) x).norm_le_of_bounded hr fun k ↦ ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  gcongr
  exact norm_pow_le _ _

/-- Adding a scalar to `x` multiplies the exponential of `x` by the scalar exponential. -/
theorem exp_algebraMap_add {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (c : ℂ) (x : A) : exp (algebraMap ℂ A c + x) = Complex.exp c • exp x := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [exp_add_of_commute (Algebra.commutes c x), ← algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
    ← Algebra.smul_def]

open scoped Matrix.Norms.L2Operator in
/-- The matrix exponential is continuous. -/
theorem Matrix.continuous_exp {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- If a continuous linear map `L` sends the powers of `x` to `c ^ k • v`, it sends the exponential
of `x` to `exp c • v`. -/
theorem map_exp_of_map_pow_eq_smul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (L : A →L[ℂ] F) {x : A} {c : ℂ} {v : F}
    (h : ∀ k : ℕ, L (x ^ k) = c ^ k • v) : L (exp x) = Complex.exp c • v := by
  have hx := L.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) x)
  simp only [map_smul, h, smul_smul] at hx
  rw [Complex.exp_eq_exp_ℂ]
  exact hx.unique (by simpa only [smul_eq_mul] using
    (exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const v)

/-- If a continuous linear map `L` satisfies `L (T x) = c • L x` for all `x`, then
`L (exp T x) = exp c • L x`. -/
theorem apply_exp_of_forall_apply_eq_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace F] (T : F →L[ℂ] F) (L : F →L[ℂ] G) {c : ℂ} (h : ∀ x, L (T x) = c • L x)
    (x : F) : L (exp T x) = Complex.exp c • L x := by
  refine (L.comp (apply ℂ F x)).map_exp_of_map_pow_eq_smul (x := T) fun k ↦ ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [comp_apply, apply_apply] at ih ⊢
    rw [pow_succ', mul_apply_eq_comp, h, ih, smul_smul, pow_succ']

/-- The exponential series of an operator, evaluated at a vector. -/
theorem hasSum_exp_apply [CompleteSpace F] (T : F →L[ℂ] F) (v : F) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (T ^ n) v) (exp T v) :=
  (apply ℂ F v).hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) T)

/-- A closed subspace invariant under an operator is invariant under its exponential. -/
theorem exp_apply_mem_of_forall_apply_mem [CompleteSpace F] (T : F →L[ℂ] F) {W : Submodule ℂ F}
    (hclosed : IsClosed (W : Set F)) (hW : ∀ y ∈ W, T y ∈ W) {v : F} (hv : v ∈ W) :
    exp T v ∈ W := by
  have hpow (n : ℕ) : (T ^ n) v ∈ W := by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ']
      exact hW _ ih
  exact hclosed.mem_of_tendsto (hasSum_exp_apply T v)
    (Filter.Eventually.of_forall fun s ↦ W.sum_mem fun n _ ↦ W.smul_mem _ (hpow n))

/-- The exponential of an operator acts on an eigenvector by the exponential of the
eigenvalue. -/
theorem exp_apply_of_apply_eq_smul [CompleteSpace F] (T : F →L[ℂ] F) {c : ℂ} {v : F}
    (h : T v = c • v) : exp T v = Complex.exp c • v := by
  refine (apply ℂ F v).map_exp_of_map_pow_eq_smul (x := T) fun k ↦ ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [apply_apply] at ih ⊢
    rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, pow_succ']

end ContinuousLinearMap
