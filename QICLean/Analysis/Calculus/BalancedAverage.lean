/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.ClusteringRate
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Gaussian averaging with a capped growth bound

Use the smaller of the propagation and uniform bounds *before* integration.
A global exponential majorant touches both at the balancing time when the gap
is small. When it is large the propagation estimate alone suffices. There is
no time truncation or inverse-gap prefactor.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace GaussianFilter

variable {η v L q D : ℝ}

private theorem balanced_majorant (hη : 0 < η)
    (heq : q = 2 * clusteringPower η v * L) (t : ℝ) :
    min 1 (exp (-L + v * |t|)) ≤ exp (-L + (v - min v η) * (q / η) + min v η * |t|) := by
  rcases le_total v η with h | h
  · simp [min_eq_left h]
  rw [min_eq_right h]
  rcases le_total |t| (q / η) with ht | ht
  · refine (min_le_right _ _).trans (exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h)]
  refine (min_le_left _ _).trans (one_le_exp ?_)
  have hv' := hη.trans_le h
  have hL : v * (q / η) = L := by
    rw [heq, clusteringPower_of_le hη h]
    field_simp
  linarith [mul_le_mul_of_nonneg_left ht hη.le]

/-- **Balanced Gaussian localization**. A norm bounded by `D` at all times and by
`D exp(-L+v|t|)` propagates with a loss of just the clustering power in `L`. -/
theorem norm_integral_le_balanced {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hη : 0 < η) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (heq : q = 2 * clusteringPower η v * L) (f : ℝ → E)
    (hglob : ∀ t, ‖f t‖ ≤ D) (hgrowth : ∀ t, ‖f t‖ ≤ D * exp (-L + v * |t|)) :
    ‖∫ t, f t ∂gaussianReal 0 (q / η ^ 2).toNNReal‖ ≤ 2 * D * exp (-q / 2) := by
  let h := (q / η ^ 2).toNNReal
  let u := min v η
  let z := -L + (v - u) * (q / η)
  have hb : z + (h : ℝ) * u ^ 2 / 2 = -q / 2 := by
    unfold h z u
    rw [Real.coe_toNNReal _ (by positivity), heq, add_assoc]
    exact balanced_exponents hη v L
  have hbnd (t : ℝ) : ‖f t‖ ≤ D * exp z * exp (u * |t|) := by
    rw [mul_assoc, ← exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (balanced_majorant hη heq t) hD)
    rw [mul_min_of_nonneg _ _ hD, mul_one]
    exact le_min (hglob t) (hgrowth t)
  have hm := integral_exp_abs_le h u
  have hint : Integrable (fun t : ℝ ↦ exp (u * |t|)) (gaussianReal 0 h) :=
    integrable_exp_mul_abs (X := id) (integrable_exp_mul_gaussianReal u)
      (integrable_exp_mul_gaussianReal (-u))
  refine (norm_integral_le_of_norm_le (hint.const_mul (D * exp z))
    (Filter.Eventually.of_forall hbnd)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ D * exp z)).trans_eq ?_
  rw [← hb, exp_add z]
  ring

end GaussianFilter
