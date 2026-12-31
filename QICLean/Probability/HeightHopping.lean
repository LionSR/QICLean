/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.HeightKernel
public import QICLean.Spectral.Eigenvalue.HeatEquation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Height hopping and the coordinate heat equation

For each site take a unit shift and its inverse with the same
coefficient. The corresponding bounded operator is symmetric. After
diagonalizing a confining potential minus this operator, the heat
evolution gives the height kernel, with a scalar correction for the
total jump rate and the energy shift.

The convention for the energy is that of
[the compact QED problem, Theorem 2](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md).
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {ι J E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pull a vector back by raising one height in its coordinates. -/
noncomputable def heightTranslation (b : HilbertBasis (ι → ℤ) ℝ E) (i : ι) : E ≃ₗᵢ[ℝ] E :=
  (b.reindex (heightStep (i, true)).toEquiv.symm).repr.trans b.repr.symm

/-- The forward translation reads the coordinate at the raised height. -/
theorem heightTranslation_repr (b : HilbertBasis (ι → ℤ) ℝ E) (i : ι) (x : E) (k : ι → ℤ) :
    b.repr (heightTranslation b i x) k = b.repr x (heightStep (i, true) k) := by
  rw [heightTranslation, LinearIsometryEquiv.trans_apply, b.repr.apply_symm_apply,
    b.repr_reindex_apply]
  rfl

/-- The inverse translation reads the coordinate at the lowered height. -/
theorem heightTranslation_symm_repr (b : HilbertBasis (ι → ℤ) ℝ E) (i : ι) (x : E)
    (k : ι → ℤ) :
    b.repr ((heightTranslation b i).symm x) k = b.repr x (heightStep (i, false) k) := by
  have H := heightTranslation_repr b i ((heightTranslation b i).symm x) (heightStep (i, false) k)
  have he : heightStep (i, true) (heightStep (i, false) k) = k := by
    simp [heightStep, Pi.single_neg, add_assoc]
  rw [LinearIsometryEquiv.apply_symm_apply, he] at H
  exact H.symm

variable [Fintype ι]

/-- Sum of the forward and backward translations, each weighted by the
rate at its site. The Hamiltonian is the potential minus this operator. -/
noncomputable def heightHopping (b : HilbertBasis (ι → ℤ) ℝ E) (r : ι → ℝ) : E →L[ℝ] E :=
  ∑ i, r i • ((heightTranslation b i).toLinearIsometry.toContinuousLinearMap +
    (heightTranslation b i).symm.toLinearIsometry.toContinuousLinearMap)

/-- Hopping in coordinates. -/
theorem heightHopping_repr (b : HilbertBasis (ι → ℤ) ℝ E) (r : ι → ℝ)
    (x : E) (k : ι → ℤ) :
    b.repr (heightHopping b r x) k =
      ∑ j : ι × Bool, r j.1 * b.repr x (heightStep j k) := by
  rw [heightHopping, b.repr_apply_apply, _root_.sum_apply, inner_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  change ⟪b k, r i • (heightTranslation b i x + (heightTranslation b i).symm x)⟫_ℝ = _
  rw [real_inner_smul_right, inner_add_right, mul_add, ← b.repr_apply_apply, ← b.repr_apply_apply]
  exact congrArg₂ (· + ·) (congrArg (r i * ·) (heightTranslation_repr b i x k))
    (congrArg (r i * ·) (heightTranslation_symm_repr b i x k))

/-- The two directions are adjoints, making the hopping symmetric. -/
theorem heightHopping_symmetric (b : HilbertBasis (ι → ℤ) ℝ E) (r : ι → ℝ) :
    (heightHopping b r).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪heightHopping b r x, y⟫_ℝ = ⟪x, heightHopping b r y⟫_ℝ
  rw [heightHopping, _root_.sum_apply, _root_.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let U := heightTranslation b i
  change ⟪r i • (U x + U.symm x), y⟫_ℝ = ⟪x, r i • (U y + U.symm y)⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]
  rw [U.inner_map_eq_flip, U.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, add_comm]

variable {b : HilbertBasis (ι → ℤ) ℝ E} {r : ι → ℝ} {V : (ι → ℤ) → ℝ}
  {v : HilbertBasis J ℝ E} {e : J → ℝ} {a : ℝ} {S : ℝ → E →L[ℝ] E}

/-- The corrected heat semigroup of the height Hamiltonian satisfies
all three kernel conditions. Both signs contribute to the total rate. -/
theorem isHeightKernel_of_spectrum
    (h : b.IsConfiningSpectrum V (heightHopping b r) v e)
    (hS : v.IsHeatSemigroup (fun j ↦ e j - a) S) :
    IsHeightKernel (fun j ↦ r j.1) V (fun t z ↦
      Real.exp (-(a + ∑ j : ι × Bool, r j.1) * t) * ⟪b z.1, S t (b z.2)⟫_ℝ) := by
  let c := a + ∑ j : ι × Bool, r j.1
  constructor
  · intro x y
    rw [hS.zero, mul_zero, Real.exp_zero, one_mul]
    exact orthonormal_iff_ite.mp b.orthonormal _ _
  · intro T _
    refine ⟨Real.exp (|c| * T), fun t ht z ↦ ?_⟩
    have H := (abs_real_inner_le_norm (b z.1) (S t (b z.2))).trans
      (mul_le_mul_of_nonneg_left (hS.norm_le t ht.1 _) (norm_nonneg _))
    rw [b.orthonormal.1, b.orthonormal.1, one_mul] at H
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le H).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul (neg_le_abs c) ht.2 ht.1 (abs_nonneg _)
  · intro t ht x y
    have H := h.coordinate_heat (heightHopping_symmetric b r) hS (b y) x ht
    have H' := (((hasDerivAt_id' t).const_mul (-c)).exp.hasDerivWithinAt).fun_mul H
    convert H' using 1
    rw [← b.repr_apply_apply (heightHopping b r _), heightHopping_repr]
    simp only [JumpEvolution.generator, b.repr_apply_apply, c, mul_one]
    rw [show (∑ j : ι × Bool, r j.1 *
        (Real.exp (-(a + ∑ k : ι × Bool, r k.1) * t) * ⟪b (heightStep j x), S t (b y)⟫_ℝ)) =
        Real.exp (-(a + ∑ k : ι × Bool, r k.1) * t) *
          ∑ j : ι × Bool, r j.1 * ⟪b (heightStep j x), S t (b y)⟫_ℝ from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _]
    ring

end ProbabilityTheory
