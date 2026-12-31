/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.HeatSemigroup
public import QICLean.Spectral.Eigenvalue.Confining
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The heat equation for a confining Hamiltonian

The graph of the generator of the shifted heat evolution is exactly
the graph specified in the original coordinates. Testing against one
original basis vector gives the corresponding scalar equation for an
arbitrary initial vector, even at time zero.

For [the compact QED problem, Theorem 2](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md)
the shift is the lowest energy and hopping is the sum of the signed
height translations.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace HilbertBasis

variable {α ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : HilbertBasis α ℝ E} {V : α → ℝ} {B : E →L[ℝ] E}
  {v : HilbertBasis ι ℝ E} {e : ι → ℝ} {a : ℝ} {S : ℝ → E →L[ℝ] E}

namespace IsConfiningSpectrum

/-- After subtracting a lower bound `a` from the energy, the negative
of the strong generator is multiplication by `V - a` minus `B` on
the full coordinate domain. -/
theorem generator_iff (h : b.IsConfiningSpectrum V B v e)
    (hS : v.IsHeatSemigroup (fun j ↦ e j - a) S) (x y : E) :
    HasDerivWithinAt (fun t ↦ S t x) (-y) (Ici 0) 0 ↔
      ∀ i, b.repr y i + b.repr (B x) i = (V i - a) * b.repr x i := by
  have H (i : α) : b.repr (y + a • x) i + b.repr (B x) i = V i * b.repr x i ↔
      b.repr y i + b.repr (B x) i = (V i - a) * b.repr x i := by
    simp only [b.repr_apply_apply, inner_add_right, real_inner_smul_right]
    constructor <;> intro h <;> linarith
  rw [hS.hasDerivWithinAt_zero_iff, ← forall_congr' H, h.graph]
  apply forall_congr'
  intro j
  simp only [v.repr_apply_apply, inner_add_right, real_inner_smul_right]
  constructor <;> intro h <;> linarith

/-- Every solution starting from a Hilbert space vector satisfies the
coordinate heat equation, with a right derivative at zero. The initial
vector need not belong to the domain. -/
theorem coordinate_heat (h : b.IsConfiningSpectrum V B v e)
    (hB : B.toLinearMap.IsSymmetric) (hS : v.IsHeatSemigroup (fun j ↦ e j - a) S)
    (x : E) (i : α) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ⟪b i, S s x⟫_ℝ)
      (⟪b i, B (S t x)⟫_ℝ - (V i - a) * ⟪b i, S t x⟫_ℝ) (Ici 0) t := by
  let z := V i • b i - B (b i) - a • b i
  have hz (j : ι) : v.repr z j = (e j - a) * v.repr (b i) j := by
    have H := h.coordinate i j
    simp only [z, v.repr_apply_apply, inner_sub_right, real_inner_smul_right] at H ⊢
    linarith
  have H := (innerSL ℝ x).hasFDerivAt.comp_hasDerivWithinAt t (hS.hasDerivWithinAt hz ht)
  have he : innerSL ℝ x (-(S t z)) =
      ⟪b i, B (S t x)⟫_ℝ - (V i - a) * ⟪b i, S t x⟫_ℝ := by
    rw [innerSL_apply_apply, inner_neg_right, ← (hS.symmetric _ ht).apply_clm,
      real_inner_comm z]
    unfold z
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hB.apply_clm]
    ring
  rw [he] at H
  refine H.congr_of_mem (fun s hs ↦ ?_) ht
  rw [Function.comp_apply, innerSL_apply_apply, ← (hS.symmetric s hs).apply_clm,
    real_inner_comm x]

end IsConfiningSpectrum

namespace IsHeatSemigroup

/-- The norm bound away from one basis vector is exactly a lower
bound on all the other diagonal entries of the energy. -/
theorem norm_le_iff {d : ι → ℝ} (h : v.IsHeatSemigroup d S) (i : ι) (m : ℝ) :
    (∀ t, 0 ≤ t → ∀ y, ⟪v i, y⟫_ℝ = 0 → ‖S t y‖ ≤ Real.exp (-m * t) * ‖y‖) ↔
      ∀ j, j ≠ i → m ≤ d j := by
  constructor
  · intro hn j hj
    have H := hn 1 zero_le_one (v j) (v.orthonormal.2 hj.symm)
    rwa [h.basis _ zero_le_one, norm_smul, v.orthonormal.1, mul_one, mul_one, mul_one, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff] at H
  · intro hd t ht y hy
    refine v.norm_le_mul_of_repr (Real.exp_pos _).le fun j ↦ ?_
    rw [h.repr _ ht, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hj : j = i
    · simp [hj, v.repr_apply_apply, hy]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hd _ hj)) ht)) (norm_nonneg _)

end IsHeatSemigroup

end HilbertBasis
