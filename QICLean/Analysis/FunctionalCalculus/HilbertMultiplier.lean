/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Multiplication in a Hilbert basis

Bounded diagonal entries give a bounded operator. If only finitely many
entries exceed any positive threshold in modulus, finite sums of
rank-one operators approximate this operator in norm.
-/

@[expose] public section

open scoped InnerProductSpace lp

namespace HilbertBasis

variable {α 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Comparison of norms by a coordinatewise majorant in a Hilbert basis. -/
theorem norm_le_mul_of_repr (b : HilbertBasis α 𝕜 E) {x y : E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖b.repr x i‖ ≤ C * ‖b.repr y i‖) : ‖x‖ ≤ C * ‖y‖ := by
  have H : ‖b.repr x‖ ≤ ‖C • b.repr y‖ := by
    refine lp.norm_mono (by simp) fun i ↦ ?_
    change ‖b.repr x i‖ ≤ ‖C • b.repr y i‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    exact h i
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC, b.repr.norm_map, b.repr.norm_map] at H

/-- A uniformly bounded family of scalars acts diagonally in a Hilbert
basis with the same bound on the operator norm. -/
theorem exists_multiplier (b : HilbertBasis α 𝕜 E) {d : α → 𝕜} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, ‖d i‖ ≤ C) :
    ∃ T : E →L[𝕜] E, ‖T‖ ≤ C ∧ ∀ x i, b.repr (T x) i = d i * b.repr x i := by
  let M (i : α) := ContinuousLinearMap.mul 𝕜 𝕜 (d i)
  have hM (i : α) : ‖M i‖ ≤ C := by
    refine ((ContinuousLinearMap.mul 𝕜 𝕜).le_of_opNorm_le
      (ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜) _).trans ?_
    rw [one_mul]
    exact h i
  let T := b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((lp.mapCLM 2 M hC hM).comp b.repr.toLinearIsometry.toContinuousLinearMap)
  have hT (x : E) (i : α) : b.repr (T x) i = d i * b.repr x i := by
    change b.repr (b.repr.symm (lp.mapCLM 2 M hC hM (b.repr x))) i = _
    rw [b.repr.apply_symm_apply]
    rfl
  refine ⟨T, T.opNorm_le_bound hC fun x ↦ b.norm_le_mul_of_repr hC fun i ↦ ?_, hT⟩
  rw [hT, norm_mul]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

/-- The multiplier acts on a basis vector by the corresponding scalar. -/
theorem multiplier_basis (b : HilbertBasis α 𝕜 E) {d : α → 𝕜} {T : E →L[𝕜] E}
    (h : ∀ x i, b.repr (T x) i = d i * b.repr x i) (j : α) :
    T (b j) = d j • b j := by
  classical
  refine b.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [h, map_smul, b.repr_self]
  change d i * _ = d j * lp.single (E := fun _ ↦ 𝕜) 2 j (1 : 𝕜) i
  by_cases he : i = j <;> simp [lp.single_apply, he]

private theorem compact_sum (b : HilbertBasis α 𝕜 E) (d : α → 𝕜) (s : Finset α) :
    IsCompactOperator (⇑(∑ i ∈ s, (innerSL 𝕜 (b i)).smulRight (d i • b i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have H := (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton 𝕜 (d i • b i))).comp_clm (innerSL 𝕜 (b i))
    exact H.add ih

/-- A diagonal operator is compact if the coefficients tend to zero
outside finite subsets. -/
theorem isCompactOperator_of_multiplier [CompleteSpace E] (b : HilbertBasis α 𝕜 E)
    {d : α → 𝕜} {T : E →L[𝕜] E}
    (h : ∀ x i, b.repr (T x) i = d i * b.repr x i)
    (hd : ∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖d i‖}.Finite) : IsCompactOperator T := by
  classical
  have hc : IsClosed {A : E →L[𝕜] E | IsCompactOperator A} := isClosed_setOfPred_isCompactOperator
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  let s := (hd (ε / 2) (half_pos hε)).toFinset
  let A := ∑ i ∈ s, (innerSL 𝕜 (b i)).smulRight (d i • b i)
  refine ⟨A, b.compact_sum d s, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((T - A).opNorm_le_bound (half_pos hε).le fun x ↦
    b.norm_le_mul_of_repr (half_pos hε).le fun i ↦ ?_) (half_lt_self hε)
  have H : b.repr (A x) i = if i ∈ s then d i * b.repr x i else 0 := by
    simp [A, _root_.sum_apply, b.repr_apply_apply,
      orthonormal_iff_ite.mp b.orthonormal, mul_comm]
  change ‖b.repr (T x - A x) i‖ ≤ _
  rw [map_sub]
  change ‖b.repr (T x) i - b.repr (A x) i‖ ≤ _
  rw [h, H]
  split
  · rw [sub_self, norm_zero]
    exact mul_nonneg (half_pos hε).le (norm_nonneg _)
  · rename_i hi
    have hl : ‖d i‖ < ε / 2 := lt_of_not_ge fun he ↦ hi (by simpa [s] using he)
    rw [sub_zero, norm_mul]
    exact mul_le_mul_of_nonneg_right hl.le (norm_nonneg _)

end HilbertBasis
