/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Resolvent.Confining
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heat evolution in a real Hilbert basis

For a nonnegative, possibly unbounded list of energies we construct a
strongly continuous symmetric contraction semigroup. Its orbits have a
strong derivative at all nonnegative times, from the right at zero,
for every vector in the domain of the energy multiplier.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dominated convergence for coordinates in a Hilbert basis. A single
square summable majorant suffices. -/
theorem tendsto_of_repr_dominated (v : HilbertBasis ι ℝ E)
    {α : Type*} {l : Filter α} {F : α → E} {x y : E}
    (h : ∀ i, Tendsto (fun a ↦ v.repr (F a) i) l (𝓝 (v.repr x i)))
    (hb : ∀ᶠ a in l, ∀ i, ‖v.repr (F a) i‖ ≤ ‖v.repr y i‖) :
    Tendsto F l (𝓝 x) := by
  let f (a : α) (i : ι) := ‖⟪v i, F a - x⟫_ℝ‖ ^ 2
  have H (i : ι) : Tendsto (fun a ↦ f a i) l (𝓝 (0 : ℝ)) := by
    simpa only [f, v.repr_apply_apply, inner_sub_right, sub_self, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((h i).sub (tendsto_const_nhds (x := v.repr x i))).norm.pow 2
  have hsum := ((v.summable_norm_inner_sq y).add (v.summable_norm_inner_sq x)).mul_left 2
  have hd : ∀ᶠ a in l, ∀ i, ‖f a i‖ ≤ 2 * (‖⟪v i, y⟫_ℝ‖ ^ 2 + ‖⟪v i, x⟫_ℝ‖ ^ 2) := by
    filter_upwards [hb] with a ha i
    have hi := ha i
    rw [v.repr_apply_apply, v.repr_apply_apply] at hi
    unfold f
    rw [Real.norm_of_nonneg (sq_nonneg _), inner_sub_right]
    refine (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add_left hi _)) 2).trans ?_
    linarith only [sq_nonneg (‖⟪v i, y⟫_ℝ‖ - ‖⟪v i, x⟫_ℝ‖)]
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ ↦ 0) hsum H hd
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [f, v.tsum_norm_inner_sq, tsum_zero, Real.sqrt_zero,
    Real.sqrt_sq (norm_nonneg _)] using ht.sqrt

/-- The diagonal formula for a heat semigroup. No law at negative times
is imposed. -/
structure IsHeatSemigroup (v : HilbertBasis ι ℝ E) (d : ι → ℝ)
    (S : ℝ → E →L[ℝ] E) : Prop where
  nonneg : ∀ j, 0 ≤ d j
  repr : ∀ t, 0 ≤ t → ∀ x j, v.repr (S t x) j = Real.exp (-d j * t) * v.repr x j

variable {v : HilbertBasis ι ℝ E} {d : ι → ℝ} {S : ℝ → E →L[ℝ] E}

private theorem factor_le_one {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ‖Real.exp (-a * t)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht

/-- Every nonnegative energy list gives a heat semigroup. -/
theorem exists_heatSemigroup (v : HilbertBasis ι ℝ E) (hd : ∀ i, 0 ≤ d i) :
    ∃ S : ℝ → E →L[ℝ] E, v.IsHeatSemigroup d S := by
  choose S _ h using fun t : ℝ ↦
    v.exists_multiplier (d := fun i ↦ Real.exp (-d i * max t 0)) zero_le_one
      (fun i ↦ factor_le_one (hd i) (le_max_right ..))
  exact ⟨S, hd, fun t ht ↦ by simpa only [max_eq_left ht] using h t⟩

namespace IsHeatSemigroup

/-- The time-zero operator is the identity. -/
theorem zero (h : v.IsHeatSemigroup d S) : S 0 = 1 := by
  refine ContinuousLinearMap.ext fun x ↦ v.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [h.repr _ le_rfl, mul_zero, Real.exp_zero, one_mul]
  rfl

/-- The semigroup law at nonnegative times. -/
theorem add (h : v.IsHeatSemigroup d S) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    S (s + t) = S s * S t := by
  refine ContinuousLinearMap.ext fun x ↦ v.repr.injective (lp.ext (funext fun i ↦ ?_))
  change v.repr (S (s + t) x) i = v.repr (S s (S t x)) i
  rw [h.repr _ (add_nonneg hs ht), h.repr _ hs, h.repr _ ht, mul_add, Real.exp_add, mul_assoc]

/-- Symmetry of every heat operator. -/
theorem symmetric (h : v.IsHeatSemigroup d S) (t : ℝ) (ht : 0 ≤ t) :
    (S t).toLinearMap.IsSymmetric :=
  fun x y ↦ v.inner_eq_of_repr_mul (d := fun i ↦ Real.exp (-d i * t))
    (h.repr _ ht x) (h.repr _ ht y)

private theorem repr_le (h : v.IsHeatSemigroup d S) (t : ℝ) (ht : 0 ≤ t) (x : E) (i : ι) :
    ‖v.repr (S t x) i‖ ≤ ‖v.repr x i‖ := by
  rw [h.repr _ ht, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (factor_le_one (h.nonneg i) ht)

/-- Every heat operator is a contraction. -/
theorem norm_le (h : v.IsHeatSemigroup d S) (t : ℝ) (ht : 0 ≤ t) (x : E) :
    ‖S t x‖ ≤ ‖x‖ := by
  simpa using v.norm_le_mul_of_repr (x := S t x) (y := x) zero_le_one
    (fun i ↦ by rw [one_mul]; exact h.repr_le t ht x i)

/-- Strong continuity holds on the closed half-line. -/
theorem continuousOn (h : v.IsHeatSemigroup d S) (x : E) :
    ContinuousOn (fun t ↦ S t x) (Ici 0) := by
  intro t ht
  apply v.tendsto_of_repr_dominated (y := x) _
    (eventually_mem_nhdsWithin.mono fun s hs ↦ h.repr_le _ hs x)
  intro i
  have H : Continuous (fun s : ℝ ↦ Real.exp (-d i * s) * v.repr x i) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
  rw [h.repr t ht]
  exact (H.continuousWithinAt.tendsto).congr'
    (eventually_mem_nhdsWithin.mono fun s hs ↦ (h.repr _ hs x i).symm)

/-- On a basis vector the semigroup multiplies by its heat weight. -/
theorem basis (h : v.IsHeatSemigroup d S) (t : ℝ) (ht : 0 ≤ t) (i : ι) :
    S t (v i) = Real.exp (-d i * t) • v i :=
  v.multiplier_basis (d := fun j ↦ Real.exp (-d j * t)) (h.repr _ ht) i

private theorem coord_deriv (h : v.IsHeatSemigroup d S) {x y : E}
    (hy : ∀ i, v.repr y i = d i * v.repr x i) (i : ι) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ v.repr (S s x) i) (v.repr (-(S t y)) i) (Ici 0) t := by
  have H := ((((hasDerivAt_id' t).const_mul (-d i)).exp).mul_const (v.repr x i))
  have he : v.repr (-(S t y)) i =
      Real.exp (-d i * t) * (-d i * 1) * v.repr x i := by
    rw [map_neg]
    change -(v.repr (S t y) i) = _
    rw [h.repr _ ht, hy]
    ring
  rw [he]
  exact H.hasDerivWithinAt.congr_of_mem (fun s hs ↦ h.repr _ hs x i) ht

/-- On the domain of the energy multiplier the derivative is strong,
including the right derivative at zero. -/
theorem hasDerivWithinAt (h : v.IsHeatSemigroup d S) {x y : E}
    (hy : ∀ i, v.repr y i = d i * v.repr x i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ S s x) (-(S t y)) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have he (i : ι) (s : ℝ) : v.repr (slope (fun a ↦ S a x) t s) i =
      slope (fun a ↦ v.repr (S a x) i) t s := by
    simp only [slope_def_module, v.repr_apply_apply, real_inner_smul_right,
      inner_sub_right, smul_eq_mul]
  apply v.tendsto_of_repr_dominated (y := y)
  · intro i
    simp_rw [he]
    exact hasDerivWithinAt_iff_tendsto_slope.mp (h.coord_deriv hy i t ht)
  · filter_upwards [self_mem_nhdsWithin] with s hs i
    have H := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun a ↦ v.repr (-(S a y)) i) (C := ‖v.repr y i‖) (h.coord_deriv hy i)
      (fun a ha ↦ by
        rw [map_neg]
        change ‖-v.repr (S a y) i‖ ≤ _
        rw [norm_neg]
        exact h.repr_le _ ha y i) ht hs.1
    rw [he, slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs.2))]
    exact H

/-- The right derivative at zero recovers the full generator domain. -/
theorem hasDerivWithinAt_zero_iff (h : v.IsHeatSemigroup d S) (x y : E) :
    HasDerivWithinAt (fun s ↦ S s x) (-y) (Ici 0) 0 ↔
      ∀ i, v.repr y i = d i * v.repr x i := by
  constructor
  · intro hd i
    have H := (innerSL ℝ (v i)).hasFDerivAt.comp_hasDerivWithinAt 0 hd
    have hg : HasDerivWithinAt ((innerSL ℝ (v i)) ∘ (fun s ↦ S s x))
        (-(d i * v.repr x i)) (Ici 0) 0 := by
      have h₀ := ((((hasDerivAt_id' (0 : ℝ)).const_mul (-d i)).exp).mul_const (v.repr x i))
      have h₁ : HasDerivAt (fun t ↦ Real.exp (-d i * t) * v.repr x i)
          (-(d i * v.repr x i)) 0 := by simpa using h₀
      refine h₁.hasDerivWithinAt.congr_of_mem (fun s hs ↦ ?_) (mem_Ici.mpr le_rfl)
      simpa only [Function.comp_apply, innerSL_apply_apply, v.repr_apply_apply] using
        h.repr _ hs x i
    have he := (H.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      (hg.derivWithin (uniqueDiffWithinAt_Ici _))
    simpa only [innerSL_apply_apply, inner_neg_right, neg_inj, v.repr_apply_apply] using he
  · intro hy
    have H := h.hasDerivWithinAt hy (t := 0) le_rfl
    rw [h.zero] at H
    exact H

/-- Each heat orbit converges in norm to its zero-energy component,
which is fixed at every nonnegative time. No gap is required. -/
theorem exists_limit (h : v.IsHeatSemigroup d S) (x : E) :
    ∃ w, Tendsto (fun t ↦ S t x) atTop (𝓝 w) ∧ (∀ t, 0 ≤ t → S t w = w) ∧
      ∀ j, v.repr w j = if d j = 0 then v.repr x j else 0 := by
  let m (j : ι) : ℝ := if d j = 0 then 1 else 0
  have hm (j : ι) : ‖m j‖ ≤ 1 := by unfold m; split <;> simp
  obtain ⟨P, _, hP⟩ := v.exists_multiplier zero_le_one hm
  have he (j : ι) : v.repr (P x) j = if d j = 0 then v.repr x j else 0 := by
    rw [hP]
    simp [m]
  refine ⟨P x, v.tendsto_of_repr_dominated (y := x) ?_ ?_, ?_, he⟩
  · intro j
    rw [he]
    split
    · rename_i hj
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [h.repr _ ht, hj, neg_zero, zero_mul, Real.exp_zero, one_mul]
    · rename_i hj
      have hp := (h.nonneg j).lt_of_ne (Ne.symm hj)
      have ht := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
      have H := ht.mul_const (v.repr x j)
      rw [zero_mul] at H
      exact H.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (h.repr _ ht x j).symm)
  · exact (eventually_ge_atTop 0).mono fun t ht ↦ h.repr_le _ ht x
  · intro t ht
    refine v.repr.injective (lp.ext (funext fun j ↦ ?_))
    rw [h.repr _ ht, he]
    split
    · rename_i hj
      simp [hj]
    · rw [mul_zero]

end IsHeatSemigroup

end HilbertBasis
