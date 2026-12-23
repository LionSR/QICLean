/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Order.ConeDualRatios
import QICLean.Analysis.Real.BirkhoffBoundaryDiameter

/-!
# Projective diameter and adjoints on self-dual cones

A finite bound on the projective diameter is equivalent to an inner-product
cross inequality. Its symmetry gives the same extended diameter for two
adjoint positive maps between self-dual cones.
-/

@[expose] public section

open scoped ENNReal

namespace ProperCone

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- On a self-dual cone, a projective distance bound between nonzero
vectors is equivalent to the cross inequality tested by cone vectors. -/
theorem projectiveEDist_le_log_iff_inner_cross {K : ProperCone ℝ F}
    (hK : (K : ConvexCone ℝ F).Salient) (hself : innerDual (K : Set F) = K)
    {x y : F} (hx : x ∈ K) (hx₀ : x ≠ 0) (hy : y ∈ K) (hy₀ : y ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) :
    K.projectiveEDist x y ≤ ENNReal.ofReal (Real.log R) ↔
      ∀ a ∈ K, ∀ b ∈ K,
        inner ℝ a x * inner ℝ b y ≤ R * (inner ℝ a y * inner ℝ b x) := by
  have hp := zero_lt_one.trans_le hR
  rw [projectiveEDist_le_ofReal_iff_one_le_mul_lowerRatios hK hx hx₀ hy hy₀
    (Real.log_nonneg hR), Real.exp_log hp,
    one_le_mul_lowerRatios_iff_dual_cross hK hx hx₀ hy hy₀ hp]
  constructor
  · intro h a ha b hb
    have ha' : a ∈ innerDual (K : Set F) := by rwa [hself]
    have hb' : b ∈ innerDual (K : Set F) := by rwa [hself]
    simpa only [innerSL_apply_apply] using
      h (innerSL ℝ a) (innerSL ℝ b)
        (fun z hz => by simpa only [innerSL_apply_apply, real_inner_comm] using
          mem_innerDual.mp ha' hz)
        (fun z hz => by simpa only [innerSL_apply_apply, real_inner_comm] using
          mem_innerDual.mp hb' hz)
  · intro h f g hf hg
    let a := (InnerProductSpace.toDual ℝ F).symm f
    let b := (InnerProductSpace.toDual ℝ F).symm g
    have ha : a ∈ K := by
      rw [← hself]
      exact mem_innerDual.mpr fun {z} hz => by
        rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
        exact hf z hz
    have hb : b ∈ K := by
      rw [← hself]
      exact mem_innerDual.mpr fun {z} hz => by
        rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
        exact hg z hz
    simpa only [a, b, InnerProductSpace.toDual_symm_apply] using h a ha b hb

/-- A projective diameter bound can be tested by all cone inputs and all
cone probes when the output cone is self-dual. This includes boundary
inputs that map to zero: both cross products then vanish. -/
theorem projectiveDiameter_le_log_iff_inner_cross
    {C : ProperCone ℝ E} {K : ProperCone ℝ F}
    (hK : (K : ConvexCone ℝ F).Salient) (hself : innerDual (K : Set F) = K)
    (T : E →L[ℝ] F) (hT : ∀ x ∈ C, T x ∈ K)
    {u : E} (hu : u ∈ interior (C : Set E)) {R : ℝ} (hR : 1 ≤ R) :
    C.projectiveDiameter K T.toLinearMap ≤ ENNReal.ofReal (Real.log R) ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ a ∈ K, ∀ b ∈ K,
        inner ℝ a (T x) * inner ℝ b (T y) ≤ R * (inner ℝ a (T y) * inner ℝ b (T x)) := by
  constructor
  · intro hd x hx y hy a ha b hb
    by_cases hx₀ : T x = 0
    · simp [hx₀]
    by_cases hy₀ : T y = 0
    · simp [hy₀]
    exact (projectiveEDist_le_log_iff_inner_cross hK hself (hT x hx) hx₀ (hT y hy) hy₀ hR).1
      ((projectiveEDist_map_le_diameter_of_cone hK hT hu hx hy hx₀ hy₀).trans hd) a ha b hb
  · intro h
    by_cases hT₀ : T.toLinearMap = 0
    · rw [hT₀, (projectiveDiameter_zero_and_factor_zero C K).1]
      exact bot_le
    unfold projectiveDiameter
    refine iSup_le fun ⟨x, hx⟩ => iSup_le fun ⟨y, hy⟩ => ?_
    have hxc := interior_subset hx
    have hyc := interior_subset hy
    exact (projectiveEDist_le_log_iff_inner_cross hK hself (hT x hxc)
      (map_ne_zero_of_mem_interior hK hT₀ hT hx) (hT y hyc)
      (map_ne_zero_of_mem_interior hK hT₀ hT hy) hR).2 (h x hxc y hyc)

/-- Mutually adjoint positive maps between self-dual cones with nonempty
interiors have equal extended projective diameters. In the finite case
both diameters obey the same logarithmic cross bounds. -/
theorem projectiveDiameter_eq_of_inner_adjoint [CompleteSpace E]
    {C : ProperCone ℝ E} {K : ProperCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    (hCself : innerDual (C : Set E) = C) (hKself : innerDual (K : Set F) = K)
    (T : E →L[ℝ] F) (S : F →L[ℝ] E)
    (hT : ∀ x ∈ C, T x ∈ K)
    (hadj : ∀ x a, inner ℝ a (T x) = inner ℝ x (S a))
    {u : E} (hu : u ∈ interior (C : Set E)) {v : F} (hv : v ∈ interior (K : Set F)) :
    C.projectiveDiameter K T.toLinearMap = K.projectiveDiameter C S.toLinearMap := by
  have hS (a : F) (ha : a ∈ K) : S a ∈ C := by
    rw [← hCself]
    refine mem_innerDual.mpr fun {x} hx => ?_
    have ha' : a ∈ innerDual (K : Set F) := by rwa [hKself]
    rw [← hadj, real_inner_comm]
    exact mem_innerDual.mp ha' (hT x hx)
  have hcut (R : ℝ) (hR : 1 ≤ R) :
      C.projectiveDiameter K T.toLinearMap ≤ ENNReal.ofReal (Real.log R) ↔
        K.projectiveDiameter C S.toLinearMap ≤ ENNReal.ofReal (Real.log R) := by
    rw [projectiveDiameter_le_log_iff_inner_cross hK hKself T hT hu hR,
      projectiveDiameter_le_log_iff_inner_cross hC hCself S hS hv hR]
    constructor
    · intro h a ha b hb x hx y hy
      simpa only [hadj, mul_comm (inner ℝ y (S a))] using h x hx y hy a ha b hb
    · intro h x hx y hy a ha b hb
      simpa only [hadj, mul_comm (inner ℝ x (S b))] using
        h a ha b hb x hx y hy
  have hcompare {d e : ℝ≥0∞}
      (h : ∀ R : ℝ, 1 ≤ R → e ≤ ENNReal.ofReal (Real.log R) → d ≤ ENNReal.ofReal (Real.log R)) :
      d ≤ e := by
    by_cases he : e = ⊤
    · rw [he]; exact le_top
    have hR : 1 ≤ Real.exp e.toReal := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr ENNReal.toReal_nonneg
    have heq : ENNReal.ofReal (Real.log (Real.exp e.toReal)) = e := by
      rw [Real.log_exp, ENNReal.ofReal_toReal he]
    rw [← heq]
    exact h _ hR heq.ge
  exact le_antisymm (hcompare fun R hR => (hcut R hR).2) (hcompare fun R hR => (hcut R hR).1)

end ProperCone
