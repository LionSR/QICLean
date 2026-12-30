/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import QICLean.Analysis.Calculus.RectangleSimplePoles
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.LinearCombination

/-!
# Half of the Cauchy integral at the midpoint of an edge

Subtract the value at zero on the upper rectangle and use the extended divided
difference to pass through the origin. Reflecting the other three edges gives
half the residue. The result holds for functions with values in any complex
Banach space and will be applied in the operator norm.
-/

@[expose] public section

open Set intervalIntegral Real
open scoped Interval

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {a b : ℝ} {f : ℂ → E}

/-- Boundary integral over the right, top and left edges, from `a` to `-a`. -/
noncomputable def upperEdges (a b : ℝ) (f : ℂ → E) : E :=
  -(∫ x : ℝ in -a..a, f (x + b * I)) +
    I • (∫ y : ℝ in 0..b, f (a + y * I)) - I • (∫ y : ℝ in 0..b, f (-↑a + y * I))

private theorem vertical_inv (ha : a ≠ 0) (b : ℝ) :
    (∫ y : ℝ in -b..b, ((a : ℂ) + y * I)⁻¹) =
      (∫ y : ℝ in 0..b, ((a : ℂ) + y * I)⁻¹) -
      (∫ y : ℝ in 0..b, (-(a : ℂ) + y * I)⁻¹) := by
  let g (y : ℝ) := ((a : ℂ) + y * I)⁻¹
  have hc : Continuous g := by
    refine Continuous.inv₀ (by fun_prop) fun y he ↦ ha ?_
    simpa using congrArg re he
  have he : (∫ y in -b..0, g y) = -(∫ y : ℝ in 0..b, (-(a : ℂ) + y * I)⁻¹) := by
    have h := integral_comp_neg (a := 0) (b := b) g
    rw [neg_zero] at h
    rw [← h, ← integral_neg]
    exact integral_congr fun y _ ↦ by simp [g, ← inv_neg, add_comm]
  change (∫ y in -b..b, g y) = _
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (-b) 0)
    (hc.intervalIntegrable 0 b), he, sub_eq_add_neg, add_comm]

/-- The outer three edges enclose exactly half the residue at the origin. -/
theorem upperEdges_inv (ha : 0 < a) (hb : 0 < b) :
    upperEdges a b (fun z ↦ z⁻¹) = π * I := by
  have h := integral_boundary_rect_inv_sub (z := ⟨-a, -b⟩) (w := ⟨a, b⟩) (p := 0)
    ⟨neg_lt_zero.mpr ha, ha⟩ ⟨neg_lt_zero.mpr hb, hb⟩
  have ht : (∫ x : ℝ in -a..a, ((x : ℂ) + ↑(-b) * I)⁻¹) =
      -(∫ x : ℝ in -a..a, ((x : ℂ) + b * I)⁻¹) := by
    have hx := integral_comp_neg (a := -a) (b := a) fun x : ℝ ↦ ((x : ℂ) + ↑(-b) * I)⁻¹
    rw [neg_neg] at hx
    rw [← hx, ← integral_neg]
    exact integral_congr fun x _ ↦ by simp [← inv_neg, add_comm]
  simp only [rectBoundaryIntegral, sub_zero] at h
  rw [ht, vertical_inv ha.ne', vertical_inv (neg_ne_zero.mpr ha.ne')] at h
  simp only [upperEdges, smul_eq_mul, ofReal_neg, neg_neg] at h ⊢
  linear_combination h / 2

private theorem edge_dslope {g : ℝ → ℂ} {c d : ℝ}
    (hg : Continuous g) (hne : ∀ x, g x ≠ 0) (hf : ∀ x ∈ [[c, d]], ContinuousAt f (g x)) :
    (∫ x in c..d, dslope f 0 (g x)) =
      (∫ x in c..d, (g x)⁻¹ • f (g x)) - (∫ x in c..d, (g x)⁻¹) • f 0 := by
  have hgi := hg.inv₀ hne
  have hfg : ContinuousOn (fun x ↦ f (g x)) [[c, d]] :=
    fun x hx ↦ ((hf x hx).comp hg.continuousAt).continuousWithinAt
  rw [← intervalIntegral.integral_smul_const,
    ← intervalIntegral.integral_sub (f := fun x ↦ (g x)⁻¹ • f (g x))
      (g := fun x ↦ (g x)⁻¹ • f 0) (hgi.continuousOn.smul hfg).intervalIntegrable
    ((hgi.smul (continuous_const (y := f 0))).intervalIntegrable c d)]
  exact integral_congr fun x _ ↦ by
    rw [dslope_of_ne _ (hne x), slope_def_module, sub_zero, smul_sub]

private theorem upperEdges_dslope (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ z : ℂ, |z.re| ≤ a → DifferentiableAt ℂ f z) :
    upperEdges a b (dslope f 0) =
      upperEdges a b (fun z ↦ z⁻¹ • f z) - ((π : ℂ) * I) • f 0 := by
  have ht : ∀ x : ℝ, (x : ℂ) + b * I ≠ 0 := fun x h ↦ hb.ne' (by simpa using congrArg im h)
  have hr : ∀ y : ℝ, (a : ℂ) + y * I ≠ 0 := fun y h ↦ ha.ne' (by simpa using congrArg re h)
  have hl : ∀ y : ℝ, -(a : ℂ) + y * I ≠ 0 :=
    fun y h ↦ ha.ne' (by simpa using congrArg re h)
  rw [← upperEdges_inv ha hb]
  unfold upperEdges
  rw [edge_dslope (by fun_prop) ht, edge_dslope (by fun_prop) hr, edge_dslope (by fun_prop) hl]
  · simp only [sub_smul, add_smul, neg_smul, mul_smul, smul_sub, smul_eq_mul]
    abel
  · intro y _
    apply (hf _ _).continuousAt
    simp [abs_of_pos ha]
  · intro y _
    apply (hf _ _).continuousAt
    simp [abs_of_pos ha]
  intro x hx
  apply (hf _ _).continuousAt
  simpa [abs_le, neg_le_self ha.le] using (uIcc_of_le (neg_le_self ha.le) ▸ hx :
    x ∈ Icc (-a) a)

/-- **Cauchy formula at an edge midpoint** expressed using the continuous divided
difference on the real axis. No singular integral is taken. -/
theorem cauchy_upperEdges (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ z : ℂ, |z.re| ≤ a → DifferentiableAt ℂ f z) :
    ((π : ℂ) * I) • f 0 = (∫ x : ℝ in -a..a, dslope f 0 x) +
      upperEdges a b (fun z ↦ z⁻¹ • f z) := by
  have hc : ContinuousOn (dslope f 0) (Icc (-a) a ×ℂ Icc 0 b) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    rcases eq_or_ne z 0 with rfl | h
    · exact continuousAt_dslope_same.mpr (hf _ (abs_le.mpr hz.1))
    exact (continuousAt_dslope_of_ne h).mpr (hf _ (abs_le.mpr hz.1)).continuousAt
  have hd : DifferentiableOn ℂ (dslope f 0) (Ioo (-a) a ×ℂ Ioo 0 b) := by
    intro z hz
    have h : z ≠ 0 := fun he ↦ hz.2.1.ne' (congrArg im he)
    exact ((differentiableAt_dslope_of_ne h).mpr
      (hf _ (abs_le.mpr ⟨hz.1.1.le, hz.1.2.le⟩))).differentiableWithinAt
  have he : (∫ x : ℝ in -a..a, dslope f 0 x) + upperEdges a b (dslope f 0) = 0 := by
    have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      (dslope f 0) ⟨-a, 0⟩ ⟨a, b⟩
      (by simpa only [uIcc_of_le (neg_le_self ha.le), uIcc_of_le hb.le] using hc)
      (by
        simpa only [min_eq_left (neg_le_self ha.le), max_eq_right (neg_le_self ha.le),
          min_eq_left hb.le, max_eq_right hb.le] using hd)
    simpa only [upperEdges, ofReal_zero, zero_mul, add_zero, ofReal_neg, sub_eq_add_neg,
      add_assoc] using h
  rw [upperEdges_dslope ha hb hf, ← add_sub_assoc] at he
  exact (sub_eq_zero.mp he).symm

end Complex
