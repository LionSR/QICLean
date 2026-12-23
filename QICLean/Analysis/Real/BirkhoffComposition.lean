/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Real.BirkhoffBoundaryDiameter
import QICLean.Analysis.Real.BirkhoffHopfSharpness

/-!
# Projective diameter and Birkhoff contraction under composition

A positive continuous map may send interior points into a proper face.
Boundary contraction and sharpness give submultiplicativity without
requiring either factor to preserve the interior. The diameter of a
composition is bounded by the diameter of either factor, and a finite
first diameter admits a stronger bound using the second factor's coefficient.
-/

@[expose] public section

namespace ProperCone

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {C : ProperCone ℝ E} {K : ProperCone ℝ F} {L : ProperCone ℝ G}
  {T : E →L[ℝ] F} {S : F →L[ℝ] G}

private theorem comp_mem_cone
    (hT : ∀ x ∈ C, T x ∈ K) (hS : ∀ x ∈ K, S x ∈ L) :
    ∀ x ∈ C, (S.comp T) x ∈ L :=
  fun x hx ↦ hS _ (hT x hx)

/-- Every bound on the diameter of the first factor bounds the diameter
of the composition. The composition may vanish identically. -/
theorem projectiveDiameter_comp_le_first
    (hK : (K : ConvexCone ℝ F).Salient) (hL : (L : ConvexCone ℝ G).Salient)
    (hT : ∀ x ∈ C, T x ∈ K) (hS : ∀ x ∈ K, S x ∈ L) :
    C.projectiveDiameter L (S.comp T).toLinearMap ≤ C.projectiveDiameter K T.toLinearMap := by
  by_cases h₀ : (S.comp T).toLinearMap = 0
  · rw [h₀, (projectiveDiameter_zero_and_factor_zero C L).1]
    exact bot_le
  unfold projectiveDiameter
  refine iSup_le fun ⟨x, hx⟩ ↦ iSup_le fun ⟨y, hy⟩ ↦ ?_
  have hne {z : E} (hz : z ∈ interior (C : Set E)) : S (T z) ≠ 0 :=
    map_ne_zero_of_mem_interior hL h₀ (comp_mem_cone hT hS) hz
  exact (projectiveEDist_map_le_of_images_ne_zero hK hL
    (T := S.toLinearMap) hS (hT _ (interior_subset hx)) (hT _ (interior_subset hy))
    (hne hx) (hne hy)).trans (le_iSup_of_le ⟨x, hx⟩ (le_iSup_of_le ⟨y, hy⟩ le_rfl))

/-- The diameter of the second factor bounds the diameter of the
composition even if the first factor's images lie on the boundary. -/
theorem projectiveDiameter_comp_le_second
    (hL : (L : ConvexCone ℝ G).Salient)
    (hT : ∀ x ∈ C, T x ∈ K) (hS : ∀ x ∈ K, S x ∈ L)
    {u : F} (hu : u ∈ interior (K : Set F)) :
    C.projectiveDiameter L (S.comp T).toLinearMap ≤ K.projectiveDiameter L S.toLinearMap := by
  by_cases h₀ : (S.comp T).toLinearMap = 0
  · rw [h₀, (projectiveDiameter_zero_and_factor_zero C L).1]
    exact bot_le
  unfold projectiveDiameter
  refine iSup_le fun ⟨x, hx⟩ ↦ iSup_le fun ⟨y, hy⟩ ↦ ?_
  have hne {z : E} (hz : z ∈ interior (C : Set E)) : S (T z) ≠ 0 :=
    map_ne_zero_of_mem_interior hL h₀ (comp_mem_cone hT hS) hz
  exact projectiveEDist_map_le_diameter_of_cone hL hS hu
    (hT _ (interior_subset hx)) (hT _ (interior_subset hy)) (hne hx) (hne hy)

/-- If the first diameter is finite, it shrinks by the second factor's
Birkhoff coefficient. No interior-preserving hypothesis is required. -/
theorem projectiveDiameter_comp_le_factor_mul
    (hK : (K : ConvexCone ℝ F).Salient) (hL : (L : ConvexCone ℝ G).Salient)
    (hT : ∀ x ∈ C, T x ∈ K) (hS : ∀ x ∈ K, S x ∈ L)
    {u : F} (hu : u ∈ interior (K : Set F))
    (hfin : C.projectiveDiameter K T.toLinearMap ≠ ⊤) :
    C.projectiveDiameter L (S.comp T).toLinearMap ≤
      projectiveContractionFactor (K.projectiveDiameter L S.toLinearMap) *
        C.projectiveDiameter K T.toLinearMap := by
  by_cases h₀ : (S.comp T).toLinearMap = 0
  · rw [h₀, (projectiveDiameter_zero_and_factor_zero C L).1]
    exact bot_le
  unfold projectiveDiameter
  refine iSup_le fun ⟨x, hx⟩ ↦ iSup_le fun ⟨y, hy⟩ ↦ ?_
  have hne {z : E} (hz : z ∈ interior (C : Set E)) : T z ≠ 0 := by
    intro hz₀
    exact map_ne_zero_of_mem_interior hL h₀ (comp_mem_cone hT hS) hz
      (show S (T z) = 0 by rw [hz₀, map_zero])
  have hd : K.projectiveEDist (T x) (T y) ≤ C.projectiveDiameter K T.toLinearMap :=
    le_iSup_of_le ⟨x, hx⟩ (le_iSup_of_le ⟨y, hy⟩ le_rfl)
  refine (projectiveEDist_map_le_diameter_factor_of_cone_finite hK hL hS hu
    (hT _ (interior_subset hx)) (hne hx) (hT _ (interior_subset hy)) (hne hy)
    (ne_top_of_le_ne_top hfin hd)).trans ?_
  exact mul_le_mul_of_nonneg_left hd bot_le

/-- Birkhoff--Hopf contraction coefficients are submultiplicative under
composition, even when intermediate images are singular or the factor
diameters are infinite. See Reeb--Kastoryano--Wolf, after Equation (12). -/
theorem projectiveContractionFactor_comp_le_mul
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    (hL : (L : ConvexCone ℝ G).Salient)
    (hT : ∀ x ∈ C, T x ∈ K) (hS : ∀ x ∈ K, S x ∈ L)
    {u : F} (hu : u ∈ interior (K : Set F)) :
    projectiveContractionFactor (C.projectiveDiameter L (S.comp T).toLinearMap) ≤
      projectiveContractionFactor (K.projectiveDiameter L S.toLinearMap) *
        projectiveContractionFactor (C.projectiveDiameter K T.toLinearMap) := by
  apply (isLeast_projectiveContractionFactor hC hL (comp_mem_cone hT hS)).2
  intro x hx y hy
  by_cases h₀ : (S.comp T).toLinearMap = 0
  · rw [h₀, LinearMap.zero_apply, LinearMap.zero_apply, projectiveEDist_zero_zero]
    exact bot_le
  have hn {z : E} (hz : z ∈ interior (C : Set E)) : T z ≠ 0 := by
    intro hz₀
    exact map_ne_zero_of_mem_interior hL h₀ (comp_mem_cone hT hS) hz
      (show S (T z) = 0 by rw [hz₀, map_zero])
  have hxn : x ≠ 0 := fun h ↦ hn hx (by rw [h, map_zero])
  have hyn : y ≠ 0 := fun h ↦ hn hy (by rw [h, map_zero])
  have hfin : C.projectiveEDist x y ≠ ⊤ :=
    (projectiveEDist_ne_top_iff hxn hyn).2
      ⟨lowerRatio_pos_of_mem_interior hC hx (interior_subset hy) hyn,
        lowerRatio_pos_of_mem_interior hC hy (interior_subset hx) hxn⟩
  have h₁ := projectiveEDist_map_le_diameter_factor hC hK (T := T.toLinearMap) hT hx hy
  have hfin' := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (projectiveContractionFactor_ne_top _) hfin) h₁
  have h₂ := projectiveEDist_map_le_diameter_factor_of_cone_finite hK hL hS hu
    (hT _ (interior_subset hx)) (hn hx) (hT _ (interior_subset hy)) (hn hy) hfin'
  rw [mul_assoc]
  refine h₂.trans ?_
  exact mul_le_mul_of_nonneg_left h₁ bot_le

section Iterates

variable {A : E →L[ℝ] E}

/-- The projective contraction coefficient of every positive power is
bounded by the corresponding power of the one-step coefficient. -/
theorem projectiveContractionFactor_pow_succ_le
    (hC : (C : ConvexCone ℝ E).Salient) (hA : ∀ x ∈ C, A x ∈ C)
    {u : E} (hu : u ∈ interior (C : Set E)) (n : ℕ) :
    projectiveContractionFactor (C.projectiveDiameter C (A ^ (n + 1)).toLinearMap) ≤
      projectiveContractionFactor (C.projectiveDiameter C A.toLinearMap) ^ (n + 1) := by
  have hpow (m : ℕ) : Set.MapsTo (A ^ m) C C := by
    rw [FunLike.coe_pow_eq_iterate]
    exact Set.MapsTo.iterate (fun _ hx => hA _ hx) m
  let κ := projectiveContractionFactor (C.projectiveDiameter C A.toLinearMap)
  change _ ≤ κ ^ (n + 1)
  induction n with
  | zero => simp [κ]
  | succ n ih =>
    rw [show A ^ (n + 1 + 1) = A.comp (A ^ (n + 1)) from pow_succ' A (n + 1)]
    calc
      _ ≤ κ * projectiveContractionFactor (C.projectiveDiameter C (A ^ (n + 1)).toLinearMap) :=
        projectiveContractionFactor_comp_le_mul hC hC hC
          (fun _ hx ↦ hpow (n + 1) hx) hA hu
      _ ≤ κ * κ ^ (n + 1) := mul_le_mul_of_nonneg_left ih bot_le
      _ = κ ^ (n + 1 + 1) := (pow_succ' κ (n + 1)).symm

/-- A positive endomorphism with finite projective diameter loses diameter
geometrically on positive powers, even when some outputs lie on the boundary. -/
theorem projectiveDiameter_pow_succ_le
    (hC : (C : ConvexCone ℝ E).Salient) (hA : ∀ x ∈ C, A x ∈ C)
    {u : E} (hu : u ∈ interior (C : Set E))
    (hfin : C.projectiveDiameter C A.toLinearMap ≠ ⊤) (n : ℕ) :
    C.projectiveDiameter C (A ^ (n + 1)).toLinearMap ≤
      projectiveContractionFactor (C.projectiveDiameter C A.toLinearMap) ^ n *
        C.projectiveDiameter C A.toLinearMap := by
  let δ := C.projectiveDiameter C A.toLinearMap
  have hpow (m : ℕ) : Set.MapsTo (A ^ m) C C := by
    rw [FunLike.coe_pow_eq_iterate]
    exact Set.MapsTo.iterate (fun _ hx => hA _ hx) m
  let κ := projectiveContractionFactor δ
  have hκ : κ ≠ ⊤ := projectiveContractionFactor_ne_top δ
  change _ ≤ κ ^ n * δ
  induction n with
  | zero => simp [δ]
  | succ n ih =>
    have hfin' : C.projectiveDiameter C (A ^ (n + 1)).toLinearMap ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hκ) hfin) ih
    rw [show A ^ (n + 1 + 1) = A.comp (A ^ (n + 1)) from pow_succ' A (n + 1)]
    calc
      _ ≤ κ * C.projectiveDiameter C (A ^ (n + 1)).toLinearMap :=
        projectiveDiameter_comp_le_factor_mul hC hC
          (fun _ hx ↦ hpow (n + 1) hx) hA hu hfin'
      _ ≤ κ * (κ ^ n * δ) := mul_le_mul_of_nonneg_left ih bot_le
      _ = κ ^ (n + 1) * δ := by rw [pow_succ', mul_assoc]

end Iterates

end ProperCone
