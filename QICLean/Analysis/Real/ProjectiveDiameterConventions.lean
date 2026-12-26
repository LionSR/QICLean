/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import QICLean.Analysis.Real.BirkhoffBoundaryDiameter
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry

/-!
# Comparing projective diameter conventions

Reeb–Kastoryano–Wolf, Definition 3 and Equation (11), take the supremum
over all nonzero cone inputs. The interior-input convention omits
boundary kernels, which can make the two values differ.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace ProperCone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {C : ProperCone ℝ E} {K : ProperCone ℝ F}

/-- The projective diameter over all nonzero cone inputs in Reeb–Kastoryano–Wolf,
Definition 3 and Equation (11). The inputs may lie on the boundary. -/
noncomputable def projectiveDiameterNonzeroInputs (C : ProperCone ℝ E) (K : ProperCone ℝ F)
    (T : E →ₗ[ℝ] F) : ℝ≥0∞ :=
  ⨆ x : {x // x ∈ C ∧ x ≠ 0}, ⨆ y : {y // y ∈ C ∧ y ≠ 0},
    K.projectiveEDist (T x) (T y)

/-- Every pair of nonzero cone inputs contributes an image distance to the diameter. -/
theorem projectiveEDist_map_le_diameter_nonzero_inputs {T : E →ₗ[ℝ] F}
    {x y : E} (hx : x ∈ C) (hx₀ : x ≠ 0) (hy : y ∈ C) (hy₀ : y ≠ 0) :
    K.projectiveEDist (T x) (T y) ≤ C.projectiveDiameterNonzeroInputs K T := by
  let a : {x // x ∈ C ∧ x ≠ 0} := ⟨x, hx, hx₀⟩
  let b : {x // x ∈ C ∧ x ≠ 0} := ⟨y, hy, hy₀⟩
  refine (le_iSup (fun b : {x // x ∈ C ∧ x ≠ 0} ↦ K.projectiveEDist (T a) (T b)) b).trans ?_
  exact le_iSup (fun a : {x // x ∈ C ∧ x ≠ 0} ↦
    ⨆ b : {x // x ∈ C ∧ x ≠ 0}, K.projectiveEDist (T a) (T b)) a

/-- The nonzero-input diameter is at least the interior diameter
for a nonzero positive map into a salient cone. -/
theorem projectiveDiameter_le_nonzeroInputs
    (hs : (K : ConvexCone ℝ F).Salient) {T : E →ₗ[ℝ] F} (hT₀ : T ≠ 0)
    (hT : ∀ x ∈ C, T x ∈ K) :
    C.projectiveDiameter K T ≤ C.projectiveDiameterNonzeroInputs K T := by
  refine iSup_le fun ⟨x, hx⟩ ↦ iSup_le fun ⟨y, hy⟩ ↦ ?_
  have hx₀ : x ≠ 0 := fun h ↦ map_ne_zero_of_mem_interior hs hT₀ hT hx (by simp [h])
  have hy₀ : y ≠ 0 := fun h ↦ map_ne_zero_of_mem_interior hs hT₀ hT hy (by simp [h])
  exact projectiveEDist_map_le_diameter_nonzero_inputs (interior_subset hx) hx₀
    (interior_subset hy) hy₀

/-- If no nonzero cone point is sent to zero, passing from interior inputs
to all nonzero cone inputs does not change the diameter. -/
theorem projectiveDiameter_eq_nonzeroInputs_of_ne_zero
    (hs : (K : ConvexCone ℝ F).Salient) {T : E →L[ℝ] F} (hT₀ : T.toLinearMap ≠ 0)
    (hT : ∀ x ∈ C, T x ∈ K) {u : E} (hu : u ∈ interior (C : Set E))
    (hker : ∀ x ∈ C, x ≠ 0 → T x ≠ 0) :
    C.projectiveDiameter K T.toLinearMap =
      C.projectiveDiameterNonzeroInputs K T.toLinearMap := by
  refine le_antisymm (projectiveDiameter_le_nonzeroInputs hs hT₀ hT) ?_
  refine iSup_le fun ⟨x, hx, hx₀⟩ ↦ iSup_le fun ⟨y, hy, hy₀⟩ ↦ ?_
  exact projectiveEDist_map_le_diameter_of_cone hs hT hu hx hy
    (hker x hx hx₀) (hker y hy hy₀)

/-- For a nonzero positive map, finite diameter over all nonzero cone inputs
is precisely finite interior diameter with no vanished nonzero cone input. -/
theorem projectiveDiameterNonzeroInputs_ne_top_iff
    (hs : (K : ConvexCone ℝ F).Salient) {T : E →L[ℝ] F} (hT₀ : T.toLinearMap ≠ 0)
    (hT : ∀ x ∈ C, T x ∈ K) {u : E} (hu : u ∈ interior (C : Set E)) :
    C.projectiveDiameterNonzeroInputs K T.toLinearMap ≠ ⊤ ↔
      C.projectiveDiameter K T.toLinearMap ≠ ⊤ ∧ ∀ x ∈ C, x ≠ 0 → T x ≠ 0 := by
  constructor
  · intro hd
    refine ⟨ne_top_of_le_ne_top hd (projectiveDiameter_le_nonzeroInputs hs hT₀ hT), ?_⟩
    intro x hx hx₀ hTx
    have hTu : T u ≠ 0 := map_ne_zero_of_mem_interior hs hT₀ hT hu
    have hu₀ : u ≠ 0 := fun h ↦ hTu (by simp [h])
    have hle := projectiveEDist_map_le_diameter_nonzero_inputs (K := K) (T := T.toLinearMap)
      hx hx₀ (interior_subset hu) hu₀
    change K.projectiveEDist (T x) (T u) ≤ _ at hle
    rw [hTx, projectiveEDist_zero_left _ hTu] at hle
    exact hd (top_unique hle)
  · rintro ⟨hd, hk⟩
    rw [← projectiveDiameter_eq_nonzeroInputs_of_ne_zero hs hT₀ hT hu hk]
    exact hd

/-- **Monotonicity in the cones** (arXiv:1102.5170, Section 4). The projective diameter does not
increase when the input cone is restricted to a subcone and the output cone is enlarged. -/
theorem projectiveDiameterNonzeroInputs_le_of_le {C' : ProperCone ℝ E} {K' : ProperCone ℝ F}
    (hs : (K : ConvexCone ℝ F).Salient) (hC : C' ≤ C) (hK : K' ≤ K) {T : E →ₗ[ℝ] F}
    (hT : ∀ x ∈ C', T x ∈ K') :
    C'.projectiveDiameterNonzeroInputs K T ≤ C.projectiveDiameterNonzeroInputs K T ∧
      C'.projectiveDiameterNonzeroInputs K T ≤ C'.projectiveDiameterNonzeroInputs K' T :=
  ⟨iSup_le fun ⟨_, hx, hx₀⟩ ↦ iSup_le fun ⟨_, hy, hy₀⟩ ↦
      projectiveEDist_map_le_diameter_nonzero_inputs (hC hx) hx₀ (hC hy) hy₀,
    iSup_le fun ⟨_, hx, hx₀⟩ ↦ iSup_le fun ⟨_, hy, hy₀⟩ ↦
      (projectiveEDist_le_of_le hs hK (hT _ hx) (hT _ hy)).trans
        (projectiveEDist_map_le_diameter_nonzero_inputs hx hx₀ hy hy₀)⟩

end ProperCone
