/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QICLean.Analysis.Real.ProjectiveDiameterConventions
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Transport of Hilbert distance and projective diameter

Injective linear maps that preserve and reflect cone order preserve both order
ratios, so they preserve Hilbert distance including its infinite and zero
cases. Intertwining maps have equal diameters when the input identification
also carries interiors to interiors. The output map need not be surjective.
This applies to both the interior
convention and the nonzero-input convention of Reeb–Kastoryano–Wolf,
arXiv:1102.5170, Equations (6), (8) and (11).
-/

@[expose] public section

open Set

namespace ProperCone

variable {E E' F F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- A linear map that preserves and reflects cone membership preserves the admissible lower
scales and hence their supremum. -/
theorem lowerRatio_of_mem_iff {C : ProperCone ℝ E} {C' : ProperCone ℝ E'}
    (e : E →ₗ[ℝ] E') (he : ∀ x, e x ∈ C' ↔ x ∈ C) (x y : E) :
    C'.lowerRatio (e x) (e y) = C.lowerRatio x y := by
  unfold lowerRatio
  congr 1
  ext t
  change (0 ≤ t ∧ e x - t • e y ∈ C') ↔ (0 ≤ t ∧ x - t • y ∈ C)
  rw [← map_smul, ← map_sub, he]

/-- Injective cone-order embeddings preserve the extended projective distance, even at zero
and at pairs on the boundary that are at infinite distance. -/
theorem projectiveEDist_of_injective_mem_iff {C : ProperCone ℝ E} {C' : ProperCone ℝ E'}
    (e : E →ₗ[ℝ] E') (hi : Function.Injective e)
    (he : ∀ x, e x ∈ C' ↔ x ∈ C) (x y : E) :
    C'.projectiveEDist (e x) (e y) = C.projectiveEDist x y := by
  classical
  have hz (a : E) : e a = 0 ↔ a = 0 :=
    ⟨fun h => hi (h.trans e.map_zero.symm), fun h => h ▸ e.map_zero⟩
  simp only [projectiveEDist, finiteProjectiveDistance, ne_eq, hz, lowerRatio_of_mem_iff e he]

/-- A continuous linear identification that preserves and reflects membership
in the cones preserves and reflects membership in their interiors. -/
theorem mem_interior_continuousLinearEquiv_iff
    {C : ProperCone ℝ E} {C' : ProperCone ℝ E'}
    (e : E ≃L[ℝ] E') (he : ∀ x, e x ∈ C' ↔ x ∈ C) (x : E) :
    e x ∈ interior (C' : Set E') ↔ x ∈ interior (C : Set E) := by
  have hpre : e.toHomeomorph ⁻¹' (C' : Set E') = (C : Set E) := Set.ext he
  change x ∈ e.toHomeomorph ⁻¹' interior (C' : Set E') ↔ _
  rw [e.toHomeomorph.preimage_interior, hpre]

private theorem iSup_pair_equiv {ι κ : Type*} (e : ι ≃ κ)
    (v : ι → ι → ENNReal) (w : κ → κ → ENNReal)
    (h : ∀ x y, w (e x) (e y) = v x y) :
    (⨆ x, ⨆ y, w x y) = ⨆ x, ⨆ y, v x y :=
  (e.iSup_congr (fun x => (e.iSup_congr (h x)).symm)).symm

/-- The projective diameter over interior inputs is unchanged by conjugating
the domain and codomain through cone identifications. The codomain
map need not be surjective or continuous because only order ratios are used. -/
theorem projectiveDiameter_eq_of_intertwines
    {C : ProperCone ℝ E} {C' : ProperCone ℝ E'}
    {K : ProperCone ℝ F} {K' : ProperCone ℝ F'}
    (e : E ≃L[ℝ] E') (f : F →ₗ[ℝ] F') (hfi : Function.Injective f)
    (he : ∀ x, e x ∈ C' ↔ x ∈ C) (hf : ∀ y, f y ∈ K' ↔ y ∈ K)
    {T : E →ₗ[ℝ] F} {T' : E' →ₗ[ℝ] F'} (hT : ∀ x, T' (e x) = f (T x)) :
    C'.projectiveDiameter K' T' = C.projectiveDiameter K T := by
  let g : {x // x ∈ interior (C : Set E)} ≃ {x // x ∈ interior (C' : Set E')} :=
    e.toLinearEquiv.toEquiv.subtypeEquiv (fun x =>
      (mem_interior_continuousLinearEquiv_iff e he x).symm)
  unfold projectiveDiameter
  apply iSup_pair_equiv g
  intro x y
  change K'.projectiveEDist (T' (e x)) (T' (e y)) = K.projectiveEDist (T x) (T y)
  rw [hT, hT, projectiveEDist_of_injective_mem_iff f hfi hf]

/-- The diameter over all nonzero inputs is invariant under an invertible domain
identification and an injective codomain embedding, without a topological premise. -/
theorem projectiveDiameterNonzeroInputs_eq_of_intertwines
    {C : ProperCone ℝ E} {C' : ProperCone ℝ E'}
    {K : ProperCone ℝ F} {K' : ProperCone ℝ F'}
    (e : E ≃ₗ[ℝ] E') (f : F →ₗ[ℝ] F') (hfi : Function.Injective f)
    (he : ∀ x, e x ∈ C' ↔ x ∈ C) (hf : ∀ y, f y ∈ K' ↔ y ∈ K)
    {T : E →ₗ[ℝ] F} {T' : E' →ₗ[ℝ] F'} (hT : ∀ x, T' (e x) = f (T x)) :
    C'.projectiveDiameterNonzeroInputs K' T' = C.projectiveDiameterNonzeroInputs K T := by
  let g : {x // x ∈ C ∧ x ≠ 0} ≃ {x // x ∈ C' ∧ x ≠ 0} :=
    e.toEquiv.subtypeEquiv (fun x => by
      change (x ∈ C ∧ x ≠ 0) ↔ e x ∈ C' ∧ e x ≠ 0
      rw [he, map_ne_zero_iff e e.injective])
  unfold projectiveDiameterNonzeroInputs
  apply iSup_pair_equiv g
  intro x y
  change K'.projectiveEDist (T' (e x)) (T' (e y)) = K.projectiveEDist (T x) (T y)
  rw [hT, hT, projectiveEDist_of_injective_mem_iff f hfi hf]

/-- Postcomposition by a cone-order embedding preserves interior projective
diameter without changing the inputs or requiring an interior output. -/
theorem projectiveDiameter_comp_eq_of_injective_mem_iff
    {C : ProperCone ℝ E} {K : ProperCone ℝ F} {K' : ProperCone ℝ F'}
    (T : E →ₗ[ℝ] F) (f : F →ₗ[ℝ] F') (hfi : Function.Injective f)
    (hf : ∀ y, f y ∈ K' ↔ y ∈ K) :
    C.projectiveDiameter K' (f.comp T) = C.projectiveDiameter K T := by
  simp only [projectiveDiameter, LinearMap.comp_apply,
    projectiveEDist_of_injective_mem_iff f hfi hf]

/-- Postcomposition by a cone-order embedding preserves the diameter over
all nonzero cone inputs, also when some outputs vanish. -/
theorem projectiveDiameterNonzeroInputs_comp_eq_of_injective_mem_iff
    {C : ProperCone ℝ E} {K : ProperCone ℝ F} {K' : ProperCone ℝ F'}
    (T : E →ₗ[ℝ] F) (f : F →ₗ[ℝ] F') (hfi : Function.Injective f)
    (hf : ∀ y, f y ∈ K' ↔ y ∈ K) :
    C.projectiveDiameterNonzeroInputs K' (f.comp T) = C.projectiveDiameterNonzeroInputs K T := by
  simp only [projectiveDiameterNonzeroInputs, LinearMap.comp_apply,
    projectiveEDist_of_injective_mem_iff f hfi hf]

end ProperCone
