/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.ProjectiveValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Attainment on a quotient in finite dimension

Intersect the unit sphere with any linear complement of the null
space. Every allowed value is represented on this compact set,
including when the null space is all of the ambient space.
-/

@[expose] public section

namespace IsProjectiveValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Submodule ℝ E} {u : E → ℝ} {x y : E}
variable [FiniteDimensional ℝ E] {L : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
theorem image_sphere (h : IsProjectiveValue K u) (hc : IsCompl K L) :
    u '' (K : Set E)ᶜ = u '' (Metric.sphere (0 : E) 1 ∩ (L : Set E)) := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, v, hv, rfl⟩ :=
      Submodule.mem_sup.mp (show x ∈ K ⊔ L by rw [hc.sup_eq_top]; trivial)
    have hne : v ≠ 0 := by
      intro he
      apply hx
      rwa [he, add_zero]
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    refine ⟨‖v‖⁻¹ • v, ⟨?_, L.smul_mem _ hv⟩, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ hn
    rw [h.smul _ (inv_ne_zero hn)]
    exact (h.congr _ _ (by rw [add_sub_cancel_right]; exact ha)).symm
  rintro ⟨v, ⟨hs, hv⟩, rfl⟩
  refine ⟨v, fun he ↦ ?_, rfl⟩
  have hz := Submodule.disjoint_def.mp hc.disjoint v he hv
  simp [hz] at hs

theorem isCompact_image (h : IsProjectiveValue K u) : IsCompact (u '' (K : Set E)ᶜ) := by
  obtain ⟨L, hc⟩ := K.exists_isCompl
  let := FiniteDimensional.proper ℝ E
  rw [h.image_sphere hc]
  refine ((isCompact_sphere _ _).inter_right L.isClosed_of_finiteDimensional).image_of_continuousOn
    (h.continuousOn.mono ?_)
  rintro v ⟨hs, hv⟩ he
  have hz := Submodule.disjoint_def.mp hc.disjoint v he hv
  simp [hz] at hs

/-- A known minimizer gives a closed interval with an attained
right endpoint, without assuming a bound in advance. -/
theorem image_eq_Icc (h : IsProjectiveValue K u) {a : ℝ}
    (ha : IsLeast (u '' (K : Set E)ᶜ) a) :
    u '' (K : Set E)ᶜ = Set.Icc a (sSup (u '' (K : Set E)ᶜ)) := by
  have hg := h.isCompact_image.isGreatest_sSup ⟨_, ha.1⟩
  exact Set.Subset.antisymm (fun _ hv ↦ ⟨ha.2 hv, hg.2 hv⟩)
    (h.ordConnected.out ha.1 hg.1)

end IsProjectiveValue
