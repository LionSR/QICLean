/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous degree-zero observables modulo a subspace

Different values force linear independence modulo the null space.
One affine line already sees every intermediate value even when
the punctured domain itself is disconnected.
-/

@[expose] public section

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Submodule ℝ E} {u : E → ℝ} {x y : E}

/-- A real observable on the projective space of a quotient,
represented on the original space. Only its values away from
the null space are of interest. -/
structure IsProjectiveValue (K : Submodule ℝ E) (u : E → ℝ) : Prop where
  /-- Continuity on the punctured domain. -/
  continuousOn : ContinuousOn u (K : Set E)ᶜ
  /-- Insensitivity to a null direction. -/
  congr : ∀ x y : E, x - y ∈ K → u x = u y
  /-- Insensitivity to all nonzero real rescalings. -/
  smul : ∀ r : ℝ, r ≠ 0 → ∀ x : E, u (r • x) = u x

namespace IsProjectiveValue

/-- A full affine line avoiding the singular set. -/
theorem line (h : IsProjectiveValue K u) (hx : x ∉ K) (hy : y ∉ K)
    (hd : u x ≠ u y) (t : ℝ) : (1 - t) • x + t • y ∉ K := by
  by_cases ht : t = 0
  · simpa [ht] using hx
  by_cases hs : 1 - t = 0
  · simpa [(sub_eq_zero.mp hs).symm] using hy
  intro he
  have hu := h.congr ((1 - t) • x) ((-t) • y) (by rw [neg_smul, sub_neg_eq_add]; exact he)
  rw [h.smul _ hs, h.smul _ (neg_ne_zero.mpr ht)] at hu
  exact hd hu

/-- Continuous interpolation can use the original two representatives. -/
theorem interpolate (h : IsProjectiveValue K u) (hx : x ∉ K) (hy : y ∉ K) {v : ℝ}
    (hv : v ∈ Set.Icc (u x) (u y)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∉ K ∧
      u ((1 - t) • x + t • y) = v := by
  by_cases hd : u x = u y
  · have he := hv.1.antisymm (hv.2.trans_eq hd.symm)
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hx, by simpa using he⟩
  let l (t : ℝ) := (1 - t) • x + t • y
  have hc : Continuous l :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hh : Continuous (u ∘ l) := h.continuousOn.comp_continuous hc (h.line hx hy hd)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hh.continuousOn (show v ∈ Set.Icc ((u ∘ l) 0) ((u ∘ l) 1) by simpa [l] using hv)
  exact ⟨t, ht, h.line hx hy hd t, he⟩

theorem ordConnected (h : IsProjectiveValue K u) :
    Set.OrdConnected (u '' (K : Set E)ᶜ) := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ v hv
  obtain ⟨t, _, ht, he⟩ := h.interpolate hx hy hv
  exact ⟨_, ht, he⟩

end IsProjectiveValue

/-- The submodule killed by a real seminorm. -/
def Seminorm.nullSpace (p : Seminorm ℝ E) : Submodule ℝ E where
  carrier := {x | p x = 0}
  zero_mem' := map_zero p
  add_mem' {x y} hx hy := le_antisymm
    ((map_add_le_add p x y).trans_eq ((congrArg₂ (· + ·) hx hy).trans (zero_add _)))
    (apply_nonneg _ _)
  smul_mem' r x hx := (map_smul_eq_mul p r x).trans (by rw [show p x = 0 from hx, mul_zero])

theorem Seminorm.mem_nullSpace_iff (p : Seminorm ℝ E) (x : E) :
    x ∈ p.nullSpace ↔ p x = 0 := Iff.rfl

theorem Seminorm.notMem_nullSpace_iff (p : Seminorm ℝ E) (x : E) :
    x ∉ p.nullSpace ↔ 0 < p x :=
  ⟨fun h ↦ (apply_nonneg p x).lt_of_ne (Ne.symm h), fun h ↦ h.ne'⟩

end
