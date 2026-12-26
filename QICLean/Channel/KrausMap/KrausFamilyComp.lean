/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausFamily

/-!
# Composition of finite Kraus families

The composition of two finite Kraus families, first `K` and then `L`, is the family of the
products `Lᵢ Kⱼ`, indexed by pairs. Its map is the composition of the two maps, and it is
trace-preserving, respectively trace-nonincreasing, when both factors are. This file also
characterizes trace preservation by the map and records that the map of a family is positive.

## Main definitions

* `KrausFamily.comp L K` — first `K`, then `L`.

## Main results

* `KrausFamily.isTP_iff_forall_trace_map` — a family is trace-preserving exactly when its map
  preserves the trace of every matrix (Wolf, §2.1).
* `KrausFamily.map_posSemidef` — the map of a family sends positive semidefinite matrices to
  positive semidefinite matrices.
* `KrausFamily.map_comp` — the map of a composition is the composition of the maps.
* `KrausFamily.IsTP.comp`, `KrausFamily.IsTraceNonincreasing.comp` — composition preserves
  trace preservation and trace nonincrease.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace KrausFamily

variable {α β γ : Type}

/-- A Kraus family is trace-preserving exactly when its map preserves the trace of every
matrix (Wolf, *Quantum Channels & Operations*, §2.1). -/
theorem isTP_iff_forall_trace_map [Fintype α] [Fintype β] [DecidableEq α]
    {K : KrausFamily α β} : K.IsTP ↔ ∀ ρ : Matrix α α ℂ, (K.map ρ).trace = ρ.trace := by
  refine ⟨fun h ρ ↦ trace_map h ρ, fun h ↦ ?_⟩
  rw [isTP_iff_effect_eq_one]
  refine Matrix.ext_iff_trace_mul_left.mpr fun ρ ↦ ?_
  rw [Matrix.mul_one, ← h ρ, trace_map_eq_trace_effect_mul, trace_mul_comm]

/-- The map of a Kraus family sends positive semidefinite matrices to positive semidefinite
matrices (Wolf, *Quantum Channels & Operations*, Thm. 2.1). -/
theorem map_posSemidef [Fintype α] [Finite β] (K : KrausFamily α β) {ρ : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) : (K.map ρ).PosSemidef := by
  rw [map_apply]
  exact posSemidef_sum _ fun i _ ↦ hρ.mul_mul_conjTranspose_same (K.op i)

/-- The composition of two Kraus families, first `K`, then `L`: the products `Lᵢ Kⱼ` of their
operators, indexed by pairs. -/
def comp [Fintype β] (L : KrausFamily β γ) (K : KrausFamily α β) : KrausFamily α γ :=
  ⟨L.Index × K.Index, fun p ↦ L.op p.1 * K.op p.2⟩

@[simp]
theorem comp_op [Fintype β] (L : KrausFamily β γ) (K : KrausFamily α β)
    (p : (L.comp K).Index) : (L.comp K).op p = L.op p.1 * K.op p.2 :=
  rfl

/-- The map of a composition of Kraus families is the composition of their maps. -/
theorem map_comp [Fintype α] [Fintype β] (L : KrausFamily β γ) (K : KrausFamily α β)
    (ρ : Matrix α α ℂ) : (L.comp K).map ρ = L.map (K.map ρ) := by
  change ∑ p : L.Index × K.Index, (L.op p.1 * K.op p.2) * ρ * (L.op p.1 * K.op p.2)ᴴ =
    ∑ i, L.op i * (∑ j, K.op j * ρ * (K.op j)ᴴ) * (L.op i)ᴴ
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- The effect of a composition is `∑ⱼ Kⱼᴴ E_L Kⱼ`, where `E_L` is the effect of `L`. -/
theorem effect_comp [Fintype β] [Fintype γ] (L : KrausFamily β γ)
    (K : KrausFamily α β) : (L.comp K).effect = ∑ j, (K.op j)ᴴ * L.effect * K.op j := by
  change ∑ p : L.Index × K.Index, (L.op p.1 * K.op p.2)ᴴ * (L.op p.1 * K.op p.2) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [effect, Matrix.mul_sum, Matrix.sum_mul]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- The composition of two trace-preserving Kraus families is trace-preserving. -/
theorem IsTP.comp [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    {L : KrausFamily β γ} {K : KrausFamily α β} (hL : L.IsTP) (hK : K.IsTP) :
    (L.comp K).IsTP := by
  rw [isTP_iff_effect_eq_one, effect_comp, isTP_iff_effect_eq_one.mp hL]
  simpa only [Matrix.mul_one, effect] using isTP_iff_effect_eq_one.mp hK

/-- The composition of two trace-nonincreasing Kraus families is trace-nonincreasing: its effect
is `∑ⱼ Kⱼᴴ E_L Kⱼ`, at most `∑ⱼ Kⱼᴴ Kⱼ`, at most `1`. -/
theorem IsTraceNonincreasing.comp [Finite α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] {L : KrausFamily β γ} {K : KrausFamily α β}
    (hL : L.IsTraceNonincreasing) (hK : K.IsTraceNonincreasing) :
    (L.comp K).IsTraceNonincreasing := by
  have hsub : (1 : Matrix α α ℂ) - (L.comp K).effect =
      (1 - K.effect) + ∑ j, (K.op j)ᴴ * (1 - L.effect) * K.op j := by
    rw [effect_comp]
    simp only [effect, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib]
    abel
  rw [IsTraceNonincreasing, Matrix.le_iff, hsub]
  exact (Matrix.le_iff.mp hK).add (posSemidef_sum _ fun j _ ↦
    (Matrix.le_iff.mp hL).conjTranspose_mul_mul_same (K.op j))

end KrausFamily
