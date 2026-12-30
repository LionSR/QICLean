/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.CoordinateEmbedding

/-!
# Entanglement-breaking powers under similarity by a local filter

Positive scalar multiples and invertible Kraus changes of coordinates
preserve exactly which powers break entanglement.
-/

@[expose] public section

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

namespace Matrix

variable {d : ℕ} {T L : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- A positive scalar multiple preserves complete copositivity. -/
theorem _root_.IsCompletelyCopositiveMap.smul_nonneg
    (hT : IsCompletelyCopositiveMap T) {r : ℝ} (hr : 0 ≤ r) :
    IsCompletelyCopositiveMap ((r : ℂ) • T) :=
  IsCPMap.smul_nonneg hT hr

/-- A local similarity commutes with arbitrary powers. -/
theorem filtered_pow_apply {C D : Mat} (hcd : C * D = 1) (hdc : D * C = 1)
    {z : ℂ} (h : L = z • (singleKrausMap C).comp (T.comp (singleKrausMap D)))
    (k : ℕ) (X : Mat) :
    (L ^ k) X = z ^ k • singleKrausMap C ((T ^ k) (singleKrausMap D X)) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self, one_smul,
      singleKrausMap_retract hcd]
  | succ k ih =>
    rw [pow_succ', pow_succ' z, pow_succ' T, mul_apply_eq_comp, ih, map_smul,
      h, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      singleKrausMap_retract hdc, mul_apply_eq_comp, smul_smul, mul_comm (z ^ k)]

/-- A similarity and nonzero rescaling can be undone with the inverse filters. -/
theorem filtered_eq_inverse {C D : Mat} (hdc : D * C = 1)
    {z : ℂ} (hz : z ≠ 0)
    (h : L = z • (singleKrausMap C).comp (T.comp (singleKrausMap D))) :
    T = z⁻¹ • (singleKrausMap D).comp (L.comp (singleKrausMap C)) := by
  apply LinearMap.ext
  intro X
  rw [h, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    singleKrausMap_retract hdc, map_smul, singleKrausMap_retract hdc,
    inv_smul_smul₀ hz]

/-- Entanglement breaking of each power passes through the similarity. -/
theorem isEntanglementBreaking_pow_filtered {C D : Mat} (hcd : C * D = 1)
    (hdc : D * C = 1) {r : ℝ} (hr : 0 ≤ r)
    (h : L = (r : ℂ) • (singleKrausMap C).comp (T.comp (singleKrausMap D)))
    {k : ℕ} (he : IsEntanglementBreaking (T ^ k)) :
    IsEntanglementBreaking (L ^ k) := by
  have heq : L ^ k =
      (((r ^ k : ℝ) : ℂ) • singleKrausMap C).comp ((T ^ k).comp (singleKrausMap D)) := by
    apply LinearMap.ext
    intro X
    rw [filtered_pow_apply hcd hdc h, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Complex.ofReal_pow]
  rw [heq]
  exact ((singleKrausMap_isCPMap C).smul_nonneg (pow_nonneg hr k)).isPositiveMap
    |>.comp_isEntanglementBreaking (he.comp_isCPMap (singleKrausMap_isCPMap D))

/-- An invertible filter preserves the entire set of entanglement-breaking times. -/
theorem isEntanglementBreaking_pow_filtered_iff {C D : Mat} (hcd : C * D = 1)
    (hdc : D * C = 1) {r : ℝ} (hr : 0 < r)
    (h : L = (r : ℂ) • (singleKrausMap C).comp (T.comp (singleKrausMap D))) (k : ℕ) :
    IsEntanglementBreaking (L ^ k) ↔ IsEntanglementBreaking (T ^ k) := by
  refine ⟨?_, isEntanglementBreaking_pow_filtered hcd hdc hr.le h⟩
  have hi := filtered_eq_inverse hdc (Complex.ofReal_ne_zero.mpr hr.ne') h
  rw [← Complex.ofReal_inv] at hi
  exact isEntanglementBreaking_pow_filtered hdc hcd (inv_nonneg.mpr hr.le) hi

end Matrix
