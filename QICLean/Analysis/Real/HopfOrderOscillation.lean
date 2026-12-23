/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Order.ConeDualRatios
import QICLean.Analysis.Real.BirkhoffBoundaryDiameter
import QICLean.Analysis.Real.BirkhoffContractionScalar
import QICLean.Analysis.Real.BirkhoffOrderTransport

/-!
# Hopf oscillation from signed order intervals

The Birkhoff endpoint formulas contract the width of an order interval
relative to the image of the reference vector, without requiring that
the reference is fixed. The endpoints may be signed. Finite diameter
bounds the distance between the two nonzero residual images even when
the reference image lies on the boundary.

This oscillation contraction is the real-variable step toward the spectral
bound on projective diameter in Wolf, *Quantum Channels & Operations*,
Eq. (8.91) (`Notes/WolfNoteTexSource/ch08_distance_measures.tex`,
lines 1026–1037). For the scope of Eq. (8.91) at boundary fixed points
and infinite diameter, see `docs/paper-gaps/wolf_ch8_projective_spectral_bound.tex`.
-/

@[expose] public section

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ProperCone ℝ E}

variable {F : Type*}
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {K : ProperCone ℝ F}

/-- An interval around any reference is contracted relative to its image. -/
theorem exists_order_interval_map_width_le_diameter_factor_of_image_reference
    (hK : (K : ConvexCone ℝ F).Salient) {T : E →L[ℝ] F} (hT : ∀ z ∈ C, T z ∈ K)
    {u c a : E} (hu : u ∈ interior (C : Set E))
    {m M : ℝ} (hmM : m ≤ M) (hlo : a - m • c ∈ C) (hhi : M • c - a ∈ C) :
    ∃ l r : ℝ, l ≤ r ∧ T a - l • T c ∈ K ∧ r • T c - T a ∈ K ∧
      r - l ≤ (projectiveContractionFactor (C.projectiveDiameter K T.toLinearMap)).toReal *
        (M - m) := by
  let δ := C.projectiveDiameter K T.toLinearMap
  let k := (projectiveContractionFactor δ).toReal
  change ∃ l r : ℝ, l ≤ r ∧ T a - l • T c ∈ K ∧ r • T c - T a ∈ K ∧ r - l ≤ k * (M - m)
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hw : 0 ≤ k * (M - m) := mul_nonneg hk (sub_nonneg.mpr hmM)
  let x := a - m • c
  let y := M • c - a
  have hTx : T x = T a - m • T c := by simp only [x, map_sub, map_smul]
  have hTy : T y = M • T c - T a := by simp only [y, map_sub, map_smul]
  by_cases hδ : δ = ⊤
  · have hk1 : k = 1 := by simp [k, projectiveContractionFactor, hδ]
    refine ⟨m, M, hmM, hTx ▸ hT x hlo, hTy ▸ hT y hhi, ?_⟩
    simp [hk1]
  by_cases hx₀ : T x = 0
  · have heq : T a = m • T c := sub_eq_zero.mp (hTx ▸ hx₀)
    refine ⟨m, m, le_rfl, ?_, ?_, ?_⟩
    · rw [heq, sub_self]; exact K.zero_mem
    · rw [heq, sub_self]; exact K.zero_mem
    · rwa [sub_self]
  by_cases hy₀ : T y = 0
  · have heq : T a = M • T c := (sub_eq_zero.mp (hTy ▸ hy₀)).symm
    refine ⟨M, M, le_rfl, ?_, ?_, ?_⟩
    · rw [heq, sub_self]; exact K.zero_mem
    · rw [heq, sub_self]; exact K.zero_mem
    · rwa [sub_self]
  have hTxC := hT x hlo
  have hTyC := hT y hhi
  have hd : K.projectiveEDist (T x) (T y) ≤ δ :=
    projectiveEDist_map_le_diameter_of_cone hK hT hu hlo hhi hx₀ hy₀
  obtain ⟨hα, hn⟩ := (projectiveEDist_ne_top_iff hx₀ hy₀).1 (ne_top_of_le_ne_top hδ hd)
  let α := K.lowerRatio (T x) (T y)
  let β := (K.lowerRatio (T y) (T x))⁻¹
  have hβ : 0 < β := inv_pos.mpr hn
  have hαβ : α ≤ β := by
    rw [show β = 1 / K.lowerRatio (T y) (T x) by simp [β]]
    exact (le_div_iff₀ hn).2 (lowerRatio_mul_le_one_of_salient hK hTxC hTyC hx₀ hy₀)
  have hl := (lowerRatio_mem_of_salient hK hTxC hTyC hy₀).2
  have hr := (inv_lowerRatio_isLeast_upperScale_of_salient hK hTxC hTyC hx₀ hn).1.2
  change T x - α • T y ∈ K at hl
  change β • T y - T x ∈ K at hr
  rw [hTx, hTy] at hl hr
  have hlog : Real.log (β / α) ≤ δ.toReal := by
    rw [projectiveEDist_eq_ofReal hx₀ hy₀ hα hn] at hd
    have hh := (ENNReal.ofReal_le_iff_le_toReal hδ).1 hd
    change Real.log ((K.lowerRatio (T y) (T x))⁻¹ / α) ≤ δ.toReal
    rwa [div_eq_mul_inv, ← mul_inv_rev, Real.log_inv]
  have hk' : k = Real.tanh (δ.toReal / 4) := by
    rw [show k = (ENNReal.ofReal (Real.tanh (δ.toReal / 4))).toReal by
      simp only [k, projectiveContractionFactor, ite_eq_right hδ]]
    exact ENNReal.toReal_ofReal (by
      simpa only [zero_div, Real.tanh_zero] using
        Real.birkhoff_tanh_quarter_mono (a := 0) ENNReal.toReal_nonneg)
  obtain ⟨hgap₀, hgap⟩ := Real.birkhoff_logistic_derivative_bounds hα hαβ (x := 1) zero_le_one
  simp only [mul_one] at hgap₀ hgap
  rw [Real.birkhoff_sqrt_ratio_eq_tanh hα hβ] at hgap
  have hgap' := hgap.trans (Real.birkhoff_tanh_quarter_mono hlog)
  let l := (M * α + m) / (1 + α)
  let r := (M * β + m) / (1 + β)
  have heq : r - l = (M - m) * (β / (1 + β) - α / (1 + α)) := by
    have hα' : 1 + α ≠ 0 := by positivity
    have hβ' : 1 + β ≠ 0 := by positivity
    dsimp only [l, r]
    field_simp
    ring
  obtain ⟨hL, hR⟩ := K.birkhoff_endpoints_mem_of_residual_order
    (x := T a) (y := T c) (m := m) (M := M) hα.le hβ.le hl hr
  refine ⟨l, r, sub_nonneg.mp (heq ▸ mul_nonneg (sub_nonneg.mpr hmM) hgap₀),
    hL, hR, ?_⟩
  rw [heq, hk', mul_comm (M - m)]
  exact mul_le_mul_of_nonneg_right hgap' (sub_nonneg.mpr hmM)

/-- For any signed order interval relative to a fixed vector, the image
admits an interval whose width is at most the Birkhoff coefficient times
the original width. The fixed vector need not be interior. -/
theorem exists_order_interval_map_width_le_diameter_factor
    (hC : (C : ConvexCone ℝ E).Salient) {T : E →L[ℝ] E}
    (hT : ∀ z ∈ C, T z ∈ C)
    {u c a : E} (hu : u ∈ interior (C : Set E)) (hc : T c = c)
    {m M : ℝ} (hmM : m ≤ M) (hlo : a - m • c ∈ C) (hhi : M • c - a ∈ C) :
    ∃ l r : ℝ, l ≤ r ∧ T a - l • c ∈ C ∧ r • c - T a ∈ C ∧
      r - l ≤ (projectiveContractionFactor (C.projectiveDiameter C T.toLinearMap)).toReal *
        (M - m) := by
  simpa only [hc] using
    (exists_order_interval_map_width_le_diameter_factor_of_image_reference hC hT hu hmM hlo hhi)

/-- Greatest signed lower order scale relative to a reference cone vector
when the order interval is finite. -/
noncomputable def orderIntervalLowerScale (C : ProperCone ℝ E) (c a : E) : ℝ :=
  sSup {m : ℝ | a - m • c ∈ C}

/-- Least signed upper order scale relative to a reference cone vector
when the order interval is finite. -/
noncomputable def orderIntervalUpperScale (C : ProperCone ℝ E) (c a : E) : ℝ :=
  sInf {M : ℝ | M • c - a ∈ C}

/-- Width of the optimal signed order interval around a vector in the
principal order ideal of the reference vector. -/
noncomputable def orderOscillation (C : ProperCone ℝ E) (c a : E) : ℝ :=
  C.orderIntervalUpperScale c a - C.orderIntervalLowerScale c a

/-- In a closed salient cone, finite signed order bounds have attained
optimal endpoints. A positive dual functional on the reference vector
bounds both sets and orders the optimal endpoints. -/
theorem orderInterval_scales_extremal
    (hC : (C : ConvexCone ℝ E).Salient) {c a : E} (hc : c ∈ C) (hc₀ : c ≠ 0)
    {m M : ℝ} (hm : a - m • c ∈ C) (hM : M • c - a ∈ C) :
    IsGreatest {t : ℝ | a - t • c ∈ C} (C.orderIntervalLowerScale c a) ∧
      IsLeast {t : ℝ | t • c - a ∈ C} (C.orderIntervalUpperScale c a) ∧
      C.orderIntervalLowerScale c a ≤ C.orderIntervalUpperScale c a := by
  obtain ⟨f, hf, hfc⟩ := exists_positive_functional_of_salient hC hc hc₀
  let L : Set ℝ := {t | a - t • c ∈ C}
  let U : Set ℝ := {t | t • c - a ∈ C}
  have hL : ∀ t ∈ L, t ≤ f a / f c := by
    intro t ht
    have h := hf _ ht
    rw [map_sub, map_smul, smul_eq_mul, sub_nonneg] at h
    exact (le_div_iff₀ hfc).2 h
  have hU : ∀ t ∈ U, f a / f c ≤ t := by
    intro t ht
    have h := hf _ ht
    rw [map_sub, map_smul, smul_eq_mul, sub_nonneg] at h
    exact (div_le_iff₀ hfc).2 h
  have hLc : IsClosed L :=
    C.isClosed.preimage (continuous_const.sub (continuous_id.smul continuous_const))
  have hUc : IsClosed U :=
    C.isClosed.preimage ((continuous_id.smul continuous_const).sub continuous_const)
  have hLb : BddAbove L := ⟨_, hL⟩
  have hUb : BddBelow U := ⟨_, hU⟩
  have hmax := hLc.csSup_mem ⟨m, hm⟩ hLb
  have hmin := hUc.csInf_mem ⟨M, hM⟩ hUb
  exact ⟨⟨hmax, fun _ h => le_csSup hLb h⟩, ⟨hmin, fun _ h => csInf_le hUb h⟩,
    (hL _ hmax).trans (hU _ hmin)⟩

/-- A finite signed order interval has zero oscillation exactly for a
multiple of the reference vector. -/
theorem orderOscillation_eq_zero_iff
    (hC : (C : ConvexCone ℝ E).Salient) {c a : E} (hc : c ∈ C) (hc₀ : c ≠ 0)
    {m M : ℝ} (hm : a - m • c ∈ C) (hM : M • c - a ∈ C) :
    C.orderOscillation c a = 0 ↔ ∃ s : ℝ, a = s • c := by
  obtain ⟨hlo, hhi, _⟩ := orderInterval_scales_extremal hC hc hc₀ hm hM
  constructor
  · intro h
    have hEq := sub_eq_zero.mp h
    have hneg : -(a - C.orderIntervalLowerScale c a • c) ∈ C := by
      rw [neg_sub, ← hEq]
      exact hhi.1
    have hz : a - C.orderIntervalLowerScale c a • c = 0 := by
      by_contra hn
      exact hC _ hlo.1 hn hneg
    exact ⟨_, sub_eq_zero.mp hz⟩
  · rintro ⟨s, rfl⟩
    have hslo : s ≤ C.orderIntervalLowerScale c (s • c) := hlo.2 (by
      change s • c - s • c ∈ C
      rw [sub_self]; exact C.zero_mem)
    have hshi : C.orderIntervalUpperScale c (s • c) ≤ s := hhi.2 (by
      change s • c - s • c ∈ C
      rw [sub_self]; exact C.zero_mem)
    exact sub_eq_zero.mpr (le_antisymm (hshi.trans hslo)
      (orderInterval_scales_extremal hC hc hc₀ hm hM).2.2)

/-- The Birkhoff coefficient bounds the contraction of the optimal order
interval width on the principal ideal of a nonzero fixed vector. -/
theorem orderOscillation_map_le_diameter_factor
    (hC : (C : ConvexCone ℝ E).Salient) {T : E →L[ℝ] E}
    (hT : ∀ z ∈ C, T z ∈ C) {u c a : E} (hu : u ∈ interior (C : Set E))
    (hc : c ∈ C) (hc₀ : c ≠ 0) (hTc : T c = c)
    {m M : ℝ} (hm : a - m • c ∈ C) (hM : M • c - a ∈ C) :
    C.orderOscillation c (T a) ≤
      (projectiveContractionFactor (C.projectiveDiameter C T.toLinearMap)).toReal *
        C.orderOscillation c a := by
  obtain ⟨hlo, hhi, hle⟩ := orderInterval_scales_extremal hC hc hc₀ hm hM
  obtain ⟨l, r, _, hl, hr, hw⟩ :=
    exists_order_interval_map_width_le_diameter_factor hC hT hu hTc hle hlo.1 hhi.1
  obtain ⟨hlo', hhi', _⟩ := orderInterval_scales_extremal hC hc hc₀ hl hr
  exact (sub_le_sub (hhi'.2 hr) (hlo'.2 hl)).trans hw

end ProperCone
