/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.HopfProjectiveSpectrum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Real.BirkhoffContractionScalar
import QICLean.Analysis.Real.BirkhoffHopfSharpness
import QICLean.Analysis.Real.BirkhoffOrderTransport
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import QICLean.Analysis.Real.BirkhoffProjectiveSegment

/-!
# Sharp contraction of order oscillation

For a continuous positive linear map, the Birkhoff–Hopf factor is
optimal when the interior reference vector may vary. A positive summand
of the optimal mixture realizes the sharp lower bound for each output
pair without an infinitesimal limit.
-/

@[expose] public section

open scoped ENNReal

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ProperCone ℝ E}

/-- The order oscillation of a nonzero cone vector relative to a nonzero
reference is the reciprocal reverse lower scale minus the forward lower
scale, when the reverse lower scale is positive. -/
theorem orderOscillation_eq_inv_lowerRatio_sub_of_mem
    (hC : (C : ConvexCone ℝ E).Salient) {c w : E} (hc : c ∈ C) (hw : w ∈ C)
    (hc₀ : c ≠ 0) (hw₀ : w ≠ 0) (hcu : 0 < C.lowerRatio c w) :
    C.orderOscillation c w = (C.lowerRatio c w)⁻¹ - C.lowerRatio w c := by
  have lower := lowerRatio_mem_of_salient hC hw hc hc₀
  have upper := inv_lowerRatio_isLeast_upperScale_of_salient hC hw hc hw₀ hcu
  obtain ⟨hl, hh, _⟩ := orderInterval_scales_extremal hC hc hc₀ lower.2 upper.1.2
  have hlo : C.orderIntervalLowerScale c w = C.lowerRatio w c := by
    refine le_antisymm ?_ (hl.2 lower.2)
    by_cases h : 0 ≤ C.orderIntervalLowerScale c w
    · exact le_csSup (lowerRatio_bddAbove_of_salient hC hc hc₀) ⟨h, hl.1⟩
    · exact (le_of_not_ge h).trans lower.1
  have hhi : C.orderIntervalUpperScale c w = (C.lowerRatio c w)⁻¹ := by
    refine le_antisymm (hh.2 upper.1.2) (upper.2 ⟨?_, hh.1⟩)
    by_contra! h
    let m := C.orderIntervalUpperScale c w
    have hm : -w ∈ C := by
      have hh' : m • c - w + (-m) • c ∈ C :=
        C.add_mem hh.1 (C.smul_mem hc (neg_nonneg.mpr h))
      rwa [show m • c - w + (-m) • c = -w by module] at hh'
    exact hC w hw hw₀ hm
  rw [orderOscillation, hlo, hhi]

/-- At the optimal mixture, the oscillation of its positive summand is
exactly the coefficient of the endpoint distance. -/
theorem orderOscillation_optimal_mixture
    (hC : (C : ConvexCone ℝ E).Salient) {u v : E} (hu : u ∈ C) (hv : v ∈ C)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) (huv : 0 < C.lowerRatio u v)
    (hvu : 0 < C.lowerRatio v u) :
    let a := (√(C.lowerRatio u v) * √((C.lowerRatio v u)⁻¹))⁻¹
    C.orderOscillation (v + a • u) (a • u) =
      Real.tanh (C.finiteProjectiveDistance u v / 4) := by
  dsimp only
  let α := C.lowerRatio u v
  let n := C.lowerRatio v u
  let β := n⁻¹
  let a := (√α * √β)⁻¹
  let x := v + a • u
  change C.orderOscillation x (a • u) = _
  have hα : 0 < α := huv
  have hn : 0 < n := hvu
  have hβ : 0 < β := inv_pos.mpr hn
  have ha : 0 < a := by positivity
  have hx : x ∈ C := C.add_mem hv (C.smul_mem hu ha.le)
  have hx₀ : x ≠ 0 := by
    intro hz
    exact hC v hv hv₀ (by
      change -v ∈ C
      rw [neg_eq_of_add_eq_zero_right hz]
      exact C.smul_mem hu ha.le)
  obtain ⟨hxu, _, _, hux⟩ := lowerRatios_projectiveSegment hC hv hu hv₀ hu₀ ha
  change C.lowerRatio x u = n + a at hxu
  change C.lowerRatio u x = α / (1 + a * α) at hux
  have hxu₀ : 0 < C.lowerRatio x u := hxu.symm ▸ add_pos hn ha
  have huI : C.HasOrderInterval x u := ⟨_, _,
    (lowerRatio_mem_of_salient hC hu hx hx₀).2,
    (inv_lowerRatio_isLeast_upperScale_of_salient hC hu hx hu₀ hxu₀).1.2⟩
  rw [orderOscillation_smul hC hx hx₀ huI, abs_of_pos ha,
    orderOscillation_eq_inv_lowerRatio_sub_of_mem hC hx hu hx₀ hu₀ hxu₀, hxu, hux]
  have hlog : C.finiteProjectiveDistance u v = Real.log (β / α) := by
    change -Real.log (α * n) = Real.log (n⁻¹ / α)
    rw [div_eq_mul_inv, ← mul_inv_rev, Real.log_inv]
  rw [hlog, ← Real.birkhoff_sqrt_ratio_eq_tanh hα hβ,
    ← Real.birkhoff_logistic_derivative_attains hα hβ]
  change a * ((n + a)⁻¹ - α / (1 + a * α)) =
    β * a / (1 + β * a) - α * a / (1 + α * a)
  have hh : (n + a)⁻¹ = β / (1 + β * a) := by
    dsimp only [β]
    have hn' := hn.ne'
    have hna : n + a ≠ 0 := (add_pos hn ha).ne'
    have hh : 1 + n⁻¹ * a ≠ 0 := by positivity
    field_simp
  rw [hh]
  rw [mul_comm a α]
  ring

section VariableReference

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {K : ProperCone ℝ F}

/-- The Birkhoff factor bounds the oscillation at the transported reference
for every signed input interval around a nonzero interior vector. -/
theorem orderOscillation_at_image_le_diameter_factor
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    {T : E →L[ℝ] F} (hT₀ : T ≠ 0) (hT : ∀ z ∈ C, T z ∈ K)
    {c w : E} (hc : c ∈ interior (C : Set E)) (hw : C.HasOrderInterval c w) :
    K.orderOscillation (T c) (T w) ≤
      (projectiveContractionFactor (C.projectiveDiameter K T.toLinearMap)).toReal *
        C.orderOscillation c w := by
  have hlin : T.toLinearMap ≠ 0 := fun h =>
    hT₀ (ContinuousLinearMap.ext fun x => DFunLike.congr_fun h x)
  have hTc₀ := map_ne_zero_of_mem_interior hK hlin hT hc
  have hc₀ : c ≠ 0 := fun h => hTc₀ (by rw [h, map_zero])
  obtain ⟨m, M, hm, hM⟩ := hw
  obtain ⟨hl, hh, hle⟩ := orderInterval_scales_extremal hC (interior_subset hc) hc₀ hm hM
  obtain ⟨l, r, _, hl', hr', hwidth⟩ :=
    exists_order_interval_map_width_le_diameter_factor_of_image_reference hK hT hc hle hl.1 hh.1
  obtain ⟨hlo, hhi, _⟩ := orderInterval_scales_extremal hK
    (hT c (interior_subset hc)) hTc₀ hl' hr'
  exact (sub_le_sub (hhi.2 hr') (hlo.2 hl')).trans hwidth

/-- Every variable-reference oscillation bound dominates the Birkhoff
factor of each interior output pair. -/
theorem projectiveContractionFactor_pair_le_of_orderOscillation_contracts
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    {T : E →L[ℝ] F} (hT₀ : T ≠ 0) (hT : ∀ z ∈ C, T z ∈ K) {q : ℝ≥0∞}
    (hq : ∀ c ∈ interior (C : Set E), ∀ w, C.HasOrderInterval c w →
      ENNReal.ofReal (K.orderOscillation (T c) (T w)) ≤
        q * ENNReal.ofReal (C.orderOscillation c w))
    {u v : E} (hu : u ∈ interior (C : Set E)) (hv : v ∈ interior (C : Set E)) :
    projectiveContractionFactor (K.projectiveEDist (T u) (T v)) ≤ q := by
  have hlin : T.toLinearMap ≠ 0 := fun h =>
    hT₀ (ContinuousLinearMap.ext fun x => DFunLike.congr_fun h x)
  have huC := interior_subset hu
  have hvC := interior_subset hv
  have hTu₀ : T u ≠ 0 := map_ne_zero_of_mem_interior hK hlin hT hu
  have hTv₀ : T v ≠ 0 := map_ne_zero_of_mem_interior hK hlin hT hv
  have hu₀ : u ≠ 0 := fun h => hTu₀ (by rw [h, map_zero])
  have hv₀ : v ≠ 0 := fun h => hTv₀ (by rw [h, map_zero])
  have hα : 0 < K.lowerRatio (T u) (T v) :=
    (lowerRatio_pos_of_mem_interior hC hu hvC hv₀).trans_le
      (lowerRatio_le_map_of_salient hC hK hT huC hvC hv₀ hTv₀)
  have hn : 0 < K.lowerRatio (T v) (T u) :=
    (lowerRatio_pos_of_mem_interior hC hv huC hu₀).trans_le
      (lowerRatio_le_map_of_salient hC hK hT hvC huC hu₀ hTu₀)
  let a := (√(K.lowerRatio (T u) (T v)) * √((K.lowerRatio (T v) (T u))⁻¹))⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos (Real.sqrt_pos.2 hα) (Real.sqrt_pos.2 (inv_pos.mpr hn)))
  let c := v + a • u
  let w := a • u
  have hc : c ∈ interior (C : Set E) := C.add_pos_smul_mem_interior hvC hu ha
  have hc₀ : c ≠ 0 := fun h =>
    map_ne_zero_of_mem_interior hK hlin hT hc (by rw [h, map_zero])
  have hw₁ : w - (0 : ℝ) • c ∈ C := by
    simpa only [zero_smul, sub_zero, w] using C.smul_mem huC ha.le
  have hw₂ : (1 : ℝ) • c - w ∈ C := by simp only [one_smul, c, w, add_sub_cancel_right]; exact hvC
  obtain ⟨hl, hh, _⟩ := orderInterval_scales_extremal hC (interior_subset hc) hc₀ hw₁ hw₂
  have hwidth : C.orderOscillation c w ≤ 1 := by
    simpa only [orderOscillation, sub_zero] using sub_le_sub (hh.2 hw₂) (hl.2 hw₁)
  have heq : K.orderOscillation (T c) (T w) =
      Real.tanh (K.finiteProjectiveDistance (T u) (T v) / 4) := by
    simpa only [c, w, map_add, map_smul, a] using
      orderOscillation_optimal_mixture hK (hT u huC) (hT v hvC) hTu₀ hTv₀ hα hn
  have hfin := (projectiveEDist_ne_top_iff hTu₀ hTv₀).2 ⟨hα, hn⟩
  have hreal : (K.projectiveEDist (T u) (T v)).toReal =
      K.finiteProjectiveDistance (T u) (T v) := by
    rw [projectiveEDist_eq_ofReal hTu₀ hTv₀ hα hn, ENNReal.toReal_ofReal
      (finiteProjectiveDistance_nonneg_of_salient hK (hT u huC) (hT v hvC) hTu₀ hTv₀ hα hn)]
  rw [projectiveContractionFactor, ite_eq_right hfin, hreal, ← heq]
  calc
    _ ≤ q * ENNReal.ofReal (C.orderOscillation c w) := hq c hc w ⟨0, 1, hw₁, hw₂⟩
    _ ≤ q * ENNReal.ofReal 1 := by gcongr
    _ = q := by rw [ENNReal.ofReal_one, mul_one]

/-- The projective factor is the least uniform order-oscillation coefficient
for signed vectors relative to arbitrary interior references and their images. -/
theorem isLeast_orderOscillationContractionFactor
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    {T : E →L[ℝ] F} (hT₀ : T ≠ 0) (hT : ∀ z ∈ C, T z ∈ K) :
    IsLeast {q : ℝ≥0∞ | ∀ c ∈ interior (C : Set E), ∀ w, C.HasOrderInterval c w →
      ENNReal.ofReal (K.orderOscillation (T c) (T w)) ≤
        q * ENNReal.ofReal (C.orderOscillation c w)}
      (projectiveContractionFactor (C.projectiveDiameter K T.toLinearMap)) := by
  constructor
  · intro c hc w hw
    let k := projectiveContractionFactor (C.projectiveDiameter K T.toLinearMap)
    change _ ≤ k * _
    have hk : k ≠ ⊤ := projectiveContractionFactor_ne_top _
    rw [← ENNReal.ofReal_toReal hk,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (orderOscillation_at_image_le_diameter_factor hC hK hT₀ hT hc hw)
  · intro q hq
    exact projectiveContractionFactor_diameter_le_of_pair_bounds fun _ hu _ hv =>
      projectiveContractionFactor_pair_le_of_orderOscillation_contracts hC hK hT₀ hT hq hu hv

/-- The supremum of nonzero oscillation ratios over interior references and
signed order-bounded vectors is exactly the Birkhoff–Hopf factor. -/
theorem iSup_orderOscillation_ratio_eq_projectiveContractionFactor
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    {T : E →L[ℝ] F} (hT₀ : T ≠ 0) (hT : ∀ z ∈ C, T z ∈ K) :
    (⨆ c : {c // c ∈ interior (C : Set E)}, ⨆ w : {w // C.HasOrderInterval c w},
      ⨆ (_ : ENNReal.ofReal (C.orderOscillation c w) ≠ 0),
        ENNReal.ofReal (K.orderOscillation (T c) (T w)) /
          ENNReal.ofReal (C.orderOscillation c w)) =
      projectiveContractionFactor (C.projectiveDiameter K T.toLinearMap) := by
  let L := ⨆ c : {c // c ∈ interior (C : Set E)}, ⨆ w : {w // C.HasOrderInterval c w},
    ⨆ (_ : ENNReal.ofReal (C.orderOscillation c w) ≠ 0),
      ENNReal.ofReal (K.orderOscillation (T c) (T w)) / ENNReal.ofReal (C.orderOscillation c w)
  have h := isLeast_orderOscillationContractionFactor hC hK hT₀ hT
  apply le_antisymm
  · exact iSup_le fun c => iSup_le fun w => iSup_le fun h₀ =>
      (ENNReal.div_le_iff_le_mul (Or.inl h₀) (Or.inl ENNReal.ofReal_ne_top)).2
        (h.1 c c.property w w.property)
  · change projectiveContractionFactor (C.projectiveDiameter K T.toLinearMap) ≤ L
    refine h.2 ?_
    intro c hc w hw
    by_cases h₀ : ENNReal.ofReal (C.orderOscillation c w) = 0
    · simpa only [h₀, mul_zero] using h.1 c hc w hw
    · apply (ENNReal.div_le_iff_le_mul (Or.inl h₀) (Or.inl ENNReal.ofReal_ne_top)).1
      exact le_iSup_of_le ⟨c, hc⟩ (le_iSup_of_le ⟨w, hw⟩ (le_iSup_of_le h₀ le_rfl))

end VariableReference

end ProperCone
