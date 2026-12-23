/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Real.BirkhoffContractionScalar
import QICLean.Analysis.Real.BirkhoffOrderTransport
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import QICLean.Analysis.Real.BirkhoffProjectiveSegment

/-!
# Optimal Birkhoff–Hopf contraction

The diameter bound gives a valid coefficient for a positive linear map.
Interior mixtures with one-sided slopes approaching the optimal value show
that no smaller coefficient works, even at infinite diameter.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace ProperCone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The projective contraction coefficient commutes with the diameter
supremum; a finite inverse cut covers also the case of infinite diameter. -/
theorem projectiveContractionFactor_diameter_le_of_pair_bounds
    {C : ProperCone ℝ E} {K : ProperCone ℝ F} {T : E →ₗ[ℝ] F} {q : ℝ≥0∞}
    (h : ∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
      projectiveContractionFactor (K.projectiveEDist (T x) (T y)) ≤ q) :
    projectiveContractionFactor (C.projectiveDiameter K T) ≤ q := by
  by_cases hq : 1 ≤ q
  · have hh := projectiveContractionFactor_mono (le_top (a := C.projectiveDiameter K T))
    simpa [projectiveContractionFactor] using hh.trans (show projectiveContractionFactor ⊤ ≤ q by
      simpa [projectiveContractionFactor] using hq)
  have hq₁ : q < 1 := lt_of_not_ge hq
  have hqfin : q ≠ ⊤ := ne_of_lt (hq₁.trans ENNReal.one_lt_top)
  have hqreal : q.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hq₁
  obtain ⟨r, _, hr⟩ := Real.tanh_surjOn
    (show q.toReal ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [ENNReal.toReal_nonneg (a := q)], hqreal⟩)
  have hmono : StrictMono (fun t : ℝ => Real.tanh (t / 4)) :=
    Real.birkhoff_tanh_quarter_mono.strictMono_of_injective
      (fun a b hab => by linarith [Real.tanh_injective hab])
  have hr₀ : 0 ≤ r := by
    have hh : Real.tanh 0 ≤ Real.tanh r := by
      rw [Real.tanh_zero, hr]
      exact ENNReal.toReal_nonneg
    have hh' : Real.tanh (0 / 4) ≤ Real.tanh ((4 * r) / 4) := by
      simpa [show 4 * r / 4 = r by ring] using hh
    linarith [hmono.le_iff_le.mp hh']
  have hb : C.projectiveDiameter K T ≤ ENNReal.ofReal (4 * r) := by
    refine iSup_le fun x => iSup_le fun y => ?_
    let d := K.projectiveEDist (T x) (T y)
    change d ≤ ENNReal.ofReal (4 * r)
    have hd := h x x.property y y.property
    change projectiveContractionFactor d ≤ q at hd
    have hdfin : d ≠ ⊤ := by
      intro hdtop
      simp only [hdtop, projectiveContractionFactor, ite_true] at hd
      exact hq hd
    unfold projectiveContractionFactor at hd
    rw [ite_eq_right hdfin, ← ENNReal.ofReal_toReal hqfin] at hd
    have hpos : 0 ≤ q.toReal := ENNReal.toReal_nonneg
    have hz := (ENNReal.ofReal_le_ofReal_iff hpos).1 hd
    have hRe : d.toReal ≤ 4 * r := hmono.le_iff_le.mp (by
      rw [show 4 * r / 4 = r by ring, hr]
      exact hz)
    exact (ENNReal.ofReal_toReal hdfin).symm.le.trans (ENNReal.ofReal_le_ofReal hRe)
  apply (projectiveContractionFactor_mono hb).trans
  unfold projectiveContractionFactor
  rw [ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
    show 4 * r / 4 = r by ring, hr, ENNReal.ofReal_toReal hqfin]

/-- The factor calculated from one interior output pair is a lower bound
on every uniform contraction coefficient on the interior. -/
theorem projectiveContractionFactor_pair_le_of_contracts
    {C : ProperCone ℝ E} {K : ProperCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    {T : E →ₗ[ℝ] F} (hT₀ : T ≠ 0) (hT : ∀ x ∈ C, T x ∈ K) {q : ℝ≥0∞}
    (hq : ∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
      K.projectiveEDist (T x) (T y) ≤ q * C.projectiveEDist x y)
    {u v : E} (hu : u ∈ interior (C : Set E)) (hv : v ∈ interior (C : Set E)) :
    projectiveContractionFactor (K.projectiveEDist (T u) (T v)) ≤ q := by
  by_cases hqfin : q = ⊤
  · rw [hqfin]
    exact le_top
  let U := T u
  let V := T v
  let α := K.lowerRatio U V
  let n := K.lowerRatio V U
  let β := n⁻¹
  have huvC := interior_subset hu
  have hvC := interior_subset hv
  have hU := hT u huvC
  have hV := hT v hvC
  have hU₀ := map_ne_zero_of_mem_interior hK hT₀ hT hu
  have hV₀ := map_ne_zero_of_mem_interior hK hT₀ hT hv
  have hu₀ : u ≠ 0 := fun h => hU₀ (by rw [h, map_zero])
  have hv₀ : v ≠ 0 := fun h => hV₀ (by rw [h, map_zero])
  have hα : 0 < α := (lowerRatio_pos_of_mem_interior hC hu hvC hv₀).trans_le
    (lowerRatio_le_map_of_salient hC hK hT huvC hvC hv₀ hV₀)
  have hn : 0 < n := (lowerRatio_pos_of_mem_interior hC hv huvC hu₀).trans_le
    (lowerRatio_le_map_of_salient hC hK hT hvC huvC hu₀ hU₀)
  have hβ : 0 < β := inv_pos.mpr hn
  have hout : K.projectiveEDist U V ≠ ⊤ := (projectiveEDist_ne_top_iff hU₀ hV₀).2 ⟨hα, hn⟩
  have houtreal : (K.projectiveEDist U V).toReal = Real.log (β / α) := by
    rw [projectiveEDist_eq_ofReal hU₀ hV₀ hα hn, ENNReal.toReal_ofReal
      (finiteProjectiveDistance_nonneg_of_salient hK hU hV hU₀ hV₀ hα hn)]
    change -Real.log (α * n) = Real.log (n⁻¹ / α)
    rw [div_eq_mul_inv, ← mul_inv_rev, Real.log_inv]
  rw [projectiveContractionFactor, ite_eq_right hout, houtreal,
    ← ENNReal.ofReal_toReal hqfin]
  refine ENNReal.ofReal_le_ofReal (Real.birkhoff_tanh_quarter_le_of_mixture_bound hα hβ ?_)
  dsimp only
  let a := (√α * √β)⁻¹
  have ha : 0 < a := by positivity
  intro s hs
  let r := Real.exp s
  let b := a * r
  let x := v + a • u
  let y := v + b • u
  have hr : 1 < r := Real.one_lt_exp_iff.2 hs
  have hab : a < b := by
    dsimp only [b]
    exact lt_mul_of_one_lt_right ha hr
  have hb : 0 < b := ha.trans hab
  have hx := C.add_pos_smul_mem_interior hvC hu ha
  have hy := C.add_pos_smul_mem_interior hvC hu hb
  have hTx₀ := map_ne_zero_of_mem_interior hK hT₀ hT hx
  have hTy₀ := map_ne_zero_of_mem_interior hK hT₀ hT hy
  have hx₀ : x ≠ 0 := fun h => hTx₀ (by change T x = 0; rw [h, map_zero])
  have hy₀ : y ≠ 0 := fun h => hTy₀ (by change T y = 0; rw [h, map_zero])
  have hxy := lowerRatio_pos_of_mem_interior hC hx (interior_subset hy) hy₀
  have hyx := lowerRatio_pos_of_mem_interior hC hy (interior_subset hx) hx₀
  have hxyT := hxy.trans_le
    (lowerRatio_le_map_of_salient hC hK hT (interior_subset hx) (interior_subset hy) hy₀ hTy₀)
  have hyxT := hyx.trans_le
    (lowerRatio_le_map_of_salient hC hK hT (interior_subset hy) (interior_subset hx) hx₀ hTx₀)
  have h₁ : y - (1 : ℝ) • x ∈ C := by
    rw [show y - (1 : ℝ) • x = (b - a) • u by dsimp [y, x]; module]
    exact C.smul_mem huvC (sub_nonneg.mpr hab.le)
  have h₂ : r • x - y ∈ C := by
    rw [show r • x - y = (r - 1) • v by dsimp [x, y, b]; module]
    exact C.smul_mem hvC (sub_nonneg.mpr hr.le)
  have hin := finiteProjectiveDistance_le_of_sandwich hC
    (interior_subset hy) (interior_subset hx) hy₀ hx₀ one_pos hr.le h₁ h₂
  rw [div_one, Real.log_exp] at hin
  have hin' : (C.projectiveEDist x y).toReal ≤ s := by
    rw [projectiveEDist_comm C x y, projectiveEDist_eq_ofReal hy₀ hx₀ hyx hxy,
      ENNReal.toReal_ofReal
        (finiteProjectiveDistance_nonneg_of_salient hC (interior_subset hy)
          (interior_subset hx) hy₀ hx₀ hyx hxy)]
    exact hin
  have hTon := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hqfin ((projectiveEDist_ne_top_iff hx₀ hy₀).2 ⟨hxy, hyx⟩))
    (hq x hx y hy)
  rw [ENNReal.toReal_mul, projectiveEDist_eq_ofReal hTx₀ hTy₀ hxyT hyxT,
    ENNReal.toReal_ofReal (finiteProjectiveDistance_nonneg_of_salient hK
      (hT x (interior_subset hx)) (hT y (interior_subset hy)) hTx₀ hTy₀ hxyT hyxT)] at hTon
  have hf : K.finiteProjectiveDistance (T x) (T y) =
      Real.log ((1 + β * a * Real.exp s) / (1 + β * a)) -
        Real.log ((1 + α * a * Real.exp s) / (1 + α * a)) := by
    change K.finiteProjectiveDistance (T (v + a • u)) (T (v + b • u)) = _
    rw [map_add, map_add, map_smul, map_smul]
    have h := finiteProjectiveDistance_mixtures hK hU hV hU₀ hV₀ hα hn ha hab
    dsimp only at h
    change K.finiteProjectiveDistance (V + a • U) (V + b • U) =
      Real.log ((1 + β * b) / (1 + β * a)) -
        Real.log ((1 + α * b) / (1 + α * a)) at h
    simpa only [b, r, mul_assoc] using h
  rw [← hf]
  exact hTon.trans (mul_le_mul_of_nonneg_left hin' ENNReal.toReal_nonneg)

/-- Birkhoff–Hopf sharpness: the diameter coefficient is the least uniform
contraction factor on all interior pairs, including for the zero map or
infinite diameter. -/
theorem isLeast_projectiveContractionFactor
    {C : ProperCone ℝ E} {K : ProperCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    {T : E →ₗ[ℝ] F} (hT : ∀ x ∈ C, T x ∈ K) :
    IsLeast {q : ℝ≥0∞ | ∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
      K.projectiveEDist (T x) (T y) ≤ q * C.projectiveEDist x y}
      (projectiveContractionFactor (C.projectiveDiameter K T)) := by
  refine ⟨fun _ hx _ hy => projectiveEDist_map_le_diameter_factor hC hK hT hx hy, ?_⟩
  intro q hq
  by_cases hT₀ : T = 0
  · subst T
    rw [(projectiveDiameter_zero_and_factor_zero C K).1,
      (projectiveDiameter_zero_and_factor_zero C K).2]
    exact bot_le
  exact projectiveContractionFactor_diameter_le_of_pair_bounds fun _ hu _ hv =>
    projectiveContractionFactor_pair_le_of_contracts hC hK hT₀ hT hq hu hv

/-- The supremum of nonzero interior-pair distance ratios is the
Birkhoff–Hopf coefficient, with zero for an empty family of such pairs. -/
theorem iSup_projectiveEDist_ratio_eq_projectiveContractionFactor
    {C : ProperCone ℝ E} {K : ProperCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    {T : E →ₗ[ℝ] F} (hT : ∀ x ∈ C, T x ∈ K) :
    (⨆ x : {x // x ∈ interior (C : Set E)}, ⨆ y : {y // y ∈ interior (C : Set E)},
      ⨆ (_ : C.projectiveEDist x y ≠ 0),
        K.projectiveEDist (T x) (T y) / C.projectiveEDist x y) =
      projectiveContractionFactor (C.projectiveDiameter K T) := by
  by_cases hT₀ : T = 0
  · subst T
    rw [(projectiveDiameter_zero_and_factor_zero C K).1,
      (projectiveDiameter_zero_and_factor_zero C K).2]
    simp
  have hfin {x y : E} (hx : x ∈ interior (C : Set E)) (hy : y ∈ interior (C : Set E)) :
      C.projectiveEDist x y ≠ ⊤ := by
    have hx₀ : x ≠ 0 := fun h => map_ne_zero_of_mem_interior hK hT₀ hT hx (by rw [h, map_zero])
    have hy₀ : y ≠ 0 := fun h => map_ne_zero_of_mem_interior hK hT₀ hT hy (by rw [h, map_zero])
    exact (projectiveEDist_ne_top_iff hx₀ hy₀).2
      ⟨lowerRatio_pos_of_mem_interior hC hx (interior_subset hy) hy₀,
        lowerRatio_pos_of_mem_interior hC hy (interior_subset hx) hx₀⟩
  let L := ⨆ x : {x // x ∈ interior (C : Set E)}, ⨆ y : {y // y ∈ interior (C : Set E)},
    ⨆ (_ : C.projectiveEDist x y ≠ 0), K.projectiveEDist (T x) (T y) / C.projectiveEDist x y
  have h := isLeast_projectiveContractionFactor hC hK hT
  apply le_antisymm
  · exact iSup_le fun x => iSup_le fun y => iSup_le fun h₀ =>
      (ENNReal.div_le_iff_le_mul (Or.inl h₀) (Or.inl (hfin x.property y.property))).2
        (h.1 x x.property y y.property)
  · change projectiveContractionFactor (C.projectiveDiameter K T) ≤ L
    refine h.2 ?_
    intro x hx y hy
    by_cases h₀ : C.projectiveEDist x y = 0
    · have hzero := h.1 x hx y hy
      simpa only [h₀, mul_zero] using hzero
    · apply (ENNReal.div_le_iff_le_mul (Or.inl h₀) (Or.inl (hfin hx hy))).1
      exact le_iSup_of_le ⟨x, hx⟩ (le_iSup_of_le ⟨y, hy⟩ (le_iSup_of_le h₀ le_rfl))

end ProperCone
