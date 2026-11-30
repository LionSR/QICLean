/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.Order.ConeDualRatios
import QICLean.Analysis.Real.BirkhoffProjectiveDistance

/-!
# Finite projective diameter at the cone boundary

For a continuous positive map, the finite projective diameter over
interior inputs also bounds distances between any two nonzero cone
images. A closed dual test permits the passage to the boundary without
assuming the images themselves are interior.
-/

open Filter
open scoped ENNReal Topology

namespace ProperCone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {C : ProperCone ℝ E} {K : ProperCone ℝ F} {x y : E}

/-- A finite extended distance bound is equivalent to an exponential
lower bound on the attained scale product. The product inequality
itself forces comparability of the two nonzero cone vectors. -/
theorem projectiveEDist_le_ofReal_iff_one_le_mul_lowerRatios
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) (hx₀ : x ≠ 0)
    (hy : y ∈ C) (hy₀ : y ≠ 0) {d : ℝ} (hd : 0 ≤ d) :
    C.projectiveEDist x y ≤ ENNReal.ofReal d ↔
      1 ≤ Real.exp d * (C.lowerRatio x y * C.lowerRatio y x) := by
  have hcalc (hm : 0 < C.lowerRatio x y) (hn : 0 < C.lowerRatio y x) :
      C.projectiveEDist x y ≤ ENNReal.ofReal d ↔
        1 ≤ Real.exp d * (C.lowerRatio x y * C.lowerRatio y x) := by
    have hneg (p : ℝ) : -Real.log p ≤ d ↔ -d ≤ Real.log p := by
      constructor <;> intro h <;> linarith only [h]
    rw [projectiveEDist_eq_ofReal hx₀ hy₀ hm hn, ENNReal.ofReal_le_ofReal_iff hd,
      finiteProjectiveDistance, hneg, ← Real.exp_le_exp, Real.exp_log (mul_pos hm hn),
      Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos d)]
  constructor
  · intro h
    have hfin := (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne
    obtain ⟨hm, hn⟩ := (projectiveEDist_ne_top_iff hx₀ hy₀).1 hfin
    exact (hcalc hm hn).1 h
  · intro h
    have hm := (lowerRatio_mem_of_salient hC hx hy hy₀).1
    have hn := (lowerRatio_mem_of_salient hC hy hx hx₀).1
    have hpos := pos_of_mul_pos_right (zero_lt_one.trans_le h) (Real.exp_pos d).le
    exact (hcalc (pos_of_mul_pos_left hpos hn) (pos_of_mul_pos_right hpos hm)).2 h

/-- A finite extended projective distance bound passes to limits with
nonzero coordinates, including boundary points. -/
theorem projectiveEDist_le_of_tendsto
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) (hx₀ : x ≠ 0)
    (hy : y ∈ C) (hy₀ : y ≠ 0) {d : ℝ≥0∞} (hd : d ≠ ⊤)
    {ι : Type*} {l : Filter ι} [l.NeBot] {u v : ι → E}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y))
    (h : ∀ᶠ i in l, u i ∈ C ∧ u i ≠ 0 ∧ v i ∈ C ∧ v i ≠ 0 ∧
      C.projectiveEDist (u i) (v i) ≤ d) :
    C.projectiveEDist x y ≤ d := by
  rw [← ENNReal.ofReal_toReal hd] at h ⊢
  apply (projectiveEDist_le_ofReal_iff_one_le_mul_lowerRatios
    hC hx hx₀ hy hy₀ ENNReal.toReal_nonneg).2
  apply one_le_mul_lowerRatios_of_tendsto hC hx hx₀ hy hy₀ (Real.exp_pos _) hu hv
  filter_upwards [h] with i ⟨hui, hui₀, hvi, hvi₀, hdi⟩
  exact ⟨hui, hui₀, hvi, hvi₀, (projectiveEDist_le_ofReal_iff_one_le_mul_lowerRatios
    hC hui hui₀ hvi hvi₀ ENNReal.toReal_nonneg).1 hdi⟩

/-- A continuous positive map's diameter over interior points also bounds
the distance between nonzero images of arbitrary cone points. Its image
is allowed to lie in a proper face of the target cone. -/
theorem projectiveEDist_map_le_diameter_of_cone
    (hK : (K : ConvexCone ℝ F).Salient) {T : E →L[ℝ] F}
    (hT : ∀ z ∈ C, T z ∈ K) {u : E} (hu : u ∈ interior (C : Set E))
    (hx : x ∈ C) (hy : y ∈ C) (hx₀ : T x ≠ 0) (hy₀ : T y ≠ 0) :
    K.projectiveEDist (T x) (T y) ≤ C.projectiveDiameter K T.toLinearMap := by
  by_cases hd : C.projectiveDiameter K T.toLinearMap = ⊤
  · rw [hd]
    exact le_top
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hxlim : Tendsto (fun t : ℝ => T (x + t • u)) l (𝓝 (T x)) := by
    have hc : Continuous (fun t : ℝ => T (x + t • u)) := by fun_prop
    simpa only [l, ContinuousWithinAt, zero_smul, add_zero] using
      hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  have hylim : Tendsto (fun t : ℝ => T (y + t • u)) l (𝓝 (T y)) := by
    have hc : Continuous (fun t : ℝ => T (y + t • u)) := by fun_prop
    simpa only [l, ContinuousWithinAt, zero_smul, add_zero] using
      hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  have hxne : ∀ᶠ t in l, T (x + t • u) ≠ 0 :=
    hxlim.eventually (isOpen_compl_singleton.mem_nhds hx₀)
  have hyne : ∀ᶠ t in l, T (y + t • u) ≠ 0 :=
    hylim.eventually (isOpen_compl_singleton.mem_nhds hy₀)
  have hpos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  apply projectiveEDist_le_of_tendsto hK (hT _ hx) hx₀ (hT _ hy) hy₀ hd hxlim hylim
  filter_upwards [hxne, hyne, hpos] with t hxt hyt ht
  have hxi := C.add_pos_smul_mem_interior hx hu ht
  have hyi := C.add_pos_smul_mem_interior hy hu ht
  refine ⟨hT _ (interior_subset hxi), hxt, hT _ (interior_subset hyi), hyt, ?_⟩
  exact le_iSup_of_le ⟨_, hxi⟩ (le_iSup_of_le ⟨_, hyi⟩ le_rfl)

/-- Every real image of a finite-diameter map is order bounded above and
below by multiples of any fixed nonzero cone image. The reference image
need not be interior. -/
theorem exists_order_bounds_map_of_projectiveDiameter_ne_top
    (hK : (K : ConvexCone ℝ F).Salient) {T : E →L[ℝ] F}
    (hT : ∀ z ∈ C, T z ∈ K) {u w : E} (hu : u ∈ interior (C : Set E))
    (hw : w ∈ C) (hw₀ : T w ≠ 0) (hfin : C.projectiveDiameter K T.toLinearMap ≠ ⊤)
    (z : E) : ∃ s : ℝ, 0 < s ∧ s • T w - T z ∈ K ∧ s • T w + T z ∈ K := by
  have hwK := hT _ hw
  have hdom (v : E) (hv : v ∈ C) : ∃ r : ℝ, 0 < r ∧ r • T w - T v ∈ K := by
    by_cases hTv : T v = 0
    · exact ⟨1, zero_lt_one, by simpa only [hTv, sub_zero, one_smul] using hwK⟩
    have hd := projectiveEDist_map_le_diameter_of_cone hK hT hu hv hw hTv hw₀
    have hne : K.projectiveEDist (T v) (T w) ≠ ⊤ := ne_top_of_le_ne_top hfin hd
    have hpos := ((projectiveEDist_ne_top_iff hTv hw₀).1 hne).2
    obtain ⟨hm, _⟩ := inv_lowerRatio_isLeast_upperScale_of_salient hK (hT _ hv) hwK hTv hpos
    exact ⟨_, hm⟩
  have huC := interior_subset hu
  have hl : Tendsto (fun t : ℝ => u + t • z) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    have hc : Continuous (fun t : ℝ => u + t • z) := by fun_prop
    simpa only [ContinuousWithinAt, zero_smul, add_zero] using
      hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), u + t • z ∈ C :=
    hl.eventually (mem_interior_iff_mem_nhds.mp hu)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨ε, hε, hz⟩ := (hpos.and hmem).exists
  obtain ⟨r, hr, hru⟩ := hdom (u + ε • z) hz
  obtain ⟨s, hs, hsu⟩ := hdom u huC
  have hupper : r • T w - ε • T z ∈ K := by
    have h := K.add_mem hru (hT _ huC)
    rw [map_add, map_smul, show r • T w - (T u + ε • T z) + T u =
      r • T w - ε • T z by abel] at h
    exact h
  have hlower : s • T w + ε • T z ∈ K := by
    have h := K.add_mem hsu (hT _ hz)
    rw [map_add, map_smul, show s • T w - T u + (T u + ε • T z) =
      s • T w + ε • T z by abel] at h
    exact h
  have hInv := inv_pos.mpr hε
  refine ⟨ε⁻¹ * (r + s), mul_pos hInv (add_pos hr hs), ?_, ?_⟩
  · have h := K.smul_mem (K.add_mem hupper (K.smul_mem hwK hs.le)) hInv.le
    rw [show r • T w - ε • T z + s • T w =
      (r + s) • T w - ε • T z by rw [add_smul]; abel,
      smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at h
    exact h
  · have h := K.smul_mem (K.add_mem hlower (K.smul_mem hwK hr.le)) hInv.le
    rw [show s • T w + ε • T z + r • T w =
      (r + s) • T w + ε • T z by rw [add_smul]; abel,
      smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at h
    exact h

end ProperCone
