/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Real.BirkhoffOrderTransport
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry

/-!
# Additivity on a Hilbert projective segment

For comparable cone vectors, the ray of \(x+ty\) separates the two endpoints
into two subsegments whose Hilbert distances add. The four exact lower
ratios prove this without a norm-monotonicity assumption. This is the
line-segment geometry of Kohlberg and Pratt, Lemma 3.16, used in the proof underlying
Wolf's uniqueness theorem for Hilbert's projective metric.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ProperCone ℝ E} {x y : E}

/-- A positive scaling of the numerator and a nonnegative translation in
the denominator direction transform the optimal lower order ratio affinely. -/
theorem lowerRatio_smul_add_smul_right_of_salient
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) (hy : y ∈ C)
    (hy₀ : y ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    C.lowerRatio (a • x + b • y) y = a * C.lowerRatio x y + b := by
  let m := C.lowerRatio x y
  let w := a • x + b • y
  have hw : w ∈ C := C.add_mem (C.smul_mem hx ha.le) (C.smul_mem hy hb)
  have ⟨hm, hxm⟩ := lowerRatio_mem_of_salient hC hx hy hy₀
  change C.lowerRatio w y = a * m + b
  apply le_antisymm
  · by_contra! h
    let r := C.lowerRatio w y
    have hmr : m < (r - b) / a := (lt_div_iff₀ ha).2 (by linarith [mul_comm m a])
    have hr := (lowerRatio_mem_of_salient hC hw hy hy₀).2
    have heq : a⁻¹ • (w - r • y) = x - ((r - b) / a) • y := by
      dsimp only [w]
      have h₁ : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
      have h₂ : a⁻¹ * b - a⁻¹ * r = -((r - b) / a) := by ring
      calc
        _ = (a⁻¹ * a) • x + (a⁻¹ * b - a⁻¹ * r) • y := by module
        _ = _ := by rw [h₁, h₂, one_smul, neg_smul, ← sub_eq_add_neg]
    have hle := le_csSup (lowerRatio_bddAbove_of_salient hC hy hy₀)
      (a := (r - b) / a) ⟨hm.trans hmr.le, by
        rw [← heq]
        exact C.smul_mem hr (inv_nonneg.mpr ha.le)⟩
    exact (not_lt_of_ge hle) hmr
  · apply le_csSup (lowerRatio_bddAbove_of_salient hC hy hy₀)
    refine ⟨add_nonneg (mul_nonneg ha.le hm) hb, ?_⟩
    have heq : w - (a * m + b) • y = a • (x - m • y) := by
      dsimp only [w]
      module
    rw [heq]
    exact C.smul_mem hxm ha.le

private theorem segment_mem_and_ne_zero
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) (hy : y ∈ C)
    (hx₀ : x ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    x + t • y ∈ C ∧ x + t • y ≠ 0 := by
  have hy' := C.smul_mem hy ht
  refine ⟨C.add_mem hx hy', fun h => hC x hx hx₀ ?_⟩
  change -x ∈ C
  rw [neg_eq_of_add_eq_zero_right h]
  exact hy'

/-- The two lower ratios with numerator on the segment are affine in its
parameter; the two reverse ratios follow by a fractional-linear change. -/
theorem lowerRatios_projectiveSegment
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) (hy : y ∈ C)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    let z := x + t • y
    let m := C.lowerRatio x y
    let n := C.lowerRatio y x
    C.lowerRatio z y = m + t ∧ C.lowerRatio z x = 1 + t * n ∧
      C.lowerRatio x z = m / (m + t) ∧ C.lowerRatio y z = n / (1 + t * n) := by
  dsimp only
  let m := C.lowerRatio x y
  let n := C.lowerRatio y x
  let z := x + t • y
  obtain ⟨hn, hyn⟩ := lowerRatio_mem_of_salient hC hy hx hx₀
  obtain ⟨hm, hxm⟩ := lowerRatio_mem_of_salient hC hx hy hy₀
  obtain ⟨hz, hz₀⟩ := segment_mem_and_ne_zero hC hx hy hx₀ ht.le
  have hmt : 0 < m + t := add_pos_of_nonneg_of_pos hm ht
  have hnt : 0 < 1 + t * n := by positivity
  have hz_y : C.lowerRatio z y = m + t := by
    simpa only [z, one_smul, one_mul] using
      lowerRatio_smul_add_smul_right_of_salient hC hx hy hy₀ (a := 1) (b := t) one_pos ht.le
  have hz_x : C.lowerRatio z x = 1 + t * n := by
    simpa only [z, one_smul, add_comm] using
      lowerRatio_smul_add_smul_right_of_salient hC hy hx hx₀ (a := t) (b := 1) ht zero_le_one
  refine ⟨hz_y, hz_x, ?_, ?_⟩
  · apply le_antisymm
    · have h := lowerRatio_mul_le_lowerRatio_of_salient hC hx hz hy hz₀ hy₀
      rw [hz_y] at h
      exact (le_div_iff₀ hmt).2 h
    · apply le_csSup (lowerRatio_bddAbove_of_salient hC hz hz₀)
      refine ⟨div_nonneg hm hmt.le, ?_⟩
      have heq : x - (m / (m + t)) • z = (t / (m + t)) • (x - m • y) := by
        dsimp only [z]
        have h₁ : 1 - m / (m + t) = t / (m + t) := by
          field_simp [hmt.ne']
          ring
        have h₂ : m / (m + t) * t = t / (m + t) * m := by ring
        calc
          _ = (1 - m / (m + t)) • x - (m / (m + t) * t) • y := by module
          _ = _ := by rw [h₁, h₂, smul_sub, smul_smul]
      rw [heq]
      exact C.smul_mem hxm (div_nonneg ht.le hmt.le)
  · apply le_antisymm
    · have h := lowerRatio_mul_le_lowerRatio_of_salient hC hy hz hx hz₀ hx₀
      rw [hz_x] at h
      exact (le_div_iff₀ hnt).2 h
    · apply le_csSup (lowerRatio_bddAbove_of_salient hC hz hz₀)
      refine ⟨div_nonneg hn hnt.le, ?_⟩
      have heq : y - (n / (1 + t * n)) • z =
          (1 + t * n)⁻¹ • (y - n • x) := by
        dsimp only [z]
        have h₁ : 1 - n / (1 + t * n) * t = (1 + t * n)⁻¹ := by
          rw [← one_div]
          apply (eq_div_iff hnt.ne').2
          calc
            _ = (1 + t * n) - (n / (1 + t * n) * (1 + t * n)) * t := by ring
            _ = 1 := by rw [div_mul_cancel₀ _ hnt.ne']; ring
        have h₂ : n / (1 + t * n) = (1 + t * n)⁻¹ * n := by ring
        calc
          _ = (1 - n / (1 + t * n) * t) • y - (n / (1 + t * n)) • x := by module
          _ = _ := by rw [h₁, h₂, smul_sub, smul_smul]
      rw [heq]
      exact C.smul_mem hyn (inv_nonneg.mpr hnt.le)

/-- Hilbert's finite distance is additive through every positive
combination \(x+ty\) of two comparable nonzero cone vectors. -/
theorem finiteProjectiveDistance_projectiveSegment
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) (hy : y ∈ C)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) (hxy : 0 < C.lowerRatio x y)
    (hyx : 0 < C.lowerRatio y x) {t : ℝ} (ht : 0 < t) :
    C.finiteProjectiveDistance x (x + t • y) +
      C.finiteProjectiveDistance (x + t • y) y = C.finiteProjectiveDistance x y := by
  obtain ⟨hzy, hzx, hxz, hyz⟩ := lowerRatios_projectiveSegment hC hx hy hx₀ hy₀ ht
  simp only [finiteProjectiveDistance, hzy, hzx, hxz, hyz]
  have h₁ : 0 < C.lowerRatio x y + t := add_pos hxy ht
  have h₂ : 0 < 1 + t * C.lowerRatio y x := by positivity
  rw [← neg_add, ← Real.log_mul (mul_pos (div_pos hxy h₁) h₂).ne'
    (mul_pos h₁ (div_pos hyx h₂)).ne']
  congr 2
  field_simp

/-- Exact additivity for the extended metric, including incomparable nonzero
vectors. An infinite distance forces at least one infinite subdistance. -/
theorem projectiveEDist_projectiveSegment
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) (hy : y ∈ C)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    C.projectiveEDist x (x + t • y) + C.projectiveEDist (x + t • y) y =
      C.projectiveEDist x y := by
  obtain ⟨hz, hz₀⟩ := segment_mem_and_ne_zero hC hx hy hx₀ ht.le
  obtain ⟨hzy, hzx, hxz, hyz⟩ := lowerRatios_projectiveSegment hC hx hy hx₀ hy₀ ht
  by_cases hfin : 0 < C.lowerRatio x y ∧ 0 < C.lowerRatio y x
  · obtain ⟨hxy, hyx⟩ := hfin
    have hzx' : 0 < C.lowerRatio (x + t • y) x := by rw [hzx]; positivity
    have hxz' : 0 < C.lowerRatio x (x + t • y) := by rw [hxz]; positivity
    have hzy' : 0 < C.lowerRatio (x + t • y) y := by rw [hzy]; positivity
    have hyz' : 0 < C.lowerRatio y (x + t • y) := by rw [hyz]; positivity
    have h₁ := finiteProjectiveDistance_nonneg_of_salient hC hx hz hx₀ hz₀ hxz' hzx'
    have h₂ := finiteProjectiveDistance_nonneg_of_salient hC hz hy hz₀ hy₀ hzy' hyz'
    rw [projectiveEDist_eq_ofReal hx₀ hz₀ hxz' hzx',
      projectiveEDist_eq_ofReal hz₀ hy₀ hzy' hyz', projectiveEDist_eq_ofReal hx₀ hy₀ hxy hyx,
      ← ENNReal.ofReal_add h₁ h₂,
      finiteProjectiveDistance_projectiveSegment hC hx hy hx₀ hy₀ hxy hyx ht]
  · have htop : C.projectiveEDist x y = ⊤ := by
      by_contra hn
      exact hfin ((projectiveEDist_ne_top_iff hx₀ hy₀).1 hn)
    rw [htop]
    by_cases hm : 0 < C.lowerRatio x y
    · have hnt : ¬ 0 < C.lowerRatio y x := fun hn => hfin ⟨hm, hn⟩
      have hn := (lowerRatio_mem_of_salient hC hy hx hx₀).1
      have hn₀ := le_antisymm (le_of_not_gt hnt) hn
      have hz_y : C.projectiveEDist (x + t • y) y = ⊤ := by
        by_contra h
        have h' := ((projectiveEDist_ne_top_iff hz₀ hy₀).1 h).2
        rw [hyz, hn₀, zero_div] at h'
        exact (lt_irrefl 0) h'
      simp [hz_y]
    · have hm₀ :=
        le_antisymm (le_of_not_gt hm) (lowerRatio_mem_of_salient hC hx hy hy₀).1
      have hx_z : C.projectiveEDist x (x + t • y) = ⊤ := by
        by_contra h
        have h' := ((projectiveEDist_ne_top_iff hx₀ hz₀).1 h).1
        rw [hxz, hm₀, zero_div] at h'
        exact (lt_irrefl 0) h'
      simp [hx_z]

/-- Every strict subdivision of a finite Hilbert distance is realized by a
positive combination of the two endpoint vectors. -/
theorem exists_projectiveSegment_at_finiteProjectiveDistance
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) (hy : y ∈ C)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) (hxy : 0 < C.lowerRatio x y)
    (hyx : 0 < C.lowerRatio y x) {d : ℝ} (hd : 0 < d)
    (hdx : d < C.finiteProjectiveDistance x y) :
    ∃ t : ℝ, 0 < t ∧ C.finiteProjectiveDistance (x + t • y) y = d ∧
      C.finiteProjectiveDistance x (x + t • y) = C.finiteProjectiveDistance x y - d := by
  let m := C.lowerRatio x y
  let n := C.lowerRatio y x
  let q := Real.exp (-d)
  have hmn : 0 < m * n := mul_pos hxy hyx
  have hq₁ : m * n < q := by
    have h := Real.exp_lt_exp.mpr (show Real.log (m * n) < -d by
      change d < -Real.log (m * n) at hdx
      linarith)
    simpa only [Real.exp_log hmn] using h
  have hq₂ : q < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_neg_of_pos hd)
  let t := (q - m * n) / (n * (1 - q))
  have ht : 0 < t := div_pos (sub_pos.mpr hq₁) (mul_pos hyx (sub_pos.mpr hq₂))
  have htq : t * (n * (1 - q)) = q - m * n :=
    (div_mul_cancel₀ _ (mul_pos hyx (sub_pos.mpr hq₂)).ne')
  have hden : 0 < 1 + t * n := by positivity
  have hq : (m + t) * (n / (1 + t * n)) = q := by
    rw [← mul_div_assoc, div_eq_iff hden.ne']
    nlinarith only [htq]
  obtain ⟨hzy, _, _, hyz⟩ := lowerRatios_projectiveSegment hC hx hy hx₀ hy₀ ht
  have hd' : C.finiteProjectiveDistance (x + t • y) y = d := by
    dsimp only [finiteProjectiveDistance]
    rw [hzy, hyz, hq, Real.log_exp, neg_neg]
  have hsum := finiteProjectiveDistance_projectiveSegment hC hx hy hx₀ hy₀ hxy hyx ht
  exact ⟨t, ht, hd', by linarith⟩

/-- The prescribed subdivision of an interior pair is itself interior. -/
theorem exists_mem_interior_projectiveSegment_at_distance
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ interior (C : Set E))
    (hy : y ∈ interior (C : Set E)) (hx₀ : x ≠ 0) (hy₀ : y ≠ 0)
    {d : ℝ} (hd : 0 < d) (hdx : d < C.finiteProjectiveDistance x y) :
    ∃ t : ℝ, 0 < t ∧ x + t • y ∈ interior (C : Set E) ∧
      C.finiteProjectiveDistance (x + t • y) y = d ∧
      C.finiteProjectiveDistance x (x + t • y) = C.finiteProjectiveDistance x y - d := by
  have hxy := lowerRatio_pos_of_mem_interior hC hx (interior_subset hy) hy₀
  have hyx := lowerRatio_pos_of_mem_interior hC hy (interior_subset hx) hx₀
  obtain ⟨t, ht, h₁, h₂⟩ := exists_projectiveSegment_at_finiteProjectiveDistance hC
    (interior_subset hx) (interior_subset hy) hx₀ hy₀ hxy hyx hd hdx
  exact ⟨t, ht, C.add_pos_smul_mem_interior (interior_subset hx) hy ht, h₁, h₂⟩

/-- The real projective distance between two strictly ordered mixtures is
the difference of their log output scale fractions. -/
theorem finiteProjectiveDistance_mixtures {u v : E}
    (hC : (C : ConvexCone ℝ E).Salient) (hu : u ∈ C) (hv : v ∈ C)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) (huv : 0 < C.lowerRatio u v)
    (hvu : 0 < C.lowerRatio v u) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let α := C.lowerRatio u v
    let β := (C.lowerRatio v u)⁻¹
    C.finiteProjectiveDistance (v + a • u) (v + b • u) =
      Real.log ((1 + β * b) / (1 + β * a)) -
        Real.log ((1 + α * b) / (1 + α * a)) := by
  let α := C.lowerRatio u v
  let n := C.lowerRatio v u
  let x := v + a • u
  let y := v + b • u
  let t := b - a
  change C.finiteProjectiveDistance x y =
      Real.log ((1 + n⁻¹ * b) / (1 + n⁻¹ * a)) -
        Real.log ((1 + α * b) / (1 + α * a))
  have ht : 0 < t := sub_pos.mpr hab
  have hn : 0 < n := hvu
  have hα : 0 < α := huv
  have hx : x ∈ C := C.add_mem hv (C.smul_mem hu ha.le)
  have hx₀ : x ≠ 0 := by
    intro hz
    exact hC v hv hv₀ (by
      change -v ∈ C
      rw [neg_eq_of_add_eq_zero_right hz]
      exact C.smul_mem hu ha.le)
  have hxy : x + t • u = y := by dsimp [x, y, t]; module
  obtain ⟨hxu, _, _, hux⟩ := lowerRatios_projectiveSegment hC hv hu hv₀ hu₀ ha
  change C.lowerRatio x u = n + a at hxu
  change C.lowerRatio u x = α / (1 + a * α) at hux
  obtain ⟨_, hyx, hxy', _⟩ := lowerRatios_projectiveSegment hC hx hu hx₀ hu₀ ht
  change C.lowerRatio (x + t • u) x = 1 + t * C.lowerRatio u x at hyx
  change C.lowerRatio x (x + t • u) =
    C.lowerRatio x u / (C.lowerRatio x u + t) at hxy'
  rw [hxy, hux] at hyx
  rw [hxy, hxu] at hxy'
  have hb : 0 < b := ha.trans hab
  have hnab : 0 < n + a := add_pos hn ha
  have hβ : 0 < n⁻¹ := inv_pos.mpr hn
  have hyx' : C.lowerRatio y x = (1 + α * b) / (1 + α * a) := by
    rw [hyx, mul_comm α a]
    field_simp [show 1 + a * α ≠ 0 by positivity]
    dsimp [t]
    ring
  have hxy'' : C.lowerRatio x y = ((1 + n⁻¹ * b) / (1 + n⁻¹ * a))⁻¹ := by
    rw [hxy', inv_div]
    dsimp [t]
    field_simp [hn.ne', show n + a + (b - a) ≠ 0 by linarith]
    ring
  have hN : 0 < (1 + n⁻¹ * b) / (1 + n⁻¹ * a) := by positivity
  have hA : 0 < (1 + α * b) / (1 + α * a) := by positivity
  rw [finiteProjectiveDistance, hxy'', hyx', Real.log_mul (inv_pos.mpr hN).ne' hA.ne',
    Real.log_inv]
  ring

end ProperCone
