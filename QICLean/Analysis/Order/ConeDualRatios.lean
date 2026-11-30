/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.Order.ConeNormBound
import Mathlib.Analysis.Convex.Cone.Dual

/-!
# Dual characterizations of projective order scales

Wolf's dual-functional ratios (8.59) give the attained lower order
scale and the extended upper order scale (8.60)–(8.61).
Only functionals with strictly positive denominator enter the ratio set.
Separation still detects an infinite upper scale at the boundary: a
positive functional that vanishes on the denominator can be added to
one that is strictly positive there.
-/

open scoped ENNReal

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ProperCone ℝ E} {a b : E}

/-- Ratios from continuous real functionals nonnegative on the cone, with
the denominator required to be strictly positive. -/
def positiveDualRatios (C : ProperCone ℝ E) (a b : E) : Set ℝ :=
  {r | ∃ f : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ f x) ∧ 0 < f b ∧ r = f a / f b}

/-- The extended upper order scale is infinite when there is no admissible
finite scale. -/
noncomputable def upperRatio (C : ProperCone ℝ E) (a b : E) : ℝ≥0∞ :=
  sInf {r | ∃ t : ℝ, 0 ≤ t ∧ t • b - a ∈ C ∧ r = ENNReal.ofReal t}

/-- Every nonzero cone vector has strictly positive value under at least
one nonnegative continuous functional. -/
theorem exists_positive_functional_of_salient
    (hs : (C : ConvexCone ℝ E).Salient) (hb : b ∈ C) (hb₀ : b ≠ 0) :
    ∃ f : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ f x) ∧ 0 < f b := by
  obtain ⟨f, hf, hfb⟩ := C.hyperplane_separation_point (hs b hb hb₀)
  exact ⟨f, hf, by simpa only [map_neg, neg_lt_zero] using hfb⟩

/-- A scale is admissible from below exactly when it bounds
all dual ratios from below. -/
theorem sub_smul_mem_iff_le_positiveDualRatios (ha : a ∈ C) (hb : b ∈ C)
    {s : ℝ} :
    a - s • b ∈ C ↔ ∀ r ∈ C.positiveDualRatios a b, s ≤ r := by
  constructor
  · rintro h r ⟨f, hf, hfb, rfl⟩
    have h' := hf _ h
    rw [map_sub, map_smul, smul_eq_mul] at h'
    exact (le_div_iff₀ hfb).2 (sub_nonneg.mp h')
  · intro h
    by_contra hout
    obtain ⟨f, hf, hsep⟩ := C.hyperplane_separation_point hout
    rw [map_sub, map_smul, smul_eq_mul] at hsep
    have hfb : 0 < f b := by
      rcases (hf b hb).lt_or_eq with hpos | hz
      · exact hpos
      · rw [← hz, mul_zero, sub_zero] at hsep
        exact False.elim ((not_lt_of_ge (hf a ha)) hsep)
    have hscale := (le_div_iff₀ hfb).1 (h _ ⟨f, hf, hfb, rfl⟩)
    exact (not_lt_of_ge (sub_nonneg.mpr hscale)) hsep

/-- A nonnegative scale is admissible from above exactly when it bounds
all dual ratios from above. The proof includes separators vanishing on
the denominator. -/
theorem smul_sub_mem_iff_positiveDualRatios_le
    (hc : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C)
    (hb₀ : b ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    s • b - a ∈ C ↔ ∀ r ∈ C.positiveDualRatios a b, r ≤ s := by
  constructor
  · rintro h r ⟨f, hf, hfb, rfl⟩
    have h' := hf _ h
    rw [map_sub, map_smul, smul_eq_mul] at h'
    exact (div_le_iff₀ hfb).2 (sub_nonneg.mp h')
  · intro h
    by_contra hout
    obtain ⟨f, hf, hsep⟩ := C.hyperplane_separation_point hout
    rw [map_sub, map_smul, smul_eq_mul] at hsep
    rcases (hf b hb).lt_or_eq with hfb | hz
    · have hscale := (div_le_iff₀ hfb).1 (h _ ⟨f, hf, hfb, rfl⟩)
      exact (not_lt_of_ge (sub_nonneg.mpr hscale)) hsep
    · have hfa : 0 < f a := by linarith only [hsep, show s * f b = 0 by rw [← hz, mul_zero]]
      obtain ⟨g, hg, hgb⟩ := exists_positive_functional_of_salient hc hb hb₀
      let t := (s * g b + 1) / f a
      have ht : 0 ≤ t := div_nonneg (by positivity) hfa.le
      let k := g + t • f
      have hk x (hx : x ∈ C) : 0 ≤ k x := by
        change 0 ≤ g x + t * f x
        exact add_nonneg (hg _ hx) (mul_nonneg ht (hf _ hx))
      have hkb : k b = g b := by
        change g b + t * f b = g b
        rw [← hz, mul_zero, add_zero]
      have hka : k a = g a + (s * g b + 1) := by
        change g a + t * f a = _
        rw [div_mul_cancel₀ _ hfa.ne']
      have hscale := (div_le_iff₀ (hkb ▸ hgb)).1 (h _ ⟨k, hk, hkb ▸ hgb, rfl⟩)
      rw [hkb, hka] at hscale
      linarith only [hscale, hg _ ha]

/-- Wolf (8.59) and (8.61): the attained lower scale is the infimum of
the dual ratios. -/
theorem lowerRatio_eq_sInf_positiveDualRatios
    (hc : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C)
    (hb₀ : b ≠ 0) : C.lowerRatio a b = sInf (C.positiveDualRatios a b) := by
  obtain ⟨hm, hmem⟩ := lowerRatio_mem_of_salient hc ha hb hb₀
  suffices h : IsGLB (C.positiveDualRatios a b) (C.lowerRatio a b) by
    obtain ⟨f, hf, hfb⟩ := exists_positive_functional_of_salient hc hb hb₀
    exact (h.csInf_eq ⟨_, f, hf, hfb, rfl⟩).symm
  refine ⟨(sub_smul_mem_iff_le_positiveDualRatios ha hb).1 hmem, ?_⟩
  intro t ht
  by_cases htn : 0 ≤ t
  · exact le_csSup (lowerRatio_bddAbove_of_salient hc hb hb₀)
      ⟨htn, (sub_smul_mem_iff_le_positiveDualRatios ha hb).2 ht⟩
  · exact (le_of_not_ge htn).trans hm

/-- Wolf (8.59) and (8.60): the extended upper scale is the supremum of
the dual ratios, including when they are unbounded. -/
theorem upperRatio_eq_sSup_positiveDualRatios
    (hc : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C) (hb₀ : b ≠ 0) :
    C.upperRatio a b = sSup (ENNReal.ofReal '' C.positiveDualRatios a b) := by
  let v := sSup (ENNReal.ofReal '' C.positiveDualRatios a b)
  change C.upperRatio a b = v
  apply le_antisymm
  · by_cases hv : v = ⊤
    · rw [hv]
      exact le_top
    have hr r (h : r ∈ C.positiveDualRatios a b) : r ≤ v.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hv).1 (le_sSup ⟨r, h, rfl⟩)
    exact sInf_le ⟨v.toReal, ENNReal.toReal_nonneg,
      (smul_sub_mem_iff_positiveDualRatios_le hc ha hb hb₀ ENNReal.toReal_nonneg).2 hr,
      (ENNReal.ofReal_toReal hv).symm⟩
  · apply le_sInf
    rintro _ ⟨t, ht, hmem, rfl⟩
    apply sSup_le
    rintro _ ⟨r, hr, rfl⟩
    exact ENNReal.ofReal_le_ofReal
      ((smul_sub_mem_iff_positiveDualRatios_le hc ha hb hb₀ ht).1 hmem r hr)

/-- The extended upper ratio is the inverse of the reverse lower ratio.
The extended inverse sends a zero lower ratio to infinity. -/
theorem upperRatio_eq_inv_lowerRatio
    (hc : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C)
    (ha₀ : a ≠ 0) :
    C.upperRatio a b = (ENNReal.ofReal (C.lowerRatio b a))⁻¹ := by
  have hpos {t : ℝ} (ht : 0 ≤ t) (hm : t • b - a ∈ C) : 0 < t := by
    apply lt_of_le_of_ne ht
    intro hz
    apply hc a ha ha₀
    change -a ∈ C
    simpa only [← hz, zero_smul, zero_sub] using hm
  have hn := (lowerRatio_mem_of_salient hc hb ha ha₀).1
  rcases hn.lt_or_eq with hr | hr
  · rw [← ENNReal.ofReal_inv_of_pos hr]
    obtain ⟨hmin, hleast⟩ := inv_lowerRatio_isLeast_upperScale_of_salient hc ha hb ha₀ hr
    apply le_antisymm
    · exact sInf_le ⟨_, hmin.1.le, hmin.2, rfl⟩
    · apply le_sInf
      rintro _ ⟨t, ht, hm, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hleast ⟨hpos ht hm, hm⟩)
  · have hemp :
        {r : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ t • b - a ∈ C ∧ r = ENNReal.ofReal t} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨t, ht, hm, _⟩
      have hp := hpos ht hm
      have hs := C.smul_mem hm (inv_nonneg.mpr ht)
      have hcomp : b - t⁻¹ • a ∈ C := by
        simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hp.ne', one_smul] using hs
      have hle : t⁻¹ ≤ C.lowerRatio b a :=
        le_csSup (lowerRatio_bddAbove_of_salient hc ha ha₀) ⟨(inv_pos.mpr hp).le, hcomp⟩
      rw [← hr] at hle
      exact (not_le_of_gt (inv_pos.mpr hp)) hle
    rw [upperRatio, hemp, sInf_empty, ← hr, ENNReal.ofReal_zero, ENNReal.inv_zero]

end ProperCone
