/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddTorsor
public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Real.BirkhoffBoundaryDiameter
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import QICLean.Analysis.Real.BirkhoffProjectiveSegment

/-!
# Exact Hilbert distances on normalized cone segments

The two order scales between points of a positive normalized segment are
fractional-linear functions of its endpoint scales. They give a finiteness
criterion even when the endpoints lie in different cone parts.
-/

@[expose] public section

open scoped ENNReal

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ProperCone ℝ E} {a b : E} {p q : ℝ}

private theorem lineMap_mem_of_mem_Icc {t : ℝ} (ha : a ∈ C) (hb : b ∈ C)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : AffineMap.lineMap a b t ∈ C := by
  rw [AffineMap.lineMap_apply_module]
  exact C.add_mem (C.smul_mem ha (sub_nonneg.mpr ht.2)) (C.smul_mem hb ht.1)

private theorem apply_lineMap_eq_one {φ : E →L[ℝ] ℝ}
    (ha : φ a = 1) (hb : φ b = 1) (t : ℝ) :
    φ (AffineMap.lineMap a b t) = 1 := by
  rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, ha, hb]
  simp

private theorem ne_zero_of_apply_eq_one {φ : E →L[ℝ] ℝ} {x : E}
    (h : φ x = 1) : x ≠ 0 := by
  intro hx
  simp [hx] at h

private theorem lineMap_sub_smul_lineMap (a b : E) (p q t : ℝ) :
    AffineMap.lineMap a b q - t • AffineMap.lineMap a b p =
      ((1 - q) - t * (1 - p)) • a + (q - t * p) • b := by
  simp only [AffineMap.lineMap_apply_module]
  module

private theorem lowerRatio_le_one_of_apply_eq_one
    (hs : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C)
    {φ : E →L[ℝ] ℝ} (hφ : ∀ x ∈ C, 0 ≤ φ x) (hφa : φ a = 1) (hφb : φ b = 1) :
    C.lowerRatio a b ≤ 1 := by
  have H := hφ _ (lowerRatio_mem_of_salient hs ha hb (ne_zero_of_apply_eq_one hφb)).2
  rwa [map_sub, map_smul, hφa, hφb, smul_eq_mul, mul_one, sub_nonneg] at H

/-- The order scale from a later point to an earlier point of a normalized
segment is determined by the order scale from the second endpoint to the
first. The normalization is by any positive continuous functional. -/
theorem lowerRatio_lineMap_ge_param
    (hs : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C)
    {φ : E →L[ℝ] ℝ} (hφ : ∀ x ∈ C, 0 ≤ φ x) (hφa : φ a = 1) (hφb : φ b = 1)
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    C.lowerRatio (AffineMap.lineMap a b q) (AffineMap.lineMap a b p) =
      ((1 - q) + q * C.lowerRatio b a) / ((1 - p) + p * C.lowerRatio b a) := by
  let s := C.lowerRatio b a
  let d := (1 - p) + p * s
  let t := ((1 - q) + q * s) / d
  let u := AffineMap.lineMap a b p
  let v := AffineMap.lineMap a b q
  have ha₀ := ne_zero_of_apply_eq_one hφa
  have hscale := lowerRatio_mem_of_salient hs hb ha ha₀
  have hs₀ : 0 ≤ s := hscale.1
  have hq₀ := hp.trans hpq.le
  have hpu := hpq.le.trans hq
  have hd : 0 < d := add_pos_of_pos_of_nonneg (sub_pos.mpr (hpq.trans_le hq)) (mul_nonneg hp hs₀)
  have ht : 0 ≤ t := div_nonneg (add_nonneg (sub_nonneg.mpr hq) (mul_nonneg hq₀ hs₀)) hd.le
  have htd : t * d = (1 - q) + q * s := div_mul_cancel₀ _ hd.ne'
  have ht₁ : t ≤ 1 := by
    have H := hφ _ hscale.2
    rw [map_sub, map_smul, hφb, hφa, smul_eq_mul, mul_one, sub_nonneg] at H
    exact (div_le_iff₀ hd).2 (by
      change (1 - q) + q * s ≤ 1 * ((1 - p) + p * s)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hpq.le) (sub_nonneg.mpr H)])
  have hu : u ∈ C := lineMap_mem_of_mem_Icc ha hb ⟨hp, hpu⟩
  have hv : v ∈ C := lineMap_mem_of_mem_Icc ha hb ⟨hq₀, hq⟩
  have hφu : φ u = 1 := apply_lineMap_eq_one hφa hφb _
  have hφv : φ v = 1 := apply_lineMap_eq_one hφa hφb _
  have hu₀ := ne_zero_of_apply_eq_one hφu
  change C.lowerRatio v u = t
  have hrbase (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
      C.lowerRatio (AffineMap.lineMap a b z) a = (1 - z) + z * s := by
    rcases hz.1.lt_or_eq with hz' | hz'
    · rw [AffineMap.lineMap_apply_module, add_comm, lowerRatio_smul_add_smul_right_of_salient
        hs hb ha ha₀ hz' (sub_nonneg.mpr hz.2)]
      exact add_comm _ _
    · have hself : C.lowerRatio a a = 1 :=
        le_antisymm (lowerRatio_le_one_of_apply_eq_one hs ha ha hφ hφa hφa)
          (le_csSup (lowerRatio_bddAbove_of_salient hs ha ha₀) ⟨zero_le_one, by simp⟩)
      simpa [← hz'] using hself
  apply le_antisymm ?_ ?_
  · have H := lowerRatio_mul_le_lowerRatio_of_salient hs hv hu ha hu₀ ha₀
    rw [hrbase p ⟨hp, hpu⟩, hrbase q ⟨hq₀, hq⟩] at H
    exact (le_div_iff₀ hd).2 H
  · apply le_csSup (lowerRatio_bddAbove_of_salient hs hu hu₀)
    refine ⟨ht, ?_⟩
    let β := q - t * p
    have hβ : 0 ≤ β := (mul_le_of_le_one_left hp ht₁).trans hpq.le |> sub_nonneg.mpr
    have he : (1 - q) - t * (1 - p) = -(β * s) := by
      change (1 - q) - t * (1 - p) = -((q - t * p) * s)
      have htd' : t * ((1 - p) + p * s) = (1 - q) + q * s := htd
      nlinarith only [htd']
    have hidentity : v - t • u = β • (b - s • a) := by
      change AffineMap.lineMap a b q - t • AffineMap.lineMap a b p = _
      rw [lineMap_sub_smul_lineMap, smul_sub, smul_smul, he]
      change _ • a + β • b = _
      module
    rw [hidentity]
    exact C.smul_mem hscale.2 hβ

/-- The reverse scale on a normalized segment is obtained by reversing its
endpoints and replacing both parameters by their complements. -/
theorem lowerRatio_lineMap_le_param
    (hs : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C)
    {φ : E →L[ℝ] ℝ} (hφ : ∀ x ∈ C, 0 ≤ φ x) (hφa : φ a = 1) (hφb : φ b = 1)
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    C.lowerRatio (AffineMap.lineMap a b p) (AffineMap.lineMap a b q) =
      (p + (1 - p) * C.lowerRatio a b) / (q + (1 - q) * C.lowerRatio a b) := by
  have H := lowerRatio_lineMap_ge_param hs hb ha hφ hφb hφa (p := 1 - q) (q := 1 - p)
    (sub_nonneg.mpr hq) (sub_lt_sub_left hpq _) (sub_le_self _ hp)
  simpa only [sub_sub_cancel, AffineMap.lineMap_apply_one_sub] using H

/-- For distinct parameters a normalized segment has infinite projective
distance only when an original endpoint is reached and its directed
lower scale vanishes. -/
theorem projectiveEDist_lineMap_ne_top_iff
    (hs : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C)
    {φ : E →L[ℝ] ℝ} (hφ : ∀ x ∈ C, 0 ≤ φ x) (hφa : φ a = 1) (hφb : φ b = 1)
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    C.projectiveEDist (AffineMap.lineMap a b p) (AffineMap.lineMap a b q) ≠ ⊤ ↔
      (p ≠ 0 ∨ 0 < C.lowerRatio a b) ∧ (q ≠ 1 ∨ 0 < C.lowerRatio b a) := by
  have ha₀ := ne_zero_of_apply_eq_one hφa
  have hb₀ := ne_zero_of_apply_eq_one hφb
  have hu₀ := ne_zero_of_apply_eq_one (apply_lineMap_eq_one hφa hφb p)
  have hv₀ := ne_zero_of_apply_eq_one (apply_lineMap_eq_one hφa hφb q)
  have hr := (lowerRatio_mem_of_salient hs ha hb hb₀).1
  have ht := (lowerRatio_mem_of_salient hs hb ha ha₀).1
  have hq₀ := hp.trans_lt hpq
  have hp₁ := sub_pos.mpr (hpq.trans_le hq)
  have hdr : 0 < q + (1 - q) * C.lowerRatio a b :=
    add_pos_of_pos_of_nonneg hq₀ (mul_nonneg (sub_nonneg.mpr hq) hr)
  have hdt : 0 < (1 - p) + p * C.lowerRatio b a := add_pos_of_pos_of_nonneg hp₁ (mul_nonneg hp ht)
  rw [projectiveEDist_ne_top_iff hu₀ hv₀,
    lowerRatio_lineMap_le_param hs ha hb hφ hφa hφb hp hpq hq,
    lowerRatio_lineMap_ge_param hs ha hb hφ hφa hφb hp hpq hq,
    div_pos_iff_of_pos_right hdr, div_pos_iff_of_pos_right hdt]
  refine and_congr ?_ ?_
  · constructor
    · intro h
      by_cases h0 : p = 0
      · right
        simpa [h0] using h
      · exact Or.inl h0
    · rintro (h0 | h)
      · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hp (Ne.symm h0)) (mul_nonneg hp₁.le hr)
      · exact add_pos_of_nonneg_of_pos hp (mul_pos hp₁ h)
  · constructor
    · intro h
      by_cases h1 : q = 1
      · right
        simpa [h1] using h
      · exact Or.inl h1
    · rintro (h1 | h)
      · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne hq h1)) (mul_nonneg hq₀.le ht)
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hq) (mul_pos hq₀ h)

/-- The finite projective distance on a normalized segment is the negative
logarithm of the two fractional-linear scales. The test in the first
branch handles distinct endpoint supports without taking logarithms of zero. -/
theorem projectiveEDist_lineMap_eq
    (hs : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C)
    {φ : E →L[ℝ] ℝ} (hφ : ∀ x ∈ C, 0 ≤ φ x) (hφa : φ a = 1) (hφb : φ b = 1)
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    C.projectiveEDist (AffineMap.lineMap a b p) (AffineMap.lineMap a b q) =
      if (p ≠ 0 ∨ 0 < C.lowerRatio a b) ∧ (q ≠ 1 ∨ 0 < C.lowerRatio b a) then
        ENNReal.ofReal (-Real.log
          (((p + (1 - p) * C.lowerRatio a b) / (q + (1 - q) * C.lowerRatio a b)) *
            (((1 - q) + q * C.lowerRatio b a) / ((1 - p) + p * C.lowerRatio b a))))
      else ⊤ := by
  classical
  have hiff := projectiveEDist_lineMap_ne_top_iff hs ha hb hφ hφa hφb hp hpq hq
  split_ifs with h
  · have hu₀ := ne_zero_of_apply_eq_one (apply_lineMap_eq_one hφa hφb p)
    have hv₀ := ne_zero_of_apply_eq_one (apply_lineMap_eq_one hφa hφb q)
    obtain ⟨hl, hr⟩ := (projectiveEDist_ne_top_iff hu₀ hv₀).1 (hiff.2 h)
    rw [projectiveEDist_eq_ofReal hu₀ hv₀ hl hr, finiteProjectiveDistance,
      lowerRatio_lineMap_le_param hs ha hb hφ hφa hφb hp hpq hq,
      lowerRatio_lineMap_ge_param hs ha hb hφ hφa hφb hp hpq hq]
  · exact not_ne_iff.mp (fun hn => h (hiff.1 hn))

/-- On any closed subinterval of a normalized positive segment, the two
endpoint parameters maximize the extended projective distance. -/
theorem projectiveEDist_lineMap_le_endpoints
    (hs : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C)
    {φ : E →L[ℝ] ℝ} (hφ : ∀ x ∈ C, 0 ≤ φ x) (hφa : φ a = 1) (hφb : φ b = 1)
    {m M : ℝ} (hm : 0 ≤ m) (hM : M ≤ 1)
    (hp : p ∈ Set.Icc m M) (hq : q ∈ Set.Icc m M) :
    C.projectiveEDist (AffineMap.lineMap a b p) (AffineMap.lineMap a b q) ≤
      C.projectiveEDist (AffineMap.lineMap a b m) (AffineMap.lineMap a b M) := by
  let x : ℝ → E := AffineMap.lineMap a b
  let d := C.projectiveEDist (x m) (x M)
  have hc {t : ℝ} (ht : t ∈ Set.Icc m M) : x t ∈ C :=
    lineMap_mem_of_mem_Icc ha hb ⟨hm.trans ht.1, ht.2.trans hM⟩
  have hn (t : ℝ) : x t ≠ 0 := ne_zero_of_apply_eq_one (apply_lineMap_eq_one hφa hφb t)
  change C.projectiveEDist (x p) (x q) ≤ d
  by_cases hd : d = ⊤
  · rw [hd]; exact le_top
  suffices h : ∀ {i j : ℝ}, i ∈ Set.Icc m M → j ∈ Set.Icc m M → i < j →
      C.projectiveEDist (x i) (x j) ≤ d by
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact h hp hq hpq
    · rw [projectiveEDist_self hs (hc hp)]; exact bot_le
    · rw [projectiveEDist_comm C (x p) (x q)]; exact h hq hp hqp
  intro i j hi hj hij
  have hmM := hi.1.trans_lt (hij.trans_le hj.2)
  have hm' : m ∈ Set.Icc m M := ⟨le_rfl, hmM.le⟩
  have hM' : M ∈ Set.Icc m M := ⟨hmM.le, le_rfl⟩
  have hl (s t : ℝ) (hs₀ : 0 ≤ s) (hst : s < t) (ht₁ : t ≤ 1) :=
    lowerRatio_lineMap_le_param hs ha hb hφ hφa hφb hs₀ hst ht₁
  have hr (s t : ℝ) (hs₀ : 0 ≤ s) (hst : s < t) (ht₁ : t ≤ 1) :=
    lowerRatio_lineMap_ge_param hs ha hb hφ hφa hφb hs₀ hst ht₁
  let f (z : ℝ) := z + (1 - z) * C.lowerRatio a b
  let g (z : ℝ) := 1 - z + z * C.lowerRatio b a
  have hfm : Monotone f := by
    intro z w hzw
    dsimp [f]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzw)
      (sub_nonneg.mpr (lowerRatio_le_one_of_apply_eq_one hs ha hb hφ hφa hφb))]
  have hgm : Antitone g := by
    intro z w hzw
    dsimp [g]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzw)
      (sub_nonneg.mpr (lowerRatio_le_one_of_apply_eq_one hs hb ha hφ hφb hφa))]
  have hab := (lowerRatio_mem_of_salient hs ha hb (ne_zero_of_apply_eq_one hφb)).1
  have hba := (lowerRatio_mem_of_salient hs hb ha (ne_zero_of_apply_eq_one hφa)).1
  have hf₀ : 0 ≤ f m := add_nonneg hm (mul_nonneg (sub_nonneg.mpr (hmM.le.trans hM)) hab)
  have hg₀ : 0 ≤ g M := add_nonneg (sub_nonneg.mpr hM) (mul_nonneg (hm.trans hmM.le) hba)
  have hfj : 0 < f j :=
    add_pos_of_pos_of_nonneg (hm.trans hi.1 |>.trans_lt hij) (mul_nonneg (sub_nonneg.mpr
      (hj.2.trans hM)) hab)
  have hgi : 0 < g i := add_pos_of_pos_of_nonneg (sub_pos.mpr (hij.trans_le (hj.2.trans hM)))
    (mul_nonneg (hm.trans hi.1) hba)
  have h₁ : C.lowerRatio (x m) (x M) ≤ C.lowerRatio (x i) (x j) := by
    rw [hl _ _ hm hmM hM, hl _ _ (hm.trans hi.1) hij (hj.2.trans hM)]
    exact (div_le_div_of_nonneg_left hf₀ hfj (hfm hj.2)).trans
      (div_le_div_of_nonneg_right (hfm hi.1) hfj.le)
  have h₂ : C.lowerRatio (x M) (x m) ≤ C.lowerRatio (x j) (x i) := by
    rw [hr _ _ hm hmM hM, hr _ _ (hm.trans hi.1) hij (hj.2.trans hM)]
    exact (div_le_div_of_nonneg_left hg₀ hgi (hgm hi.1)).trans
      (div_le_div_of_nonneg_right (hgm hj.2) hgi.le)
  rw [← ENNReal.ofReal_toReal hd]
  apply (projectiveEDist_le_ofReal_iff_one_le_mul_lowerRatios hs (hc hi) (hn i) (hc hj) (hn j)
    ENNReal.toReal_nonneg).2
  have hend := (projectiveEDist_le_ofReal_iff_one_le_mul_lowerRatios hs (hc hm') (hn m)
    (hc hM') (hn M) ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal hd).ge
  exact hend.trans (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂
    (lowerRatio_mem_of_salient hs (hc hM') (hc hm') (hn m)).1
    (lowerRatio_mem_of_salient hs (hc hi) (hc hj) (hn j)).1) (Real.exp_pos _).le)

/-- The supremum over all pairs in a closed subinterval of a normalized
segment is its endpoint distance, including when it is infinite. -/
theorem iSup_projectiveEDist_lineMap_eq_endpoints
    (hs : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C)
    {φ : E →L[ℝ] ℝ} (hφ : ∀ x ∈ C, 0 ≤ φ x) (hφa : φ a = 1) (hφb : φ b = 1)
    {m M : ℝ} (hm : 0 ≤ m) (hmM : m ≤ M) (hM : M ≤ 1) :
    (⨆ p : Set.Icc m M, ⨆ q : Set.Icc m M,
      C.projectiveEDist (AffineMap.lineMap a b p.val) (AffineMap.lineMap a b q.val)) =
      C.projectiveEDist (AffineMap.lineMap a b m) (AffineMap.lineMap a b M) := by
  apply le_antisymm
  · exact iSup_le fun p => iSup_le fun q =>
      projectiveEDist_lineMap_le_endpoints hs ha hb hφ hφa hφb hm hM p.property q.property
  · exact le_iSup_of_le ⟨m, le_rfl, hmM⟩ (le_iSup_of_le ⟨M, hmM, le_rfl⟩ le_rfl)

end ProperCone
