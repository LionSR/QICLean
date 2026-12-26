/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import QICLean.Channel.Convexity.OperatorConvexJensen
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Prokhorov
import QICLean.Channel.Convexity.OperatorMonotoneSplitting
import QICLean.Channel.Convexity.OperatorMonotoneDual
import QICLean.Channel.Convexity.OperatorMonotoneJensen

/-!
# Krein--Milman integral representation on `[0, ∞)` for operator-monotone functions

This file proves the Krein--Milman integral representation on `[0, ∞)` in Hansen's proof of
Loewner's theorem (Wolf, *Quantum Channels & Operations*, Chapter 5):

1. **Elementary kernels (`Matrix.loewnerElem`):** for `u ∈ [0, 1]`, the normalized function
   `t ↦ t / ((1 - u) + u * t)` on `(0, ∞)` (extended by `0` on `(-∞, 0]`) is operator monotone
   on `[0, ∞)`.
2. **Compact convex slice (`Matrix.loewnerSlice`):** the set `K` of operator-monotone functions
   `h` on `[0, ∞)` with `h 0 = 0`, `h 1 = 1`, and `h x = 0` for `x < 0` is compact and convex in
   the product topology on `ℝ → ℝ`, and every extreme point of `K` equals `loewnerElem u` for some
   `u ∈ [0, 1]` (via Hansen's splitting lemma
   `Matrix.IsOperatorMonotoneOn.exists_dividedDiff_split_Ioi`).
3. **Krein--Milman representation (`Matrix.exists_loewnerElem_integral_of_mem_loewnerSlice`):**
   by the Krein--Milman theorem and Prokhorov compactness of probability measures on `[0, 1]`,
   every `h ∈ K` is a probability-measure average of `{loewnerElem u : u ∈ [0, 1]}`.

## Main results

* `Matrix.loewnerElem` and `Matrix.isOperatorMonotoneOn_loewnerElem`: elementary normalized
  operator-monotone kernels on `[0, ∞)`.
* `Matrix.exists_loewnerElem_integral_of_mem_loewnerSlice`: Krein--Milman representation on
  `[0, ∞)`.

## References

* F. Hansen, *The fast track to Löwner's theorem*, Linear Algebra Appl. 438 (2013), 4557–4571.
* M. M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5, Theorem 5.9.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped Matrix ComplexOrder MatrixOrder ENNReal NNReal

namespace Matrix

/-! ### Elementary operator-monotone kernels -/

section ElementaryKernels

/-- Elementary normalized operator-monotone kernel on `[0, ∞)` parameterized by `u ∈ [0, 1]`,
extended by `0` on `(-∞, 0]`: `loewnerElem u t = t / ((1 - u) + u * t)` for `t > 0`. -/
noncomputable def loewnerElem (u t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t / ((1 - u) + u * t)

theorem loewnerElem_zero (u : ℝ) : loewnerElem u 0 = 0 := by simp [loewnerElem]

theorem loewnerElem_one (u : ℝ) : loewnerElem u 1 = 1 := by
  simp [loewnerElem, show ¬((1 : ℝ) ≤ 0) by norm_num]

theorem loewnerElem_of_nonpos (u : ℝ) {t : ℝ} (ht : t ≤ 0) : loewnerElem u t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem loewnerElem_denom_pos {u t : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (ht : 0 < t) :
    0 < (1 - u) + u * t := by
  rcases eq_or_lt_of_le hu.1 with rfl | hupos
  · simp
  · nlinarith [hu.2]

theorem continuous_loewnerElem_param (t : ℝ) :
    Continuous (fun u : Set.Icc (0 : ℝ) 1 ↦ loewnerElem u.val t) := by
  by_cases ht : t ≤ 0
  · simp only [loewnerElem, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
    exact continuous_const
  · have htpos : 0 < t := lt_of_not_ge ht
    simp only [loewnerElem, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
    refine continuous_const.div ?_ fun u ↦ (loewnerElem_denom_pos u.property htpos).ne'
    exact (continuous_const.sub continuous_subtypeVal).add
      (continuous_subtypeVal.mul continuous_const)

private theorem isOperatorMonotoneOn_loewnerElem_Ioo {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (loewnerElem v) := by
  have hc : 0 < (1 - v) / v := div_pos (sub_pos.mpr hv.2) hv.1
  have hbase : IsOperatorMonotoneOn (Set.Ici (0 : ℝ))
      (fun t : ℝ ↦ ((1 - v) / v ^ 2) * (-(t + (1 - v) / v)⁻¹) + v⁻¹) :=
    ((isOperatorMonotoneOn_neg_inv_add (I := Set.Ici (0 : ℝ)) (c := (1 - v) / v)
      fun t ht ↦ by have : 0 ≤ t := ht; linarith).const_mul
        (div_nonneg (sub_nonneg.mpr hv.2.le) (sq_nonneg v))).add_const v⁻¹
  refine hbase.congr fun t ht ↦ ?_
  have hv0 : v ≠ 0 := hv.1.ne'
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with rfl | htpos
  · simp only [loewnerElem, le_refl, ↓reduceIte, zero_add]
    have h1v : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
    field_simp [hv0, h1v]
    ring
  · simp only [loewnerElem, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr htpos))]
    have hden2 : 1 - v + v * t ≠ 0 := (loewnerElem_denom_pos ⟨hv.1.le, hv.2.le⟩ htpos).ne'
    have hsum : t + (1 - v) / v = (1 - v + v * t) / v := by field_simp [hv0]; ring
    rw [hsum]
    field_simp [hv0, hden2]
    ring

/-- For every `u ∈ [0, 1]`, the elementary kernel `loewnerElem u` is operator monotone on
`[0, ∞)`. -/
theorem isOperatorMonotoneOn_loewnerElem {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (loewnerElem u) := by
  have : (𝓝[Set.Ioo (0 : ℝ) 1] u).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo zero_ne_one])
  refine isOperatorMonotoneOn_of_tendsto (l := 𝓝[Set.Ioo 0 1] u) (f := loewnerElem)
    (eventually_mem_nhdsWithin.mono fun v hv ↦ isOperatorMonotoneOn_loewnerElem_Ioo hv)
    fun t _ ↦ ?_
  exact (continuousOn_iff_continuous_domRestrict.mpr (continuous_loewnerElem_param t) u hu).mono
    Set.Ioo_subset_Icc_self

/-- A nonnegative operator-monotone function on `(0, ∞)`, extended by `0` to `(-∞, 0]`, is operator
monotone on `[0, ∞)`: with `c` its right limit at `0`, it is the sum of `c • loewnerElem 1` and a
function which is continuous at `0`. -/
theorem IsOperatorMonotoneOn.extend_zero {q : ℝ → ℝ}
    (hq : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) q) (hq0 : ∀ t > 0, 0 ≤ q t) :
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ if t ≤ 0 then 0 else q t) := by
  have hbdd : 0 ∈ lowerBounds (q '' Set.Ioi 0) := by
    rintro _ ⟨t, ht, rfl⟩
    exact hq0 t ht
  set c : ℝ := sInf (q '' Set.Ioi 0)
  have hc : 0 ≤ c := le_csInf (Set.nonempty_Ioi.image q) hbdd
  have hlim : Tendsto q (𝓝[>] 0) (𝓝 c) := hq.monotoneOn.tendsto_nhdsGT ⟨0, hbdd⟩
  let r : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else q t + -c
  have hr {t : ℝ} (ht : 0 < t) : r t = q t + -c := ite_eq_right ht.not_ge
  have hrmon : IsOperatorMonotoneOn (Set.Ioi 0) r :=
    (hq.add_const (-c)).congr fun t ht ↦ (hr ht).symm
  have hrcont : ContinuousOn r (Set.Ici 0) := by
    intro t ht
    rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | ht
    · refine continuousWithinAt_Ioi_iff_Ici.mp ?_
      rw [ContinuousWithinAt, show r 0 = c + -c by simp [r]]
      exact (hlim.add_const (-c)).congr'
        (eventually_mem_nhdsWithin.mono fun t ht ↦ (hr ht).symm)
    · exact (hrmon.continuousOn_Ioi_of_Ioi.continuousAt (Ioi_mem_nhds ht)).continuousWithinAt
  refine ((hrmon.Ici_of_Ioi_continuousOn hrcont).add
    ((isOperatorMonotoneOn_loewnerElem ⟨zero_le_one, le_rfl⟩).const_mul hc)).congr fun t ht ↦ ?_
  rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | ht
  · simp [r, loewnerElem]
  · simp [hr ht, loewnerElem, ht.not_ge, ht.ne']

end ElementaryKernels

/-! ### Compact convex slice and its extreme points -/

section LoewnerSlice

/-- The compact convex slice of normalized operator-monotone functions on `[0, ∞)` extended by
`0` on `(-∞, 0)`. -/
def loewnerSlice : Set (ℝ → ℝ) :=
  {h : ℝ → ℝ | IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h ∧ h 0 = 0 ∧ h 1 = 1 ∧ ∀ x < 0, h x = 0}

private theorem convex_loewnerSlice : Convex ℝ loewnerSlice := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hh₁.1.const_mul ha).add (hh₂.1.const_mul hb)).congr fun x _ ↦ rfl
  · simp [hh₁.2.1, hh₂.2.1]
  · simp [hh₁.2.2.1, hh₂.2.2.1, hab]
  · intro x hx
    simp [hh₁.2.2.2 x hx, hh₂.2.2.2 x hx]

private theorem isCompact_loewnerSlice : IsCompact loewnerSlice := by
  have hsub : loewnerSlice ⊆ Set.pi Set.univ (fun x : ℝ ↦ Set.Icc (0 : ℝ) (max 1 x)) := by
    intro h hh x _
    by_cases hx0 : x < 0
    · rw [hh.2.2.2 x hx0]
      exact ⟨le_rfl, le_trans zero_le_one (le_max_left 1 x)⟩
    · have hx : 0 ≤ x := not_lt.mp hx0
      have hge0 : 0 ≤ h x := by
        rw [← hh.2.1]
        exact hh.1.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      refine ⟨hge0, ?_⟩
      by_cases hx1 : x ≤ 1
      · have hle1 : h x ≤ 1 := by
          rw [← hh.2.2.1]
          exact hh.1.monotoneOn (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr zero_le_one) hx1
        exact le_trans hle1 (le_max_left 1 x)
      · have hxgt : 1 < x := not_le.mp hx1
        have hslope := slope_antitone_of_opMon hh.1 hh.2.1
          (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by linarith)) hxgt.le
        dsimp only at hslope
        rw [hh.2.2.1, div_one] at hslope
        have hlex : h x ≤ x := (div_le_iff₀ (by linarith)).mp hslope |>.trans_eq (one_mul x)
        exact le_trans hlex (le_max_right 1 x)
  have hclosed : IsClosed loewnerSlice := by
    rw [← closure_subset_iff_isClosed]
    intro h hh
    have hnb : (𝓝 h ⊓ 𝓟 loewnerSlice).NeBot := mem_closure_iff_nhds.mp hh |> fun H ↦
      Filter.inf_principal_neBot_iff.mpr fun U hU ↦ H U hU
    have hpt : ∀ x : ℝ, Tendsto (fun g : ℝ → ℝ ↦ g x) (𝓝 h ⊓ 𝓟 loewnerSlice) (𝓝 (h x)) :=
      fun x ↦ ((continuous_apply x).tendsto h).mono_left inf_le_left
    have hev : ∀ᶠ g in 𝓝 h ⊓ 𝓟 loewnerSlice, g ∈ loewnerSlice :=
      Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ hg ↦ hg)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact isOperatorMonotoneOn_of_tendsto (hev.mono fun _ hg ↦ hg.1) fun x _ ↦ hpt x
    · exact tendsto_nhds_unique (hpt 0)
        (tendsto_const_nhds.congr' (hev.mono fun _ hg ↦ hg.2.1.symm))
    · exact tendsto_nhds_unique (hpt 1)
        (tendsto_const_nhds.congr' (hev.mono fun _ hg ↦ hg.2.2.1.symm))
    · intro x hx
      exact tendsto_nhds_unique (hpt x)
        (tendsto_const_nhds.congr' (hev.mono fun _ hg ↦ (hg.2.2.2 x hx).symm))
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- An operator-monotone function on `[0, ∞)` vanishing at `0` and `1` vanishes identically on
`[0, ∞)`. -/
theorem eq_zero_of_opMon_zero_one {p : ℝ → ℝ}
    (hp : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) p) (hp0 : p 0 = 0) (hp1 : p 1 = 0) :
    ∀ t ≥ 0, p t = 0 := by
  intro t ht
  have hge0 : 0 ≤ p t := by
    rw [← hp0]; exact hp.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  by_cases ht1 : t ≤ 1
  · have hle0 : p t ≤ 0 := by
      rw [← hp1]; exact hp.monotoneOn (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr zero_le_one) ht1
    linarith
  · have htgt : 1 < t := not_le.mp ht1
    have hslope := slope_antitone_of_opMon hp hp0
      (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by linarith)) htgt.le
    dsimp only at hslope
    rw [hp1, zero_div] at hslope
    have hle0 : p t ≤ 0 := (div_nonpos_iff.mp hslope).elim (fun h ↦ by linarith) (fun h ↦ h.1)
    linarith

/-- An extreme point `h` of `loewnerSlice` is an elementary kernel. If `α` is the parameter of
Hansen's splitting `h = (1 - g) + t g`, then extremality gives `t g = α h`, whence
`h = loewnerElem (1 - α)`. -/
private theorem exists_loewnerElem_eq_of_mem_extremePoints {h : ℝ → ℝ}
    (hh_ext : h ∈ loewnerSlice.extremePoints ℝ) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, loewnerElem u = h := by
  obtain ⟨hh_mon, hh0, hh1, hh_neg⟩ := hh_ext.1
  obtain ⟨α, hL, hR⟩ := hh_mon.exists_dividedDiff_split_Ioi hh0.ge hh1
  set g : ℝ → ℝ := fun t ↦ if t = 1 then α else (h t - 1) / (t - 1)
  have hg1 : g 1 = α := ite_eq_left rfl
  have hg {t : ℝ} (ht : t ≠ 1) : g t = (h t - 1) / (t - 1) := ite_eq_right ht
  -- for `t < 1`, both summands are nonnegative because `t ≤ h t ≤ 1`
  have hpos {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : 0 ≤ 1 - g t ∧ 0 ≤ t * g t := by
    have h1 : h t ≤ 1 := hh1 ▸ hh_mon.monotoneOn ht.le (Set.mem_Ici.mpr zero_le_one) ht1.le
    have h2 : t ≤ h t := by
      have := slope_antitone_of_opMon hh_mon hh0 ht (Set.mem_Ioi.mpr one_pos) ht1.le
      simpa [hh1, le_div_iff₀ ht] using this
    rw [hg ht1.ne]
    refine ⟨?_, mul_nonneg ht.le (div_nonneg_of_nonpos (by linarith) (by linarith))⟩
    rw [sub_nonneg, div_le_one_of_neg (by linarith)]
    linarith
  have hmin {t : ℝ} (ht : 0 < t) : 0 < min t (1 / 2) ∧ min t (1 / 2) < 1 :=
    ⟨lt_min ht one_half_pos, (min_le_right _ _).trans_lt one_half_lt_one⟩
  have hp₁ := hL.extend_zero fun t ht ↦ (hpos (hmin ht).1 (hmin ht).2).1.trans
    (hL.monotoneOn (hmin ht).1 ht (min_le_left _ _))
  have hp₂ := hR.extend_zero fun t ht ↦ (hpos (hmin ht).1 (hmin ht).2).2.trans
    (hR.monotoneOn (hmin ht).1 ht (min_le_left _ _))
  set p₁ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 1 - g t
  set p₂ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else t * g t
  have hp₁1 : p₁ 1 = 1 - α := by simp [p₁, hg1]
  have hp₂1 : p₂ 1 = α := by simp [p₂, hg1]
  have hp₁0 {t : ℝ} (ht : t ≤ 0) : p₁ t = 0 := ite_eq_left ht
  have hp₂0 {t : ℝ} (ht : t ≤ 0) : p₂ t = 0 := ite_eq_left ht
  have hα0 : 0 ≤ α := by
    simpa [hp₂1, hp₂0] using
      hp₂.monotoneOn Set.self_mem_Ici (Set.mem_Ici.mpr zero_le_one) zero_le_one
  have hα1 : 0 ≤ 1 - α := by
    simpa [hp₁1, hp₁0] using
      hp₁.monotoneOn Set.self_mem_Ici (Set.mem_Ici.mpr zero_le_one) zero_le_one
  have hsum (t : ℝ) : p₁ t + p₂ t = h t := by
    rcases le_or_gt t 0 with ht | ht
    · rw [hp₁0 ht, hp₂0 ht, add_zero]
      exact (ht.eq_or_lt.elim (fun h0 ↦ h0 ▸ hh0) (hh_neg t)).symm
    · simp only [p₁, p₂, ht.not_ge, ite_false]
      rcases eq_or_ne t 1 with rfl | ht1
      · rw [hg1, hh1]; ring
      · rw [hg ht1]
        field_simp [sub_ne_zero.mpr ht1]
        ring
  -- extremality, or the vanishing of one summand, gives `p₂ = α h`
  have hp₂h {t : ℝ} (ht : 0 < t) : p₂ t = α * h t := by
    rcases hα0.eq_or_lt with h0 | h0
    · rw [eq_zero_of_opMon_zero_one hp₂ (hp₂0 le_rfl) (hp₂1.trans h0.symm) t ht.le, ← h0, zero_mul]
    rcases hα1.eq_or_lt with h1 | h1
    · rw [← hsum, eq_zero_of_opMon_zero_one hp₁ (hp₁0 le_rfl) (hp₁1.trans h1.symm) t ht.le,
        zero_add, show α = 1 by linarith, one_mul]
    have hmem {a : ℝ} {p : ℝ → ℝ} (ha : 0 < a) (hp : IsOperatorMonotoneOn (Set.Ici 0) p)
        (hp0 : ∀ {t}, t ≤ 0 → p t = 0) (hp1 : p 1 = a) : a⁻¹ • p ∈ loewnerSlice :=
      ⟨(hp.const_mul (inv_nonneg.mpr ha.le)).congr fun _ _ ↦ rfl, by simp [hp0],
        by simp [hp1, ha.ne'], fun x hx ↦ by simp [hp0 hx.le]⟩
    have h2 := hh_ext.2 (hmem h0 hp₂ hp₂0 hp₂1) (hmem h1 hp₁ hp₁0 hp₁1)
      ⟨α, 1 - α, h0, h1, by ring, by
        ext x
        simp [h0.ne', h1.ne', ← hsum x, add_comm]⟩
    rw [← h2, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h0.ne']
  refine ⟨1 - α, ⟨hα1, by linarith⟩, ?_⟩
  ext t
  rcases le_or_gt t 0 with ht | ht
  · rw [loewnerElem_of_nonpos _ ht]
    exact (ht.eq_or_lt.elim (fun h0 ↦ h0 ▸ hh0) (hh_neg t)).symm
  · rcases eq_or_ne t 1 with rfl | ht1
    · rw [loewnerElem_one, hh1]
    · have h1 := hp₂h ht
      simp only [p₂, ht.not_ge, ite_false, hg ht1] at h1
      have hden := loewnerElem_denom_pos ⟨hα1, by linarith⟩ ht
      simp only [loewnerElem, ht.not_ge, ite_false]
      rw [div_eq_iff hden.ne']
      field_simp [sub_ne_zero.mpr ht1] at h1
      linarith

/-- **Krein--Milman representation on `[0, ∞)`:** every normalized operator-monotone function
`h ∈ loewnerSlice` is the average of the elementary kernels `loewnerElem u` against a Borel
probability measure on `[0, 1]`. -/
theorem exists_loewnerElem_integral_of_mem_loewnerSlice {h : ℝ → ℝ} (hh : h ∈ loewnerSlice) :
    ∃ ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      ∀ t : ℝ, h t = ∫ u : Set.Icc (0 : ℝ) 1, loewnerElem u.val t ∂(ν : Measure _) := by
  let Φ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) → (ℝ → ℝ) :=
    fun ν t ↦ ∫ u : Set.Icc (0 : ℝ) 1, loewnerElem u.val t ∂(ν : Measure _)
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun t ↦ ProbabilityMeasure.continuous_integral_of_compactSpace
      (⟨fun u ↦ loewnerElem u.val t, continuous_loewnerElem_param t⟩ :
        C(Set.Icc (0 : ℝ) 1, ℝ))
  have hrange_closed : IsClosed (Set.range Φ) := by
    have hcomp : IsCompact (Set.range Φ) := by
      rw [← Set.image_univ]; exact isCompact_univ.image hΦ_cont
    exact hcomp.isClosed
  have hrange_conv : Convex ℝ (Set.range Φ) := by
    rintro _ ⟨ν₁, rfl⟩ _ ⟨ν₂, rfl⟩ a b ha hb hab
    let m₁ : Measure (Set.Icc (0 : ℝ) 1) := ENNReal.ofReal a • (ν₁ : Measure (Set.Icc (0 : ℝ) 1))
    let m₂ : Measure (Set.Icc (0 : ℝ) 1) := ENNReal.ofReal b • (ν₂ : Measure (Set.Icc (0 : ℝ) 1))
    let m : Measure (Set.Icc (0 : ℝ) 1) := m₁ + m₂
    have hm₁_fin : IsFiniteMeasure m₁ := ⟨by
      simp only [m₁, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top⟩
    have hm₂_fin : IsFiniteMeasure m₂ := ⟨by
      simp only [m₂, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top⟩
    have hm_prob : IsProbabilityMeasure m := ⟨by
      simp only [m, m₁, m₂, add_apply, smul_apply, smul_eq_mul, measure_univ,
        mul_one]
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
    refine ⟨⟨m, hm_prob⟩, ?_⟩
    ext t
    have hint : ∀ μ : Measure (Set.Icc (0 : ℝ) 1), IsFiniteMeasure μ →
        Integrable (fun u : Set.Icc (0 : ℝ) 1 ↦ loewnerElem u.val t) μ := fun μ _ ↦
      (continuous_loewnerElem_param t).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ u : Set.Icc (0 : ℝ) 1, loewnerElem u.val t ∂m =
      a * (∫ u : Set.Icc (0 : ℝ) 1, loewnerElem u.val t ∂(ν₁ : Measure (Set.Icc (0 : ℝ) 1))) +
      b * (∫ u : Set.Icc (0 : ℝ) 1, loewnerElem u.val t ∂(ν₂ : Measure (Set.Icc (0 : ℝ) 1)))
    rw [integral_add_measure (hint m₁ hm₁_fin) (hint m₂ hm₂_fin),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    rfl
  have hextr_sub : loewnerSlice.extremePoints ℝ ⊆ Set.range Φ := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := exists_loewnerElem_eq_of_mem_extremePoints hg
    refine ⟨MeasureTheory.diracProba ⟨u, hu⟩, ?_⟩
    ext t
    change ∫ x : Set.Icc (0 : ℝ) 1, loewnerElem x.val t ∂(Measure.dirac ⟨u, hu⟩) = loewnerElem u t
    exact integral_dirac (fun x : Set.Icc (0 : ℝ) 1 ↦ loewnerElem x.val t) ⟨u, hu⟩
  have hsub : loewnerSlice ⊆ Set.range Φ := by
    rw [← closure_convexHull_extremePoints isCompact_loewnerSlice convex_loewnerSlice]
    exact closure_minimal (convexHull_min hextr_sub hrange_conv) hrange_closed
  obtain ⟨ν, hν⟩ := hsub hh
  exact ⟨ν, fun t ↦ (congrFun hν t).symm⟩

end LoewnerSlice

end Matrix
