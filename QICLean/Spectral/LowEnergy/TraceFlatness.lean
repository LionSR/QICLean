/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.LowEnergy.TraceRank

/-!
# A converse to the three-trace test

For positive weights `w`, ask how well a multiple of `w` approximates
the indicator of a nonempty set. Use squared error on the set and total
weight off the set. This allows an arbitrary common energy shift and
does not require the number of levels to be fixed in advance.

The first three power sums determine the minimum error up to absolute
constants in the small error regime. All sufficiently good choices give
the same set, including when its cardinality is large.
-/

@[expose] public section

open Finset

noncomputable section

namespace ThermalSpectrum

variable {ι : Type*} [Fintype ι]

/-- Squared deviations inside the proposed band, plus the total weight outside. -/
def bandError [DecidableEq ι] (y : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i, if i ∈ S then (y i - 1) ^ 2 else y i

/-- The scale at which the first two power sums agree. -/
def bandScale (w : ι → ℝ) : ℝ := (∑ i, w i) / ∑ i, w i ^ 2

/-- Weights at least half the mean under sampling proportional to the weights. -/
def thermalBand (w : ι → ℝ) : Finset ι :=
  univ.filter fun i ↦ 1 / 2 ≤ bandScale w * w i

/-- The three-trace excess for a list of weights. -/
def weightExcess (w : ι → ℝ) : ℝ :=
  traceExcess (∑ i, w i) (∑ i, w i ^ 2) (∑ i, w i ^ 3)

theorem weightExcess_scale (w : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    weightExcess (fun i ↦ a * w i) = weightExcess w := by
  simp only [weightExcess, traceExcess, thermalRank, mul_pow, ← mul_sum]
  field_simp

theorem thermalBand_scale (w : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    thermalBand (fun i ↦ a * w i) = thermalBand w := by
  have he (i) : bandScale (fun j ↦ a * w j) * (a * w i) = bandScale w * w i := by
    simp only [bandScale, mul_pow, ← mul_sum]
    field_simp
  ext i
  simp [thermalBand, he]

variable [Nonempty ι] [DecidableEq ι] {w : ι → ℝ}

/-- The choice made using just the first two moments has error bounded
by four times the excess computed from all three. -/
theorem canonical_band_error (hw : ∀ i, 0 < w i) :
    (thermalBand w).Nonempty ∧
      bandError (fun i ↦ bandScale w * w i) (thermalBand w) ≤ 4 * weightExcess w := by
  have ha := sum_pos (s := univ) (fun i _ ↦ hw i) univ_nonempty
  have hb := sum_pos (s := univ) (fun i _ ↦ pow_pos (hw i) 2) univ_nonempty
  obtain ⟨h₁, h₂, h₃⟩ := scaled_sums hb (w := w) rfl rfl rfl
  let q := fun i ↦ bandScale w * w i
  have hq (i) : 0 < q i := mul_pos (div_pos ha hb) (hw i)
  have hm (i) : i ∈ thermalBand w ↔ 1 / 2 ≤ q i := by simp [thermalBand, q]
  constructor
  · obtain ⟨i, hi⟩ := exists_ge_one hq (h₂.trans h₁.symm)
    exact ⟨i, (hm i).mpr (by linarith)⟩
  · change (∑ i, if i ∈ thermalBand w then (q i - 1) ^ 2 else q i) ≤ 4 * weightExcess w
    have he : weightExcess w = ∑ i, q i * (q i - 1) ^ 2 := h₃.symm
    rw [he, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    split_ifs with h
    · nlinarith [mul_le_mul_of_nonneg_right ((hm i).mp h) (sq_nonneg (q i - 1))]
    · have hsmall : q i < 1 / 2 := lt_of_not_ge (mt (hm i).mpr h)
      have hh : 1 / 4 ≤ (q i - 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hh (hq i).le]

omit [DecidableEq ι] in
/-- The excess is bounded by the weighted error about any choice of
common height, with the cube of the change of scale. The difference
is a nonnegative multiple of the square of the change in mean. -/
theorem weightExcess_le_variance (hw : ∀ i, 0 < w i) :
    weightExcess w ≤ bandScale w ^ 3 * ∑ i, w i * (w i - 1) ^ 2 := by
  let a := ∑ i, w i
  let b := ∑ i, w i ^ 2
  have ha : 0 < a := sum_pos (fun i _ ↦ hw i) univ_nonempty
  have hb : 0 < b := sum_pos (fun i _ ↦ pow_pos (hw i) 2) univ_nonempty
  have he : bandScale w ^ 3 * (∑ i, w i * (w i - 1) ^ 2) - weightExcess w =
      a ^ 2 * (a - b) ^ 2 / b ^ 3 := by
    rw [sum_weighted_sq, weightExcess, traceExcess, thermalRank, bandScale]
    change (a / b) ^ 3 * ((∑ i, w i ^ 3) - 2 * b + a) -
      a ^ 2 / b * (a * (∑ i, w i ^ 3) / b ^ 2 - 1) = _
    field_simp
    ring
  rw [← sub_nonneg, he]
  positivity

private theorem scale_bounds {S : Finset ι} (hw : ∀ i, 0 < w i) (hS : S.Nonempty)
    (h : bandError w S ≤ 1 / 16) :
    4 / 5 ≤ bandScale w ∧ bandScale w ≤ 2 ∧
      (∀ i ∈ S, 3 / 4 ≤ w i ∧ w i ≤ 5 / 4) ∧ (∀ i ∉ S, w i ≤ 1 / 16) := by
  let d (i : ι) := if i ∈ S then (w i - 1) ^ 2 else w i
  have hn (i) : 0 ≤ d i := by
    unfold d
    split
    · exact sq_nonneg _
    · exact (hw i).le
  have hd (i) : d i ≤ 1 / 16 :=
    (single_le_sum (fun j _ ↦ hn j) (mem_univ i)).trans h
  have hi (i) (hi : i ∈ S) : 3 / 4 ≤ w i ∧ w i ≤ 5 / 4 := by
    have hu := hd i
    rw [show d i = (w i - 1) ^ 2 from ite_eq_left hi] at hu
    constructor <;> nlinarith
  have ho (i) (ho : i ∉ S) : w i ≤ 1 / 16 := by simpa [d, ho] using hd i
  have hb := sum_pos (s := univ) (fun i _ ↦ pow_pos (hw i) 2) univ_nonempty
  refine ⟨(le_div_iff₀ hb).mpr ?_, (div_le_iff₀ hb).mpr ?_, hi, ho⟩
  · rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have h' : w i ≤ 5 / 4 := if h₁ : i ∈ S then (hi i h₁).2 else by linarith [ho i h₁]
    nlinarith [hw i]
  · obtain ⟨j, hj⟩ := hS
    have h₁ : 3 / 4 ≤ ∑ i, w i :=
      (hi j hj).1.trans (single_le_sum (fun i _ ↦ (hw i).le) (mem_univ j))
    have h₂ : (3 / 4 : ℝ) * (∑ i, w i) ≤ (∑ i, w i ^ 2) + ∑ i, d i := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ ↦ ?_
      unfold d
      split_ifs with he
      · nlinarith [(hi i he).1, hw i]
      · nlinarith [hw i]
    change ∑ i, d i ≤ 1 / 16 at h
    linarith

/-- A nonempty band with small error is uniquely determined by the weights
up to a common scale. This holds for arbitrary finite multiplicities. -/
theorem band_eq_of_error_le {S : Finset ι} {a : ℝ} (hw : ∀ i, 0 < w i)
    (hS : S.Nonempty) (ha : 0 < a) (h : bandError (fun i ↦ a * w i) S ≤ 1 / 16) :
    S = thermalBand w := by
  rw [← thermalBand_scale w ha]
  obtain ⟨hl, hu, hi, ho⟩ := scale_bounds (fun i ↦ mul_pos ha (hw i)) hS h
  ext i
  rw [thermalBand, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · intro hx
    nlinarith [(hi i hx).1, mul_pos ha (hw i)]
  · intro hx
    by_contra hy
    nlinarith [ho i hy, mul_pos ha (hw i)]

/-- Conversely any nonempty band with error at most `1/16` bounds the
excess by ten times that error, uniformly in the rank and the dimension. -/
theorem weightExcess_le_bandError {S : Finset ι} {a : ℝ} (hw : ∀ i, 0 < w i)
    (hS : S.Nonempty) (ha : 0 < a) (h : bandError (fun i ↦ a * w i) S ≤ 1 / 16) :
    weightExcess w ≤ 10 * bandError (fun i ↦ a * w i) S := by
  let y (i : ι) := a * w i
  have hy (i) : 0 < y i := mul_pos ha (hw i)
  obtain ⟨hl, hu, hi, ho⟩ := scale_bounds hy hS h
  rw [← weightExcess_scale w ha]
  refine (weightExcess_le_variance hy).trans ?_
  have hp : bandScale y ^ 3 ≤ 8 := (pow_le_pow_left₀ (by linarith) hu 3).trans (by norm_num)
  refine (mul_le_mul_of_nonneg_right hp (sum_nonneg fun i _ ↦
    mul_nonneg (hy i).le (sq_nonneg _))).trans ?_
  unfold bandError
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  change 8 * (y i * (y i - 1) ^ 2) ≤ 10 * (if i ∈ S then (y i - 1) ^ 2 else y i)
  split_ifs with he
  · nlinarith [mul_le_mul_of_nonneg_right (hi i he).2 (sq_nonneg (y i - 1))]
  · have hh : (y i - 1) ^ 2 ≤ 1 := by nlinarith [ho i he, hy i]
    nlinarith [mul_le_mul_of_nonneg_left hh (hy i).le, hy i]

/-- An energy window with small squared width and small total Gibbs
tail passes the three-trace test. The reference energy need only be
a lower bound on the levels in the proposed window. -/
theorem weightExcess_le_of_window (E : ι → ℝ) {S : Finset ι} (hS : S.Nonempty)
    {T u Δ : ℝ} (hT : 0 < T) (hE : ∀ i ∈ S, u ≤ E i ∧ E i ≤ u + Δ)
    {ε : ℝ} (hε : S.card * (T * Δ) ^ 2 + (∑ i ∈ Sᶜ, Real.exp (-(T * (E i - u)))) ≤ ε)
    (hs : ε ≤ 1 / 16) :
    S = thermalBand (fun i ↦ Real.exp (-(T * E i))) ∧
    weightExcess (fun i ↦ Real.exp (-(T * E i))) ≤ 10 * ε := by
  let w (i : ι) := Real.exp (-(T * E i))
  have hw (i) : 0 < w i := Real.exp_pos _
  let a := Real.exp (T * u)
  have ha : 0 < a := Real.exp_pos _
  have hid (i : ι) : a * w i = Real.exp (-(T * (E i - u))) := by
    unfold a w
    rw [← Real.exp_add]
    ring_nf
  have he : bandError (fun i ↦ a * w i) S ≤ ε := by
    simp only [bandError, hid]
    rw [← sum_add_sum_compl S]
    apply le_trans _ hε
    refine add_le_add ?_ ?_
    · rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun i hi ↦ ?_
      rw [ite_eq_left hi, ← neg_sq, neg_sub]
      have h₁ : 0 ≤ T * (E i - u) := mul_nonneg hT.le (sub_nonneg.mpr (hE i hi).1)
      have h₂ : T * (E i - u) ≤ T * Δ :=
        mul_le_mul_of_nonneg_left (by linarith [(hE i hi).2]) hT.le
      exact pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h₁)))
        (by linarith [Real.add_one_le_exp (-(T * (E i - u)))]) 2
    · exact le_of_eq (sum_congr rfl fun i hi ↦ by rw [ite_eq_right (mem_compl.mp hi)])
  exact ⟨band_eq_of_error_le hw hS ha (he.trans hs),
    (weightExcess_le_bandError hw hS ha (he.trans hs)).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))⟩

end ThermalSpectrum
