/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Pointwise repair of trace-norm centers

A family of positive blocks with a common marginal can be compared to
scalar multiples of that marginal. A single probability vector repairs
an arbitrary real center independently of the size and entries of the
blocks. The proof first corrects the total mass uniformly, then clips and
renormalizes the trace-one center without increasing the error.
-/

open scoped Matrix ComplexOrder
open Finset

noncomputable section

namespace Matrix

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n]

/-- Subtracting the uniform mean from a family of matrices increases its
sum of nuclear norms by at most twice one minus the reciprocal cardinality. -/
theorem sum_rectangularTraceNorm_sub_mean_le [Nonempty ι]
    (H : ι → Matrix m n ℂ) :
    (∑ i, rectangularTraceNorm
      (H i - ((Fintype.card ι : ℝ)⁻¹ : ℂ) • ∑ j, H j)) ≤
      (2 * (1 - (Fintype.card ι : ℝ)⁻¹)) * ∑ i, rectangularTraceNorm (H i) := by
  classical
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by
    change (0 : ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast (Fintype.card_pos (α := ι))
  let t (i : ι) := rectangularTraceNorm (H i)
  have hpoint (i : ι) :
      rectangularTraceNorm (H i - (d⁻¹ : ℂ) • ∑ j, H j) ≤
        d⁻¹ * (d * t i + ∑ j, t j - 2 * t i) := by
    have hmean : H i - (d⁻¹ : ℂ) • ∑ j, H j = (d⁻¹ : ℂ) • ∑ j, (H i - H j) := by
      have hscale : (d⁻¹ : ℂ) * (Fintype.card ι : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ hd.ne'
      rw [sum_sub_distrib, sum_const, card_univ, smul_sub, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, hscale, one_smul]
    rw [hmean, rectangularTraceNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd.le]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
    refine (rectangularTraceNorm_sum_le univ _).trans ?_
    calc
      _ ≤ ∑ j, (t i + t j - if j = i then 2 * t i else 0) := by
        apply sum_le_sum
        intro j _
        by_cases hij : j = i
        · subst j
          simp [two_mul]
        · rw [ite_eq_right hij, sub_zero, sub_eq_add_neg]
          have hneg : rectangularTraceNorm (-H j) = t j := by
            rw [← neg_one_smul ℂ, rectangularTraceNorm_smul, norm_neg, norm_one, one_mul]
          simpa only [hneg, t] using rectangularTraceNorm_add_le (H i) (-H j)
      _ = _ := by
        simp [sum_sub_distrib, sum_add_distrib, d]
  change (∑ i, rectangularTraceNorm (H i - (d⁻¹ : ℂ) • ∑ j, H j)) ≤
    (2 * (1 - d⁻¹)) * ∑ i, t i
  refine (sum_le_sum fun i _ ↦ hpoint i).trans_eq ?_
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ]
  rw [nsmul_eq_mul]
  change d⁻¹ * (d * (∑ i, t i) + d * (∑ i, t i) - 2 * (∑ i, t i)) = _
  field_simp
  ring

/-- Uniformly shift a real vector to total mass one. -/
def uniformMassCorrection (p : ι → ℝ) (i : ι) : ℝ :=
  p i + (1 - ∑ j, p j) / Fintype.card ι

/-- The uniform mass correction sums to one. -/
theorem sum_uniformMassCorrection [Nonempty ι] (p : ι → ℝ) :
    ∑ i, uniformMassCorrection p i = 1 := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [uniformMassCorrection, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- Clip negative coordinates and divide by the total positive mass. -/
def clipNormalize (p : ι → ℝ) (i : ι) : ℝ :=
  max 0 (p i) / ∑ j, max 0 (p j)

private theorem one_le_positive_mass {p : ι → ℝ} (hp : ∑ i, p i = 1) :
    1 ≤ ∑ j, max 0 (p j) := by
  rw [← hp]
  exact sum_le_sum fun i _ ↦ le_max_right _ _

/-- Clipping and normalizing a real trace-one vector produces a
probability vector. -/
theorem clipNormalize_is_probability {p : ι → ℝ} (hp : ∑ i, p i = 1) :
    (∀ i, 0 ≤ clipNormalize p i) ∧ ∑ i, clipNormalize p i = 1 := by
  have hpos := zero_lt_one.trans_le (one_le_positive_mass hp)
  refine ⟨fun i ↦ div_nonneg (le_max_left _ _) hpos.le, ?_⟩
  simp only [clipNormalize, ← sum_div, div_self hpos.ne']

/-- For positive blocks and a positive common reference matrix, clipping
and normalization of a trace-one center cannot increase the sum of errors.
The blocks need not sum to the common reference for this step. -/
theorem sum_rectangularTraceNorm_sub_clipNormalize_le
    {p : ι → ℝ} (hp : ∑ i, p i = 1) {A : ι → Matrix n n ℂ}
    (hA : ∀ i, (A i).PosSemidef) {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    (∑ i, rectangularTraceNorm (A i - (clipNormalize p i : ℂ) • R)) ≤
      ∑ i, rectangularTraceNorm (A i - (p i : ℂ) • R) := by
  have hs := one_le_positive_mass hp
  have hr := rectangularTraceNorm_eq_re_trace_of_posSemidef hR
  let q := clipNormalize p
  have hq : ∑ i, q i = 1 := (clipNormalize_is_probability hp).2
  change (∑ i, rectangularTraceNorm (A i - (q i : ℂ) • R)) ≤ _
  calc
    _ ≤ ∑ i, (rectangularTraceNorm (A i - (p i : ℂ) • R) + (p i - q i) * R.trace.re) := by
      refine sum_le_sum fun i _ ↦ ?_
      by_cases hi : 0 ≤ p i
      · have hqi : q i ≤ p i := by
          simp only [q, clipNormalize, max_eq_right hi]
          exact div_le_self hi hs
        have heq : A i - (q i : ℂ) • R =
            (A i - (p i : ℂ) • R) + ((p i - q i : ℝ) : ℂ) • R := by
          push_cast
          rw [sub_smul]
          abel
        rw [heq]
        exact (rectangularTraceNorm_add_le _ _).trans_eq (by
          rw [rectangularTraceNorm_smul, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr hqi), hr])
      · have hqi : q i = 0 := by simp [q, clipNormalize, max_eq_left (le_of_not_ge hi)]
        have hAi : (A i - (p i : ℂ) • R).PosSemidef := by
          have hps : (A i + (-p i : ℝ) • R).PosSemidef :=
            (hA i).add (hR.smul (by linarith))
          have hsmul : (-p i : ℝ) • R = ((-p i : ℝ) : ℂ) • R := by
            ext a b
            simp [Matrix.smul_apply, Complex.real_smul]
          rw [sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg, ← hsmul]
          exact hps
        rw [hqi, Complex.ofReal_zero, zero_smul, sub_zero,
          rectangularTraceNorm_eq_re_trace_of_posSemidef (hA i),
          rectangularTraceNorm_eq_re_trace_of_posSemidef hAi]
        simp only [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        linarith
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, hp, hq, sub_self, zero_mul, add_zero]

/-- The probability repair uses only the original real center, not the
matrix size or the measured input. -/
def simplexTraceRepair (p : ι → ℝ) : ι → ℝ :=
  clipNormalize (uniformMassCorrection p)

/-- The repaired center has nonnegative entries of total mass one. -/
theorem simplexTraceRepair_is_probability [Nonempty ι] (p : ι → ℝ) :
    (∀ i, 0 ≤ simplexTraceRepair p i) ∧ ∑ i, simplexTraceRepair p i = 1 :=
  clipNormalize_is_probability (sum_uniformMassCorrection p)

/-- The deterministic probability center simultaneously repairs any family of
positive blocks with their common marginal, at a cost of at most
`2(1 - 1/n)` times the error of the original real center. -/
theorem sum_rectangularTraceNorm_sub_simplexTraceRepair_le [Nonempty ι]
    (p : ι → ℝ) {R : Matrix n n ℂ} (hR : R.PosSemidef)
    (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).PosSemidef) (htotal : (∑ i, A i) = R) :
    (∑ i, rectangularTraceNorm (A i - (simplexTraceRepair p i : ℂ) • R)) ≤
      (2 * (1 - (Fintype.card ι : ℝ)⁻¹)) * ∑ i, rectangularTraceNorm (A i - (p i : ℂ) • R) := by
  let p' := uniformMassCorrection p
  have hp' : ∑ i, p' i = 1 := sum_uniformMassCorrection p
  refine (sum_rectangularTraceNorm_sub_clipNormalize_le hp' hA hR).trans ?_
  let H (i : ι) := A i - (p i : ℂ) • R
  have hsum : (∑ i, H i) = ((1 - ∑ i, p i : ℝ) : ℂ) • R := by
    simp only [H, sum_sub_distrib, ← sum_smul, ← Complex.ofReal_sum, htotal, Complex.ofReal_sub,
      Complex.ofReal_one, sub_smul, one_smul]
  have hid (i : ι) : A i - (p' i : ℂ) • R =
      H i - ((Fintype.card ι : ℝ)⁻¹ : ℂ) • ∑ j, H j := by
    rw [hsum, smul_smul]
    simp only [p', uniformMassCorrection, div_eq_mul_inv, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_inv, add_smul, H]
    rw [mul_comm ((Fintype.card ι : ℝ) : ℂ)⁻¹]
    abel
  simpa only [← hid, H] using sum_rectangularTraceNorm_sub_mean_le H

/-- For any probability center, concentrating a positive marginal in a
least-weighted slot gives an error at least the universal repair factor
times the error of the zero center. The slot may depend on the center. -/
theorem exists_pure_slot_trace_repair_lower_bound [Nonempty ι]
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    ∃ A : ι → Matrix n n ℂ, (∀ i, (A i).PosSemidef) ∧ (∑ i, A i) = R ∧
      (∑ i, rectangularTraceNorm (A i)) = rectangularTraceNorm R ∧
      (2 * (1 - (Fintype.card ι : ℝ)⁻¹)) * rectangularTraceNorm R ≤
        ∑ i, rectangularTraceNorm (A i - (q i : ℂ) • R) := by
  classical
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hi : ∃ i, q i ≤ (Fintype.card ι : ℝ)⁻¹ := by
    by_contra! h
    have hh := sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ h i)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hd, hs, lt_self_iff_false] at hh
  obtain ⟨i, hi⟩ := hi
  let A (j : ι) := if j = i then R else 0
  have hAi : ∀ j, (A j).PosSemidef := by
    intro j
    by_cases h : j = i <;> simp [A, h, hR, PosSemidef.zero]
  have hsum : ∑ j, A j = R := by simp [A]
  have hnorm : (∑ j, rectangularTraceNorm (A j)) = rectangularTraceNorm R := by
    simp only [A, apply_ite, rectangularTraceNorm_zero, sum_ite_eq', mem_univ, ite_true]
  refine ⟨A, hAi, hsum, hnorm, ?_⟩
  have hqi : q i ≤ 1 := hs ▸ single_le_sum (fun j _ ↦ hq j) (mem_univ i)
  have heq (j : ι) : rectangularTraceNorm (A j - (q j : ℂ) • R) =
      (q j + if j = i then 1 - 2 * q i else 0) * rectangularTraceNorm R := by
    by_cases h : j = i
    · subst j
      have hh : A i - (q i : ℂ) • R = ((1 - q i : ℝ) : ℂ) • R := by
        simp [A, Complex.ofReal_sub, sub_smul]
      rw [hh, rectangularTraceNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hqi), ite_eq_left rfl]
      ring
    · rw [show A j = 0 by simp [A, h], zero_sub, ← neg_smul, rectangularTraceNorm_smul,
        norm_neg, Complex.norm_real, Real.norm_of_nonneg (hq j), ite_eq_right h, add_zero]
  simp_rw [heq]
  rw [← sum_mul, sum_add_distrib, hs]
  simp only [sum_ite_eq', mem_univ, ite_true]
  apply mul_le_mul_of_nonneg_right _ (rectangularTraceNorm_nonneg R)
  linarith

end Matrix
