/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.FunctionalCalculus.TraceCFC
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Determining the rank of the low band from three traces

Let `Z j` be the partition function at inverse temperature `j * T`.
Rescale the Boltzmann weights so that their first two power sums agree.
The common sum is the reciprocal purity of the thermal state. The excess
of the third power sum over the second controls both the distance of the
reciprocal purity to an integer and the separation between the low levels
and all other levels.

No target multiplicity, ground energy, or reference Hamiltonian is
needed. The estimates concern the entire list of energies with
multiplicity. If the excess is less than `1/8`, the nearest integer to
the reciprocal purity is the number of rescaled weights at least `1/2`.
The matrix statement uses the transfer generator `M = -H`.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder

noncomputable section

namespace ThermalSpectrum

variable {ι : Type*} [Fintype ι]

/-- Reciprocal purity in terms of the first and second traces. -/
def thermalRank (Z₁ Z₂ : ℝ) : ℝ := Z₁ ^ 2 / Z₂

/-- Excess in the Cauchy inequality for three consecutive traces, with
normalization chosen to count energy levels. -/
def traceExcess (Z₁ Z₂ Z₃ : ℝ) : ℝ :=
  thermalRank Z₁ Z₂ * (Z₁ * Z₃ / Z₂ ^ 2 - 1)

/-- Weighting the squared departure from one by the weight itself
uses just the first three power sums. -/
theorem sum_weighted_sq (w : ι → ℝ) :
    ∑ i, w i * (w i - 1) ^ 2 = (∑ i, w i ^ 3) - 2 * (∑ i, w i ^ 2) + ∑ i, w i := by
  have h (x : ℝ) : x * (x - 1) ^ 2 = x ^ 3 - 2 * x ^ 2 + x := by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum]

/-- At least one weight reaches one if the first and second power sums agree. -/
theorem exists_ge_one [Nonempty ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i)
    (h : ∑ i, q i ^ 2 = ∑ i, q i) : ∃ i, 1 ≤ q i := by
  by_contra! hlt
  have hu : ∑ i, q i ^ 2 < ∑ i, q i :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ by nlinarith [hlt i, hq i]
  exact hu.ne h

/-- The three rescaled power sums. -/
theorem scaled_sums {w : ι → ℝ} {a b d : ℝ} (hb : 0 < b)
    (h₁ : ∑ i, w i = a) (h₂ : ∑ i, w i ^ 2 = b) (h₃ : ∑ i, w i ^ 3 = d) :
    let q := fun i ↦ (a / b) * w i
    ∑ i, q i = thermalRank a b ∧ ∑ i, q i ^ 2 = thermalRank a b ∧
    ∑ i, q i * (q i - 1) ^ 2 = traceExcess a b d := by
  intro q
  have ha : ∑ i, q i = thermalRank a b := by
    simp only [q, ← mul_sum, h₁, thermalRank]
    ring
  have hq : ∑ i, q i ^ 2 = thermalRank a b := by
    simp only [q, mul_pow, ← mul_sum, h₂, thermalRank]
    field_simp
  have hd : ∑ i, q i ^ 3 = (a / b) ^ 3 * d := by
    simp only [q, mul_pow, ← mul_sum, h₃]
  refine ⟨ha, hq, ?_⟩
  rw [sum_weighted_sq, hd, hq, ha, traceExcess, thermalRank]
  field_simp
  ring

private theorem abs_round_le {x : ℝ} (hx : 0 ≤ x) (hd : x * (x - 1) ^ 2 < 1 / 8) :
    |2 * x - x ^ 2 - (if 1 / 2 ≤ x then 1 else 0)| ≤ 3 * (x * (x - 1) ^ 2) := by
  split_ifs with h
  · rw [show 2 * x - x ^ 2 - 1 = -((x - 1) ^ 2) by ring, abs_neg,
      abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (x - 1))]
  · have hs : x < 1 / 5 := by
      by_contra! hn
      have hh : 0 ≤ -4 * x ^ 2 + 6 * x - 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr (le_of_not_ge h))]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hh]
    have h₁ : 2 - x ≤ 3 * (x - 1) ^ 2 := by nlinarith [sq_nonneg (x - 1 / 5)]
    rw [sub_zero, abs_of_nonneg (by nlinarith : 0 ≤ 2 * x - x ^ 2)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hx]

/-- If the first two power sums agree, the distance of their value to the
number of weights of size at least one half is at most three times the excess.
The estimate also controls the total weight outside this set. -/
theorem rank_of_equal_sums [Nonempty ι] [DecidableEq ι] {q : ι → ℝ} {K ε : ℝ}
    (hq : ∀ i, 0 < q i) (h₁ : ∑ i, q i = K) (h₂ : ∑ i, q i ^ 2 = K)
    (h₃ : ∑ i, q i * (q i - 1) ^ 2 ≤ ε) (hε : ε < 1 / 8) :
    ∃ S : Finset ι, S.Nonempty ∧ |K - S.card| ≤ 3 * ε ∧
      (∀ i ∈ S, 1 / 2 ≤ q i ∧ (q i - 1) ^ 2 ≤ 2 * ε) ∧
      ∑ i ∈ Sᶜ, q i ≤ 4 * ε := by
  let S := univ.filter fun i ↦ 1 / 2 ≤ q i
  have mem (i : ι) : i ∈ S ↔ 1 / 2 ≤ q i := by simp [S]
  let z := fun i ↦ q i * (q i - 1) ^ 2
  have hz (i) : 0 ≤ z i := mul_nonneg (hq i).le (sq_nonneg _)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := exists_ge_one hq (h₂.trans h₁.symm)
    exact ⟨i, (mem i).mpr (by linarith)⟩
  · have hS : ∑ i, (if 1 / 2 ≤ q i then (1 : ℝ) else 0) = S.card := by
      rw [← sum_filter]
      simp [S]
    have he : K - S.card =
        ∑ i, (2 * q i - q i ^ 2 - (if 1 / 2 ≤ q i then 1 else 0)) := by
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, h₁, h₂, hS]
      ring
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hsmall (i) : z i < 1 / 8 :=
      ((single_le_sum (fun j _ ↦ hz j) (mem_univ i)).trans h₃).trans_lt hε
    exact (sum_le_sum fun i _ ↦ abs_round_le (hq i).le (hsmall i)).trans (by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left h₃ (by norm_num))
  · intro i hi
    have hi' := (mem i).1 hi
    have hzi : z i ≤ ε := (single_le_sum (fun j _ ↦ hz j) (mem_univ i)).trans h₃
    refine ⟨hi', ?_⟩
    unfold z at hzi
    nlinarith [mul_le_mul_of_nonneg_right hi' (sq_nonneg (q i - 1))]
  · have hf : ∑ i ∈ Sᶜ, z i ≤ ε := (sum_le_univ_sum_of_nonneg hz).trans h₃
    apply le_trans _ (mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ 4 by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    have hi' : q i < 1 / 2 := lt_of_not_ge fun h ↦ mem_compl.mp hi ((mem i).2 h)
    have hsq : 1 / 4 ≤ (q i - 1) ^ 2 := by nlinarith
    unfold z
    nlinarith [mul_le_mul_of_nonneg_left hsq (hq i).le]

/-- Three traces determine an isolated band. The energies are arbitrary
real numbers, listed with multiplicity. The separation is measured
from every level in the band. The last estimate bounds the
mass omitted when the Gibbs distribution is restricted to that band. -/
theorem exists_band_of_traceExcess [Nonempty ι] [DecidableEq ι] (E : ι → ℝ)
    {T g a b d : ℝ} (hT : 0 < T) (hg : 0 < g)
    (h₁ : ∑ i, Real.exp (-(T * E i)) = a)
    (h₂ : ∑ i, Real.exp (-(T * E i)) ^ 2 = b)
    (h₃ : ∑ i, Real.exp (-(T * E i)) ^ 3 = d)
    (he : traceExcess a b d ≤ Real.exp (-(T * g)) / 8) :
    ∃ S : Finset ι, S.Nonempty ∧
      |thermalRank a b - S.card| ≤ 3 / 8 * Real.exp (-(T * g)) ∧
      (∀ i ∈ S, ∀ j ∈ S, E j - E i ≤ 2 * Real.exp (-(T * g) / 2) / T) ∧
      (∀ i ∈ S, ∀ j ∉ S, E i + g ≤ E j) ∧
      (∑ i ∈ Sᶜ, Real.exp (-(T * E i))) / a ≤ Real.exp (-(T * g)) / 2 := by
  let w := fun i ↦ Real.exp (-(T * E i))
  have hw (i) : 0 < w i := Real.exp_pos _
  have ha : 0 < a := h₁ ▸ sum_pos (fun i _ ↦ hw i) univ_nonempty
  have hb : 0 < b := h₂ ▸ sum_pos (fun i _ ↦ pow_pos (hw i) 2) univ_nonempty
  have hK : 1 ≤ thermalRank a b := by
    refine (le_div_iff₀ hb).2 ?_
    have hwi (i) : w i ≤ a :=
      (single_le_sum (fun j _ ↦ (hw j).le) (mem_univ i)).trans_eq h₁
    rw [one_mul, ← h₂, sq a, ← h₁, mul_sum]
    exact sum_le_sum fun i _ ↦ by
      rw [h₁, sq]
      exact mul_le_mul_of_nonneg_right (hwi i) (hw i).le
  let q := fun i ↦ (a / b) * w i
  have hq (i) : 0 < q i := mul_pos (div_pos ha hb) (hw i)
  obtain ⟨h₄, h₅, h₆⟩ := scaled_sums hb h₁ h₂ h₃
  obtain ⟨S, hne, hcount, hin, hout⟩ :=
    rank_of_equal_sums hq h₄ h₅ (h₆.trans_le he)
      (div_lt_div_of_pos_right (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hT hg)))
        (by norm_num))
  have heq (i j) : Real.exp (T * (E j - E i)) * q j = q i := by
    simp only [q, w]
    rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    ring_nf
  refine ⟨S, hne, hcount.trans (by linarith), ?_, ?_, ?_⟩
  · intro i hi j hj
    let r := Real.exp (-(T * g) / 2)
    have hr : 0 ≤ r := (Real.exp_pos _).le
    have hr2 : r ^ 2 = Real.exp (-(T * g)) := by
      unfold r
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hclose (l) (hl : l ∈ S) : |q l - 1| ≤ r / 2 := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      linarith [(hin l hl).2]
    have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (T * (E j - E i))) (hq j).le
    rw [heq] at hu
    apply (le_div_iff₀ hT).2
    rw [mul_comm (E j - E i)]
    apply le_of_mul_le_mul_right _ (hq j)
    change T * (E j - E i) * q j ≤ 2 * r * q j
    nlinarith [(abs_le.mp (hclose i hi)).2, (abs_le.mp (hclose j hj)).1,
      mul_le_mul_of_nonneg_left (hin j hj).1 hr]
  · intro i hi j hj
    have hsmall : q j ≤ Real.exp (-(T * g)) / 2 :=
      (single_le_sum (fun l _ ↦ (hq l).le) (mem_compl.mpr hj)).trans
        (hout.trans (by linarith))
    have hsep : Real.exp (T * (E i - E j)) ≤ Real.exp (-(T * g)) := by
      apply le_of_mul_le_mul_right _ (hq i)
      rw [heq]
      linarith [mul_le_mul_of_nonneg_left (hin i hi).1 (Real.exp_pos (-(T * g))).le]
    apply le_of_mul_le_mul_left _ hT
    linarith [Real.exp_le_exp.mp hsep]
  · have hs : (∑ i ∈ Sᶜ, w i) / a * thermalRank a b = ∑ i ∈ Sᶜ, q i := by
      simp only [q, ← mul_sum, thermalRank]
      field_simp
    have hn : 0 ≤ (∑ i ∈ Sᶜ, w i) / a :=
      div_nonneg (sum_nonneg fun i _ ↦ (hw i).le) ha.le
    exact (le_mul_of_one_le_right hn hK).trans
      (hs.trans_le (hout.trans (by linarith)))

variable {𝕜 : Type*} [RCLike 𝕜] [DecidableEq ι]

/-- The trace of the transfer operator of a generator `M = -H`.
For Hermitian `M` its imaginary part vanishes. -/
def heatTrace (M : Matrix ι ι 𝕜) (t : ℝ) : ℝ :=
  RCLike.re (NormedSpace.exp (t • M)).trace

/-- The heat trace counts the eigenvalues with multiplicity. -/
theorem heatTrace_eq_sum [Nonempty ι] {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (t : ℝ) :
    heatTrace M t = ∑ i, Real.exp (t * hM.eigenvalues i) := by
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := {
    norm_smul_le := fun x A ↦ by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]
  }
  unfold heatTrace
  rw [← CFC.real_exp_eq_normedSpace_exp (hM.smul (IsSelfAdjoint.all t)).isSelfAdjoint,
    ← cfc_comp_smul t Real.exp M, hM.cfc_eq]
  exact hM.trace_cfc_eq_sum_re _

/-- Power sums of the Gibbs weights give the traces at integer multiples of the time. -/
theorem sum_pow_eq_heatTrace [Nonempty ι] {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (T : ℝ)
    (n : ℕ) : ∑ i, Real.exp (T * hM.eigenvalues i) ^ n = heatTrace M (n * T) := by
  simp only [heatTrace_eq_sum hM, mul_assoc, Real.exp_natCast_mul]

/-- The test applied directly to a real symmetric or complex Hermitian
transfer generator `M = -H`. Its three inputs are traces at inverse
temperatures `T`, `2 * T` and `3 * T`. If all levels belong to the band,
the assertion about the remaining spectrum is vacuous. -/
theorem exists_band_of_three_traces [Nonempty ι]
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) {T g : ℝ} (hT : 0 < T) (hg : 0 < g)
    (he : traceExcess (heatTrace M T) (heatTrace M (2 * T)) (heatTrace M (3 * T)) ≤
      Real.exp (-(T * g)) / 8) :
    ∃ S : Finset ι, S.Nonempty ∧
      |thermalRank (heatTrace M T) (heatTrace M (2 * T)) -
        S.card| ≤ 3 / 8 * Real.exp (-(T * g)) ∧
      (∀ i ∈ S, ∀ j ∈ S, -hM.eigenvalues j - -hM.eigenvalues i ≤
        2 * Real.exp (-(T * g) / 2) / T) ∧
      (∀ i ∈ S, ∀ j ∉ S, -hM.eigenvalues i + g ≤ -hM.eigenvalues j) ∧
      (∑ i ∈ Sᶜ, Real.exp (T * hM.eigenvalues i)) / heatTrace M T ≤
        Real.exp (-(T * g)) / 2 := by
  have h₂ := sum_pow_eq_heatTrace hM T 2
  have h₃ := sum_pow_eq_heatTrace hM T 3
  simp only [Nat.cast_ofNat] at h₂ h₃
  simpa only [mul_neg, neg_neg] using exists_band_of_traceExcess
    (fun i ↦ -hM.eigenvalues i) hT hg (by simp [heatTrace_eq_sum hM])
      (by simpa only [mul_neg, neg_neg] using h₂) (by simpa only [mul_neg, neg_neg] using h₃) he

end ThermalSpectrum
