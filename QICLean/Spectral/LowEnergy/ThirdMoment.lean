/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.LowEnergy.TraceFlatness
import Mathlib.Topology.Order.IntermediateValue

/-!
# The cost of changing the thermal rank

At fixed first and second moments, a minimizing list for the third moment
has `⌊K⌋` equal positive weights, at most one smaller positive weight
and zeros, where `K` is the reciprocal purity. This is the lower bound in
Sakai and Iwata, arXiv:1605.00019v2, Theorem 1, (244) and (246), for
orders two and three. The directions in the proof differ from those
in the statement, as detailed in `docs/paper-gaps/si16_third_moment.tex`.
A nonnegative remainder measures the distance of each weight from the
three allowed values.

The main inequality works with a single constraint on the sum of
`2x - x²`. It counts the weights on one side of a threshold and uses
the integrality of this count. In particular a continuous change of
reciprocal purity through two consecutive integers has a positive
minimum cost in the three-trace excess.
-/

@[expose] public section

open Finset

noncomputable section

namespace ThermalSpectrum

/-- Remainder for a residual weight `t` in units of the common full weight. -/
def thirdRemainder (t x : ℝ) : ℝ :=
  if t ≤ x then (x - t) * (x - 1) ^ 2
  else x * (t - x) * (3 - 2 * t - (2 - t) * x) / (2 - t)

variable {t x : ℝ}

private theorem factor_pos (ht : t < 1) (hx : x < t) :
    0 < 3 - 2 * t - (2 - t) * x := by
  nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < 2 - t by linarith), sq_nonneg (1 - t)]

theorem thirdRemainder_nonneg (ht : t < 1) (hx : 0 ≤ x) : 0 ≤ thirdRemainder t x := by
  unfold thirdRemainder
  split_ifs with h
  · exact mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)
  · have h' := lt_of_not_ge h
    exact div_nonneg (mul_nonneg (mul_nonneg hx (sub_nonneg.mpr h'.le))
      (factor_pos ht h').le) (by linarith)

/-- Only a zero, a full weight or the residual weight can give equality. -/
theorem thirdRemainder_eq_zero (h₀ : 0 < t) (ht : t < 1) :
    thirdRemainder t x = 0 ↔ x = 0 ∨ x = t ∨ x = 1 := by
  unfold thirdRemainder
  split_ifs with h
  · simp only [mul_eq_zero, sub_eq_zero, sq_eq_zero_iff]
    constructor
    · exact Or.inr
    · rintro (he | he | he)
      · exact False.elim (by linarith)
      · exact .inl he
      · exact .inr he
  · have h' := lt_of_not_ge h
    have hu := factor_pos ht h'
    have h₁ : 0 < t - x := sub_pos.mpr h'
    have h₂ : 0 < 2 - t := by linarith
    simp [div_eq_zero_iff, hu.ne', h₁.ne', h₂.ne', h'.ne, (h'.trans ht).ne]

private theorem weighted_round (ht : 0 < t) (ht' : t < 1) (hx : 0 ≤ x) :
    let b : ℝ := if t ≤ x then 1 else 0
    let r := 2 * x - x ^ 2
    let z := x * (x - 1) ^ 2 - thirdRemainder t x
    t * (b - r) ≤ z ∧ (1 - t) ^ 2 * (r - b) ≤ (2 - t) * z := by
  dsimp only
  unfold thirdRemainder
  have ht₂ : 0 < 2 - t := by linarith
  split_ifs with h
  · rw [show x * (x - 1) ^ 2 - (x - t) * (x - 1) ^ 2 = t * (x - 1) ^ 2 by ring]
    constructor
    · exact le_of_eq (by ring)
    · apply le_trans _ (mul_nonneg ht₂.le (mul_nonneg ht.le (sq_nonneg _)))
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith [sq_nonneg (x - 1)])
  · have he : x * (x - 1) ^ 2 - x * (t - x) * (3 - 2 * t - (2 - t) * x) / (2 - t) =
        (1 - t) ^ 2 * (2 * x - x ^ 2) / (2 - t) := by
      field_simp
      ring
    have hr : 0 ≤ 2 * x - x ^ 2 := by nlinarith
    rw [he, sub_zero, mul_div_cancel₀ _ ht₂.ne']
    exact ⟨le_trans (mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith))
      (div_nonneg (mul_nonneg (sq_nonneg _) hr) ht₂.le), le_rfl⟩

variable {ι : Type*} [Fintype ι] {y : ι → ℝ} {n : ℕ}

/-- An integral count forces a lower bound for the cubic sum. Only
the sum of `2y - y²` is prescribed. -/
theorem cubic_lower (hy : ∀ i, 0 ≤ y i) (ht : 0 < t) (ht' : t < 1)
    (h : ∑ i, (2 * y i - y i ^ 2) = n + (2 * t - t ^ 2)) :
    t * (1 - t) ^ 2 + ∑ i, thirdRemainder t (y i) ≤ ∑ i, y i * (y i - 1) ^ 2 := by
  let m := (univ.filter fun i ↦ t ≤ y i).card
  have hm : (∑ i, if t ≤ y i then (1 : ℝ) else 0) = m := by
    rw [← sum_filter]
    simp [m]
  rcases Nat.lt_or_ge n m with hnm | hnm
  · have h₁ := sum_le_sum (s := univ) (fun i _ ↦ (weighted_round ht ht' (hy i)).1)
    rw [← mul_sum, sum_sub_distrib, hm, h, sum_sub_distrib] at h₁
    have hc : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    linarith [mul_le_mul_of_nonneg_left hc ht.le]
  · have h₂ := sum_le_sum (s := univ) (fun i _ ↦ (weighted_round ht ht' (hy i)).2)
    rw [← mul_sum, sum_sub_distrib, hm, h, ← mul_sum, sum_sub_distrib] at h₂
    have hc : (m : ℝ) ≤ n := by exact_mod_cast hnm
    apply le_of_mul_le_mul_left _ (show 0 < 2 - t by linarith)
    linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (1 - t))]

/-- At fixed first two moments, with the full weight normalized to one.
Dropping the nonnegative remainder gives the lower inequality of
arXiv:1605.00019v2, Theorem 1 (246), at orders 2 and 3. The extremal
probability vector is obtained by dividing `n` ones and one `t` by `n + t`. -/
theorem third_moment_lower (hy : ∀ i, 0 ≤ y i) (ht : 0 < t) (ht' : t < 1)
    (h₁ : ∑ i, y i = n + t) (h₂ : ∑ i, y i ^ 2 = n + t ^ 2) :
    n + t ^ 3 + ∑ i, thirdRemainder t (y i) ≤ ∑ i, y i ^ 3 := by
  have h : ∑ i, (2 * y i - y i ^ 2) = n + (2 * t - t ^ 2) := by
    rw [sum_sub_distrib, ← mul_sum, h₁, h₂]
    ring
  have ha := cubic_lower hy ht ht' h
  rw [sum_weighted_sq, h₁, h₂] at ha
  linarith

/-- Reciprocal purity of `n` full weights and a residual weight `t`. -/
def crossingRank (n : ℕ) (t : ℝ) : ℝ :=
  (n + t) ^ 2 / (n + t ^ 2)

/-- The three-trace excess on the same list. -/
def crossingExcess (n : ℕ) (t : ℝ) : ℝ :=
  n * t * (1 - t) ^ 2 * (n + t) ^ 2 / (n + t ^ 2) ^ 3

theorem crossingRank_mem (hn : 0 < n) (ht : 0 < t) (ht' : t < 1) :
    crossingRank n t ∈ Set.Ioo (n : ℝ) (n + 1) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : (0 : ℝ) < n + t ^ 2 := by positivity
  constructor
  · rw [crossingRank, lt_div_iff₀ hp]
    nlinarith [mul_pos (mul_pos hn' ht) (sub_pos.mpr ht')]
  · rw [crossingRank, div_lt_iff₀ hp]
    linarith [mul_pos hn' (sq_pos_of_pos (sub_pos.mpr ht'))]

/-- At the indicated reciprocal purity, a sharp lower bound for
the excess and the sum of remainders for all the rescaled weights. -/
theorem crossingExcess_le [Nonempty ι] (hy : ∀ i, 0 < y i) (ht : 0 < t) (ht' : t < 1)
    (hK : thermalRank (∑ i, y i) (∑ i, y i ^ 2) = crossingRank n t) :
    crossingExcess n t + ((n + t) / (n + t ^ 2)) ^ 3 *
      ∑ i, thirdRemainder t ((n + t) / (∑ j, y j) * y i) ≤ weightExcess y := by
  have ha := sum_pos (s := univ) (fun i _ ↦ hy i) univ_nonempty
  have hb := sum_pos (s := univ) (fun i _ ↦ pow_pos (hy i) 2) univ_nonempty
  have hp : (0 : ℝ) < n + t ^ 2 := by positivity
  have hq : (0 : ℝ) < n + t := by positivity
  let c := (n + t) / ∑ j, y j
  let z (i : ι) := c * y i
  have hc : 0 < c := div_pos hq ha
  have hz : ∀ i, 0 ≤ z i := fun i ↦ (mul_pos hc (hy i)).le
  have h₁ : ∑ i, z i = n + t := by
    simp only [z, ← mul_sum, c, div_mul_cancel₀ _ ha.ne']
  have h₂ : ∑ i, z i ^ 2 = n + t ^ 2 := by
    rw [thermalRank, crossingRank, div_eq_div_iff hb.ne' hp.ne'] at hK
    simp only [z, mul_pow, ← mul_sum, c]
    field_simp
    linarith
  have h₃ := third_moment_lower hz ht ht' h₁ h₂
  rw [← weightExcess_scale y hc]
  change crossingExcess n t + ((n + t) / (n + t ^ 2)) ^ 3 *
    ∑ i, thirdRemainder t (z i) ≤ weightExcess z
  have hid : weightExcess z = crossingExcess n t + ((n + t) / (n + t ^ 2)) ^ 3 *
      ((∑ i, z i ^ 3) - (n + t ^ 3)) := by
    rw [weightExcess, traceExcess, thermalRank, h₁, h₂, crossingExcess]
    field_simp
    ring
  rw [hid]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith)
    (by positivity)) _

/-- Equality is attained in every dimension `n + 1` by the listed
weights. They are Gibbs weights for one excited level above an
`n`-fold degenerate ground energy when `0 < t < 1`. -/
theorem crossing_sharp (n : ℕ) (ht : 0 < t) :
    ∃ y : Option (Fin n) → ℝ, (∀ i, 0 < y i) ∧
      thermalRank (∑ i, y i) (∑ i, y i ^ 2) = crossingRank n t ∧
      weightExcess y = crossingExcess n t := by
  let y : Option (Fin n) → ℝ := fun i ↦ i.elim t (fun _ ↦ 1)
  have h₁ : ∑ i, y i = n + t := by simp [Fintype.sum_option, y, add_comm]
  have h₂ : ∑ i, y i ^ 2 = n + t ^ 2 := by simp [Fintype.sum_option, y, add_comm]
  have h₃ : ∑ i, y i ^ 3 = n + t ^ 3 := by simp [Fintype.sum_option, y, add_comm]
  refine ⟨y, ?_, by rw [thermalRank, crossingRank, h₁, h₂], ?_⟩
  · rintro (_ | i)
    · exact ht
    · exact one_pos
  · rw [weightExcess, traceExcess, thermalRank, h₁, h₂, h₃, crossingExcess]
    have hp : (0 : ℝ) < n + t ^ 2 := by positivity
    field_simp
    ring

/-- A rank change forces a third-moment excess. Only the reciprocal
purity must be continuous. The weights may be in an arbitrary order
at each parameter. -/
theorem exists_crossing [Nonempty ι] {w : ℝ → ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ∀ s ∈ Set.Icc a b, ∀ i, 0 < w s i)
    (hK : ContinuousOn (fun s ↦ thermalRank (∑ i, w s i) (∑ i, w s i ^ 2)) (Set.Icc a b))
    (ht : 0 < t) (ht' : t < 1)
    (ha : thermalRank (∑ i, w a i) (∑ i, w a i ^ 2) ≤ crossingRank n t)
    (hb : crossingRank n t ≤ thermalRank (∑ i, w b i) (∑ i, w b i ^ 2)) :
    ∃ s ∈ Set.Icc a b, thermalRank (∑ i, w s i) (∑ i, w s i ^ 2) = crossingRank n t ∧
      crossingExcess n t ≤ weightExcess (w s) := by
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hab hK ⟨ha, hb⟩
  have h := crossingExcess_le (hw s hs) ht ht' he
  refine ⟨s, hs, he, le_trans (le_add_of_nonneg_right ?_) h⟩
  have hp : 0 < ∑ j, w s j := sum_pos (fun i _ ↦ hw s hs i) univ_nonempty
  exact mul_nonneg (by positivity) (sum_nonneg fun i _ ↦
    thirdRemainder_nonneg ht' (mul_nonneg (by positivity) (hw s hs i).le))

/-- Along any path that changes the nearest certified integer from
`n` to at least `n+1`, the excess must exceed `4/27` somewhere. In
particular, the three-trace gap criterion cannot hold throughout. -/
theorem exists_excess_gt [Nonempty ι] {w : ℝ → ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ∀ s ∈ Set.Icc a b, ∀ i, 0 < w s i)
    (hK : ContinuousOn (fun s ↦ thermalRank (∑ i, w s i) (∑ i, w s i ^ 2)) (Set.Icc a b))
    (hn : 0 < n)
    (ha : thermalRank (∑ i, w a i) (∑ i, w a i ^ 2) ≤ n + 3 / 8)
    (hb : (n : ℝ) + 1 - 3 / 8 ≤ thermalRank (∑ i, w b i) (∑ i, w b i ^ 2)) :
    ∃ s ∈ Set.Icc a b, 4 / 27 < weightExcess (w s) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : (0 : ℝ) < n + (1 / 3 : ℝ) ^ 2 := by positivity
  have h₁ : (n : ℝ) + 3 / 8 ≤ crossingRank n (1 / 3) := by
    rw [crossingRank, le_div_iff₀ hp]
    linarith
  have h₂ : crossingRank n (1 / 3) ≤ (n : ℝ) + 1 - 3 / 8 := by
    rw [crossingRank, div_le_iff₀ hp]
    linarith
  obtain ⟨s, hs, _, he⟩ := exists_crossing hab hw hK (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num) (ha.trans h₁) (h₂.trans hb)
  refine ⟨s, hs, lt_of_lt_of_le ?_ he⟩
  rw [crossingExcess, lt_div_iff₀ (pow_pos hp _)]
  linarith [sq_nonneg (n : ℝ)]

open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] [DecidableEq ι]

theorem continuous_heatTrace (T : ℝ) :
    Continuous (fun M : Matrix ι ι 𝕜 ↦ heatTrace M T) := by
  let : NormedAlgebra ℚ (Matrix ι ι 𝕜) := NormedAlgebra.restrictScalars ℚ 𝕜 _
  have h : Continuous (NormedSpace.exp : Matrix ι ι 𝕜 → Matrix ι ι 𝕜) :=
    NormedSpace.exp_continuous
  have hs : Continuous (fun M : Matrix ι ι 𝕜 ↦ T • M) := continuous_id.const_smul T
  exact RCLike.continuous_re.comp (h.comp hs).matrix_trace

/-- The excess exceeds `4/27` on any continuous path of transfer generators
whose endpoint reciprocal purities lie on opposite sides of the indicated
interval. Eigenvalues can cross and no continuous choice of eigenvectors
is needed. -/
theorem exists_traceExcess_gt [Nonempty ι] {M : ℝ → Matrix ι ι 𝕜} {a b T : ℝ}
    (hab : a ≤ b) (hM : ContinuousOn M (Set.Icc a b))
    (hH : ∀ s ∈ Set.Icc a b, (M s).IsHermitian) (hn : 0 < n)
    (ha : thermalRank (heatTrace (M a) T) (heatTrace (M a) (2 * T)) ≤ n + 3 / 8)
    (hb : (n : ℝ) + 1 - 3 / 8 ≤ thermalRank (heatTrace (M b) T) (heatTrace (M b) (2 * T))) :
    ∃ s ∈ Set.Icc a b, 4 / 27 < traceExcess (heatTrace (M s) T)
      (heatTrace (M s) (2 * T)) (heatTrace (M s) (3 * T)) := by
  have h (s : ℝ) (hs : s ∈ Set.Icc a b) :
      ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i) = heatTrace (M s) T ∧
        (∑ i, w i ^ 2) = heatTrace (M s) (2 * T) ∧ (∑ i, w i ^ 3) = heatTrace (M s) (3 * T) :=
    ⟨fun i ↦ Real.exp (T * (hH s hs).eigenvalues i), fun _ ↦ Real.exp_pos _,
      (heatTrace_eq_sum (hH s hs) T).symm, by simpa using sum_pow_eq_heatTrace (hH s hs) T 2,
      by simpa using sum_pow_eq_heatTrace (hH s hs) T 3⟩
  choose! w hw h₁ h₂ h₃ using h
  have hpos (s) (hs : s ∈ Set.Icc a b) : 0 < heatTrace (M s) (2 * T) := by
    rw [← h₂ s hs]
    exact sum_pos (fun i _ ↦ pow_pos (hw s hs i) 2) univ_nonempty
  have hk : ContinuousOn (fun s ↦ thermalRank (∑ i, w s i) (∑ i, w s i ^ 2)) (Set.Icc a b) := by
    have hc (t : ℝ) : ContinuousOn (fun s ↦ heatTrace (M s) t) (Set.Icc a b) :=
      (continuous_heatTrace t).comp_continuousOn hM
    refine (((hc T).pow 2).div (hc (2 * T)) (fun s hs ↦ (hpos s hs).ne')).congr ?_
    intro s hs
    simp only [h₁ s hs, h₂ s hs, thermalRank, Pi.div_apply, Pi.pow_apply]
  have ha' := Set.left_mem_Icc.mpr hab
  have hb' := Set.right_mem_Icc.mpr hab
  rw [← h₁ a ha', ← h₂ a ha'] at ha
  rw [← h₁ b hb', ← h₂ b hb'] at hb
  obtain ⟨s, hs, hd⟩ := exists_excess_gt hab hw hk hn ha hb
  exact ⟨s, hs, by rwa [weightExcess, h₁ s hs, h₂ s hs, h₃ s hs] at hd⟩

end ThermalSpectrum
