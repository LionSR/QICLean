/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Probability.Process.Filtration
public import QICLean.Channel.Positive.TraceMemoryPullback
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import QICLean.Channel.Positive.TraceMemoryIndependentBlocks
import QICLean.Channel.Positive.TraceMemoryRates

/-!
# Trace-memory rates for adapted blocks

The independent-block argument needs a geometric bound on the mean of the
product of block coefficients. A conditional mean estimate gives the same
bound for dependent blocks: at each step the earlier product is measurable
with respect to the past and can be pulled out of conditional expectation.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal MeasureTheory

noncomputable section

namespace Matrix

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable (F : Filtration ℕ m) {B : ℕ → Ω → ℝ}
variable (hB : ∀ j, Measurable[F (j + 1)] (B j))
variable (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)

include hB in
/-- Each increment is measurable in the filtration at the end of its block. -/
private theorem measurable_of_next_filtration (j : ℕ) : Measurable (B j) :=
  (hB j).mono (F.le _) le_rfl

include hB in
private theorem stronglyMeasurable_range_prod_before (k : ℕ) :
    StronglyMeasurable[F k] (fun ω => ∏ j ∈ Finset.range k, B j ω) := by
  apply Finset.stronglyMeasurable_fun_prod
  intro j hj
  have hle : F (j + 1) ≤ F k := F.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  exact ((hB j).mono hle le_rfl).stronglyMeasurable

include hB hunit in
/-- A new block multiplies the preceding product mean by at most its
conditional mean bound. The past product need not be independent of that block. -/
theorem integral_range_prod_traceMemoryBounds_succ_le_of_condExp
    {r : ℝ} (k : ℕ) (hmean : ∀ᵐ ω ∂μ, (μ[B k | F k]) ω ≤ r) :
    (∫ ω, ∏ j ∈ Finset.range (k + 1), B j ω ∂μ) ≤
      r * (∫ ω, ∏ j ∈ Finset.range k, B j ω ∂μ) := by
  let P : Ω → ℝ := fun ω => ∏ j ∈ Finset.range k, B j ω
  have hm := measurable_of_next_filtration F hB
  have hintP : Integrable P μ := integrable_range_prod_traceMemoryBounds hm hunit k
  have hintB : Integrable (B k) μ := (integrable_const (1 : ℝ)).mono'
    (hm k).aestronglyMeasurable (ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hunit k ω).1] using (hunit k ω).2)
  have he : (fun ω => ∏ j ∈ Finset.range (k + 1), B j ω) = P * B k := by
    funext ω
    exact Finset.prod_range_succ _ _
  have hintPB : Integrable (P * B k) μ := by
    rw [← he]
    exact integrable_range_prod_traceMemoryBounds hm hunit (k + 1)
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (stronglyMeasurable_range_prod_before F hB k) hintPB hintB
  rw [he, ← integral_condExp (F.le k), ← integral_const_mul]
  refine integral_mono_ae (integrable_condExp : Integrable (μ[P * B k | F k]) μ)
    (hintP.const_mul r) ?_
  filter_upwards [hpull, hmean] with ω hω hmeanω
  rw [hω]
  change P ω * (μ[B k | F k]) ω ≤ r * P ω
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_left hmeanω (Finset.prod_nonneg (fun j _ => (hunit j ω).1))

include hB hunit in
/-- Conditional means bounded by a common nonnegative rate yield a
geometric upper bound on the mean of the preceding block product. -/
theorem integral_range_prod_traceMemoryBounds_le_pow_of_condExp
    {r : ℝ} (hr : 0 ≤ r) (hmean : ∀ j, ∀ᵐ ω ∂μ, (μ[B j | F j]) ω ≤ r) (k : ℕ) :
    (∫ ω, ∏ j ∈ Finset.range k, B j ω ∂μ) ≤ r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    exact (integral_range_prod_traceMemoryBounds_succ_le_of_condExp F hB hunit k
      (hmean k)).trans (mul_le_mul_of_nonneg_left ih hr)

variable {d : ℕ}
variable (T : Ω → ℤ → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
variable (hT : ∀ ω t, Set.MapsTo (T ω t) (densityMatrices d) (densityMatrices d))
variable (s : ℤ) (L : ℕ)
variable (hbound : ∀ j ω,
  traceMemoryCoefficient (channelTimeWindow (T ω) (s + (j * L : ℕ)) L) ≤ B j ω)

include hB hunit hT hbound

/-- The expected trace-memory coefficient satisfies the same geometric
envelope for adapted blocks as for independent blocks. -/
theorem integral_traceMemoryCoefficient_channelTimeWindow_le_pow_div_of_condExp
    {r : ℝ} (hr : 0 ≤ r) (hmean : ∀ j, ∀ᵐ ω ∂μ, (μ[B j | F j]) ω ≤ r)
    (n : ℕ) (hκ : Measurable (fun ω => traceMemoryCoefficient (channelTimeWindow (T ω) s n))) :
    (∫ ω, traceMemoryCoefficient (channelTimeWindow (T ω) s n) ∂μ) ≤ r ^ (n / L) :=
  integral_traceMemoryCoefficient_channelTimeWindow_le_pow_div_of_product_moment
    T hT s L hbound (measurable_of_next_filtration F hB) hunit
    (integral_range_prod_traceMemoryBounds_le_pow_of_condExp F hB hunit hr hmean) n hκ

/-- The tail bound for dependent blocks does not require measurability of
the full channel coefficient. -/
theorem measure_traceMemoryCoefficient_channelTimeWindow_ge_of_condExp
    {r η : ℝ} (hr : 0 ≤ r) (hη : 0 < η)
    (hmean : ∀ j, ∀ᵐ ω ∂μ, (μ[B j | F j]) ω ≤ r)
    (n : ℕ) :
    μ {ω | η ^ (n / L) ≤ traceMemoryCoefficient (channelTimeWindow (T ω) s n)} ≤
      ENNReal.ofReal ((r / η) ^ (n / L)) :=
  measure_traceMemoryCoefficient_channelTimeWindow_ge_of_product_moment
    T hT s L hbound (measurable_of_next_filtration F hB) hunit hr hη
    (integral_range_prod_traceMemoryBounds_le_pow_of_condExp F hB hunit hr hmean) n

/-- Almost surely the adapted schedule obeys every fixed looser
geometric envelope, without independence or stationarity. -/
theorem ae_eventually_traceMemoryCoefficient_channelTimeWindow_lt_pow_div_of_condExp
    (hL : 0 < L) {r η : ℝ} (hr : 0 ≤ r) (hrη : r < η)
    (hmean : ∀ j, ∀ᵐ ω ∂μ, (μ[B j | F j]) ω ≤ r) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      traceMemoryCoefficient (channelTimeWindow (T ω) s n) < η ^ (n / L) :=
  ae_eventually_traceMemoryCoefficient_channelTimeWindow_lt_pow_div_of_product_moment
    T hT s L hbound hL (measurable_of_next_filtration F hB) hunit hr hrη
    (integral_range_prod_traceMemoryBounds_le_pow_of_condExp F hB hunit hr hmean)

omit hB hunit hbound in
/-- If the conditional chance of a good block is at least \(p\), and
on that event its coefficient is at most \(q\), the effective rate is
\(1-(1-q)p\). No independence between good-block events is required. -/
theorem ae_eventually_traceMemoryCoefficient_channelTimeWindow_lt_of_conditional_good_blocks
    (hL : 0 < L) (E : ℕ → Set Ω) (hE : ∀ j, MeasurableSet[F (j + 1)] (E j))
    {p q η : ℝ} (hp : p ≤ 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hη : 1 - (1 - q) * p < η)
    (hchance : ∀ j, ∀ᵐ ω ∂μ, p ≤ (μ[(E j).indicator (1 : Ω → ℝ) | F j]) ω)
    (hgood : ∀ j ω, ω ∈ E j →
      traceMemoryCoefficient (channelTimeWindow (T ω) (s + (j * L : ℕ)) L) ≤ q) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      traceMemoryCoefficient (channelTimeWindow (T ω) s n) < η ^ (n / L) := by
  let I (j : ℕ) : Ω → ℝ := (E j).indicator (1 : Ω → ℝ)
  let K (j : ℕ) : Ω → ℝ := (fun _ => 1) - (1 - q) • I j
  have Kmeas (j : ℕ) : Measurable[F (j + 1)] (K j) :=
    measurable_const.sub (measurable_const.smul (measurable_const.indicator (hE j)))
  have Kgood (j : ℕ) (ω : Ω) (h : ω ∈ E j) : K j ω = q := by
    simp [K, I, Set.indicator_of_mem h]
  have Kbad (j : ℕ) (ω : Ω) (h : ω ∉ E j) : K j ω = 1 := by
    simp [K, I, Set.indicator_of_notMem h]
  have Kunit (j : ℕ) (ω : Ω) : K j ω ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : ω ∈ E j
    · simpa only [Kgood j ω h] using hq
    · simp [Kbad j ω h]
  have Kbound (j : ℕ) (ω : Ω) :
      traceMemoryCoefficient (channelTimeWindow (T ω) (s + (j * L : ℕ)) L) ≤ K j ω := by
    by_cases h : ω ∈ E j
    · rw [Kgood j ω h]
      exact hgood j ω h
    · rw [Kbad j ω h]
      exact traceMemoryCoefficient_channelTimeWindow_le_one (T ω) (hT ω) _ _
  have Kmean (j : ℕ) : ∀ᵐ ω ∂μ, (μ[K j | F j]) ω ≤ 1 - (1 - q) * p := by
    have hI : Integrable (I j) μ :=
      (integrable_const (1 : ℝ)).indicator (F.le _ _ (hE j))
    have hsub := condExp_sub (integrable_const (1 : ℝ)) (hI.smul (1 - q)) (F j)
    have hmul := condExp_smul (μ := μ) (1 - q) (I j) (F j)
    filter_upwards [hsub, hmul, hchance j] with ω hs hm hc
    change (μ[K j | F j]) ω =
      (μ[(fun _ : Ω => (1 : ℝ)) | F j]) ω - (μ[(1 - q) • I j | F j]) ω at hs
    rw [hs, hm, condExp_const (F.le j)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hq.2)) _
  have hr : 0 ≤ 1 - (1 - q) * p := by
    have h := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hq.2)
    linarith [hq.1]
  exact ae_eventually_traceMemoryCoefficient_channelTimeWindow_lt_pow_div_of_condExp
    F Kmeas Kunit T hT s L Kbound hL hr hη Kmean

end Matrix
