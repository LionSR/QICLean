/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Independence.Basic
public import QICLean.Channel.Positive.TraceMemoryPullback
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import QICLean.Channel.Positive.TraceMemoryRates

/-!
# Trace-memory rates for independent blocks

Independent scalar bounds on the coefficients of disjoint blocks give a
geometric expectation bound and an almost-sure eventual geometric bound.
The almost-sure proof only needs measurability of the scalar bounds,
not of the full channel or its coefficient.

The expectation argument uses the independent product factorization in
Pathirana, *Asymptotic Replacement for Quantum Channel Products*,
Lemma 4.19.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- Different consecutive blocks can carry different bounds. A terminal
partial block costs at most one. -/
theorem traceMemoryCoefficient_channelTimeWindow_le_prod_div
    (T : ℤ → Module.End ℂ Mat)
    (hT : ∀ t, Set.MapsTo (T t) (densityMatrices d) (densityMatrices d))
    (s : ℤ) (L n : ℕ) (b : ℕ → ℝ)
    (hb : ∀ j < n / L,
      traceMemoryCoefficient (channelTimeWindow T (s + (j * L : ℕ)) L) ≤ b j) :
    traceMemoryCoefficient (channelTimeWindow T s n) ≤ ∏ j ∈ Finset.range (n / L), b j := by
  apply traceMemoryCoefficient_channelTimeWindow_le_prod_disjoint T hT s n (n / L)
    (fun j => j * L) (fun j => (j + 1) * L) b
  · intro j hj
    exact ⟨Nat.mul_le_mul_right L (Nat.le_succ j),
      (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hj)).trans (Nat.div_mul_le_self n L)⟩
  · exact fun _ _ => le_rfl
  · intro j hj
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left] using hb j hj

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integrable_of_mem_unit_interval {f : Ω → ℝ}
    (hf : Measurable f) (hunit : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hunit ω).1] using (hunit ω).2)

omit [MeasurableSpace Ω] in
private theorem range_prod_mem_unit_interval {B : ℕ → Ω → ℝ}
    (hB : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (ω : Ω) :
    (∏ j ∈ Finset.range k, B j ω) ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨Finset.prod_nonneg (fun j _ => (hB j ω).1),
    Finset.prod_le_one₀ (fun j _ => (hB j ω).1) (fun j _ => (hB j ω).2)⟩

omit [IsProbabilityMeasure μ] in
/-- Independence factors the mean of the finite block product as the
product of the individual means. No identical-distribution hypothesis
is required. -/
theorem integral_range_prod_traceMemoryBounds
    {B : ℕ → Ω → ℝ} (hB : ∀ j, Measurable (B j)) (hInd : iIndepFun B μ) (k : ℕ) :
    (∫ ω, ∏ j ∈ Finset.range k, B j ω ∂μ) =
      ∏ j ∈ Finset.range k, ∫ ω, B j ω ∂μ := by
  have hind := hInd.precomp (g := fun j : Fin k => (j : ℕ)) Fin.val_injective
  have hl (ω : Ω) : (∏ j : Fin k, B (j : ℕ) ω) = ∏ j ∈ Finset.range k, B j ω :=
    Fin.prod_univ_eq_prod_range (fun j => B j ω) k
  have hr : (∏ j : Fin k, ∫ ω, B (j : ℕ) ω ∂μ) =
      ∏ j ∈ Finset.range k, ∫ ω, B j ω ∂μ :=
    Fin.prod_univ_eq_prod_range (fun j => ∫ ω, B j ω ∂μ) k
  simpa only [hl, hr] using
    hind.integral_fun_prod_eq_prod_integral (fun j => (hB j).aestronglyMeasurable)

omit [IsProbabilityMeasure μ] in
/-- A common mean bound for independent blocks bounds the product mean
by its corresponding power. -/
theorem integral_range_prod_traceMemoryBounds_le_pow
    {B : ℕ → Ω → ℝ} (hB : ∀ j, Measurable (B j)) (hInd : iIndepFun B μ)
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hmean : ∀ j, (∫ ω, B j ω ∂μ) ≤ r) (k : ℕ) :
    (∫ ω, ∏ j ∈ Finset.range k, B j ω ∂μ) ≤ r ^ k := by
  rw [integral_range_prod_traceMemoryBounds hB hInd]
  have he : (∏ _j ∈ Finset.range k, r) = r ^ k := by simp
  rw [← he]
  exact Finset.prod_le_prod₀ (fun j _ => integral_nonneg (fun ω => (hunit j ω).1))
    (fun j _ => hmean j)

/-- A measurable product of unit-interval block bounds is integrable. -/
theorem integrable_range_prod_traceMemoryBounds
    {B : ℕ → Ω → ℝ} (hB : ∀ j, Measurable (B j))
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    Integrable (fun ω => ∏ j ∈ Finset.range k, B j ω) μ :=
  integrable_of_mem_unit_interval
    (Finset.measurable_fun_prod (Finset.range k) (fun j _ => hB j))
    (range_prod_mem_unit_interval hunit k)

/-- Markov's inequality at a geometric threshold only needs a bound
on the product mean, regardless of how that bound was obtained. -/
theorem measure_range_prod_traceMemoryBounds_ge_of_integral_le
    {B : ℕ → Ω → ℝ} (hB : ∀ j, Measurable (B j))
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)
    {r η : ℝ} (hr : 0 ≤ r) (hη : 0 < η) (k : ℕ)
    (hmean : (∫ ω, ∏ j ∈ Finset.range k, B j ω ∂μ) ≤ r ^ k) :
    μ {ω | η ^ k ≤ ∏ j ∈ Finset.range k, B j ω} ≤ ENNReal.ofReal ((r / η) ^ k) := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun ω => (range_prod_mem_unit_interval hunit k ω).1)
    (integrable_range_prod_traceMemoryBounds hB hunit k) (η ^ k)
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _)
    (pow_nonneg (div_nonneg hr hη.le) _)).2
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos hη _)).mpr
  rw [mul_comm]
  exact hm.trans hmean

/-- Markov's inequality at level \(\eta^k\) for the product of `k` block
bounds with individual means at most `r`. -/
theorem measure_range_prod_traceMemoryBounds_ge
    {B : ℕ → Ω → ℝ} (hB : ∀ j, Measurable (B j)) (hInd : iIndepFun B μ)
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)
    {r η : ℝ} (hr : 0 ≤ r) (hη : 0 < η)
    (hmean : ∀ j, (∫ ω, B j ω ∂μ) ≤ r) (k : ℕ) :
    μ {ω | η ^ k ≤ ∏ j ∈ Finset.range k, B j ω} ≤ ENNReal.ofReal ((r / η) ^ k) := by
  exact measure_range_prod_traceMemoryBounds_ge_of_integral_le hB hunit hr hη k
    (integral_range_prod_traceMemoryBounds_le_pow hB hInd hunit hmean k)

/-- A geometric moment bound makes the events exceeding a looser
geometric envelope summable. -/
theorem ae_eventually_range_prod_traceMemoryBounds_lt_of_integral_le
    {B : ℕ → Ω → ℝ} (hB : ∀ j, Measurable (B j))
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)
    {r η : ℝ} (hr : 0 ≤ r) (hrη : r < η)
    (hmean : ∀ k, (∫ ω, ∏ j ∈ Finset.range k, B j ω ∂μ) ≤ r ^ k) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, (∏ j ∈ Finset.range k, B j ω) < η ^ k := by
  have hη₀ : 0 < η := hr.trans_lt hrη
  have hratio : r / η < 1 := (div_lt_one hη₀).2 hrη
  let bad (k : ℕ) : Set Ω := {ω | η ^ k ≤ ∏ j ∈ Finset.range k, B j ω}
  have hsum : (∑' k, μ (bad k)) < ∞ := by
    refine (tsum_le_tsum (fun k =>
      measure_range_prod_traceMemoryBounds_ge_of_integral_le hB hunit hr hη₀ k
        (hmean k))).trans_lt ?_
    simp only [ENNReal.ofReal_pow (div_nonneg hr hη₀.le)]
    exact tsum_geometric_lt_top.mpr (by simpa using hratio)
  exact (ae_eventually_notMem hsum.ne).mono (fun ω h =>
    h.mono (fun k hk => lt_of_not_ge hk))

/-- The block-bound product eventually lies below every fixed looser
geometric envelope with base strictly above the mean bound. -/
theorem ae_eventually_range_prod_traceMemoryBounds_lt
    {B : ℕ → Ω → ℝ} (hB : ∀ j, Measurable (B j)) (hInd : iIndepFun B μ)
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)
    {r η : ℝ} (hr : 0 ≤ r) (hrη : r < η)
    (hmean : ∀ j, (∫ ω, B j ω ∂μ) ≤ r) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, (∏ j ∈ Finset.range k, B j ω) < η ^ k := by
  exact ae_eventually_range_prod_traceMemoryBounds_lt_of_integral_le hB hunit hr hrη
    (integral_range_prod_traceMemoryBounds_le_pow hB hInd hunit hmean)

variable (T : Ω → ℤ → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
variable (hT : ∀ ω t, Set.MapsTo (T ω t) (densityMatrices d) (densityMatrices d))
variable (s : ℤ) (L : ℕ) {B : ℕ → Ω → ℝ}
variable (hbound : ∀ j ω,
  traceMemoryCoefficient (channelTimeWindow (T ω) (s + (j * L : ℕ)) L) ≤ B j ω)

include hT hbound

/-- A product-moment bound gives a tail bound even without measurability
of the full channel coefficient. -/
theorem measure_traceMemoryCoefficient_channelTimeWindow_ge_of_product_moment
    (hB : ∀ j, Measurable (B j))
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)
    {r η : ℝ} (hr : 0 ≤ r) (hη : 0 < η)
    (hmean : ∀ k, (∫ ω, ∏ j ∈ Finset.range k, B j ω ∂μ) ≤ r ^ k)
    (n : ℕ) :
    μ {ω | η ^ (n / L) ≤ traceMemoryCoefficient (channelTimeWindow (T ω) s n)} ≤
      ENNReal.ofReal ((r / η) ^ (n / L)) := by
  refine le_trans (measure_mono ?_)
    (measure_range_prod_traceMemoryBounds_ge_of_integral_le hB hunit hr hη (n / L)
      (hmean (n / L)))
  intro ω hω
  exact hω.trans (traceMemoryCoefficient_channelTimeWindow_le_prod_div
    (T ω) (hT ω) s L n (fun j => B j ω) (fun j _ => hbound j ω))

/-- A finite-window tail bound for the trace-memory coefficient follows
by inclusion in the corresponding block-product event. The channel
coefficient itself need not be assumed measurable. -/
theorem measure_traceMemoryCoefficient_channelTimeWindow_ge
    (hB : ∀ j, Measurable (B j)) (hInd : iIndepFun B μ)
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)
    {r η : ℝ} (hr : 0 ≤ r) (hη : 0 < η)
    (hmean : ∀ j, (∫ ω, B j ω ∂μ) ≤ r) (n : ℕ) :
    μ {ω | η ^ (n / L) ≤ traceMemoryCoefficient (channelTimeWindow (T ω) s n)} ≤
      ENNReal.ofReal ((r / η) ^ (n / L)) := by
  exact measure_traceMemoryCoefficient_channelTimeWindow_ge_of_product_moment (μ := μ)
    T hT s L hbound hB hunit hr hη
    (integral_range_prod_traceMemoryBounds_le_pow hB hInd hunit hmean) n

/-- The mean of a measurable window coefficient is bounded by the
mean of the corresponding block product. -/
theorem integral_traceMemoryCoefficient_channelTimeWindow_le_pow_div_of_product_moment
    (hB : ∀ j, Measurable (B j))
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hmean : ∀ k, (∫ ω, ∏ j ∈ Finset.range k, B j ω ∂μ) ≤ r ^ k) (n : ℕ)
    (hκ : Measurable (fun ω => traceMemoryCoefficient (channelTimeWindow (T ω) s n))) :
    (∫ ω, traceMemoryCoefficient (channelTimeWindow (T ω) s n) ∂μ) ≤ r ^ (n / L) := by
  have hκint := integrable_of_mem_unit_interval (μ := μ) hκ (fun ω =>
    ⟨traceMemoryCoefficient_nonneg _,
      traceMemoryCoefficient_channelTimeWindow_le_one (T ω) (hT ω) s n⟩)
  have hprodint := integrable_range_prod_traceMemoryBounds (μ := μ) hB hunit (n / L)
  refine (integral_mono hκint hprodint (fun ω =>
    traceMemoryCoefficient_channelTimeWindow_le_prod_div (T ω) (hT ω) s L n
      (fun j => B j ω) (fun j _ => hbound j ω))).trans ?_
  exact hmean (n / L)

/-- If the window coefficient is measurable, its expectation is bounded by
the geometric mean envelope for the independent complete blocks. -/
theorem integral_traceMemoryCoefficient_channelTimeWindow_le_pow_div
    (hB : ∀ j, Measurable (B j)) (hInd : iIndepFun B μ)
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hmean : ∀ j, (∫ ω, B j ω ∂μ) ≤ r) (n : ℕ)
    (hκ : Measurable (fun ω => traceMemoryCoefficient (channelTimeWindow (T ω) s n))) :
    (∫ ω, traceMemoryCoefficient (channelTimeWindow (T ω) s n) ∂μ) ≤ r ^ (n / L) := by
  exact integral_traceMemoryCoefficient_channelTimeWindow_le_pow_div_of_product_moment (μ := μ)
    T hT s L hbound hB hunit
    (integral_range_prod_traceMemoryBounds_le_pow hB hInd hunit hmean) n hκ

/-- A bound on block-product moments implies an eventual geometric
envelope for the full channel coefficient. -/
theorem ae_eventually_traceMemoryCoefficient_channelTimeWindow_lt_pow_div_of_product_moment
    (hL : 0 < L) (hB : ∀ j, Measurable (B j))
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)
    {r η : ℝ} (hr : 0 ≤ r) (hrη : r < η)
    (hmean : ∀ k, (∫ ω, ∏ j ∈ Finset.range k, B j ω ∂μ) ≤ r ^ k) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      traceMemoryCoefficient (channelTimeWindow (T ω) s n) < η ^ (n / L) := by
  refine (ae_eventually_range_prod_traceMemoryBounds_lt_of_integral_le
    hB hunit hr hrη hmean).mono ?_
  intro ω hω
  obtain ⟨k, hk⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨k * L, fun n hn => ?_⟩
  have hkn := (Nat.le_div_iff_mul_le hL).2 hn
  exact (traceMemoryCoefficient_channelTimeWindow_le_prod_div (T ω) (hT ω) s L n
    (fun j => B j ω) (fun j _ => hbound j ω)).trans_lt (hk _ hkn)

/-- For almost every schedule and any fixed looser base `η`, all
sufficiently long windows starting at `s` have coefficient below
\(\eta^{n/L}\). Only the independent block bounds must be measurable. -/
theorem ae_eventually_traceMemoryCoefficient_channelTimeWindow_lt_pow_div
    (hL : 0 < L) (hB : ∀ j, Measurable (B j)) (hInd : iIndepFun B μ)
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)
    {r η : ℝ} (hr : 0 ≤ r) (hrη : r < η)
    (hmean : ∀ j, (∫ ω, B j ω ∂μ) ≤ r) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      traceMemoryCoefficient (channelTimeWindow (T ω) s n) < η ^ (n / L) := by
  exact ae_eventually_traceMemoryCoefficient_channelTimeWindow_lt_pow_div_of_product_moment
    (μ := μ) T hT s L hbound hL hB hunit hr hrη
    (integral_range_prod_traceMemoryBounds_le_pow hB hInd hunit hmean)

/-- Almost surely, every pair of input states is eventually at most
\(2\eta^{n/L}\) apart after a common window. The threshold is uniform
over the input pair. -/
theorem ae_eventually_traceNorm_channelTimeWindow_sub_lt_two_mul_pow_div
    (hL : 0 < L) (hB : ∀ j, Measurable (B j)) (hInd : iIndepFun B μ)
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)
    {r η : ℝ} (hr : 0 ≤ r) (hrη : r < η)
    (hmean : ∀ j, (∫ ω, B j ω ∂μ) ≤ r) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ P ∈ densityMatrices d, ∀ Q ∈ densityMatrices d,
      traceNorm (channelTimeWindow (T ω) s n P - channelTimeWindow (T ω) s n Q) <
        2 * η ^ (n / L) := by
  refine (ae_eventually_traceMemoryCoefficient_channelTimeWindow_lt_pow_div (μ := μ)
    T hT s L hbound hL hB hInd hunit hr hrη hmean).mono (fun ω hω => hω.mono ?_)
  intro n hn P hP Q hQ
  exact (traceNorm_map_sub_le_two_mul_traceMemoryCoefficient _ hP hQ).trans_lt
    (mul_lt_mul_of_pos_left hn (by norm_num))

/-- A strictly subunit mean bound forces almost-sure loss of trace
memory at the chosen starting time. -/
theorem ae_tendsto_traceMemoryCoefficient_channelTimeWindow_zero
    (hL : 0 < L) (hB : ∀ j, Measurable (B j)) (hInd : iIndepFun B μ)
    (hunit : ∀ j ω, B j ω ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hmean : ∀ j, (∫ ω, B j ω ∂μ) ≤ r) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => traceMemoryCoefficient (channelTimeWindow (T ω) s n))
      atTop (nhds 0) := by
  obtain ⟨η, hrη, hη₁⟩ := exists_between hr₁
  have hdiv : Tendsto (fun n : ℕ => n / L) atTop atTop := (map_div_atTop_eq_nat L hL).le
  have hdecay : Tendsto (fun n : ℕ => η ^ (n / L)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (hr.trans hrη.le) hη₁).comp hdiv
  refine (ae_eventually_traceMemoryCoefficient_channelTimeWindow_lt_pow_div (μ := μ)
    T hT s L hbound hL hB hInd hunit hr hrη hmean).mono ?_
  intro ω hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay
    (Eventually.of_forall (fun _ => traceMemoryCoefficient_nonneg _))
    (hω.mono (fun _ hn => hn.le))

omit hbound in
/-- Countably many starting times can share the same full-measure set.
Independence is only required along the disjoint blocks for each
individual starting time. -/
theorem ae_forall_start_tendsto_traceMemoryCoefficient_channelTimeWindow_zero
    (hL : 0 < L) {bound : ℤ → ℕ → Ω → ℝ}
    (hblock : ∀ t j ω, traceMemoryCoefficient
      (channelTimeWindow (T ω) (t + (j * L : ℕ)) L) ≤ bound t j ω)
    (hmeas : ∀ t j, Measurable (bound t j)) (hind : ∀ t, iIndepFun (bound t) μ)
    (hunit : ∀ t j ω, bound t j ω ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hmean : ∀ t j, (∫ ω, bound t j ω ∂μ) ≤ r) :
    ∀ᵐ ω ∂μ, ∀ t : ℤ, Tendsto (fun n => traceMemoryCoefficient (channelTimeWindow (T ω) t n))
      atTop (nhds 0) := by
  exact ae_all_iff.2 (fun t =>
    ae_tendsto_traceMemoryCoefficient_channelTimeWindow_zero (μ := μ)
      T hT t L (hblock t) hL (hmeas t) (hind t) (hunit t) hr hr₁ (hmean t))

end Probability

end Matrix
