/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import QICLean.Channel.Convexity.DuhamelExponential
import QICLean.Channel.Convexity.ExpDividedDiff

/-!
# Fourier representations and divided-difference regularity

This file provides the analytic scalar prerequisites for the Duhamel proof of Loewner's and
Kraus's theorems:

1. Every `C^4` function on an open set `I ⊆ ℝ` admits a rapidly convergent Fourier series
   representation on any compact subinterval `[a, b] ⊆ I` via a smooth bump cutoff.
2. Divided differences at `0` transfer `C^{m+1}` regularity on an open convex set `I ∋ 0` to `C^m`
   regularity.
3. Termwise evaluation of the first and second exponential divided differences recovers the
   corresponding divided differences of a Fourier-represented function.

## Main results

* `Matrix.exists_fourier_rep_of_contDiffOn`: `C^4` Fourier series representation on `[a, b] ⊆ I`.
* `Matrix.contDiffOn_dividedDiff_zero`: regularity transfer `C^{m+1}` to `C^m` for
  `x ↦ dividedDiff f x 0`.
* `Matrix.tsum_expDiv1_eq_dividedDiff`: Fourier series evaluation of the first divided difference.
* `Matrix.tsum_expQuot0_eq_dividedDiff_zero`: Fourier series evaluation of `dividedDiff f · 0`.
* `Matrix.tsum_expDiv2_eq_dividedDiff`: Fourier series evaluation of the second divided difference.

## References

* K. Löwner, *Über monotone Matrixfunktionen*, Math. Z. 38 (1934), 177–216.
* F. Kraus, *Über konvexe Matrixfunktionen*, Math. Z. 41 (1936), 18–42.
-/

open Complex Filter MeasureTheory Metric NormedSpace Real Set Topology

namespace Matrix

/-! ### Fourier series representation for `C^4` functions on compact subintervals -/

section FourierRep

/-- Given a compact subinterval `[a, b]` inside an open set `I ⊆ ℝ`, there exists `δ > 0` such
that `[a - 2δ, b + 2δ] ⊆ I`. -/
theorem exists_pad_Icc_subset_open {I : Set ℝ} (hI : IsOpen I) {a b : ℝ} (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ I) : ∃ δ : ℝ, 0 < δ ∧ Set.Icc (a - 2 * δ) (b + 2 * δ) ⊆ I := by
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hI a (hsub ⟨le_rfl, hab⟩)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp hI b (hsub ⟨hab, le_rfl⟩)
  refine ⟨min δ₁ δ₂ / 3, by positivity, fun x hx ↦ ?_⟩
  by_cases hxa : x < a
  · refine hb₁ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    constructor <;> linarith [hx.1, hx.2]
  · by_cases hxb : b < x
    · refine hb₂ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h2 : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
      constructor <;> linarith [hx.1, hx.2]
    · exact hsub ⟨not_lt.mp hxa, not_lt.mp hxb⟩

private theorem iteratedDeriv_eq_zero_of_eventually_zero {g : ℝ → ℂ} {x : ℝ}
    (h : g =ᶠ[𝓝 x] 0) (k : ℕ) : iteratedDeriv k g x = 0 := by
  induction k generalizing x with
  | zero => simpa using h.self_of_nhds
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k g =ᶠ[𝓝 x] (0 : ℝ → ℂ) := by
      filter_upwards [eventually_eventually_nhds.mpr h] with y hy
      exact ih hy
    rw [hev.deriv_eq]
    simp

private theorem fourierCoeffOn_iteratedDeriv_step {A B : ℝ} (hAB : A < B) {g : ℝ → ℂ}
    (hg : ContDiff ℝ 4 g) (hA : g =ᶠ[𝓝 A] 0) (hB : g =ᶠ[𝓝 B] 0) (k : ℕ) (hk : k < 4)
    {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn hAB (iteratedDeriv k g) n =
      ((B - A : ℂ) / (2 * π * Complex.I * n)) *
        fourierCoeffOn hAB (iteratedDeriv (k + 1) g) n := by
  have hd : ∀ x ∈ uIcc A B,
      HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g x) x := fun x _ ↦ by
    rw [iteratedDeriv_succ]
    exact (hg.differentiable_iteratedDeriv k (by exact_mod_cast hk) x).hasDerivAt
  have hint : IntervalIntegrable (iteratedDeriv (k + 1) g) volume A B :=
    (hg.continuous_iteratedDeriv (k + 1) (by exact_mod_cast hk)).intervalIntegrable A B
  rw [fourierCoeffOn_of_hasDerivAt hAB hn hd hint,
    iteratedDeriv_eq_zero_of_eventually_zero hA k,
    iteratedDeriv_eq_zero_of_eventually_zero hB k,
    sub_self, mul_zero, zero_sub]
  ring

/-- Every `C^4` function on an open set `I ⊆ ℝ` admits a Fourier series representation on any
compact subinterval `[a, b] ⊆ I` whose coefficients satisfy `Summable (fun n ↦ ‖c n‖ * n ^ 2)`. -/
theorem exists_fourier_rep_of_contDiffOn {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f I) {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ I) :
    ∃ (ω : ℝ) (c : ℤ → ℂ), 0 < ω ∧
      Summable (fun n : ℤ ↦ ‖c n‖ * (n : ℝ) ^ 2) ∧
      ∀ x ∈ Set.Icc a b, (f x : ℂ) = ∑' n : ℤ, c n * Complex.exp (Complex.I * (n * ω * x)) := by
  obtain ⟨δ, hδ, hpad⟩ := exists_pad_Icc_subset_open hI hab hsub
  let m : ℝ := (a + b) / 2
  let rIn : ℝ := (b - a) / 2 + δ / 2
  let rOut : ℝ := (b - a) / 2 + δ
  have hrIn : 0 < rIn := by dsimp [rIn]; linarith
  have hrLt : rIn < rOut := by dsimp [rIn, rOut]; linarith
  let χ : ContDiffBump m := ⟨rIn, rOut, hrIn, hrLt⟩
  let g : ℝ → ℂ := fun x ↦ ((χ x * f x : ℝ) : ℂ)
  have hball_sub : Metric.ball m (rOut + δ / 2) ⊆ I := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    exact hpad ⟨by dsimp [m, rOut] at hx; linarith, by dsimp [m, rOut] at hx; linarith⟩
  have hg_smooth : ContDiff ℝ 4 g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : dist x m < rOut + δ / 2
    · have hmem : x ∈ Metric.ball m (rOut + δ / 2) := hx
      have hf_at : ContDiffAt ℝ 4 f x :=
        (hf x (hball_sub hmem)).contDiffAt (hI.mem_nhds (hball_sub hmem))
      have hχ_at : ContDiffAt ℝ 4 χ x := χ.contDiffAt
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (hχ_at.mul hf_at)
    · have hout : rOut < dist x m := by linarith
      have hmem : x ∈ (Metric.closedBall m rOut)ᶜ := by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
        exact hout
      have hev : g =ᶠ[𝓝 x] (0 : ℝ → ℂ) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hmem] with y hy
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hy
        simp [g, χ.zero_of_le_dist hy.le]
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  let A : ℝ := a - 2 * δ
  let B : ℝ := b + 2 * δ
  have hAB : A < B := by dsimp [A, B]; linarith
  let T : ℝ := B - A
  have hT : 0 < T := sub_pos.mpr hAB
  have : Fact (0 < T) := ⟨hT⟩
  have hA_zero : g =ᶠ[𝓝 A] 0 := by
    have hmem : A ∈ (Metric.closedBall m rOut)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, not_le]
      rw [abs_of_neg (by dsimp [A, m]; linarith)]
      dsimp [A, m, rOut]; linarith
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hmem] with y hy
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hy
    simp [g, χ.zero_of_le_dist hy.le]
  have hB_zero : g =ᶠ[𝓝 B] 0 := by
    have hmem : B ∈ (Metric.closedBall m rOut)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, not_le]
      rw [abs_of_pos (by dsimp [B, m]; linarith)]
      dsimp [B, m, rOut]; linarith
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hmem] with y hy
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hy
    simp [g, χ.zero_of_le_dist hy.le]
  let c : ℤ → ℂ := fourierCoeffOn hAB g
  let ω : ℝ := 2 * π / T
  have hω : 0 < ω := div_pos (by positivity) hT
  have hg4_cont : Continuous (iteratedDeriv 4 g) := hg_smooth.continuous_iteratedDeriv 4 le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg4_cont.continuousOn (s := Set.Icc A B))
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM A ⟨le_rfl, hAB.le⟩)
  have hc4_bound : ∀ n : ℤ, ‖fourierCoeffOn hAB (iteratedDeriv 4 g) n‖ ≤ M := by
    intro n
    rw [fourierCoeffOn_eq_integral, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hT)]
    have hint : ‖∫ x in A..B,
        fourier (-n) (x : AddCircle (B - A)) • iteratedDeriv 4 g x‖ ≤ M * |B - A| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [Set.uIoc_of_le hAB.le] at hx
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      exact hM x ⟨hx.1.le, hx.2⟩
    rw [abs_of_pos hT] at hint
    calc (1 / T) * ‖∫ x in A..B, fourier (-n) (x : AddCircle T) • iteratedDeriv 4 g x‖
        ≤ (1 / T) * (M * T) := mul_le_mul_of_nonneg_left hint (one_div_pos.mpr hT).le
      _ = M := by field_simp [hT.ne']
  have hdecay : ∀ n : ℤ, n ≠ 0 →
      ‖c n‖ * (n : ℝ) ^ 2 ≤ ((T / (2 * π)) ^ 4 * M) * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    have h0 := fourierCoeffOn_iteratedDeriv_step hAB hg_smooth hA_zero hB_zero 0 (by norm_num) hn
    have h1 := fourierCoeffOn_iteratedDeriv_step hAB hg_smooth hA_zero hB_zero 1 (by norm_num) hn
    have h2 := fourierCoeffOn_iteratedDeriv_step hAB hg_smooth hA_zero hB_zero 2 (by norm_num) hn
    have h3 := fourierCoeffOn_iteratedDeriv_step hAB hg_smooth hA_zero hB_zero 3 (by norm_num) hn
    simp only [iteratedDeriv_zero] at h0
    have hstep : c n = ((T : ℂ) / (2 * π * Complex.I * n)) ^ 4 *
        fourierCoeffOn hAB (iteratedDeriv 4 g) n := by
      change fourierCoeffOn hAB g n = _
      rw [h0, h1, h2, h3]
      dsimp [T]; push_cast; ring
    rw [hstep, norm_mul, norm_pow, norm_div]
    have hden : ‖(2 * (π : ℂ) * Complex.I * (n : ℂ))‖ = 2 * π * |(n : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
    rw [Complex.norm_real, Real.norm_of_nonneg hT.le, hden]
    have h4 : (T / (2 * π * |(n : ℝ)|)) ^ 4 = (T / (2 * π)) ^ 4 / (n : ℝ) ^ 4 := by
      rw [div_pow, mul_pow, show |(n : ℝ)| ^ 4 = (n : ℝ) ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]]
      ring
    rw [h4]
    have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    calc ((T / (2 * π)) ^ 4 / (n : ℝ) ^ 4) *
            ‖fourierCoeffOn hAB (iteratedDeriv 4 g) n‖ * (n : ℝ) ^ 2
        ≤ ((T / (2 * π)) ^ 4 / (n : ℝ) ^ 4) * M * (n : ℝ) ^ 2 := by
          gcongr; exact hc4_bound n
      _ = ((T / (2 * π)) ^ 4 * M) * (1 / (n : ℝ) ^ 2) := by field_simp [hnr]
  have hsumm2 : Summable (fun n : ℤ ↦ ‖c n‖ * (n : ℝ) ^ 2) := by
    have hdom : Summable (fun n : ℤ ↦ ((T / (2 * π)) ^ 4 * M) * (1 / (n : ℝ) ^ 2)) :=
      (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (hdom.add (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℤ ↦
        if n = 0 then ‖c 0‖ * (0 : ℝ) ^ 2 else 0) (fun n hn ↦ by simp at hn; simp [hn])))
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero]
      exact hdecay n hn
  have hsumm_c : Summable c := by
    refine Summable.of_norm_bounded (g := fun n : ℤ ↦ ‖c n‖ * (n : ℝ) ^ 2 +
        if n = 0 then ‖c 0‖ else 0)
      (hsumm2.add (summable_of_ne_finset_zero (s := {0})
        (f := fun n : ℤ ↦ if n = 0 then ‖c 0‖ else 0)
        (fun n hn ↦ by simp at hn; simp [hn])))
      fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero]
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1' : (1 : ℤ) ≤ n ^ 2 := by
          have : 0 < n ^ 2 := sq_pos_of_ne_zero hn
          omega
        exact_mod_cast h1'
      nlinarith [norm_nonneg (c n)]
  refine ⟨ω, c, hω, hsumm2, fun x hx ↦ ?_⟩
  have hgAB : g A = g (A + T) := by
    rw [show A + T = B by dsimp [T]; ring]
    rw [hA_zero.self_of_nhds, hB_zero.self_of_nhds]; rfl
  let G : C(AddCircle T, ℂ) :=
    ⟨AddCircle.liftIco T A g, AddCircle.liftIco_continuous hgAB hg_smooth.continuous.continuousOn⟩
  have hcoeff : ∀ n : ℤ, fourierCoeff G n = c n := fun n ↦ by
    change fourierCoeff (AddCircle.liftIco T A g) n = fourierCoeffOn hAB g n
    rw [fourierCoeff_liftIco_eq (hT := ⟨hT⟩), fourierCoeffOn_eq_integral,
      fourierCoeffOn_eq_integral]
    have hAB' : A + T = B := by dsimp [T]; ring
    simp only [hAB']
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [fourier_coe_apply, hAB']
  have hsummG : Summable (fourierCoeff G) := hsumm_c.congr fun n ↦ (hcoeff n).symm
  have hsum := has_pointwise_sum_fourier_series_of_summable (hT := ⟨hT⟩) hsummG (x : AddCircle T)
  have hx_mem : x ∈ Set.Ico A (A + T) := by
    refine ⟨by dsimp [A]; linarith [hx.1], by dsimp [A, T, B]; linarith [hx.2]⟩
  have hGx : G (x : AddCircle T) = (f x : ℂ) := by
    change AddCircle.liftIco T A g (x : AddCircle T) = (f x : ℂ)
    rw [AddCircle.liftIco_coe_apply hx_mem]
    have hχ1 : χ x = 1 := by
      refine χ.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      have hx1 : a ≤ x := hx.1
      have hx2 : x ≤ b := hx.2
      constructor <;> (dsimp only [χ, m, rIn]; linarith)
    simp [g, hχ1]
  rw [← hGx, ← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [hcoeff n, smul_eq_mul, fourier_coe_apply]
  congr 2
  dsimp [ω]; push_cast; ring

/-- `Summable (fun n ↦ ‖c n‖ * n ^ 2)` implies `Summable (fun n ↦ ‖c n‖)`. -/
theorem summable_norm_of_summable_mul_sq {c : ℤ → ℂ}
    (hc : Summable (fun n : ℤ ↦ ‖c n‖ * (n : ℝ) ^ 2)) : Summable (fun n : ℤ ↦ ‖c n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (hc.add (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℤ ↦ if n = 0 then ‖c 0‖ else 0)
      (fun n hn ↦ by simp at hn; simp [hn])))
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte, add_zero]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ n ^ 2 := by have := sq_pos_of_ne_zero hn; omega
      exact_mod_cast this
    nlinarith [norm_nonneg (c n)]

/-- `Summable (fun n ↦ ‖c n‖ * n ^ 2)` implies `Summable (fun n ↦ ‖c n‖ * |n|)`. -/
theorem summable_norm_mul_abs_of_summable_mul_sq {c : ℤ → ℂ}
    (hc : Summable (fun n : ℤ ↦ ‖c n‖ * (n : ℝ) ^ 2)) :
    Summable (fun n : ℤ ↦ ‖c n‖ * |(n : ℝ)|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (hc.add (summable_norm_of_summable_mul_sq hc))
  have hle : |(n : ℝ)| ≤ (n : ℝ) ^ 2 + 1 := by
    have : 0 ≤ (|(n : ℝ)| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (n : ℝ)]
  nlinarith [norm_nonneg (c n)]

end FourierRep

/-! ### Regularity transfer for `x ↦ dividedDiff f x 0` -/

section DividedDiffRegularity

private theorem dividedDiff_zero_eq_integral {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f I)
    (hf0 : f 0 = 0) {x : ℝ} (hx : x ∈ I) :
    dividedDiff f x 0 = ∫ u in (0 : ℝ)..1, deriv f (u * x) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [dividedDiff, ↓reduceIte, mul_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, one_mul]
  · simp only [dividedDiff, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hx0), hf0, sub_zero]
    have hmem : ∀ u ∈ Set.Icc (0 : ℝ) 1, u * x ∈ I := fun u hu ↦ by
      have := hI_conv h0 hx (sub_nonneg.mpr hu.2) hu.1 (by ring)
      simpa using this
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (s * x)) (deriv f (u * x) * x) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hfd : DifferentiableAt ℝ f (u * x) :=
        ((hf (u * x) (hmem u hu)).differentiableWithinAt (by norm_num)).differentiableAt
          (hI_open.mem_nhds (hmem u hu))
      have hlin : HasDerivAt (fun s : ℝ ↦ s * x) x u := by
        simpa using (hasDerivAt_id u).mul_const x
      exact hfd.hasDerivAt.comp u hlin
    have hcont : ContinuousOn (fun u : ℝ ↦ deriv f (u * x) * x) (Set.Icc 0 1) := by
      have hderiv_cont : ContinuousOn (deriv f) I := by
        have h1 := hf.continuousOn_iteratedDerivWithin (m := 1) le_rfl hI_open.uniqueDiffOn
        refine h1.congr fun y hy ↦ ?_
        rw [iteratedDerivWithin_of_isOpen hI_open hy, iteratedDeriv_one]
      exact (hderiv_cont.comp (continuous_id.mul continuous_const).continuousOn hmem).mul
        continuousOn_const
    have hint : IntervalIntegrable (fun u : ℝ ↦ deriv f (u * x) * x) volume 0 1 :=
      hcont.intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [intervalIntegral.integral_mul_const, one_mul, zero_mul, hf0, sub_zero] at hftc
    exact (div_eq_iff hx0).mpr hftc.symm

private theorem continuousOn_integral_pow_iteratedDeriv {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} {k m : ℕ} (hkm : k + 1 ≤ m)
    (hf : ContDiffOn ℝ m f I) :
    ContinuousOn (fun z : ℝ ↦ ∫ u in (0 : ℝ)..1, u ^ k * iteratedDeriv (k + 1) f (u * z)) I := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI_open x hx
  have hcb : Metric.closedBall x (r / 2) ⊆ I :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let K : Set ℝ := (fun p : ℝ × ℝ ↦ p.1 * p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x (r / 2))
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall x (r / 2))).image continuous_mul
  have hK_sub : K ⊆ I := by
    rintro _ ⟨⟨u, z⟩, ⟨hu, hz⟩, rfl⟩
    have := hI_conv h0 (hcb hz) (sub_nonneg.mpr hu.2) hu.1 (by ring)
    simpa using this
  have hcont_k1 : ContinuousOn (iteratedDeriv (k + 1) f) I := by
    have h1 := hf.continuousOn_iteratedDerivWithin (m := k + 1)
      (by exact_mod_cast hkm) hI_open.uniqueDiffOn
    exact h1.congr fun y hy ↦ by rw [iteratedDerivWithin_of_isOpen hI_open hy]
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hcont_k1.mono hK_sub)
  have hball_mem : Metric.ball x (r / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x (by positivity)
  have hca : ContinuousAt
      (fun z : ℝ ↦ ∫ u in (0 : ℝ)..1, u ^ k * iteratedDeriv (k + 1) f (u * z)) x := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hball_mem] with z hz
      have hc : ContinuousOn (fun u : ℝ ↦ u ^ k * iteratedDeriv (k + 1) f (u * z))
          (Set.Icc 0 1) :=
        (continuous_pow k).continuousOn.mul
          (hcont_k1.comp (continuous_id.mul continuous_const).continuousOn
            (fun u hu ↦ hK_sub ⟨⟨u, z⟩, ⟨hu, Metric.ball_subset_closedBall hz⟩, rfl⟩))
      rw [Set.uIoc_of_le zero_le_one]
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hball_mem] with z hz
      refine Filter.Eventually.of_forall fun u hu ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_le : |u ^ k| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hu.1.le _)]
        exact pow_le_one₀ hu.1.le hu.2
      have hM_u : ‖iteratedDeriv (k + 1) f (u * z)‖ ≤ M :=
        hM _ ⟨⟨u, z⟩, ⟨⟨hu.1.le, hu.2⟩, Metric.ball_subset_closedBall hz⟩, rfl⟩
      rw [norm_mul, Real.norm_eq_abs]
      calc |u ^ k| * ‖iteratedDeriv (k + 1) f (u * z)‖
          ≤ 1 * M := mul_le_mul hu_le hM_u (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    · refine Filter.Eventually.of_forall fun u hu ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hux : u * x ∈ I := hK_sub ⟨⟨u, x⟩, ⟨⟨hu.1.le, hu.2⟩,
        Metric.mem_closedBall_self (by positivity)⟩, rfl⟩
      exact continuousAt_const.mul ((hcont_k1.continuousAt (hI_open.mem_nhds hux)).comp
        (continuousAt_const.mul continuousAt_id))
  exact hca.continuousWithinAt

private theorem hasDerivAt_integral_pow_iteratedDeriv {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} {k m : ℕ} (hkm : k + 2 ≤ m)
    (hf : ContDiffOn ℝ m f I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun z : ℝ ↦ ∫ u in (0 : ℝ)..1, u ^ k * iteratedDeriv (k + 1) f (u * z))
      (∫ u in (0 : ℝ)..1, u ^ (k + 1) * iteratedDeriv (k + 2) f (u * x)) x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI_open x hx
  have hcb : Metric.closedBall x (r / 2) ⊆ I :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let K : Set ℝ := (fun p : ℝ × ℝ ↦ p.1 * p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x (r / 2))
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall x (r / 2))).image continuous_mul
  have hK_sub : K ⊆ I := by
    rintro _ ⟨⟨u, z⟩, ⟨hu, hz⟩, rfl⟩
    have := hI_conv h0 (hcb hz) (sub_nonneg.mpr hu.2) hu.1 (by ring)
    simpa using this
  have hcont_k1 : ContinuousOn (iteratedDeriv (k + 1) f) I := by
    have h1 := hf.continuousOn_iteratedDerivWithin (m := k + 1)
      (by exact_mod_cast (by omega : k + 1 ≤ m)) hI_open.uniqueDiffOn
    exact h1.congr fun y hy ↦ by rw [iteratedDerivWithin_of_isOpen hI_open hy]
  have hcont_k2 : ContinuousOn (iteratedDeriv (k + 2) f) I := by
    have h1 := hf.continuousOn_iteratedDerivWithin (m := k + 2)
      (by exact_mod_cast hkm) hI_open.uniqueDiffOn
    exact h1.congr fun y hy ↦ by rw [iteratedDerivWithin_of_isOpen hI_open hy]
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hcont_k2.mono hK_sub)
  have hball_mem : Metric.ball x (r / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x (by positivity)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (x₀ := x)
    (s := Metric.ball x (r / 2))
    (F := fun z u ↦ u ^ k * iteratedDeriv (k + 1) f (u * z))
    (F' := fun z u ↦ u ^ (k + 1) * iteratedDeriv (k + 2) f (u * z))
    (bound := fun _ ↦ M) hball_mem ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hball_mem] with z hz
    have hc : ContinuousOn (fun u : ℝ ↦ u ^ k * iteratedDeriv (k + 1) f (u * z)) (Set.Icc 0 1) :=
      (continuous_pow k).continuousOn.mul
        (hcont_k1.comp (continuous_id.mul continuous_const).continuousOn
          (fun u hu ↦ hK_sub ⟨⟨u, z⟩, ⟨hu, Metric.ball_subset_closedBall hz⟩, rfl⟩))
    rw [Set.uIoc_of_le zero_le_one]
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · have hc : ContinuousOn (fun u : ℝ ↦ u ^ k * iteratedDeriv (k + 1) f (u * x)) (Set.Icc 0 1) :=
      (continuous_pow k).continuousOn.mul
        (hcont_k1.comp (continuous_id.mul continuous_const).continuousOn
          (fun u hu ↦ hK_sub ⟨⟨u, x⟩, ⟨hu, Metric.mem_closedBall_self (by positivity)⟩, rfl⟩))
    exact hc.intervalIntegrable_of_Icc zero_le_one
  · have hc : ContinuousOn (fun u : ℝ ↦ u ^ (k + 1) * iteratedDeriv (k + 2) f (u * x))
        (Set.Icc 0 1) :=
      (continuous_pow (k + 1)).continuousOn.mul
        (hcont_k2.comp (continuous_id.mul continuous_const).continuousOn
          (fun u hu ↦ hK_sub ⟨⟨u, x⟩, ⟨hu, Metric.mem_closedBall_self (by positivity)⟩, rfl⟩))
    rw [Set.uIoc_of_le zero_le_one]
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine Filter.Eventually.of_forall fun u hu z hz ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu_le : |u ^ (k + 1)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hu.1.le _)]
      exact pow_le_one₀ hu.1.le hu.2
    have hM_u : ‖iteratedDeriv (k + 2) f (u * z)‖ ≤ M :=
      hM _ ⟨⟨u, z⟩, ⟨⟨hu.1.le, hu.2⟩, Metric.ball_subset_closedBall hz⟩, rfl⟩
    rw [norm_mul, Real.norm_eq_abs]
    calc |u ^ (k + 1)| * ‖iteratedDeriv (k + 2) f (u * z)‖
        ≤ 1 * M := mul_le_mul hu_le hM_u (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun u hu z hz ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hmem : u * z ∈ I :=
      hK_sub ⟨⟨u, z⟩, ⟨⟨hu.1.le, hu.2⟩, Metric.ball_subset_closedBall hz⟩, rfl⟩
    have hdiff_k1 : DifferentiableAt ℝ (iteratedDeriv (k + 1) f) (u * z) := by
      have hdw := hf.differentiableOn_iteratedDerivWithin (m := k + 1)
        (by exact_mod_cast (by omega : k + 1 < m)) hI_open.uniqueDiffOn (u * z) hmem
      have hda := hdw.differentiableAt (hI_open.mem_nhds hmem)
      exact hda.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨I, hI_open.mem_nhds hmem, fun y hy ↦ (iteratedDerivWithin_of_isOpen hI_open hy).symm⟩)
    have hd_comp : HasDerivAt (fun w : ℝ ↦ iteratedDeriv (k + 1) f (u * w))
        (iteratedDeriv (k + 2) f (u * z) * u) z := by
      have hlin : HasDerivAt (fun w : ℝ ↦ u * w) u z := by
        simpa using (hasDerivAt_id z).const_mul u
      have hhd := hdiff_k1.hasDerivAt
      rw [← iteratedDeriv_succ] at hhd
      exact hhd.comp z hlin
    convert hd_comp.const_mul (u ^ k) using 1
    rw [pow_succ]; ring

private theorem contDiffOn_integral_pow_iteratedDeriv {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} :
    ∀ (d k : ℕ), ContDiffOn ℝ (k + d + 1 : ℕ) f I →
      ContDiffOn ℝ d
        (fun z : ℝ ↦ ∫ u in (0 : ℝ)..1, u ^ k * iteratedDeriv (k + 1) f (u * z)) I := by
  intro d
  induction d with
  | zero =>
    intro k hf
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_integral_pow_iteratedDeriv hI_conv hI_open h0 (by omega) hf
  | succ d ih =>
    intro k hf
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hI_open]
    refine ⟨fun x hx ↦
      (hasDerivAt_integral_pow_iteratedDeriv hI_conv hI_open h0 (by omega) hf
        hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    have hnext : ContDiffOn ℝ d
        (fun z : ℝ ↦ ∫ u in (0 : ℝ)..1, u ^ (k + 1) * iteratedDeriv (k + 2) f (u * z)) I :=
      ih (k + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf)
    refine hnext.congr fun x hx ↦ ?_
    exact (hasDerivAt_integral_pow_iteratedDeriv hI_conv hI_open h0 (by omega) hf hx).deriv

/-- If `f` is `C^{m+1}` on an open convex set `I ∋ 0` with `f 0 = 0`, then
`x ↦ dividedDiff f x 0` is `C^m` on `I`. -/
theorem contDiffOn_dividedDiff_zero {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} {m : ℕ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f I) (hf0 : f 0 = 0) :
    ContDiffOn ℝ m (fun x ↦ dividedDiff f x 0) I := by
  have h1 : ContDiffOn ℝ m
      (fun z : ℝ ↦ ∫ u in (0 : ℝ)..1, u ^ 0 * iteratedDeriv 1 f (u * z)) I :=
    contDiffOn_integral_pow_iteratedDeriv hI_conv hI_open h0 m 0 (by simpa using hf)
  refine h1.congr fun x hx ↦ ?_
  simp only [pow_zero, one_mul, iteratedDeriv_one]
  exact dividedDiff_zero_eq_integral hI_conv hI_open h0
    (hf.of_le (by exact_mod_cast (Nat.le_add_left 1 m))) hf0 hx

end DividedDiffRegularity

/-! ### Termwise Fourier evaluation of divided differences -/

section FourierDividedDiffEval

/-- Termwise evaluation of the first exponential divided difference for a Fourier-represented
function on the interior `(a, b)`. -/
theorem tsum_expDiv1_eq_dividedDiff {g : ℝ → ℝ} {ω : ℝ} {c : ℤ → ℂ} {a b : ℝ}
    (hω : 0 < ω) (hc : Summable (fun k : ℤ ↦ ‖c k‖ * (k : ℝ) ^ 2))
    (hrep : ∀ x ∈ Set.Icc a b, (g x : ℂ) = ∑' k : ℤ, c k * Complex.exp (Complex.I * (k * ω * x)))
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    ∑' k : ℤ, c k * expDiv1 (k * ω) x y = (dividedDiff g x y : ℂ) := by
  have hc_norm := summable_norm_of_summable_mul_sq hc
  have hc_abs := summable_norm_mul_abs_of_summable_mul_sq hc
  have hsumm_exp : ∀ z : ℝ, Summable (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k * ω * z))) := by
    intro z
    refine Summable.of_norm_bounded hc_norm fun k ↦ ?_
    rw [norm_mul, show Complex.I * ((k : ℂ) * (ω : ℂ) * (z : ℂ)) = ((k * ω * z : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hxy : x = y
  · subst hxy
    simp only [dividedDiff, ↓reduceIte, expDiv1]
    have hderiv_tsum : HasDerivAt
        (fun z : ℝ ↦ ∑' k : ℤ, c k * Complex.exp (Complex.I * (k * ω * z)))
        (∑' k : ℤ, c k * (Complex.I * (k * ω) * Complex.exp (Complex.I * (k * ω * x)))) x := by
      refine hasDerivAt_tsum
        (g := fun (k : ℤ) (z : ℝ) ↦ c k * Complex.exp (Complex.I * ((k : ℂ) * (ω : ℂ) * (z : ℂ))))
        (g' := fun (k : ℤ) (z : ℝ) ↦ c k * (Complex.I * ((k : ℂ) * (ω : ℂ)) *
          Complex.exp (Complex.I * ((k : ℂ) * (ω : ℂ) * (z : ℂ)))))
        (u := fun k : ℤ ↦ ‖c k‖ * (|(k : ℝ)| * ω))
        (by simpa only [mul_assoc] using hc_abs.mul_right ω)
        (fun k z ↦ ?_) (fun k z ↦ ?_) (hsumm_exp x) x
      · have h1 : HasDerivAt (fun w : ℝ ↦ Complex.I * ((k : ℂ) * (ω : ℂ) * (w : ℂ)))
            (Complex.I * (k * ω)) z := by
          have h0 : HasDerivAt (fun w : ℝ ↦ (Complex.I * ((k : ℂ) * (ω : ℂ))) * (w : ℂ))
              (Complex.I * ((k : ℂ) * (ω : ℂ))) z := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul
              (Complex.I * ((k : ℂ) * (ω : ℂ)))
          exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by ring)
        have h2 := (Complex.hasDerivAt_exp (Complex.I * ((k : ℂ) * (ω : ℂ) * (z : ℂ)))).comp z h1
        have h3 := h2.const_mul (c k)
        exact h3.congr_deriv (by ring)
      · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          show Complex.I * ((k : ℂ) * (ω : ℂ) * (z : ℂ)) = ((k * ω * z : ℝ) : ℂ) * Complex.I
            by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
          norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg hω.le]
    have hev : (fun z : ℝ ↦ (g z : ℂ)) =ᶠ[𝓝 x]
        (fun z : ℝ ↦ ∑' k : ℤ, c k * Complex.exp (Complex.I * (k * ω * z))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
      exact hrep z ⟨hz.1.le, hz.2.le⟩
    have hdg : HasDerivAt (fun z : ℝ ↦ (g z : ℂ))
        (∑' k : ℤ, c k * (Complex.I * (k * ω) * Complex.exp (Complex.I * (k * ω * x)))) x :=
      hderiv_tsum.congr_of_eventuallyEq hev
    have hdg_real : HasDerivAt g (∑' k : ℤ,
        c k * (Complex.I * (k * ω) * Complex.exp (Complex.I * (k * ω * x)))).re x := by
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdg
      have heqg : (⇑Complex.reCLM ∘ fun z : ℝ ↦ (g z : ℂ)) = g := funext fun _ ↦ rfl
      rwa [heqg] at hre
    have hdg_c : HasDerivAt (fun z : ℝ ↦ (g z : ℂ)) ((deriv g x : ℝ) : ℂ) x := by
      have hco := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        hdg_real.differentiableAt.hasDerivAt
      have heqc : (⇑Complex.ofRealCLM ∘ g) = fun z : ℝ ↦ (g z : ℂ) := funext fun _ ↦ rfl
      rwa [heqc] at hco
    simpa [Complex.ofReal_mul] using hdg.unique hdg_c
  · simp only [dividedDiff, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hxy), expDiv1]
    have hrew : ∀ k : ℤ, c k * ((Complex.exp (Complex.I * ((k * ω : ℝ) * x)) -
        Complex.exp (Complex.I * ((k * ω : ℝ) * y))) / (x - y : ℂ)) =
        (c k * Complex.exp (Complex.I * (k * ω * x)) -
          c k * Complex.exp (Complex.I * (k * ω * y))) / (x - y : ℂ) := fun k ↦ by
      push_cast; ring
    simp_rw [hrew, tsum_div_const, (hsumm_exp x).tsum_sub (hsumm_exp y),
      ← hrep x ⟨hx.1.le, hx.2.le⟩, ← hrep y ⟨hy.1.le, hy.2.le⟩]
    push_cast; rfl

/-- Termwise evaluation of `expQuot0` for a Fourier-represented function vanishing at `0`. -/
theorem tsum_expQuot0_eq_dividedDiff_zero {f : ℝ → ℝ} {ω : ℝ} {c : ℤ → ℂ} {a b : ℝ}
    (hω : 0 < ω) (hc : Summable (fun k : ℤ ↦ ‖c k‖ * (k : ℝ) ^ 2)) (hf0 : f 0 = 0)
    (h0_mem : (0 : ℝ) ∈ Set.Ioo a b)
    (hrep : ∀ x ∈ Set.Icc a b, (f x : ℂ) = ∑' k : ℤ, c k * Complex.exp (Complex.I * (k * ω * x)))
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    ∑' k : ℤ, c k * expQuot0 (k * ω) x = (dividedDiff f x 0 : ℂ) := by
  have hc_norm := summable_norm_of_summable_mul_sq hc
  have hsumm_c : Summable c := Summable.of_norm hc_norm
  have hsumm_exp : ∀ z : ℝ, Summable (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k * ω * z))) := by
    intro z
    refine Summable.of_norm_bounded hc_norm fun k ↦ ?_
    rw [norm_mul, show Complex.I * ((k : ℂ) * (ω : ℂ) * (z : ℂ)) = ((k * ω * z : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hx0 : x = 0
  · subst hx0
    have h1 := tsum_expDiv1_eq_dividedDiff hω hc hrep h0_mem h0_mem
    refine Eq.trans (tsum_congr fun k ↦ ?_) h1
    simp [expQuot0, expDiv1]
  · simp only [expQuot0, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hx0),
      dividedDiff, hf0, sub_zero]
    have hrew : ∀ k : ℤ, c k * ((Complex.exp (Complex.I * ((k * ω : ℝ) * x)) - 1) / (x : ℂ)) =
        (c k * Complex.exp (Complex.I * (k * ω * x)) - c k) / (x : ℂ) := fun k ↦ by
      push_cast; ring
    have hsum0 : ∑' k : ℤ, c k = 0 := by
      have h0 := hrep 0 ⟨h0_mem.1.le, h0_mem.2.le⟩
      simpa [hf0] using h0.symm
    simp_rw [hrew, tsum_div_const, (hsumm_exp x).tsum_sub hsumm_c,
      ← hrep x ⟨hx.1.le, hx.2.le⟩, hsum0, sub_zero]
    push_cast; rfl

/-- Termwise evaluation of the second exponential divided difference for a Fourier-represented
function vanishing at `0`. -/
theorem tsum_expDiv2_eq_dividedDiff {f : ℝ → ℝ} {ω : ℝ} {c : ℤ → ℂ} {a b : ℝ}
    (hω : 0 < ω) (hc : Summable (fun k : ℤ ↦ ‖c k‖ * (k : ℝ) ^ 2)) (hf0 : f 0 = 0)
    (h0_mem : (0 : ℝ) ∈ Set.Ioo a b)
    (hrep : ∀ x ∈ Set.Icc a b, (f x : ℂ) = ∑' k : ℤ, c k * Complex.exp (Complex.I * (k * ω * x)))
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    ∑' k : ℤ, c k * expDiv2 (k * ω) x y =
      (dividedDiff (fun z ↦ dividedDiff f z 0) x y : ℂ) := by
  let q : ℝ → ℝ := fun z ↦ dividedDiff f z 0
  have hc_abs := summable_norm_mul_abs_of_summable_mul_sq hc
  have hsumm_q : ∀ z : ℝ, Summable (fun k : ℤ ↦ c k * expQuot0 (k * ω) z) := fun z ↦ by
    refine Summable.of_norm_bounded (g := fun k : ℤ ↦ ‖c k‖ * (|(k : ℝ)| * ω))
      (by simpa only [mul_assoc] using hc_abs.mul_right ω) fun k ↦ ?_
    rw [norm_mul]
    have hbd := norm_expQuot0_le (k * ω) z
    rw [abs_mul, abs_of_pos hω] at hbd
    exact mul_le_mul_of_nonneg_left hbd (norm_nonneg (c k))
  by_cases hxy : x = y
  · subst hxy
    simp only [dividedDiff, ↓reduceIte, expDiv2]
    have hderiv_tsum : HasDerivAt (fun z : ℝ ↦ ∑' k : ℤ, c k * expQuot0 (k * ω) z)
        (∑' k : ℤ, c k * expQuot0Deriv (k * ω) x) x := by
      refine hasDerivAt_tsum (u := fun k : ℤ ↦ ‖c k‖ * (k : ℝ) ^ 2 * ω ^ 2)
        (hc.mul_right (ω ^ 2))
        (fun k z ↦ (hasDerivAt_expQuot0 (k * ω) z).const_mul (c k))
        (fun k z ↦ ?_) (hsumm_q x) x
      rw [norm_mul]
      calc ‖c k‖ * ‖expQuot0Deriv (k * ω) z‖
          ≤ ‖c k‖ * ((k * ω : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (norm_expQuot0Deriv_le (k * ω) z) (norm_nonneg _)
        _ = ‖c k‖ * (k : ℝ) ^ 2 * ω ^ 2 := by ring
    have hev : (fun z : ℝ ↦ (q z : ℂ)) =ᶠ[𝓝 x]
        (fun z : ℝ ↦ ∑' k : ℤ, c k * expQuot0 (k * ω) z) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
      exact (tsum_expQuot0_eq_dividedDiff_zero hω hc hf0 h0_mem hrep hz).symm
    have hdq : HasDerivAt (fun z : ℝ ↦ (q z : ℂ)) (∑' k : ℤ, c k * expQuot0Deriv (k * ω) x) x :=
      hderiv_tsum.congr_of_eventuallyEq hev
    have hdq_real : HasDerivAt q (∑' k : ℤ, c k * expQuot0Deriv (k * ω) x).re x := by
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdq
      have heqq : (⇑Complex.reCLM ∘ fun z : ℝ ↦ (q z : ℂ)) = q := funext fun _ ↦ rfl
      rwa [heqq] at hre
    have hdq_c : HasDerivAt (fun z : ℝ ↦ (q z : ℂ)) ((deriv q x : ℝ) : ℂ) x := by
      have hco := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        hdq_real.differentiableAt.hasDerivAt
      have heqc : (⇑Complex.ofRealCLM ∘ q) = fun z : ℝ ↦ (q z : ℂ) := funext fun _ ↦ rfl
      rwa [heqc] at hco
    exact hdq.unique hdq_c
  · simp only [dividedDiff, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hxy), expDiv2]
    have hrew : ∀ k : ℤ, c k * ((expQuot0 (k * ω) x - expQuot0 (k * ω) y) / (x - y : ℂ)) =
        (c k * expQuot0 (k * ω) x - c k * expQuot0 (k * ω) y) / (x - y : ℂ) := fun k ↦ by ring
    simp_rw [hrew, tsum_div_const, (hsumm_q x).tsum_sub (hsumm_q y),
      tsum_expQuot0_eq_dividedDiff_zero hω hc hf0 h0_mem hrep hx,
      tsum_expQuot0_eq_dividedDiff_zero hω hc hf0 h0_mem hrep hy]
    push_cast; rfl

end FourierDividedDiffEval

end Matrix
