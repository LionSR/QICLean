/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.DuhamelTrace
public import Mathlib.Analysis.Matrix.Order
import QICLean.Analysis.Exponential.ExpConjugation
import QICLean.Analysis.Exponential.ProductFormula
import QICLean.Analysis.Exponential.TraceExponentialPerturbation
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# A quadratic commutator bound on trace splitting

Along the path `Tr e^{(1-s)(A+B)} e^{sA} e^{sB}`, taking the real
part turns the derivative into the trace product of *two*
commutators. The first is estimated in operator norm, the second
by Duhamel and trace Hölder. The resulting weight `s²(1-s)/2`
has integral `1/24`, the exact leading coefficient for anticommuting
binary observables. No dimension or norm of `B` enters the relative
error bound.
-/

@[expose] public section

open NormedSpace Set
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B H K : Matrix n n ℂ}
local notation "Mat" => Matrix n n ℂ

omit [Nonempty n] in
/-- Semigroup growth from a one-sided spectral bound. -/
theorem norm_exp_smul_le_of_le (hA : A.IsHermitian) {a : ℝ}
    (ha : A ≤ a • (1 : Mat)) {u : ℝ} (hu : 0 ≤ u) :
    ‖exp (u • A)‖ ≤ Real.exp (a * u) := by
  have hua := hA.smul (IsSelfAdjoint.all u)
  have hl : u • A ≤ (a * u) • (1 : Mat) := by
    rw [mul_comm, mul_smul]
    exact smul_le_smul_of_nonneg_left ha hu
  have hd := hua.exp_le_exp_of_commute
    (isHermitian_one.smul (IsSelfAdjoint.all (a * u)))
    ((Commute.one_right _).smul_right _) hl
  have he : exp ((a * u) • (1 : Mat)) = Real.exp (a * u) • (1 : Mat) := by
    simpa using exp_add_smul_one (0 : Mat) (a * u)
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (Real.exp_pos _).le
    hua.isSelfAdjoint.exp_nonneg, Algebra.algebraMap_eq_smul_one, ← he]
  exact hd

section Bridge

omit [Nonempty n] in
private theorem bridge_deriv (A B : Mat) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (exp ((1 - r) • (A + B)) * exp (r • A) * exp (r • B)).trace.re)
      (exp ((1 - s) • (A + B)) * (exp (s • A) * B - B * exp (s • A)) * exp (s • B)).trace.re s := by
  let T : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (Complex.reLm ∘ₗ traceLinearMap n ℝ ℂ)
  have h : HasDerivAt (fun r : ℝ ↦ exp ((1 - r) • (A + B)))
      (-(exp ((1 - s) • (A + B)) * (A + B))) s := by
    simpa only [Function.comp_def, neg_smul, one_smul] using
      (hasDerivAt_exp_smul_const (A + B) (1 - s)).scomp s ((hasDerivAt_id' s).const_sub 1)
  have he : HasDerivAt (fun r : ℝ ↦ exp ((1 - r) • (A + B)) * exp (r • A) * exp (r • B))
      (exp ((1 - s) • (A + B)) * (exp (s • A) * B - B * exp (s • A)) * exp (s • B)) s :=
    ((h.mul (hasDerivAt_exp_smul_const' A s)).mul (hasDerivAt_exp_smul_const' B s)).congr_deriv
      (by simp only [Pi.mul_apply]; noncomm_ring)
  exact T.hasFDerivAt.comp_hasDerivAt s he

omit [DecidableEq n] [Nonempty n] in
/-- The real trace of a product of a skew-Hermitian matrix and two
Hermitian matrices sees only the commutator of the latter two. -/
theorem re_trace_mul_skew_mul_eq {M : Matrix n n ℂ}
    (hm : Mᴴ = -M) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (H * M * K).trace.re = (M * (K * H - H * K)).trace.re / 2 := by
  have h : (M * (H * K)).trace.re = -(H * M * K).trace.re := by
    conv_rhs => rw [← Complex.conj_re (H * M * K).trace, ← Complex.star_def, ← trace_conjTranspose]
    rw [conjTranspose_mul, conjTranspose_mul, hm, hK.eq, hH.eq, Matrix.neg_mul, Matrix.mul_neg,
      trace_neg, Complex.neg_re, neg_neg, trace_mul_comm K, Matrix.mul_assoc]
  have he : (M * (K * H)).trace = (H * M * K).trace := by
    rw [trace_mul_cycle', Matrix.mul_assoc]
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, he, h]
  ring

/-- The splitting derivative has two powers of the commutator, with
an interpolated partition function estimate. -/
theorem trace_splitting_derivative_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a s : ℝ} (ha : A ≤ a • (1 : Mat)) (hs : s ∈ Icc 0 1) :
    |(exp ((1 - s) • (A + B)) * (exp (s • A) * B - B * exp (s • A)) *
        exp (s • B)).trace.re| ≤
      ‖A * B - B * A‖ ^ 2 / 2 * (s ^ 2 * (1 - s)) *
        ((exp (A + B)).trace.re ^ (1 - s) * (Real.exp a * (exp B).trace.re) ^ s) := by
  let M := exp (s • A) * B - B * exp (s • A)
  have hm : Mᴴ = -M := by
    simp only [M, conjTranspose_sub, conjTranspose_mul, hB.eq,
      (hA.smul (IsSelfAdjoint.all s)).exp.eq, neg_sub]
  have ht := sub_nonneg.mpr hs.2
  have hh := hA.add hB
  rw [re_trace_mul_skew_mul_eq hm (hh.smul (IsSelfAdjoint.all (1 - s))).exp
    (hB.smul (IsSelfAdjoint.all s)).exp, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : ‖M‖ ≤ Real.exp (a * s) * ‖A * B - B * A‖ * s := by
    unfold M
    rw [norm_sub_rev, norm_sub_rev (A * B)]
    exact ProductFormula.norm_mul_exp_sub_exp_mul_le_growth _ _ hs.1
      (fun _ hu ↦ norm_exp_smul_le_of_le hA ha hu.1)
  have h2 := norm_trace_mul_exp_commutator_le hh hB M ht hs.1 (sub_add_cancel 1 s)
  rw [show (A + B) * B - B * (A + B) = A * B - B * A by noncomm_ring] at h2
  refine (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans h2)
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have hp := hh.re_trace_exp_nonneg
  have hq := hB.re_trace_exp_nonneg
  have hs0 := hs.1
  rw [Real.mul_rpow (Real.exp_pos _).le hq, ← Real.exp_mul]
  calc
    _ ≤ Real.exp (a * s) * ‖A * B - B * A‖ * s * ‖A * B - B * A‖ *
        ((exp (A + B)).trace.re ^ (1 - s) * (exp B).trace.re ^ s) * s * (1 - s) / 2 := by
      gcongr
    _ = _ := by ring

end Bridge

private theorem scalar_estimate {f d : ℝ → ℝ} {D P Q : ℝ}
    (hd : ∀ s, HasDerivAt f (d s) s)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, |d s| ≤ D * (s ^ 2 * (1 - s)) * ((1 - s) * P + s * Q)) :
    |f 1 - f 0| ≤ D * (2 * P + 3 * Q) / 60 := by
  let F (s : ℝ) := D * ((s ^ 3 / 3 - s ^ 4 / 2 + s ^ 5 / 5) * P +
    (s ^ 4 / 4 - s ^ 5 / 5) * Q)
  have hb (s : ℝ) :
      HasDerivAt F (D * (s ^ 2 * (1 - s)) * ((1 - s) * P + s * Q)) s := by
    have h3 := hasDerivAt_pow 3 s
    have h4 := hasDerivAt_pow 4 s
    have h5 := hasDerivAt_pow 5 s
    exact (((((h3.div_const 3).fun_sub (h4.div_const 2)).fun_add
      (h5.div_const 5)).mul_const P).fun_add
      (((h4.div_const 4).fun_sub (h5.div_const 5)).mul_const Q) |>.const_mul D).congr_deriv
        (by norm_num; ring)
  have he := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s ↦ f s - f 0)
    (fun s _ ↦ ((hd s).sub_const _).continuousAt.continuousWithinAt)
    (fun s _ ↦ ((hd s).sub_const _).hasDerivWithinAt) (by simp [F]) hb
    (fun s hs ↦ by rw [Real.norm_eq_abs]; exact h s ⟨hs.1, hs.2.le⟩)
    (right_mem_Icc.mpr zero_le_one)
  exact he.trans_eq (by unfold F; ring)

/-- **Trace splitting with a squared commutator.** The estimate uses only an
upper spectral bound on the first exponent. The constant `1/24` at zero
is the sum `(2 + 3) / 120`. -/
theorem abs_re_trace_exp_mul_sub_exp_add_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a : ℝ} (ha : A ≤ a • (1 : Mat)) :
    |(exp A * exp B).trace.re - (exp (A + B)).trace.re| ≤
      ‖A * B - B * A‖ ^ 2 * (2 * (exp (A + B)).trace.re +
        3 * (Real.exp a * (exp B).trace.re)) / 120 := by
  have he := scalar_estimate (D := ‖A * B - B * A‖ ^ 2 / 2)
    (P := (exp (A + B)).trace.re) (Q := Real.exp a * (exp B).trace.re)
    (bridge_deriv A B) (by
      intro s hs
      have hs' := sub_nonneg.mpr hs.2
      refine (trace_splitting_derivative_le hA hB ha hs).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.geom_mean_le_arith_mean2_weighted hs' hs.1
        (hA.add hB).re_trace_exp_nonneg
        (mul_nonneg (Real.exp_pos _).le hB.re_trace_exp_nonneg) (sub_add_cancel 1 s))
  simp only [sub_self, sub_zero, zero_smul, exp_zero, Matrix.one_mul, one_smul,
    Matrix.mul_one] at he
  exact he.trans_eq (by ring)

/-- Relative partition function error in terms of a spectral interval for
one exponent. This is uniform in the dimension and in the other exponent. -/
theorem abs_re_trace_exp_mul_sub_exp_add_le_width (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a b : ℝ} (ha : A ≤ a • (1 : Mat)) (hb : b • (1 : Mat) ≤ A) :
    |(exp A * exp B).trace.re - (exp (A + B)).trace.re| ≤
      ‖A * B - B * A‖ ^ 2 * ((2 + 3 * Real.exp (a - b)) / 120) * (exp (A + B)).trace.re := by
  have he := (hB.add (isHermitian_one.smul (IsSelfAdjoint.all b))).re_trace_exp_le
    (hA.add hB) (by rw [add_comm A]; exact add_le_add_right hb _)
  rw [exp_add_smul_one, trace_smul, Complex.real_smul, Complex.re_ofReal_mul] at he
  have h : Real.exp a * (exp B).trace.re ≤ Real.exp (a - b) * (exp (A + B)).trace.re := by
    have hu := mul_le_mul_of_nonneg_left he (Real.exp_pos (a - b)).le
    rwa [← mul_assoc, ← Real.exp_add, sub_add_cancel] at hu
  refine (abs_re_trace_exp_mul_sub_exp_add_le hA hB ha).trans ?_
  refine le_trans ?_ (le_of_eq (show ‖A * B - B * A‖ ^ 2 *
      (2 * (exp (A + B)).trace.re + 3 * (Real.exp (a - b) * (exp (A + B)).trace.re)) /
        120 = _ by ring))
  gcongr

section LeadingTerm

open Filter Topology

omit [Nonempty n]

private noncomputable def E (A : Mat) : ℝ → Mat :=
  dslope (fun u : ℝ ↦ exp (u • A)) 0

private theorem continuous_E (A : Mat) : Continuous (E A) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · exact continuousAt_dslope_same.mpr (hasDerivAt_exp_smul_const A (0 : ℝ)).differentiableAt
  exact (continuousAt_dslope_of_ne ht).mpr (hasDerivAt_exp_smul_const A t).continuousAt

private theorem E_zero (A : Mat) : E A 0 = A := by
  simp [E, dslope_same, (hasDerivAt_exp_smul_const A (0 : ℝ)).deriv]

private theorem exp_E (A : Mat) (u : ℝ) : exp (u • A) = 1 + u • E A u := by
  have he := sub_smul_dslope (fun v : ℝ ↦ exp (v • A)) 0 u
  simp only [sub_zero, zero_smul, exp_zero] at he
  rw [E, he, add_sub_cancel]

private noncomputable def scaledKernel (A B : Mat) (t s : ℝ) : ℝ :=
  let P := E A (s * t)
  let Q := E B (s * t)
  let R := E (A + B) ((1 - s) * t)
  s ^ 2 * (1 - s) / 2 * ((P * B - B * P) * (Q * R - R * Q)).trace.re

private theorem continuous_scaledKernel (A B : Mat) :
    Continuous (Function.uncurry (scaledKernel A B)) := by
  have := continuous_E A
  have := continuous_E B
  have := continuous_E (A + B)
  change Continuous (fun x : ℝ × ℝ ↦ scaledKernel A B x.1 x.2)
  simp only [scaledKernel]
  refine Continuous.mul (by fun_prop) (Complex.continuous_re.comp ?_)
  apply Continuous.matrix_trace
  fun_prop

private theorem scaled_deriv (hA : A.IsHermitian) (hB : B.IsHermitian) (t s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (exp ((1 - r) • (t • A + t • B)) *
        exp (r • t • A) * exp (r • t • B)).trace.re)
      (t ^ 4 * scaledKernel A B t s) s := by
  refine (bridge_deriv (t • A) (t • B) s).congr_deriv ?_
  have ha := hA.smul (IsSelfAdjoint.all t)
  have hb := hB.smul (IsSelfAdjoint.all t)
  have hm : (exp (s • t • A) * t • B - t • B * exp (s • t • A))ᴴ =
      -(exp (s • t • A) * t • B - t • B * exp (s • t • A)) := by
    simp only [conjTranspose_sub, conjTranspose_mul, hb.eq,
      (ha.smul (IsSelfAdjoint.all s)).exp.eq, neg_sub]
  rw [re_trace_mul_skew_mul_eq hm ((ha.add hb).smul (IsSelfAdjoint.all (1 - s))).exp
    (hb.smul (IsSelfAdjoint.all s)).exp, ← smul_add, smul_smul, smul_smul, smul_smul]
  rw [exp_E A, exp_E B, exp_E (A + B)]
  have h1 (P : Mat) : (1 + (s * t) • P) * t • B - t • B * (1 + (s * t) • P) =
      (s * t * t) • (P * B - B * P) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
    module
  have h2 (Q R : Mat) :
      (1 + (s * t) • Q) * (1 + ((1 - s) * t) • R) -
      (1 + ((1 - s) * t) • R) * (1 + (s * t) • Q) =
      (s * t * ((1 - s) * t)) • (Q * R - R * Q) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    module
  rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul, scaledKernel]
  ring

private theorem integral_scaledKernel_zero (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∫ s in (0 : ℝ)..1, scaledKernel A B 0 s) =
      ((A * B - B * A)ᴴ * (A * B - B * A)).trace.re / 24 := by
  have he (s : ℝ) : scaledKernel A B 0 s = s ^ 2 * (1 - s) / 2 *
      ((A * B - B * A)ᴴ * (A * B - B * A)).trace.re := by
    simp only [scaledKernel, mul_zero, E_zero, conjTranspose_sub, conjTranspose_mul,
      hA.eq, hB.eq, show B * (A + B) - (A + B) * B = B * A - A * B by noncomm_ring]
    rw [trace_mul_comm]
  simp only [he]
  rw [intervalIntegral.integral_mul_const]
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6 - x ^ 4 / 8) (s ^ 2 * (1 - s) / 2) s :=
    (((hasDerivAt_pow 3 s).div_const 6).fun_sub ((hasDerivAt_pow 4 s).div_const 8)).congr_deriv
      (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- **Exact fourth-order coefficient of the partition function error.**
The right-hand side is the squared Hilbert–Schmidt norm of the commutator
divided by 24. Both signs of the temperature parameter are allowed. -/
theorem tendsto_trace_exp_gap_div_fourth (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Tendsto (fun t : ℝ ↦ ((exp (t • A) * exp (t • B)).trace.re -
        (exp (t • (A + B))).trace.re) / t ^ 4) (𝓝[≠] 0)
      (𝓝 (((A * B - B * A)ᴴ * (A * B - B * A)).trace.re / 24)) := by
  have hc : Continuous fun t ↦ ∫ s in (0 : ℝ)..1, scaledKernel A B t s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_scaledKernel A B) 0 1
  rw [← integral_scaledKernel_zero hA hB]
  refine (tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  have hcont : Continuous (scaledKernel A B t) :=
    (continuous_scaledKernel A B).comp (continuous_const.prodMk continuous_id)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ scaled_deriv hA hB t s)
    ((continuous_const.mul hcont).intervalIntegrable 0 1)
  simp only [intervalIntegral.integral_const_mul, sub_self, sub_zero, zero_smul, exp_zero,
    Matrix.one_mul, one_smul, Matrix.mul_one, ← smul_add] at he
  exact (eq_div_iff (by positivity : t ^ 4 ≠ 0)).mpr ((mul_comm _ _).trans he)

end LeadingTerm

end Matrix
