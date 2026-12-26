/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.LoewnerRepresentation
public import QICLean.Channel.Convexity.OperatorConvexJensen
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.RemovableSingularity
import QICLean.Analysis.Measure.FiniteMeasureLimit
import QICLean.Channel.Convexity.IntegralJensen
import QICLean.Channel.Convexity.LoewnerKreinMilman
import QICLean.Channel.Convexity.OperatorMonotoneDual

/-!
# Loewner's Theorem (Wolf, Theorem 5.9)

This file proves Loewner's characterization of operator-monotone functions on `(0, ∞)`
(Wolf, *Quantum Channels & Operations*, Chapter 5, Theorem 5.9, Eq. (5.19)), establishing the
full three-way equivalence between:

1. **Operator monotonicity:** `IsOperatorMonotoneOn (Set.Ioi 0) f`.
2. **Pick analytic continuation:** `HasPickContinuation f`, i.e., `f` extends to a holomorphic
   function `F` on the slit plane `{z : ℂ | z.im ≠ 0 ∨ 0 < z.re}` mapping the open upper
   half-plane `{z : ℂ | 0 < z.im}` into the closed upper half-plane `{z : ℂ | 0 ≤ z.im}`.
3. **Loewner--Pick integral representation:** `LoewnerIntegralRep f`, i.e., there exist `a, b ∈ ℝ`
   with `0 ≤ b` and a finite Borel measure `μ` supported on `(-∞, 0]` such that
   `f x = a + b * x + ∫ y in Set.Iic 0, (1 + x * y) / (y - x) ∂μ` for all `x > 0`.

**Local fix (constant-function Pick boundary):** Wolf Theorem 5.9 prints strict positivity
`Im F(z) > 0` in item (2), which fails for constant functions `f(x) = c` (which are operator
monotone and satisfy item (3) with `b = 0, μ = 0`, yet have `Im F(z) = 0`). Documented in
`docs/paper-gaps/wolf_ch5_thm59_constant_pick_boundary.tex`. We formalize:

* `Matrix.loewner_tfae`: the unrestricted equivalence with `0 ≤ (F z).im` (`HasPickContinuation`).
* `Matrix.loewner_tfae_of_not_const`: the strict-Pick equivalence (`HasStrictPickContinuation`,
  `0 < (F z).im`) for every non-constant function on `(0, ∞)`.
* `Matrix.not_hasStrictPickContinuation_const`: explicit refutation of strict Pick positivity for
  constant functions.

Note also that continuity of `f` on `(0, ∞)` is not needed as an extra hypothesis because every
operator-monotone function on `(0, ∞)` is automatically continuous on `(0, ∞)`
(`Matrix.IsOperatorMonotoneOn.continuousOn_Ioi_of_Ioi`), and every function with a Pick
continuation or Loewner integral representation is analytic on `(0, ∞)`.

## Main results

* `Matrix.LoewnerIntegralRep`, `Matrix.HasPickContinuation`, `Matrix.HasStrictPickContinuation`
* `Matrix.LoewnerIntegralRep.isOperatorMonotoneOn`: `(3) ⇒ (1)`.
* `Matrix.LoewnerIntegralRep.hasPickContinuation` and `.hasStrictPickContinuation`: `(3) ⇒ (2)`.
* `Matrix.HasPickContinuation.loewnerIntegralRep`: `(2) ⇒ (3)`. The substitution
  `z = ((1 + w) / (1 - w)) ^ 2` maps the unit disk to the slit plane, and the Poisson formula for
  `(1 - w ^ 2) * (F z - F 1) / w` is the compact form `Matrix.HasCompactLoewnerRep`.
* `Matrix.loewner_tfae` and `Matrix.loewner_tfae_of_not_const`: Wolf, Theorem 5.9.
* `Matrix.not_hasStrictPickContinuation_const`: constant-function boundary refutation.

## References

* M. M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5, Theorem 5.9, Eq. (5.19).
* F. Hansen, *The fast track to Löwner's theorem*, Linear Algebra Appl. 438 (2013), 4557–4571.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal NNReal

namespace Matrix

/-! ### Predicates for Loewner's theorem -/

/-- The Loewner--Pick integral representation on `(0, ∞)` (Wolf, Theorem 5.9, Eq. (5.19)):
`f x = a + b * x + ∫ y in Set.Iic 0, (1 + x * y) / (y - x) ∂μ` for all `x > 0`, with `b ≥ 0` and
a finite Borel measure `μ` supported on `(-∞, 0]`. -/
def LoewnerIntegralRep (f : ℝ → ℝ) : Prop :=
  ∃ (a b : ℝ) (μ : Measure ℝ),
    0 ≤ b ∧ IsFiniteMeasure μ ∧ μ (Set.Iic (0 : ℝ))ᶜ = 0 ∧
    ∀ x > 0, f x = a + b * x + ∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ

/-- `f : ℝ → ℝ` admits a Pick analytic continuation to the slit plane `ℂ \ (-∞, 0]` mapping the
open upper half-plane into the closed upper half-plane (`0 ≤ (F z).im`). -/
def HasPickContinuation (f : ℝ → ℝ) : Prop :=
  ∃ F : ℂ → ℂ,
    DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0 ∨ 0 < z.re} ∧
    (∀ x : ℝ, 0 < x → F (x : ℂ) = (f x : ℂ)) ∧
    ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im

/-- `f : ℝ → ℝ` admits a strict Pick analytic continuation to the slit plane `ℂ \ (-∞, 0]`
mapping the open upper half-plane strictly into itself (`0 < (F z).im`). -/
def HasStrictPickContinuation (f : ℝ → ℝ) : Prop :=
  ∃ F : ℂ → ℂ,
    DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0 ∨ 0 < z.re} ∧
    (∀ x : ℝ, 0 < x → F (x : ℂ) = (f x : ℂ)) ∧
    ∀ z : ℂ, 0 < z.im → 0 < (F z).im

/-! ### Auxiliary bound for the Loewner kernel -/

section KernelAux

private theorem abs_loewnerKernel_real_le {x y : ℝ} (hx : 0 < x) (hy : y ≤ 0) :
    |(1 + x * y) / (y - x)| ≤ x + x⁻¹ := by
  have hden_pos : 0 < x - y := by linarith
  rw [abs_div, show |y - x| = x - y by rw [abs_of_neg (by linarith)]; ring]
  rw [div_le_iff₀ hden_pos]
  have h1 : |1 + x * y| ≤ 1 + x * (-y) := by
    calc |1 + x * y| ≤ |1| + |x * y| := abs_add_le _ _
      _ = 1 + x * (-y) := by rw [abs_one, abs_mul, abs_of_pos hx, abs_of_nonpos hy]
  have h2 : (x + x⁻¹) * (x - y) = x ^ 2 + 1 + x * (-y) + x⁻¹ * (-y) := by
    field_simp [hx.ne']; ring
  have hsq : 0 ≤ x ^ 2 := sq_nonneg x
  have hinv : 0 ≤ x⁻¹ * (-y) := mul_nonneg (inv_nonneg.mpr hx.le) (by linarith)
  linarith

end KernelAux

/-! ### Direction `(3) ⇒ (1)`: integral representation implies operator monotonicity -/

section RepToOpMon

/-- `(3) ⇒ (1)` of Wolf, Theorem 5.9: every function admitting a Loewner integral representation
is operator monotone on `(0, ∞)`. -/
theorem LoewnerIntegralRep.isOperatorMonotoneOn {f : ℝ → ℝ} (hf : LoewnerIntegralRep f) :
    IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) f := by
  obtain ⟨a, b, μ, hb, hμ_fin, -, hrep⟩ := hf
  have hInt_mon : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ))
      (fun x ↦ ∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ) := by
    let K : ℝ → ℝ → ℝ := fun y x ↦ (1 + x * y) / (y - x)
    have hK_int : ∀ x > 0, IntegrableOn (fun y ↦ K y x) (Set.Iic (0 : ℝ)) μ := fun x hx ↦ by
      have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ K y x) (μ.restrict (Set.Iic (0 : ℝ))) :=
        ((measurable_const.add (measurable_const.mul measurable_id)).div
          (measurable_id.sub measurable_const)).aestronglyMeasurable
      refine Integrable.of_bound hmeas (x + x⁻¹) ?_
      exact (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact abs_loewnerKernel_real_le hx hy)
    refine isOperatorMonotoneOn_integral (K := K)
      ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y hy ↦ ?_)) hK_int
    have hy_nonpos : y ≤ 0 := hy
    have hbase : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ))
        (fun x : ℝ ↦ (1 + y ^ 2) * (-(x + (-y))⁻¹) + (-y)) :=
      ((isOperatorMonotoneOn_neg_inv_add (I := Set.Ioi (0 : ℝ)) (c := -y)
        fun x hx ↦ by have : 0 < x := hx; linarith).const_mul (by positivity)).add_const (-y)
    refine hbase.congr fun x hx ↦ ?_
    have hxpos : 0 < x := hx
    have hne1 : x + -y ≠ 0 := by linarith
    have hne2 : y - x ≠ 0 := by linarith
    dsimp [K]
    field_simp [hne1, hne2]
    ring
  have hsum : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ))
      (fun x ↦ a + b * x + ∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ) := by
    have hlin : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) (fun x ↦ a + b * x) :=
      ((isOperatorMonotoneOn_id (Set.Ioi (0 : ℝ))).const_mul hb).add_const a |>.congr
        fun _ _ ↦ by dsimp; ring
    exact hlin.add hInt_mon
  exact hsum.congr fun x hx ↦ (hrep x hx).symm

end RepToOpMon

/-! ### The slit plane -/

private theorem setOf_im_ne_zero_or_re_pos :
    {z : ℂ | z.im ≠ 0 ∨ 0 < z.re} = slitPlane :=
  Set.ext fun _ ↦ or_comm

/-- Two holomorphic functions on the slit plane which agree on `(0, ∞)` are equal. -/
private theorem eqOn_slitPlane_of_eq_ofReal {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F slitPlane)
    (hG : DifferentiableOn ℂ G slitPlane) (h : ∀ x : ℝ, 0 < x → F x = G x) :
    EqOn F G slitPlane := by
  refine (hF.analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd isOpen_slitPlane) 
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane ?_
  have hlim : Tendsto (fun k : ℕ ↦ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
    · refine (Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).comp ?_
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · rw [Set.mem_compl_singleton_iff, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  exact hlim.frequently (Frequently.of_forall fun k ↦ h _ (by positivity))

/-! ### Direction `(3) ⇒ (2)`: integral representation implies Pick continuation -/

section RepToPick

private theorem compactLoewnerDenom_ne_zero {z : ℂ} (hz : z ∈ slitPlane) (u : Icc (0 : ℝ) 1) :
    (1 - (u.val : ℂ)) + u.val * z ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im, Complex.sub_im,
    Complex.one_im, Complex.mul_im, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at hre him
  rcases hz with hz | hz
  · exact (loewnerElem_denom_pos u.property hz).ne' hre
  · rw [him.resolve_right hz] at hre
    norm_num at hre

private theorem differentiableOn_integral_compactLoewnerKernel (ρ : Measure (Icc (0 : ℝ) 1))
    [IsFiniteMeasure ρ] :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ u, (z - 1) / ((1 - (u.val : ℂ)) + u.val * z) ∂ρ)
      slitPlane := by
  have hK (z : ℂ) (hz : z ∈ slitPlane) (u : Icc (0 : ℝ) 1) :
      HasDerivAt (fun z : ℂ ↦ (z - 1) / ((1 - (u.val : ℂ)) + u.val * z))
        (((1 - (u.val : ℂ)) + u.val * z) ^ 2)⁻¹ z := by
    have h := ((hasDerivAt_id z).sub_const 1).div
      (((hasDerivAt_id z).const_mul (u.val : ℂ)).const_add (1 - (u.val : ℂ)))
      (compactLoewnerDenom_ne_zero hz u)
    refine h.congr_deriv ?_
    rw [inv_eq_one_div]
    congr 1
    simp only [id]
    ring
  have hden : Continuous fun p : ℂ × Icc (0 : ℝ) 1 ↦ (1 - (p.2.val : ℂ)) + p.2.val * p.1 := by
    fun_prop
  have hne (p : ℂ × Icc (0 : ℝ) 1) (hp : p ∈ slitPlane ×ˢ (univ : Set (Icc (0 : ℝ) 1))) :
      (1 - (p.2.val : ℂ)) + p.2.val * p.1 ≠ 0 :=
    compactLoewnerDenom_ne_zero hp.1 p.2
  have hKc : ContinuousOn (fun p : ℂ × Icc (0 : ℝ) 1 ↦
      (p.1 - 1) / ((1 - (p.2.val : ℂ)) + p.2.val * p.1)) (slitPlane ×ˢ univ) :=
    (by fun_prop : Continuous fun p : ℂ × Icc (0 : ℝ) 1 ↦ p.1 - 1).continuousOn.div
      hden.continuousOn hne
  have hK'c : ContinuousOn (fun p : ℂ × Icc (0 : ℝ) 1 ↦
      ContinuousLinearMap.toSpanSingleton ℂ (((1 - (p.2.val : ℂ)) + p.2.val * p.1) ^ 2)⁻¹)
      (slitPlane ×ˢ univ) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := ℂ)).continuous.comp_continuousOn
      ((hden.pow 2).continuousOn.inv₀ fun p hp ↦ pow_ne_zero 2 (hne p hp))
  intro z hz
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ) (μ := ρ)
    (F := fun (z : ℂ) (u : Icc (0 : ℝ) 1) ↦ (z - 1) / ((1 - (u.val : ℂ)) + u.val * z))
    (isOpen_slitPlane.mem_nhds hz) isCompact_univ MeasurableSet.univ (measure_ne_top _ _)
    Subset.rfl hKc (fun u _ y hy ↦ (hK y hy u).differentiableAt.differentiableWithinAt)
    (hK'c.congr fun p hp ↦ (hK p.1 hp.1 p.2).hasFDerivAt.fderiv)
  simp only [Measure.restrict_univ] at h
  exact h.differentiableAt.differentiableWithinAt

/-- The function `z ↦ f 1 + ∫ u, (z - 1) / ((1 - u) + u * z) ∂ρ` continues `f` to the slit plane.
The imaginary part of the integrand is `Im z / |(1 - u) + u * z| ^ 2`. -/
private theorem HasCompactLoewnerRep.exists_pick_extension {f : ℝ → ℝ}
    (hf : HasCompactLoewnerRep f) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F slitPlane ∧ (∀ x : ℝ, 0 < x → F x = f x) ∧
      (∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im) ∧
      ((¬∃ c : ℝ, ∀ x > 0, f x = c) → ∀ z : ℂ, 0 < z.im → 0 < (F z).im) := by
  obtain ⟨ρ, hρ⟩ := hf
  let K : ℂ → Icc (0 : ℝ) 1 → ℂ := fun z u ↦ (z - 1) / ((1 - (u.val : ℂ)) + u.val * z)
  have hKu {z : ℂ} (hz : z ∈ slitPlane) : Continuous (K z) :=
    Continuous.div (by fun_prop) (by fun_prop) (compactLoewnerDenom_ne_zero hz)
  have hKint {z : ℂ} (hz : z ∈ slitPlane) : Integrable (K z) (ρ : Measure _) :=
    integrable_of_continuous_of_compactSpace (hKu hz) _
  let q : ℂ → Icc (0 : ℝ) 1 → ℝ := fun z u ↦
    z.im / Complex.normSq ((1 - (u.val : ℂ)) + u.val * z)
  have hqpos {z : ℂ} (hz : 0 < z.im) (u : Icc (0 : ℝ) 1) : 0 < q z u :=
    div_pos hz (Complex.normSq_pos.mpr (compactLoewnerDenom_ne_zero (Or.inr hz.ne') u))
  have hqc {z : ℂ} (hz : 0 < z.im) : Continuous (q z) :=
    continuous_const.div (Complex.continuous_normSq.comp (by fun_prop)) fun u ↦
      (Complex.normSq_pos.mpr (compactLoewnerDenom_ne_zero (Or.inr hz.ne') u)).ne'
  have him {z : ℂ} (hz : 0 < z.im) :
      ((f 1 : ℂ) + ∫ u, K z u ∂(ρ : Measure _)).im = ∫ u, q z u ∂(ρ : Measure _) := by
    rw [Complex.add_im, Complex.ofReal_im, zero_add, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm (hKint (Or.inr hz.ne'))]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [K, q, Complex.imCLM_apply, Complex.div_im, ← sub_div, Complex.add_re,
      Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero,
      zero_add]
    congr 1
    ring
  refine ⟨fun z ↦ f 1 + ∫ u, K z u ∂(ρ : Measure _), fun z hz ↦ ?_, fun x hx ↦ ?_,
    fun z hz ↦ ?_, fun hnc z hz ↦ ?_⟩
  · exact (differentiableOn_integral_compactLoewnerKernel (ρ : Measure _) z hz).const_add _
  · rw [hρ x hx, Complex.ofReal_add, ← integral_complex_ofReal]
    simp [K]
  · rw [him hz]
    exact integral_nonneg fun u ↦ (hqpos hz u).le
  · rw [him hz]
    refine (integral_nonneg fun u ↦ (hqpos hz u).le).lt_of_ne fun h ↦ hnc ⟨f 1, fun x hx ↦ ?_⟩
    rw [hρ x hx, finiteMeasure_eq_zero_of_integral_eq_zero (hqc hz) (hqpos hz) h.symm,
      integral_zero_measure, add_zero]

/-- `(3) ⇒ (2)` of Wolf, Theorem 5.9: every function with a Loewner integral representation has a
Pick continuation. -/
theorem LoewnerIntegralRep.hasPickContinuation {f : ℝ → ℝ} (hf : LoewnerIntegralRep f) :
    HasPickContinuation f := by
  obtain ⟨F, hF, hagree, him, -⟩ :=
    hf.isOperatorMonotoneOn.hasCompactLoewnerRep.exists_pick_extension
  exact ⟨F, setOf_im_ne_zero_or_re_pos ▸ hF, hagree, him⟩

/-- `(3) ⇒ (2)` of Wolf, Theorem 5.9 (strict Pick positivity for non-constant functions):
a non-constant function with a Loewner integral representation has a strict Pick continuation
with `0 < (F z).im` on the open upper half-plane. -/
theorem LoewnerIntegralRep.hasStrictPickContinuation {f : ℝ → ℝ} (hf : LoewnerIntegralRep f)
    (hnc : ¬∃ c : ℝ, ∀ x > 0, f x = c) : HasStrictPickContinuation f := by
  obtain ⟨F, hF, hagree, -, him⟩ :=
    hf.isOperatorMonotoneOn.hasCompactLoewnerRep.exists_pick_extension
  exact ⟨F, setOf_im_ne_zero_or_re_pos ▸ hF, hagree, him hnc⟩

end RepToPick

/-! ### Direction `(2) ⇒ (3)`: Pick continuation implies Loewner integral representation -/

section PickToRep

/-- A Pick continuation is symmetric under conjugation, so `Im F` has the sign of `Im z` on the
whole slit plane. -/
private theorem im_mul_im_nonneg_of_pick {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F slitPlane) (hagree : ∀ x : ℝ, 0 < x → F x = f x)
    (him : ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im) {z : ℂ} (hz : z ∈ slitPlane) :
    0 ≤ z.im * (F z).im := by
  have hconj_mem {w : ℂ} (hw : w ∈ slitPlane) : conj w ∈ slitPlane := by
    simpa [mem_slitPlane_iff] using hw
  have hconj : EqOn (conj ∘ F ∘ conj) F slitPlane := by
    refine eqOn_slitPlane_of_eq_ofReal (fun w hw ↦ ?_) hF fun x hx ↦ by simp [hagree x hx]
    have h := (hF.differentiableAt (isOpen_slitPlane.mem_nhds (hconj_mem hw))).conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 := him (conj z) (by simpa using h)
    have h2 := congrArg Complex.im (hconj hz)
    simp only [Function.comp_apply, Complex.conj_im] at h2
    exact mul_nonneg_of_nonpos_of_nonpos h.le (by linarith)
  · simp [h]
  · exact mul_nonneg h.le (him z h)

/-- The map `w ↦ ((1 + w) / (1 - w)) ^ 2` sends the open unit disk into the slit plane, and
preserves the sign of the imaginary part. -/
private theorem sq_cayley_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) :
    ((1 + w) / (1 - w)) ^ 2 ∈ slitPlane ∧
      ∃ c > 0, (((1 + w) / (1 - w)) ^ 2).im = c * w.im := by
  have hne : 1 - w ≠ 0 := fun h ↦ by
    rw [← sub_eq_zero.mp h, norm_one] at hw
    exact lt_irrefl _ hw
  have hN : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hne
  have hsq : w.re * w.re + w.im * w.im < 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hw two_ne_zero
  have hre : ((1 + w) / (1 - w)).re =
      (1 - (w.re * w.re + w.im * w.im)) / Complex.normSq (1 - w) := by
    simp only [Complex.div_re, ← add_div, Complex.add_re, Complex.sub_re, Complex.one_re,
      Complex.add_im, Complex.sub_im, Complex.one_im]
    congr 1
    ring
  have him : ((1 + w) / (1 - w)).im = 2 / Complex.normSq (1 - w) * w.im := by
    simp only [Complex.div_im, ← sub_div, Complex.add_re, Complex.sub_re, Complex.one_re,
      Complex.add_im, Complex.sub_im, Complex.one_im]
    rw [div_mul_eq_mul_div]
    congr 1
    ring
  have hre0 : 0 < ((1 + w) / (1 - w)).re := hre ▸ div_pos (by linarith) hN
  set m := (1 + w) / (1 - w)
  refine ⟨?_, 2 * m.re * (2 / Complex.normSq (1 - w)), by positivity, ?_⟩
  · rw [mem_slitPlane_iff, sq, Complex.mul_re, Complex.mul_im]
    by_cases h : m.im = 0
    · left
      rw [h]
      nlinarith
    · right
      rw [mul_comm m.im, ← two_mul]
      exact mul_ne_zero two_ne_zero (mul_ne_zero hre0.ne' h)
  · rw [sq, Complex.mul_im, him]
    ring

/-- Let `x = (√s - 1) / (√s + 1)`, so that `s = ((1 + x) / (1 - x)) ^ 2`. For `0 < r < 1` the
function `s ↦ f (((1 + r * x) / (1 - r * x)) ^ 2)` has the compact form of the Loewner
representation: this is the Poisson formula for
`(1 - w ^ 2) * (H w - H 0) / w`, where `H w = F (((1 + r * w) / (1 - r * w)) ^ 2)`. On the unit
circle the real part of this function at `exp (θ * I)` is `2 * sin θ * Im (H (exp (θ * I)))`, which
is nonnegative, and the Poisson kernel becomes the kernel of the representation with
`u = (1 - cos θ) / 2`. -/
private theorem hasCompactLoewnerRep_dilation_of_pick {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F slitPlane) (hagree : ∀ x : ℝ, 0 < x → F x = f x)
    (him : ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasCompactLoewnerRep fun s ↦
      f (((1 + r * ((√s - 1) / (√s + 1))) / (1 - r * ((√s - 1) / (√s + 1)))) ^ 2) := by
  let H : ℂ → ℂ := fun w ↦ F (((1 + r * w) / (1 - r * w)) ^ 2)
  have hrw {w : ℂ} (hw : w ∈ ball (0 : ℂ) r⁻¹) : ‖(r : ℂ) * w‖ < 1 := by
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (mul_lt_mul_of_pos_left hw hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
  have hH : DifferentiableOn ℂ H (ball 0 r⁻¹) := by
    refine hF.comp (fun w hw ↦ ?_) fun w hw ↦ (sq_cayley_mem_slitPlane (hrw hw)).1
    have hne : 1 - (r : ℂ) * w ≠ 0 := fun h ↦ by
      have := hrw hw
      rw [← sub_eq_zero.mp h, norm_one] at this
      exact lt_irrefl _ this
    exact ((by fun_prop : DifferentiableAt ℂ (fun w ↦ 1 + (r : ℂ) * w) w).div
      (by fun_prop) hne).pow 2 |>.differentiableWithinAt
  have hH0 : H 0 = f 1 := by simpa [H] using hagree 1 one_pos
  let g : ℂ → ℂ := fun w ↦ (1 - w ^ 2) * dslope H 0 w
  have hball : closedBall (0 : ℂ) 1 ⊆ ball 0 r⁻¹ :=
    closedBall_subset_ball ((one_lt_inv₀ hr0).mpr hr1)
  have hg : DifferentiableOn ℂ g (ball 0 r⁻¹) :=
    (by fun_prop : DifferentiableOn ℂ (fun w : ℂ ↦ 1 - w ^ 2) _).mul
      ((differentiableOn_dslope (ball_mem_nhds 0 (inv_pos.mpr hr0))).mpr hH)
  have hcirc (θ : ℝ) : circleMap 0 1 θ ∈ closedBall (0 : ℂ) 1 :=
    circleMap_mem_closedBall 0 zero_le_one θ
  have hmc : Continuous fun θ : ℝ ↦ (g (circleMap 0 1 θ)).re :=
    Complex.continuous_re.comp (hg.continuousOn.comp_continuous (continuous_circleMap 0 1)
      fun θ ↦ hball (hcirc θ))
  have hζ (θ : ℝ) : circleMap 0 1 θ = Real.cos θ + Real.sin θ * I := by
    simp [circleMap, Complex.exp_mul_I]
  have hm0 (θ : ℝ) : 0 ≤ (g (circleMap 0 1 θ)).re := by
    have hζ0 : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
    have h1 : g (circleMap 0 1 θ) = -(2 * Real.sin θ * I) * (H (circleMap 0 1 θ) - f 1) := by
      simp only [g]
      rw [dslope_of_ne _ hζ0, slope_def_field, hH0, sub_zero, mul_div_assoc', mul_div_right_comm]
      congr 1
      rw [div_eq_iff hζ0, hζ θ]
      have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      linear_combination -hcs + (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
    obtain ⟨hmem, c, hc, hcim⟩ := sq_cayley_mem_slitPlane (hrw (hball (hcirc θ)))
    have h2 := im_mul_im_nonneg_of_pick hF hagree him hmem
    have hs : ((r : ℂ) * circleMap 0 1 θ).im = r * Real.sin θ := by
      rw [Complex.im_ofReal_mul, hζ θ]
      simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
    rw [hcim, hs, show c * (r * Real.sin θ) * (F (((1 + r * circleMap 0 1 θ) /
      (1 - r * circleMap 0 1 θ)) ^ 2)).im = c * r * (Real.sin θ * (H (circleMap 0 1 θ)).im) by
        simp only [H]; ring] at h2
    have h3 := nonneg_of_mul_nonneg_right h2 (mul_pos hc hr0)
    rw [h1]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, Complex.re_ofNat,
      Complex.im_ofNat]
    linarith
  obtain ⟨ρ, hρ⟩ := exists_finiteMeasure_integral_eq (β := Icc (0 : ℝ) 1)
    (ν := volume.restrict (Ioc 0 (2 * π)))
    (w := fun θ ↦ (2 * π)⁻¹ * ((g (circleMap 0 1 θ)).re / 4))
    (((continuous_const.mul (hmc.div_const 4)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (fun θ ↦ by have := hm0 θ; positivity)
    (φ := fun θ ↦ ⟨(1 - Real.cos θ) / 2, by linarith [Real.cos_le_one θ],
      by linarith [Real.neg_one_le_cos θ]⟩) (by fun_prop)
  refine ⟨ρ, fun s hs ↦ ?_⟩
  set p := √s
  have hp : 0 < p := Real.sqrt_pos.mpr hs
  have hps : s = p ^ 2 := (Real.sq_sqrt hs.le).symm
  set x : ℝ := (p - 1) / (p + 1) with hx
  have hxp : x * (p + 1) = p - 1 := div_mul_cancel₀ _ (by positivity)
  have hx1 : |x| < 1 := by
    rw [hx, abs_div, abs_of_pos (by positivity : 0 < p + 1), div_lt_one (by positivity), abs_lt]
    constructor <;> linarith
  have hxball : (x : ℂ) ∈ ball (0 : ℂ) 1 := by simpa using hx1
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  -- the Poisson formula at the real point `x`
  have hP : (2 * π)⁻¹ * ∫ θ in Ioc 0 (2 * π),
      (1 - x ^ 2) / (1 - 2 * x * Real.cos θ + x ^ 2) * (g (circleMap 0 1 θ)).re = (g x).re := by
    have h := congrArg Complex.re ((hg.diffContOnCl_ball hball).circleAverage_poissonKernel_smul
      hxball)
    rw [Real.circleAverage_def, Complex.smul_re, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm] at h
    · rw [← h]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      have hden : ‖circleMap 0 1 θ - x‖ ^ 2 = 1 - 2 * x * Real.cos θ + x ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, hζ θ, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
        linear_combination Real.cos_sq_add_sin_sq θ
      have hP0 : poissonKernel 0 (x : ℂ) (circleMap 0 1 θ) =
          (1 - x ^ 2) / (1 - 2 * x * Real.cos θ + x ^ 2) := by
        rw [poissonKernel_def, sub_zero, sub_zero, hden, Complex.norm_real, Real.norm_eq_abs,
          sq_abs]
        simp
      beta_reduce
      rw [Pi.smul_apply', hP0, Complex.reCLM_apply, Complex.smul_re, smul_eq_mul]
    · refine (Continuous.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      refine Continuous.smul ?_ (hg.continuousOn.comp_continuous (continuous_circleMap 0 1)
        fun θ ↦ hball (hcirc θ))
      simp only [poissonKernel_def]
      refine Continuous.div (by fun_prop) (by fun_prop) fun θ h0 ↦ ?_
      rw [sq_eq_zero_iff, norm_eq_zero, sub_sub_sub_cancel_right, sub_eq_zero] at h0
      have : ‖circleMap 0 1 θ‖ < 1 := by rw [h0]; simpa using hx1
      simp at this
  have hgx : x * (g x).re = (1 - x ^ 2) * (f (((1 + r * x) / (1 - r * x)) ^ 2) - f 1) := by
    have h1 : (x : ℂ) * g x = (1 - x ^ 2) * (H x - f 1) := by
      rw [← hH0, ← sub_smul_dslope H 0 (x : ℂ), smul_eq_mul, sub_zero]
      simp only [g]
      ring
    have hrx : |r * x| < 1 := by
      rw [abs_mul, abs_of_pos hr0]
      nlinarith [abs_nonneg x]
    have h2 : H x = f (((1 + r * x) / (1 - r * x)) ^ 2) := by
      have hpos : 0 < ((1 + r * x) / (1 - r * x)) ^ 2 :=
        pow_pos (div_pos (by linarith [(abs_lt.mp hrx).1]) (by linarith [(abs_lt.mp hrx).2])) 2
      simpa [H] using hagree _ hpos
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    rw [Complex.re_ofReal_mul] at h3
    rw [h3]
    norm_cast
  have hone :
      ((1 + r * ((√1 - 1) / (√1 + 1))) / (1 - r * ((√1 - 1) / (√1 + 1)))) ^ 2 = (1 : ℝ) := by
    simp
  beta_reduce
  rw [hone, ← sub_eq_iff_eq_add', hρ _ (continuous_compactLoewnerKernel hs)]
  simp only [smul_eq_mul]
  refine mul_left_cancel₀ hx2.ne' (hgx.symm.trans ?_)
  rw [← hP, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have hu : 0 < 1 - (1 - Real.cos θ) / 2 + (1 - Real.cos θ) / 2 * s :=
    loewnerElem_denom_pos ⟨by linarith [Real.cos_le_one θ], by linarith [Real.neg_one_le_cos θ]⟩ hs
  have hden : (1 - 2 * x * Real.cos θ + x ^ 2) * (p + 1) ^ 2 =
      4 * (1 - (1 - Real.cos θ) / 2 + (1 - Real.cos θ) / 2 * s) := by
    rw [hps]
    linear_combination (x * (p + 1) + (p - 1) - 2 * Real.cos θ * (p + 1)) * hxp
  have hnum : x * (p + 1) ^ 2 = s - 1 := by
    rw [hps]
    linear_combination (p + 1) * hxp
  have hden0 : 1 - 2 * x * Real.cos θ + x ^ 2 ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hden
    linarith
  clear_value x
  have key : x / (1 - 2 * x * Real.cos θ + x ^ 2) =
      (s - 1) / (1 - (1 - Real.cos θ) / 2 + (1 - Real.cos θ) / 2 * s) / 4 := by
    rw [div_div, div_eq_div_iff hden0 (by positivity), ← hnum]
    linear_combination -x * hden
  beta_reduce
  linear_combination (2 * π)⁻¹ * (1 - x ^ 2) * (g (circleMap 0 1 θ)).re * key

/-- A function with a Pick continuation has the compact form of the Loewner representation. -/
theorem HasPickContinuation.hasCompactLoewnerRep {f : ℝ → ℝ} (hf : HasPickContinuation f) :
    HasCompactLoewnerRep f := by
  obtain ⟨F, hF, hagree, him⟩ := hf
  rw [setOf_im_ne_zero_or_re_pos] at hF
  have hr (k : ℕ) : 0 < 1 / ((k : ℝ) + 2) ∧ 1 / ((k : ℝ) + 2) < 1 :=
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]⟩
  refine .of_tendsto (fun k ↦ hasCompactLoewnerRep_dilation_of_pick hF hagree him
    (sub_pos.mpr (hr k).2) (sub_lt_self 1 (hr k).1)) fun s hs ↦ ?_
  have hlim : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have hp : 0 < √s := Real.sqrt_pos.mpr hs
  have hne : 1 - 1 * ((√s - 1) / (√s + 1)) ≠ 0 := by
    rw [one_mul, one_sub_div (by positivity)]
    exact (div_pos (by linarith) (by positivity)).ne'
  have hval : ((1 + 1 * ((√s - 1) / (√s + 1))) / (1 - 1 * ((√s - 1) / (√s + 1)))) ^ 2 = s := by
    rw [one_mul] at hne ⊢
    rw [show (1 + (√s - 1) / (√s + 1)) / (1 - (√s - 1) / (√s + 1)) = √s by
      rw [div_eq_iff hne]; field_simp; ring, Real.sq_sqrt hs.le]
  have hfc : ContinuousAt f s := by
    have h1 : ContinuousAt (fun x : ℝ ↦ (F x).re) s :=
      Complex.continuous_re.continuousAt.comp ((hF.differentiableAt (isOpen_slitPlane.mem_nhds
        (ofReal_mem_slitPlane.mpr hs))).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx
    rw [hagree x hx, Complex.ofReal_re]
  have hT : ContinuousAt (fun r : ℝ ↦
      ((1 + r * ((√s - 1) / (√s + 1))) / (1 - r * ((√s - 1) / (√s + 1)))) ^ 2) 1 :=
    ((by fun_prop : Continuous fun r : ℝ ↦ 1 + r * ((√s - 1) / (√s + 1))).continuousAt.div
      (by fun_prop : Continuous fun r : ℝ ↦ 1 - r * ((√s - 1) / (√s + 1))).continuousAt hne).pow 2
  have h := hT.tendsto.comp hlim
  rw [hval] at h
  exact hfc.tendsto.comp h

/-- `(2) ⇒ (3)` of Wolf, Theorem 5.9: every function admitting a Pick analytic continuation
admits a Loewner integral representation. -/
theorem HasPickContinuation.loewnerIntegralRep {f : ℝ → ℝ} (hf : HasPickContinuation f) :
    LoewnerIntegralRep f :=
  hf.hasCompactLoewnerRep.exists_integral_Iic

/-- Constant functions on `(0, ∞)` do not admit a strict Pick continuation (`0 < (F z).im`),
refuting the printed strict inequality in Wolf Theorem 5.9 (2) for constant functions: by the
identity theorem the continuation is constant. -/
theorem not_hasStrictPickContinuation_const (c : ℝ) :
    ¬HasStrictPickContinuation (fun _ ↦ c) := by
  intro ⟨F, hF, hagree, him⟩
  rw [setOf_im_ne_zero_or_re_pos] at hF
  have h := him I (by simp)
  rw [eqOn_slitPlane_of_eq_ofReal hF (differentiableOn_const (c : ℂ)) hagree
    (Or.inr (by simp)), Complex.ofReal_im] at h
  exact lt_irrefl _ h

end PickToRep

/-! ### Main TFAE statements (Wolf, Theorem 5.9) -/

/-- **Loewner's Theorem (Wolf, Theorem 5.9, unrestricted):** For `f : ℝ → ℝ`, the following are
equivalent:
1. `f` is operator monotone on `(0, ∞)`.
2. `f` admits a Pick analytic continuation to the slit plane `ℂ \ (-∞, 0]` mapping `{z | 0 < z.im}`
   into `{z | 0 ≤ z.im}`.
3. `f` admits the Loewner--Pick integral representation (Wolf, Eq. (5.19)). -/
theorem loewner_tfae (f : ℝ → ℝ) :
    List.TFAE
      [IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) f,
       HasPickContinuation f,
       LoewnerIntegralRep f] := by
  tfae_have 1 → 3 := fun hf ↦ hf.exists_loewner_integral_representation
  tfae_have 3 → 2 := fun hf ↦ hf.hasPickContinuation
  tfae_have 2 → 3 := fun hf ↦ hf.loewnerIntegralRep
  tfae_have 3 → 1 := fun hf ↦ hf.isOperatorMonotoneOn
  tfae_finish

/-- **Loewner's Theorem for non-constant functions (Wolf, Theorem 5.9 with strict Pick
positivity):** If `f : ℝ → ℝ` is not constant on `(0, ∞)`, then operator monotonicity on `(0, ∞)`,
existence of a strict Pick continuation (`0 < (F z).im`), and the Loewner--Pick integral
representation are equivalent. -/
theorem loewner_tfae_of_not_const {f : ℝ → ℝ} (hnc : ¬∃ c : ℝ, ∀ x > 0, f x = c) :
    List.TFAE
      [IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) f,
       HasStrictPickContinuation f,
       LoewnerIntegralRep f] := by
  tfae_have 1 → 3 := fun hf ↦ hf.exists_loewner_integral_representation
  tfae_have 3 → 2 := fun hf ↦ hf.hasStrictPickContinuation hnc
  tfae_have 2 → 3 := fun ⟨F, h1, h2, h3⟩ ↦
    HasPickContinuation.loewnerIntegralRep ⟨F, h1, h2, fun z hz ↦ (h3 z hz).le⟩
  tfae_have 3 → 1 := fun hf ↦ hf.isOperatorMonotoneOn
  tfae_finish

end Matrix
