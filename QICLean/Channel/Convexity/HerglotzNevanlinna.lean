/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Complex.Poisson
import QICLean.Analysis.Measure.FiniteMeasureLimit
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Herglotz and Nevanlinna--Pick integral representations

This file proves the classical Herglotz representation on the open unit disk and the
Nevanlinna--Pick integral representation on the open upper half-plane:

1. **Holomorphic uniqueness from real part (`Matrix.eq_const_of_re_eq_zero_on_ball`):** a
   holomorphic function on an open disk whose real part vanishes identically is constant.
2. **Herglotz representation on `ball 0 1` (`Matrix.herglotz_representation_ball`):** every
   holomorphic function `g` on the open unit disk with `Re g ≥ 0` satisfies
   `g w = I * (g 0).im + (g 0).re * ∫ θ, (exp (θ * I) + w) / (exp (θ * I) - w) ∂ρ` for a Borel
   probability measure `ρ` on `[0, 2π]`. For `r < 1` the Herglotz--Riesz formula represents
   `w ↦ g (r * w)` with the same kernel, and a weak limit as `r → 1` represents `g`.
3. **Nevanlinna--Pick representation on `{z | 0 < z.im}`
   (`Matrix.nevanlinna_representation_upperHalfPlane`):** pulling back the Herglotz representation
   along the Cayley transform `w ↦ I * (1 + w) / (1 - w)` and substituting
   `y = -cos (θ / 2) / sin (θ / 2)` yields
   `F z = a + b * z + ∫ y : ℝ, (1 + z * y) / (y - z) ∂μ` with `a, b ∈ ℝ`, `0 ≤ b`, and a finite
   Borel measure `μ` on `ℝ`.

## Main results

* `Matrix.eq_const_of_re_eq_zero_on_ball`: holomorphic functions with zero real part on a disk are
  constant.
* `Matrix.herglotz_representation_ball`: Herglotz integral representation on the open unit disk.
* `Matrix.nevanlinna_representation_upperHalfPlane`: Nevanlinna--Pick representation on the upper
  half-plane.

## References

* W. F. Donoghue, Jr., *Monotone Matrix Functions and Analytic Continuation*, Springer (1974),
  Chapter II.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

namespace Matrix

/-! ### Holomorphic uniqueness from vanishing real part -/

section HolomorphicUniqueness

/-- A holomorphic function on an open disk `ball 0 R` whose real part vanishes identically is
constant on `ball 0 R`. -/
theorem eq_const_of_re_eq_zero_on_ball {R : ℝ} {D : ℂ → ℂ}
    (hD : DifferentiableOn ℂ D (ball (0 : ℂ) R)) (hre : ∀ w ∈ ball (0 : ℂ) R, (D w).re = 0)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) (h0 : (0 : ℂ) ∈ ball (0 : ℂ) R) : D w = D 0 := by
  obtain ⟨c, hc⟩ := (hD.analyticOnNhd isOpen_ball).eq_const_of_re_eq_const hre isOpen_ball
    ⟨⟨0, h0⟩, (convex_ball (0 : ℂ) R).isPreconnected⟩
  rw [hc w hw, hc 0 h0]

end HolomorphicUniqueness

/-! ### Herglotz representation on the open unit disk -/

section HerglotzDisk

private theorem circleMap_mem_ball_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]

/-- The Herglotz--Riesz formula on the circle of radius `r < 1`. The two sides have the same real
part, by the Poisson formula, so their difference is constant, and it is zero at the centre. -/
private theorem herglotz_on_smaller_disk {g : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) :
    g w = I * ((g 0).im : ℂ) +
      circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • ((g ζ).re : ℂ)) 0 r := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have hgs : ContinuousOn g (sphere (0 : ℂ) r) :=
    hg.continuousOn.mono (sphere_subset_closedBall.trans hsub)
  have hre : ContinuousOn (fun ζ ↦ (g ζ).re) (sphere (0 : ℂ) r) :=
    Complex.continuous_re.comp_continuousOn hgs
  let H : ℂ → ℂ := fun z ↦ circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • ((g ζ).re : ℂ)) 0 r
  have hns {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : z ∉ sphere (0 : ℂ) |r| := by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr0]
    exact (mem_ball_zero_iff.mp hz).ne
  have hH : DifferentiableOn ℂ H (ball (0 : ℂ) r) :=
    (differentiableOn_circleAverage_herglotzRieszKernel_smul
      ((Complex.continuous_ofReal.comp_continuousOn hre).circleIntegrable hr0.le)).mono
        fun _ hz ↦ hns hz
  have hHre (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : (H z).re = (g z).re := by
    have hk : ContinuousOn (Complex.re ∘ herglotzRieszKernel 0 z) (sphere (0 : ℂ) r) := by
      simpa [abs_of_pos hr0] using Complex.continuous_re.comp_continuousOn
        (continuousOn_herglotzRieszKernel_sphere (hns hz))
    rw [re_circleAverage_herglotzRieszKernel_smul (hre.circleIntegrable hr0.le) (hns hz),
      ← (hg.diffContOnCl_ball hsub).circleAverage_re_herglotzRieszKernel_smul hz,
      ← Complex.reCLM_apply,
      ← Complex.reCLM.circleAverage_comp_comm ((hk.smul hgs).circleIntegrable hr0.le)]
    congr 1
    ext ζ
    simp
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
  have hH0 : (H 0).im = 0 := by
    have hk : ∀ ζ ∈ sphere (0 : ℂ) |r|,
        herglotzRieszKernel 0 0 ζ • ((g ζ).re : ℂ) = ((g ζ).re : ℂ) := fun ζ hζ ↦ by
      have hζ0 : ζ ≠ 0 := ne_of_mem_sphere hζ (abs_pos.mpr hr0.ne').ne'
      simp [herglotzRieszKernel_def, div_self hζ0]
    have h := Complex.ofRealCLM.circleAverage_comp_comm (hre.circleIntegrable hr0.le)
    simp only [H]
    rw [Real.circleAverage_congr_sphere hk]
    exact (congrArg Complex.im h).trans (Complex.ofReal_im _)
  have hD := eq_const_of_re_eq_zero_on_ball (D := fun z ↦ H z - g z)
    (hH.sub (hg.mono (ball_subset_ball hr1.le))) (fun z hz ↦ by simp [hHre z hz]) hw h0
  have h2 : H 0 - g 0 = -(I * ((g 0).im : ℂ)) := by
    apply Complex.ext <;> simp [hHre 0 h0, hH0]
  linear_combination -h2 - hD

/-- The representation with a finite measure on `[0, 2π]`. The Herglotz--Riesz kernel is invariant
under dilation, so for `r < 1` the function `w ↦ g (r * w)` is represented by the measure with
density `(2π)⁻¹ * Re (g (r * exp (θ * I)))`; these measures have total mass `Re (g 0)`, and a weak
limit as `r → 1` represents `g`. -/
private theorem exists_finiteMeasure_herglotz {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hre : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (g w).re) :
    ∃ ρ : FiniteMeasure (Set.Icc (0 : ℝ) (2 * π)), ∀ w ∈ ball (0 : ℂ) 1,
      g w = I * ((g 0).im : ℂ) + ∫ θ : Set.Icc (0 : ℝ) (2 * π),
        (Complex.exp ((θ.val : ℂ) * I) + w) / (Complex.exp ((θ.val : ℂ) * I) - w)
          ∂(ρ : Measure _) := by
  let K : ℂ → Set.Icc (0 : ℝ) (2 * π) → ℂ := fun w θ ↦
    (Complex.exp ((θ.val : ℂ) * I) + w) / (Complex.exp ((θ.val : ℂ) * I) - w)
  have hKc {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : Continuous (K w) :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ h ↦ by
      rw [mem_ball_zero_iff, ← sub_eq_zero.mp h, Complex.norm_exp_ofReal_mul_I] at hw
      exact lt_irrefl _ hw
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr (k : ℕ) : 0 < r k ∧ r k < 1 := by
    have h : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    exact ⟨sub_pos.mpr h, sub_lt_self 1 (by positivity)⟩
  have hrlim : Tendsto r atTop (𝓝 1) := by
    have h : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using h.const_sub 1
  have hrep (k : ℕ) : ∃ ρ : FiniteMeasure (Set.Icc (0 : ℝ) (2 * π)), ∀ w ∈ ball (0 : ℂ) 1,
      g (r k * w) = I * ((g 0).im : ℂ) + ∫ θ, K w θ ∂(ρ : Measure _) := by
    have hc : Continuous fun θ ↦ (g (circleMap 0 (r k) θ)).re :=
      Complex.continuous_re.comp (hg.continuousOn.comp_continuous (continuous_circleMap 0 _)
        (circleMap_mem_ball_one (hr k).1.le (hr k).2))
    obtain ⟨ρ, hρ⟩ := exists_finiteMeasure_integral_eq (β := Set.Icc (0 : ℝ) (2 * π))
      (ν := volume.restrict (Set.Ioc 0 (2 * π)))
      (w := fun θ ↦ (2 * π)⁻¹ * (g (circleMap 0 (r k) θ)).re)
      ((continuous_const.mul hc).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (fun θ ↦ mul_nonneg (by positivity)
        (hre _ (circleMap_mem_ball_one (hr k).1.le (hr k).2 θ)))
      (φ := Set.projIcc 0 (2 * π) Real.two_pi_pos.le) continuous_projIcc.measurable
    refine ⟨ρ, fun w hw ↦ ?_⟩
    have hrw : (r k : ℂ) * w ∈ ball (0 : ℂ) (r k) := by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr k).1.le]
      exact mul_lt_of_lt_one_right (hr k).1 hw
    rw [herglotz_on_smaller_disk (hr k).1 (hr k).2 hg hrw, hρ (K w) (hKc hw),
      Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_smul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    have hr0 : (r k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr k).1.ne'
    have hker : herglotzRieszKernel 0 (r k * w) (circleMap 0 (r k) θ) =
        K w (Set.projIcc 0 (2 * π) Real.two_pi_pos.le θ) := by
      rw [Set.projIcc_of_mem _ (Set.Ioc_subset_Icc_self hθ), herglotzRieszKernel_def]
      simp only [K, circleMap, sub_zero, zero_add, ← mul_add, ← mul_sub]
      rw [mul_div_mul_left _ _ hr0]
    simp only [hker, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  choose ρ hρ using hrep
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmass (k : ℕ) : (ρ k).mass ≤ (g 0).re.toNNReal := by
    have h := congrArg Complex.re (hρ k 0 h0)
    have hK0 : K 0 = fun _ ↦ 1 := by
      ext θ
      simp [K]
    rw [hK0, integral_const] at h
    simp only [mul_zero, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      zero_mul, sub_zero, zero_add, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] at h
    exact (Real.le_toNNReal_iff_coe_le (hre 0 h0)).mpr h.ge
  obtain ⟨σ, U, hU, hσ⟩ := exists_finiteMeasure_tendsto_integral hmass
  refine ⟨σ, fun w hw ↦ ?_⟩
  have hlim : Tendsto (fun k ↦ ∫ θ, K w θ ∂(ρ k : Measure _)) U
      (𝓝 (∫ θ, K w θ ∂(σ : Measure _))) := by
    have hi (τ : Measure (Set.Icc (0 : ℝ) (2 * π))) [IsFiniteMeasure τ] : Integrable (K w) τ :=
      integrable_of_continuous_of_compactSpace (hKc hw) τ
    have h1 := hσ _ (Complex.continuous_re.comp (hKc hw))
    have h2 := hσ _ (Complex.continuous_im.comp (hKc hw))
    have h := ((Complex.continuous_ofReal.tendsto _).comp h1).add
      (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const I)
    have hsplit (τ : Measure (Set.Icc (0 : ℝ) (2 * π))) [IsFiniteMeasure τ] :
        ((∫ θ, (K w θ).re ∂τ : ℝ) : ℂ) + ((∫ θ, (K w θ).im ∂τ : ℝ) : ℂ) * I = ∫ θ, K w θ ∂τ :=
      integral_re_add_im (hi τ)
    exact (hsplit (σ : Measure _)) ▸ h.congr fun k ↦ hsplit (ρ k : Measure _)
  have hgw : Tendsto (fun k ↦ g (r k * w)) atTop (𝓝 (g w)) := by
    refine ((hg.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp ?_)
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp hrlim).mul_const w
  exact tendsto_nhds_unique (hgw.mono_left hU)
    ((tendsto_const_nhds.add hlim).congr fun k ↦ (hρ k w hw).symm)

/-- **Herglotz integral representation on the open unit disk:** Every holomorphic function `g` on
`ball 0 1` with `0 ≤ (g w).re` admits a Borel probability measure `ρ` on `[0, 2π]` such that
`g w = I * (g 0).im + (g 0).re * ∫ θ, (exp (θ * I) + w) / (exp (θ * I) - w) ∂ρ` for all
`w ∈ ball 0 1`. -/
theorem herglotz_representation_ball {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hre_nonneg : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (g w).re) :
    ∃ ρ : ProbabilityMeasure (Set.Icc (0 : ℝ) (2 * π)),
      ∀ w ∈ ball (0 : ℂ) 1,
        g w = I * ((g 0).im : ℂ) +
          ((g 0).re : ℂ) * ∫ θ : Set.Icc (0 : ℝ) (2 * π),
            (Complex.exp ((θ.val : ℂ) * I) + w) / (Complex.exp ((θ.val : ℂ) * I) - w)
              ∂(ρ : Measure _) := by
  obtain ⟨σ, hσ⟩ := exists_finiteMeasure_herglotz hg hre_nonneg
  have : Nonempty (Set.Icc (0 : ℝ) (2 * π)) := ⟨⟨0, le_rfl, Real.two_pi_pos.le⟩⟩
  have hmass : (g 0).re = σ.mass := by
    have h := congrArg Complex.re (hσ 0 (mem_ball_self one_pos))
    simp only [add_zero, sub_zero, div_self (Complex.exp_ne_zero _), integral_const] at h
    simpa using h
  refine ⟨σ.normalize, fun w hw ↦ ?_⟩
  have h : (σ : Measure _) = (σ.mass : ℝ≥0) • (σ.normalize : Measure (Set.Icc (0 : ℝ) (2 * π))) :=
    congrArg FiniteMeasure.toMeasure σ.self_eq_mass_smul_normalize
  rw [hσ w hw, hmass]
  conv_lhs => rw [h]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

end HerglotzDisk

/-! ### Cayley transform to Nevanlinna--Pick representation on the upper half-plane -/

section NevanlinnaUpperHalfPlane

private theorem norm_cayley_lt_one {z : ℂ} (hz : 0 < z.im) :
    ‖(z - I) / (z + I)‖ < 1 := by
  have hzI_ne : z + I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hzI_ne)]
  have hsq : ‖z - I‖ ^ 2 < ‖z + I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im,
      Complex.I_im, Complex.add_re, add_zero, Complex.add_im]
    linarith
  nlinarith [norm_nonneg (z - I), norm_nonneg (z + I)]

private theorem cayley_upper_im_pos {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < (I * (1 + w) / (1 - w)).im := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w : 1 - w ≠ 0 := fun h ↦ by
    have : w = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hw_lt; exact lt_irrefl _ hw_lt
  have hsq : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1w
  have him : (I * (1 + w) / (1 - w)).im = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
    rw [Complex.div_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, zero_add, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
    ring
  rw [him]
  refine div_pos ?_ hsq
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg w]

private theorem exp_mul_I_eq_cayley_neg_cot {θ : ℝ} (hs : Real.sin (θ / 2) ≠ 0) :
    let y : ℝ := -Real.cos (θ / 2) / Real.sin (θ / 2)
    Complex.exp ((θ : ℂ) * I) = ((y : ℂ) - I) / ((y : ℂ) + I) := by
  intro y
  have hs_ne : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hyI : (y : ℂ) + I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this
  have hy_eq : (y : ℂ) = -(Real.cos (θ / 2) : ℂ) / (Real.sin (θ / 2) : ℂ) := by
    dsimp [y]; simp [Complex.ofReal_div, Complex.ofReal_neg]
  have hnum : (y : ℂ) - I = -(((Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * I) /
      (Real.sin (θ / 2) : ℂ)) := by
    rw [hy_eq]; field_simp [hs_ne]; ring
  have hden : (y : ℂ) + I = -(((Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * I) /
      (Real.sin (θ / 2) : ℂ)) := by
    rw [hy_eq]; field_simp [hs_ne]; ring
  have he1 : (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * I =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * I) := by
    rw [Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have he2 : (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * I =
      Complex.exp (-(((θ / 2 : ℝ) : ℂ) * I)) := by
    rw [show -(((θ / 2 : ℝ) : ℂ) * I) = (((-(θ / 2) : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
  rw [hnum, hden, neg_div_neg_eq, div_div_div_cancel_right₀ hs_ne, he1, he2, ← Complex.exp_sub]
  congr 1; push_cast; ring

private theorem cayley_herglotz_kernel_eq_nevanlinna {z : ℂ} (hz : 0 < z.im) (y : ℝ) :
    let ζ : ℂ := ((y : ℂ) - I) / ((y : ℂ) + I)
    let w : ℂ := (z - I) / (z + I)
    I * ((ζ + w) / (ζ - w)) = (1 + z * (y : ℂ)) / ((y : ℂ) - z) := by
  intro ζ w
  have hyI : (y : ℂ) + I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this
  have hzI : z + I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hyz : (y : ℂ) - z ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hadd : ζ + w = (2 * (1 + z * (y : ℂ))) / (((y : ℂ) + I) * (z + I)) := by
    dsimp [ζ, w]; rw [div_add_div _ _ hyI hzI]; congr 1
    ring_nf; simp [Complex.I_sq]; ring
  have hsub : ζ - w = (2 * I * ((y : ℂ) - z)) / (((y : ℂ) + I) * (z + I)) := by
    dsimp [ζ, w]; rw [div_sub_div _ _ hyI hzI]; congr 1; ring
  rw [hadd, hsub, div_div_div_cancel_right₀ (mul_ne_zero hyI hzI)]
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [h2I, hyz]

/-- **Nevanlinna--Pick integral representation on the upper half-plane:** Every holomorphic
function `F` on `{z : ℂ | 0 < z.im}` with `0 ≤ (F z).im` admits real constants `a, b` with
`0 ≤ b` and a finite Borel measure `μ` on `ℝ` such that
`F z = a + b * z + ∫ y : ℝ, (1 + z * y) / (y - z) ∂μ` for all `z` with `0 < z.im`. -/
theorem nevanlinna_representation_upperHalfPlane {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (him : ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im) :
    ∃ (a b : ℝ) (μ : Measure ℝ),
      0 ≤ b ∧ IsFiniteMeasure μ ∧
      ∀ z : ℂ, 0 < z.im →
        F z = (a : ℂ) + (b : ℂ) * z + ∫ y : ℝ, (1 + z * (y : ℂ)) / ((y : ℂ) - z) ∂μ := by
  let φ : ℂ → ℂ := fun w ↦ I * (1 + w) / (1 - w)
  let g : ℂ → ℂ := fun w ↦ -I * F (φ w)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
    refine (differentiableOn_const (-I)).mul ?_
    refine hF.comp ?_ fun w hw ↦ cayley_upper_im_pos hw
    refine ((differentiableOn_const I).mul ((differentiableOn_const 1).add differentiableOn_id)).div
      ((differentiableOn_const 1).sub differentiableOn_id) fun w hw h0 ↦ ?_
    have : w = 1 := (sub_eq_zero.mp h0).symm
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [this, norm_one] at hw_lt; exact lt_irrefl _ hw_lt
  have hg_re_nonneg : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (g w).re := fun w hw ↦ by
    have : (g w).re = (F (φ w)).im := by simp [g, Complex.mul_re]
    rw [this]; exact him _ (cayley_upper_im_pos hw)
  obtain ⟨ρ, hρ⟩ := herglotz_representation_ball hg_diff hg_re_nonneg
  let c : ℝ := (g 0).re
  have hc_nonneg : 0 ≤ c := hg_re_nonneg 0 (mem_ball_self zero_lt_one)
  let ψ : Set.Icc (0 : ℝ) (2 * π) → ℝ := fun θ ↦ -Real.cos (θ.val / 2) / Real.sin (θ.val / 2)
  have hψ_meas : Measurable ψ := by fun_prop
  -- the endpoints of `[0, 2π]`, which correspond to `y = ∞`
  let B : Set (Set.Icc (0 : ℝ) (2 * π)) := {θ | Real.sin (θ.val / 2) = 0}
  have hB_meas : MeasurableSet B :=
    (isClosed_singleton.preimage (by fun_prop :
      Continuous fun θ : Set.Icc (0 : ℝ) (2 * π) ↦ Real.sin (θ.val / 2))).measurableSet
  let b : ℝ := c * (ρ : Measure _).real B
  have hb_nonneg : 0 ≤ b := mul_nonneg hc_nonneg measureReal_nonneg
  let μ : Measure ℝ := c.toNNReal • ((ρ : Measure _).restrict Bᶜ).map ψ
  have hμ_fin : IsFiniteMeasure μ := by
    have := Measure.isFiniteMeasure_map ((ρ : Measure _).restrict Bᶜ) ψ
    infer_instance
  refine ⟨-(g 0).im, b, μ, hb_nonneg, hμ_fin, fun z hz ↦ ?_⟩
  let w : ℂ := (z - I) / (z + I)
  have hw_mem : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; exact norm_cayley_lt_one hz
  have hzI : z + I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hφw : φ w = z := by
    dsimp [φ, w]
    have h1w : 1 - (z - I) / (z + I) = (2 * I) / (z + I) := by field_simp [hzI]; ring
    have h1p : 1 + (z - I) / (z + I) = (2 * z) / (z + I) := by field_simp [hzI]; ring
    rw [h1w, h1p, mul_div_assoc, div_div_div_cancel_right₀ hzI]
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [h2I]
  have hFz : F z = I * g w := by
    simp only [g, hφw, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [hFz, hρ w hw_mem, mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  let K : Set.Icc (0 : ℝ) (2 * π) → ℂ := fun θ ↦
    I * ((Complex.exp ((θ.val : ℂ) * I) + w) / (Complex.exp ((θ.val : ℂ) * I) - w))
  have hK_cont : Continuous K :=
    continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun θ h0 ↦ by
      rw [mem_ball_zero_iff, ← sub_eq_zero.mp h0, Complex.norm_exp_ofReal_mul_I] at hw_mem
      exact lt_irrefl _ hw_mem)
  have hK_on_B : ∀ θ ∈ B, K θ = z := fun θ hθ ↦ by
    have hexp1 : Complex.exp ((θ.val : ℂ) * I) = 1 := by
      have h1 : Real.cos θ.val = 1 := by
        have h2 := Real.cos_sq_add_sin_sq (θ.val / 2)
        have h3 := Real.cos_two_mul (θ.val / 2)
        rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h3
        rw [show Real.sin (θ.val / 2) = 0 from hθ] at h2
        linarith
      have h2 : Real.sin θ.val = 0 := by
        have h3 := Real.sin_two_mul (θ.val / 2)
        rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h3
        rw [h3, show Real.sin (θ.val / 2) = 0 from hθ]
        ring
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h1, h2]
      simp
    simp only [K]
    rw [hexp1, ← mul_div_assoc]
    exact hφw
  have hK_on_U : ∀ θ ∈ Bᶜ, K θ = (1 + z * (ψ θ : ℂ)) / ((ψ θ : ℂ) - z) := fun θ hθ ↦ by
    simp only [K, w]
    rw [exp_mul_I_eq_cayley_neg_cot hθ]
    exact cayley_herglotz_kernel_eq_nevanlinna hz (ψ θ)
  have hsplit := integral_add_compl hB_meas
    (integrable_of_continuous_of_compactSpace hK_cont (ρ : Measure _))
  rw [setIntegral_congr_fun hB_meas hK_on_B, setIntegral_const, Complex.real_smul,
    setIntegral_congr_fun hB_meas.compl hK_on_U] at hsplit
  have hmeas : Measurable fun y : ℝ ↦ (1 + z * (y : ℂ)) / ((y : ℂ) - z) := by fun_prop
  rw [integral_smul_nnreal_measure, integral_map hψ_meas.aemeasurable hmeas.aestronglyMeasurable,
    NNReal.smul_def, Real.coe_toNNReal _ hc_nonneg, Complex.real_smul]
  have hI : ∫ θ, K θ ∂(ρ : Measure _) = I * ∫ θ : Set.Icc (0 : ℝ) (2 * π),
      (Complex.exp ((θ.val : ℂ) * I) + w) / (Complex.exp ((θ.val : ℂ) * I) - w)
        ∂(ρ : Measure _) := integral_const_mul _ _
  rw [hI] at hsplit
  simp only [b, c]
  push_cast
  linear_combination -((g 0).re : ℂ) * hsplit

end NevanlinnaUpperHalfPlane

end Matrix
