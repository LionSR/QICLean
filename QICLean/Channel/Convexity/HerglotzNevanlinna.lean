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
import QICLean.Channel.Convexity.LoewnerRepresentation
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Herglotz and Nevanlinna--Pick integral representations

This file proves the classical Herglotz representation on the open unit disk and the
Nevanlinna--Pick integral representation on the open upper half-plane, used for the `(2) ⇒ (3)`
direction of Loewner's theorem (Wolf, *Quantum Channels & Operations*, Theorem 5.9):

1. **Holomorphic uniqueness from real part (`Matrix.eq_const_of_re_eq_zero_on_ball`):** a
   holomorphic function on an open disk whose real part vanishes identically is constant.
2. **Herglotz representation on `ball 0 1` (`Matrix.herglotz_representation_ball`):** every
   holomorphic function `g` on the open unit disk with `Re g ≥ 0` satisfies
   `g w = I * (g 0).im + (g 0).re * ∫ θ, (exp (θ * I) + w) / (exp (θ * I) - w) ∂ρ` for a Borel
   probability measure `ρ` on `[0, 2π]`. Proved via the Poisson/Herglotz--Riesz formula on
   shrinking disks `ball 0 R_k` (`R_k ↑ 1`) and Prokhorov compactness.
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

* M. M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5, Theorem 5.9.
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
  refine isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected hD
    (fun z hz ↦ ?_) hw h0
  have hda : HasDerivAt D (deriv D z) z :=
    (hD.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd_real : HasDerivAt (fun t : ℝ ↦ D (z + (t : ℂ))) (deriv D z) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ)) 1 (0 : ℝ) := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
    have hda' : HasDerivAt D (deriv D z) (z + ((0 : ℝ) : ℂ)) := by convert hda using 1; simp
    simpa [Function.comp_def, smul_eq_mul, mul_one] using HasDerivAt.scomp (0 : ℝ) hda' h1
  have hd_imag : HasDerivAt (fun t : ℝ ↦ D (z + (t : ℂ) * I)) (deriv D z * I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * I) I (0 : ℝ) := by
      have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
      simpa using (hof.mul_const I).const_add z
    have hda' : HasDerivAt D (deriv D z) (z + ((0 : ℝ) : ℂ) * I) := by convert hda using 1; simp
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using HasDerivAt.scomp (0 : ℝ) hda' h1
  have hre_zero_nhds : (fun t : ℝ ↦ (D (z + (t : ℂ))).re) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    have hcont : Continuous (fun t : ℝ ↦ z + (t : ℂ)) := by fun_prop
    have hmem : (fun t : ℝ ↦ z + (t : ℂ)) ⁻¹' ball (0 : ℂ) R ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hz)
    filter_upwards [hmem] with t ht using hre _ ht
  have him_zero_nhds : (fun t : ℝ ↦ (D (z + (t : ℂ) * I)).re) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    have hcont : Continuous (fun t : ℝ ↦ z + (t : ℂ) * I) := by fun_prop
    have hmem : (fun t : ℝ ↦ z + (t : ℂ) * I) ⁻¹' ball (0 : ℂ) R ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hz)
    filter_upwards [hmem] with t ht using hre _ ht
  have hre0 : (deriv D z).re = 0 := by
    have hcomp := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_real).deriv
    change deriv (fun t : ℝ ↦ (D (z + (t : ℂ))).re) 0 = (deriv D z).re at hcomp
    rw [hre_zero_nhds.deriv_eq, deriv_const] at hcomp
    exact hcomp.symm
  have him0 : (deriv D z).im = 0 := by
    have hcomp := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_imag).deriv
    change deriv (fun t : ℝ ↦ (D (z + (t : ℂ) * I)).re) 0 = (deriv D z * I).re at hcomp
    rw [him_zero_nhds.deriv_eq, deriv_const] at hcomp
    have hval : (deriv D z * I).re = 0 := hcomp.symm
    simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub,
      neg_eq_zero] at hval
    exact hval
  exact Complex.ext hre0 him0

end HolomorphicUniqueness

/-! ### Herglotz representation on the open unit disk -/

section HerglotzDisk

private theorem herglotz_on_smaller_disk {g : ℂ → ℂ} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    g w = I * ((g 0).im : ℂ) +
      circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • ((g ζ).re : ℂ)) 0 R := by
  have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hR1
  have hdiff_cl : DiffContOnCl ℂ g (ball (0 : ℂ) R) := by
    refine ⟨hg.mono (ball_subset_ball hR1.le), ?_⟩
    rw [closure_ball (0 : ℂ) hR0.ne']
    exact hg.continuousOn.mono hsub
  have hg_cont_sph : ContinuousOn g (sphere (0 : ℂ) R) :=
    hg.continuousOn.mono (sphere_subset_closedBall.trans hsub)
  have hg_re_cint : CircleIntegrable (fun ζ ↦ (g ζ).re) 0 R :=
    (Complex.continuous_re.comp_continuousOn hg_cont_sph).circleIntegrable hR0.le
  have hg_re_C_cint : CircleIntegrable (fun ζ ↦ ((g ζ).re : ℂ)) 0 R :=
    (Complex.continuous_ofReal.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn hg_cont_sph)).circleIntegrable hR0.le
  let H : ℂ → ℂ := fun z ↦
    I * ((g 0).im : ℂ) + circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • ((g ζ).re : ℂ)) 0 R
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) R) := by
    refine (differentiableOn_const _).add ?_
    refine (differentiableOn_circleAverage_herglotzRieszKernel_smul hg_re_C_cint).mono ?_
    intro z hz hmem
    rw [mem_sphere_zero_iff_norm, abs_of_pos hR0] at hmem
    rw [mem_ball_zero_iff] at hz
    linarith
  have hH_re : ∀ z ∈ ball (0 : ℂ) R, (H z).re = (g z).re := by
    intro z hz
    have hz_nsph : z ∉ sphere (0 : ℂ) |R| := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hR0]
      exact (mem_ball_zero_iff.mp hz).ne
    have hre_add : (H z).re =
        (circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • ((g ζ).re : ℂ)) 0 R).re := by
      simp [H, Complex.mul_re]
    rw [hre_add, re_circleAverage_herglotzRieszKernel_smul hg_re_cint hz_nsph]
    have hci_prod : CircleIntegrable ((Complex.re ∘ herglotzRieszKernel 0 z) • g) 0 R := by
      have hcont_k : ContinuousOn (Complex.re ∘ herglotzRieszKernel 0 z) (sphere (0 : ℂ) R) := by
        simpa [abs_of_pos hR0] using Complex.continuous_re.comp_continuousOn
          (continuousOn_herglotzRieszKernel_sphere hz_nsph)
      exact (hcont_k.smul hg_cont_sph).circleIntegrable hR0.le
    have hcomm := Complex.reCLM.circleAverage_comp_comm hci_prod
    have hcomp_eq : (Complex.reCLM ∘ ((Complex.re ∘ herglotzRieszKernel 0 z) • g)) =
        ((Complex.re ∘ herglotzRieszKernel 0 z) • fun ζ ↦ (g ζ).re) := by
      ext ζ; simp [Function.comp_def, Complex.real_smul]
    rw [← hcomp_eq, hcomm, hdiff_cl.circleAverage_re_herglotzRieszKernel_smul hz]
    rfl
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR0
  have hH0 : H 0 = g 0 := by
    have hker0 : ∀ ζ ∈ sphere (0 : ℂ) |R|,
        herglotzRieszKernel 0 0 ζ • ((g ζ).re : ℂ) = ((g ζ).re : ℂ) := by
      intro ζ hζ
      have hζ0 : ζ ≠ 0 := by
        rw [mem_sphere_zero_iff_norm, abs_of_pos hR0] at hζ
        exact norm_pos_iff.mp (hζ ▸ hR0)
      simp [herglotzRieszKernel_def, div_self hζ0]
    have havg0 : circleAverage (fun ζ ↦ herglotzRieszKernel 0 0 ζ • ((g ζ).re : ℂ)) 0 R =
        ((g 0).re : ℂ) := by
      rw [Real.circleAverage_congr_sphere hker0]
      have hre0 : (circleAverage (fun ζ ↦ ((g ζ).re : ℂ)) 0 R).re = (g 0).re := by
        have h0 := hH_re 0 h0_mem
        simp only [H, Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_self, zero_add] at h0
        rwa [Real.circleAverage_congr_sphere hker0] at h0
      have him0 : (circleAverage (fun ζ ↦ ((g ζ).re : ℂ)) 0 R).im = 0 := by
        have hcomm := Complex.imCLM.circleAverage_comp_comm hg_re_C_cint
        have hzero : (Complex.imCLM ∘ fun ζ ↦ ((g ζ).re : ℂ)) = fun _ ↦ (0 : ℝ) := by
          ext ζ; simp
        change Complex.imCLM (circleAverage (fun ζ ↦ ((g ζ).re : ℂ)) 0 R) = 0
        rw [← hcomm, hzero, Real.circleAverage_const]
      exact Complex.ext hre0 him0
    simp only [H, havg0]
    apply Complex.ext <;> simp
  have hD_eq := eq_const_of_re_eq_zero_on_ball (D := fun z ↦ H z - g z)
    (hH_diff.sub (hg.mono (ball_subset_ball hR1.le)))
    (fun z hz ↦ by simp [hH_re z hz]) hw h0_mem
  have hsub0 : H 0 - g 0 = 0 := sub_eq_zero.mpr hH0
  rw [hsub0, sub_eq_zero] at hD_eq
  exact hD_eq.symm

private theorem herglotz_eq_imaginary_of_re_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hre_nonneg : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (g w).re)
    (hg0_zero : 0 = (g 0).re) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    g w = I * ((g 0).im : ℂ) := by
  let R : ℝ := (‖w‖ + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith [norm_nonneg w]
  have hR1 : R < 1 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hw]
  have hwR : w ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith [mem_ball_zero_iff.mp hw]
  have hrep := herglotz_on_smaller_disk hR0 hR1 hg hwR
  have hrep0 := herglotz_on_smaller_disk hR0 hR1 hg (mem_ball_self hR0)
  have hker0 : ∀ ζ ∈ sphere (0 : ℂ) |R|,
      herglotzRieszKernel 0 0 ζ • ((g ζ).re : ℂ) = ((g ζ).re : ℂ) := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hR0] at hζ
      exact norm_pos_iff.mp (hζ ▸ hR0)
    simp [herglotzRieszKernel_def, div_self hζ0]
  have hcont_re : Continuous (fun θ : ℝ ↦ (g (circleMap 0 R θ)).re) := by
    refine Complex.continuous_re.comp ?_
    refine hg.continuousOn.comp_continuous (continuous_circleMap 0 R) fun θ ↦ ?_
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hR0]
    exact hR1
  have hint_zero : ∫ θ in (0 : ℝ)..(2 * π), (g (circleMap 0 R θ)).re = 0 := by
    have hre_eq := congrArg Complex.re hrep0
    rw [Real.circleAverage_congr_sphere hker0] at hre_eq
    have hci_re : CircleIntegrable (fun ζ ↦ ((g ζ).re : ℂ)) 0 R :=
      (Complex.continuous_ofReal.comp_continuousOn
        (Complex.continuous_re.comp_continuousOn (hg.continuousOn.mono
          (t := sphere (0 : ℂ) R) fun z hz ↦ by
            rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm] at hz; linarith)))
        |>.circleIntegrable hR0.le
    have hcomm := Complex.reCLM.circleAverage_comp_comm hci_re
    have havg0 : circleAverage (fun ζ ↦ (g ζ).re) 0 R = 0 := by
      have hcomp : (Complex.reCLM ∘ fun ζ ↦ ((g ζ).re : ℂ)) = fun ζ ↦ (g ζ).re := by
        ext ζ; simp
      rw [← hcomp, hcomm]
      change (circleAverage (fun ζ ↦ ((g ζ).re : ℂ)) 0 R).re = 0
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_self, zero_add] at hre_eq
      linarith [hre_eq, hg0_zero]
    rw [Real.circleAverage_def, smul_eq_mul, mul_eq_zero] at havg0
    exact havg0.resolve_left (inv_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero))
  have hre_zero_sph : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), (g (circleMap 0 R θ)).re = 0 := by
    intro θ hθ
    have hnonneg : ∀ t : ℝ, 0 ≤ (g (circleMap 0 R t)).re := fun t ↦
      hre_nonneg _ (by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hR0]; exact hR1)
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hint_zero
    have hae := (integral_eq_zero_iff_of_nonneg hnonneg
      (hcont_re.integrableOn_Ioc)).mp hint_zero
    by_contra hne
    have hpos : 0 < (g (circleMap 0 R θ)).re :=
      lt_of_le_of_ne (hnonneg θ) (Ne.symm hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont_re.continuousAt (x := θ))
      ((g (circleMap 0 R θ)).re / 2) (half_pos hpos)
    have hI_nonempty : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ Set.Ioc 0 (2 * π) ∩ ball θ δ := by
      by_cases hθ0 : θ = 0
      · subst hθ0
        refine ⟨0, min δ (2 * π), lt_min hδ (by positivity), fun t ht ↦
          ⟨⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩, ?_⟩⟩
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le (min_le_left _ _)
      · have hθpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
        refine ⟨max 0 (θ - δ), θ, max_lt hθpos (by linarith), fun t ht ↦
          ⟨⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2.le.trans hθ.2⟩, ?_⟩⟩
        rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
        have : θ - δ < t := lt_of_le_of_lt (le_max_right _ _) ht.1
        linarith
    obtain ⟨a, b, hab, hsub⟩ := hI_nonempty
    have hmeas_pos : 0 < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have hnull : volume (Set.Ioo a b) = 0 := by
      have hnull_rest : (volume.restrict (Set.Ioc 0 (2 * π))) (Set.Ioo a b) = 0 := by
        refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hae)
        have hmem := hsub ht
        have hdist := hball hmem.2
        rw [Real.dist_eq, abs_lt] at hdist
        intro hzero
        have hgt0 : 0 < (g (circleMap 0 R t)).re := by linarith
        exact hgt0.ne' hzero
      rwa [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (fun t ht ↦ (hsub ht).1)] at hnull_rest
    exact hmeas_pos.ne' hnull
  rw [hrep, Real.circleAverage_def]
  have hzero_int : ∫ θ in (0 : ℝ)..(2 * π),
      herglotzRieszKernel 0 w (circleMap 0 R θ) • ((g (circleMap 0 R θ)).re : ℂ) = 0 := by
    have hcongr : Set.EqOn
        (fun θ ↦ herglotzRieszKernel 0 w (circleMap 0 R θ) • ((g (circleMap 0 R θ)).re : ℂ))
        (fun _ ↦ (0 : ℂ)) (Set.uIoc 0 (2 * π)) := by
      intro θ hθ
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hθ
      simp [hre_zero_sph θ ⟨hθ.1.le, hθ.2⟩]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ hcongr hθ),
      intervalIntegral.integral_zero]
  rw [hzero_int, smul_zero, add_zero]

private theorem herglotz_boundary_integral_limit {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {w : ℂ} (hw_lt : ‖w‖ < 1)
    (RSeq : ℕ → ℝ) (hR0 : ∀ k, 0 < RSeq k) (hR1 : ∀ k, RSeq k < 1)
    (hR_lim : Tendsto RSeq atTop (𝓝 1))
    (clamp : ℝ → Set.Icc (0 : ℝ) (2 * π))
    (hclamp_eq : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), (clamp θ).val = θ)
    (m₀ : Measure (Set.Icc (0 : ℝ) (2 * π)))
    (hm₀_int_complex : ∀ (φ : Set.Icc (0 : ℝ) (2 * π) → ℂ), Continuous φ →
      ∫ θ, φ θ ∂m₀ = ∫ θ in (0 : ℝ)..(2 * π), φ (clamp θ))
    (ρSeq : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) (2 * π)))
    (K : Set.Icc (0 : ℝ) (2 * π) → ℂ)
    (hK : ∀ θ, K θ =
      (Complex.exp ((θ.val : ℂ) * I) + w) / (Complex.exp ((θ.val : ℂ) * I) - w))
    (hK_cont : Continuous K)
    (hK_den_ne : ∀ θ : Set.Icc (0 : ℝ) (2 * π), Complex.exp ((θ.val : ℂ) * I) - w ≠ 0)
    (dens : ℕ → Set.Icc (0 : ℝ) (2 * π) → ℝ)
    (hdens : ∀ k θ, dens k θ = (g (circleMap 0 (RSeq k) θ.val)).re / ((2 * π) * (g 0).re))
    (hdens_cont : ∀ k, Continuous (dens k)) (hdens_nonneg : ∀ k θ, 0 ≤ dens k θ)
    (hρSeq : ∀ k, (ρSeq k : Measure _) = m₀.withDensity fun θ ↦ ENNReal.ofReal (dens k θ)) :
    Tendsto (fun k ↦ ∫ θ, K θ ∂(ρSeq k : Measure _)) atTop
      (𝓝 ((g w - I * ((g 0).im : ℂ)) / ((g 0).re : ℂ))) := by
  let target : ℂ := (g w - I * ((g 0).im : ℂ)) / ((g 0).re : ℂ)
  change Tendsto _ atTop (𝓝 target)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmargin : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
  let δ : ℝ := (1 - ‖w‖) / 2
  have hδ_pos : 0 < δ := half_pos hmargin
  have hR_large : ∀ᶠ k in atTop, max ((1 + ‖w‖) / 2) (1 - ε * δ ^ 2 / (4 * (‖w‖ + 1))) <
      RSeq k := by
    refine hR_lim.eventually (lt_mem_nhds ?_)
    refine max_lt (by linarith) ?_
    have hpos : 0 < ε * δ ^ 2 / (4 * (‖w‖ + 1)) := by positivity
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hR_large
  refine ⟨N, fun k hk ↦ ?_⟩
  have hRk_gt1 : (1 + ‖w‖) / 2 < RSeq k := lt_of_le_of_lt (le_max_left _ _) (hN k hk)
  have hRk_gt2 : 1 - ε * δ ^ 2 / (4 * (‖w‖ + 1)) < RSeq k :=
    lt_of_le_of_lt (le_max_right _ _) (hN k hk)
  have hwR : w ∈ ball (0 : ℂ) (RSeq k) := by rw [mem_ball_zero_iff]; linarith
  let Kk : Set.Icc (0 : ℝ) (2 * π) → ℂ := fun θ ↦
    herglotzRieszKernel 0 w (circleMap 0 (RSeq k) θ.val)
  have hKk_cont : Continuous Kk := by
    have hnsph : w ∉ sphere (0 : ℂ) |RSeq k| := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos (hR0 k)]; linarith [mem_ball_zero_iff.mp hwR]
    exact (continuousOn_herglotzRieszKernel_sphere hnsph).comp_continuous
      ((continuous_circleMap 0 (RSeq k)).comp continuous_subtypeVal) fun θ ↦ by
        rw [mem_sphere_zero_iff_norm, norm_circleMap_zero]
  have hKk_int_eq : ∫ θ : Set.Icc (0 : ℝ) (2 * π), Kk θ ∂(ρSeq k : Measure _) = target := by
    have hd_meas : Measurable (fun θ : Set.Icc (0 : ℝ) (2 * π) ↦ ENNReal.ofReal (dens k θ)) :=
      (hdens_cont k).measurable.ennreal_ofReal
    rw [hρSeq k]
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hsmul : ∀ θ : Set.Icc (0 : ℝ) (2 * π),
        (ENNReal.ofReal (dens k θ)).toReal • Kk θ =
          (((g 0).re : ℂ)⁻¹ * (2 * π : ℂ)⁻¹) *
            (Kk θ * ((g (circleMap 0 (RSeq k) θ.val)).re : ℂ)) := fun θ ↦ by
      rw [ENNReal.toReal_ofReal (hdens_nonneg k θ), Complex.real_smul]
      rw [hdens]
      push_cast
      ring
    simp_rw [hsmul]
    rw [integral_const_mul,
      hm₀_int_complex (fun θ ↦ Kk θ * ((g (circleMap 0 (RSeq k) θ.val)).re : ℂ))
      (hKk_cont.mul (Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp (hg.continuousOn.comp_continuous
          ((continuous_circleMap 0 (RSeq k)).comp continuous_subtypeVal) fun θ ↦ by
            simp only [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (hR0 k)]
            exact hR1 k))))]
    have hcongr : Set.EqOn
        (fun θ ↦ Kk (clamp θ) * ((g (circleMap 0 (RSeq k) (clamp θ).val)).re : ℂ))
        (fun θ ↦ herglotzRieszKernel 0 w (circleMap 0 (RSeq k) θ) *
          ((g (circleMap 0 (RSeq k) θ)).re : ℂ)) (Set.uIoc 0 (2 * π)) := by
      intro θ hθ
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hθ
      simp [Kk, hclamp_eq θ ⟨hθ.1.le, hθ.2⟩]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ hcongr hθ)]
    have hrep := herglotz_on_smaller_disk (hR0 k) (hR1 k) hg hwR
    rw [Real.circleAverage_def, Complex.real_smul] at hrep
    simp only [smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      at hrep
    have hval : (2 * (π : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        herglotzRieszKernel 0 w (circleMap 0 (RSeq k) θ) *
          ((g (circleMap 0 (RSeq k) θ)).re : ℂ) = g w - I * ((g 0).im : ℂ) := by
      linear_combination -hrep
    dsimp [target]
    rw [mul_assoc, hval, inv_mul_eq_div]
  -- Uniform bound `‖K θ - Kk θ‖ < ε` on `[0, 2π]`
  have hdiff_bd : ∀ θ : Set.Icc (0 : ℝ) (2 * π), ‖K θ - Kk θ‖ ≤ ε / 2 := fun θ ↦ by
    set ζ : ℂ := Complex.exp ((θ.val : ℂ) * I)
    have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ.val
    have hcm : circleMap 0 (RSeq k) θ.val = (RSeq k : ℂ) * ζ := by
      simp [circleMap, ζ]
    have hKk_eq : Kk θ = ((RSeq k : ℂ) * ζ + w) / ((RSeq k : ℂ) * ζ - w) := by
      simp [Kk, herglotzRieszKernel_def, hcm]
    have hd1 : ζ - w ≠ 0 := hK_den_ne θ
    have hd2 : (RSeq k : ℂ) * ζ - w ≠ 0 := by
      intro h0
      have heq : (RSeq k : ℂ) * ζ = w := sub_eq_zero.mp h0
      have hnorm : ‖(RSeq k : ℂ) * ζ‖ = RSeq k := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR0 k).le, hζ_norm, mul_one]
      rw [heq] at hnorm; linarith [mem_ball_zero_iff.mp hwR]
    have hsub_eq : K θ - Kk θ =
        2 * (((RSeq k : ℂ) - 1) * (ζ * w)) / ((ζ - w) * ((RSeq k : ℂ) * ζ - w)) := by
      have hK_eq : K θ = (ζ + w) / (ζ - w) := hK θ
      rw [hK_eq, hKk_eq, div_sub_div _ _ hd1 hd2]
      congr 1; ring
    have hnd1 : δ ≤ ‖ζ - w‖ := by
      calc δ ≤ 1 - ‖w‖ := by dsimp [δ]; linarith
        _ = ‖ζ‖ - ‖w‖ := by rw [hζ_norm]
        _ ≤ ‖ζ - w‖ := norm_sub_norm_le ζ w
    have hnd2 : δ ≤ ‖(RSeq k : ℂ) * ζ - w‖ := by
      have hnorm : ‖(RSeq k : ℂ) * ζ‖ = RSeq k := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR0 k).le, hζ_norm, mul_one]
      calc δ = (1 - ‖w‖) / 2 := rfl
        _ ≤ RSeq k - ‖w‖ := by linarith
        _ = ‖(RSeq k : ℂ) * ζ‖ - ‖w‖ := by rw [hnorm]
        _ ≤ ‖(RSeq k : ℂ) * ζ - w‖ := norm_sub_norm_le _ w
    rw [hsub_eq, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by simp, hζ_norm, one_mul,
      show ‖(RSeq k : ℂ) - 1‖ = 1 - RSeq k by
        rw [show (RSeq k : ℂ) - 1 = -((1 - RSeq k : ℝ) : ℂ) by push_cast; ring,
          norm_neg, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr (hR1 k)).le]]
    have hnum_le : 2 * ((1 - RSeq k) * ‖w‖) ≤ ε / 2 * δ ^ 2 := by
      have h1R : 1 - RSeq k < ε * δ ^ 2 / (4 * (‖w‖ + 1)) := by linarith
      have hmul : (1 - RSeq k) * (4 * (‖w‖ + 1)) < ε * δ ^ 2 :=
        (lt_div_iff₀ (by positivity)).mp h1R
      nlinarith only [hε, hmul, norm_nonneg w]
    calc 2 * ((1 - RSeq k) * ‖w‖) / (‖ζ - w‖ * ‖(RSeq k : ℂ) * ζ - w‖)
        ≤ 2 * ((1 - RSeq k) * ‖w‖) / (δ * δ) :=
          div_le_div_of_nonneg_left
            (mul_nonneg zero_le_two (mul_nonneg (sub_pos.mpr (hR1 k)).le (norm_nonneg w)))
            (mul_pos hδ_pos hδ_pos)
            (mul_le_mul hnd1 hnd2 hδ_pos.le (norm_nonneg _))
      _ ≤ (ε / 2 * δ ^ 2) / (δ * δ) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = ε / 2 := by field_simp [hδ_pos.ne']
  rw [dist_eq_norm, ← hKk_int_eq, ← integral_sub
    (hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hKk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  calc ‖∫ θ : Set.Icc (0 : ℝ) (2 * π), (K θ - Kk θ) ∂(ρSeq k : Measure _)‖
      ≤ ∫ θ : Set.Icc (0 : ℝ) (2 * π), ‖K θ - Kk θ‖ ∂(ρSeq k : Measure _) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Set.Icc (0 : ℝ) (2 * π), (ε / 2) ∂(ρSeq k : Measure _) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall hdiff_bd)
    _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
    _ < ε := half_lt_self hε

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
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hg0_nonneg : 0 ≤ (g 0).re := hre_nonneg 0 h0_mem
  rcases eq_or_lt_of_le hg0_nonneg with hg0_zero | hg0_pos
  · -- `(g 0).re = 0`: `(g w).re = 0` everywhere on `ball 0 1`, so `g w = I * (g 0).im`
    refine ⟨MeasureTheory.diracProba ⟨0, le_rfl, by positivity⟩, fun w hw ↦ ?_⟩
    rw [← hg0_zero, Complex.ofReal_zero, zero_mul, add_zero]
    exact herglotz_eq_imaginary_of_re_zero hg hre_nonneg hg0_zero hw
  · -- `0 < (g 0).re`: build probability measures `ρSeq k` on `[0, 2π]` for `R_k = 1 - (k + 2)⁻¹`
    let clamp : ℝ → Set.Icc (0 : ℝ) (2 * π) := fun θ ↦
      ⟨max 0 (min (2 * π) θ), le_max_left _ _,
        max_le (by positivity) (min_le_left _ _)⟩
    have hclamp_cont : Continuous clamp :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    have hclamp_eq : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), (clamp θ).val = θ := fun θ hθ ↦ by
      simp [clamp, min_eq_right hθ.2, max_eq_right hθ.1]
    let m₀ : Measure (Set.Icc (0 : ℝ) (2 * π)) :=
      Measure.map clamp (volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))
    have hm₀_int_real : ∀ (φ : Set.Icc (0 : ℝ) (2 * π) → ℝ), Continuous φ →
        ∫ θ : Set.Icc (0 : ℝ) (2 * π), φ θ ∂m₀ = ∫ θ in (0 : ℝ)..(2 * π), φ (clamp θ) := by
      intro φ hφ
      rw [integral_map hclamp_cont.measurable.aemeasurable hφ.aestronglyMeasurable,
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hm₀_int_complex : ∀ (φ : Set.Icc (0 : ℝ) (2 * π) → ℂ), Continuous φ →
        ∫ θ : Set.Icc (0 : ℝ) (2 * π), φ θ ∂m₀ = ∫ θ in (0 : ℝ)..(2 * π), φ (clamp θ) := by
      intro φ hφ
      rw [integral_map hclamp_cont.measurable.aemeasurable hφ.aestronglyMeasurable,
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    let RSeq : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
    have hR0 : ∀ k, 0 < RSeq k := fun k ↦ by
      have : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      dsimp [RSeq]; linarith
    have hR1 : ∀ k, RSeq k < 1 := fun k ↦ by
      have : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
      dsimp [RSeq]; linarith
    have hR_lim : Tendsto RSeq atTop (𝓝 1) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [RSeq] using tendsto_const_nhds.sub hinv
    let dens : ℕ → Set.Icc (0 : ℝ) (2 * π) → ℝ := fun k θ ↦
      (g (circleMap 0 (RSeq k) θ.val)).re / ((2 * π) * (g 0).re)
    have hdens_cont : ∀ k, Continuous (dens k) := fun k ↦ by
      refine (Complex.continuous_re.comp ?_).div_const _
      refine hg.continuousOn.comp_continuous ((continuous_circleMap 0 (RSeq k)).comp
        continuous_subtypeVal) fun θ ↦ ?_
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (hR0 k)]
      exact hR1 k
    have hdens_nonneg : ∀ k θ, 0 ≤ dens k θ := fun k θ ↦
      div_nonneg (hre_nonneg _ (by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (hR0 k)]; exact hR1 k))
        (by positivity)
    have hdens_int : ∀ k, ∫ θ : Set.Icc (0 : ℝ) (2 * π), dens k θ ∂m₀ = 1 := fun k ↦ by
      rw [hm₀_int_real (dens k) (hdens_cont k)]
      have hrep0 := herglotz_on_smaller_disk (hR0 k) (hR1 k) hg (mem_ball_self (hR0 k))
      have hker0 : ∀ ζ ∈ sphere (0 : ℂ) |RSeq k|,
          herglotzRieszKernel 0 0 ζ • ((g ζ).re : ℂ) = ((g ζ).re : ℂ) := by
        intro ζ hζ
        have hζ0 : ζ ≠ 0 := by
          rw [mem_sphere_zero_iff_norm, abs_of_pos (hR0 k)] at hζ
          exact norm_pos_iff.mp (hζ ▸ hR0 k)
        simp [herglotzRieszKernel_def, div_self hζ0]
      have havg : (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), (g (circleMap 0 (RSeq k) θ)).re =
          (g 0).re := by
        have hre_eq := congrArg Complex.re hrep0
        rw [Real.circleAverage_congr_sphere hker0] at hre_eq
        have hci_re : CircleIntegrable (fun ζ ↦ ((g ζ).re : ℂ)) 0 (RSeq k) :=
          (Complex.continuous_ofReal.comp_continuousOn
            (Complex.continuous_re.comp_continuousOn (hg.continuousOn.mono
              (t := sphere (0 : ℂ) (RSeq k)) fun z hz ↦ by
                rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm] at hz
                linarith [hR1 k]))).circleIntegrable (hR0 k).le
        have hcomm := Complex.reCLM.circleAverage_comp_comm hci_re
        have hcomp : (Complex.reCLM ∘ fun ζ ↦ ((g ζ).re : ℂ)) = fun ζ ↦ (g ζ).re := by
          ext ζ; simp
        change circleAverage (fun ζ ↦ (g ζ).re) 0 (RSeq k) = (g 0).re
        rw [← hcomp, hcomm]
        change (circleAverage (fun ζ ↦ ((g ζ).re : ℂ)) 0 (RSeq k)).re = (g 0).re
        simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_self, zero_add] at hre_eq
        linarith
      have hcongr : Set.EqOn (fun θ ↦ dens k (clamp θ))
          (fun θ ↦ (g (circleMap 0 (RSeq k) θ)).re / ((2 * π) * (g 0).re))
          (Set.uIoc 0 (2 * π)) := by
        intro θ hθ
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hθ
        simp [dens, hclamp_eq θ ⟨hθ.1.le, hθ.2⟩]
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ hcongr hθ),
        intervalIntegral.integral_div]
      have hmul : ∫ θ in (0 : ℝ)..(2 * π), (g (circleMap 0 (RSeq k) θ)).re =
          (2 * π) * (g 0).re := by
        have h2pi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero pi_ne_zero
        have := congrArg ((2 * π) * ·) havg
        rwa [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul] at this
      rw [hmul, div_self (mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) hg0_pos.ne')]
    have hm₀_fin : IsFiniteMeasure m₀ := by
      have hrest_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      exact Measure.isFiniteMeasure_map _ _
    let ρSeq : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) (2 * π)) := fun k ↦
      ⟨m₀.withDensity fun θ ↦ ENNReal.ofReal (dens k θ), ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        have hint : Integrable (dens k) m₀ :=
          (hdens_cont k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hdens_nonneg k)),
          hdens_int k, ENNReal.ofReal_one]⟩⟩
    obtain ⟨ρ, -, hρ_cl⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := ρSeq) (by simp)
    refine ⟨ρ, fun w hw ↦ ?_⟩
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    let K : Set.Icc (0 : ℝ) (2 * π) → ℂ := fun θ ↦
      (Complex.exp ((θ.val : ℂ) * I) + w) / (Complex.exp ((θ.val : ℂ) * I) - w)
    have hK_den_ne : ∀ θ : Set.Icc (0 : ℝ) (2 * π),
        Complex.exp ((θ.val : ℂ) * I) - w ≠ 0 := fun θ h0 ↦ by
      have heq : Complex.exp ((θ.val : ℂ) * I) = w := sub_eq_zero.mp h0
      have hnorm : ‖Complex.exp ((θ.val : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ.val
      rw [heq] at hnorm; linarith
    have hK_cont : Continuous K :=
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul
        continuous_const)).add continuous_const).div
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul
          continuous_const)).sub continuous_const) hK_den_ne
    -- For large `k` (`‖w‖ < RSeq k`), `∫ K_k ∂ρSeq k = (g w - I * (g 0).im) / (g 0).re`
    -- and `‖K_k - K‖ → 0` uniformly, hence `∫ K ∂ρSeq k → (g w - I * (g 0).im) / (g 0).re`!
    let target : ℂ := (g w - I * ((g 0).im : ℂ)) / ((g 0).re : ℂ)
    have hK_lim : Tendsto (fun k ↦ ∫ θ, K θ ∂(ρSeq k : Measure _)) atTop (𝓝 target) :=
      herglotz_boundary_integral_limit hg hw_lt RSeq hR0 hR1 hR_lim clamp hclamp_eq m₀
        hm₀_int_complex ρSeq K (fun _ ↦ rfl) hK_cont hK_den_ne dens (fun _ _ ↦ rfl)
        hdens_cont hdens_nonneg (fun _ ↦ rfl)
    -- Pass to the weak-* cluster point `ρ` on real and imaginary parts of `K`
    have hre_eq : ∫ θ : Set.Icc (0 : ℝ) (2 * π), (K θ).re ∂(ρ : Measure _) = target.re := by
      let φ : C(Set.Icc (0 : ℝ) (2 * π), ℝ) :=
        ⟨fun θ ↦ (K θ).re, Complex.continuous_re.comp hK_cont⟩
      refine mapClusterPt_eq_of_tendsto (g := fun μ : ProbabilityMeasure (Set.Icc (0 : ℝ) (2 * π)) ↦
          ∫ θ, φ θ ∂(μ : Measure _))
        hρ_cl (ProbabilityMeasure.continuous_integral_of_compactSpace φ) ?_
      have hre_lim := (Complex.continuous_re.tendsto target).comp hK_lim
      refine hre_lim.congr fun k ↦ ?_
      have hint := hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        (μ := (ρSeq k : Measure _))
      exact (Complex.reCLM.integral_comp_comm hint).symm
    have him_eq : ∫ θ : Set.Icc (0 : ℝ) (2 * π), (K θ).im ∂(ρ : Measure _) = target.im := by
      let φ : C(Set.Icc (0 : ℝ) (2 * π), ℝ) :=
        ⟨fun θ ↦ (K θ).im, Complex.continuous_im.comp hK_cont⟩
      refine mapClusterPt_eq_of_tendsto (g := fun μ : ProbabilityMeasure (Set.Icc (0 : ℝ) (2 * π)) ↦
          ∫ θ, φ θ ∂(μ : Measure _))
        hρ_cl (ProbabilityMeasure.continuous_integral_of_compactSpace φ) ?_
      have him_lim := (Complex.continuous_im.tendsto target).comp hK_lim
      refine him_lim.congr fun k ↦ ?_
      have hint := hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        (μ := (ρSeq k : Measure _))
      exact (Complex.imCLM.integral_comp_comm hint).symm
    have hK_int_ρ : ∫ θ : Set.Icc (0 : ℝ) (2 * π), K θ ∂(ρ : Measure _) = target := by
      have hint := hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        (μ := (ρ : Measure _))
      apply Complex.ext
      · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]; exact hre_eq
      · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]; exact him_eq
    rw [hK_int_ρ]
    dsimp [target]
    have hg0_ne : ((g 0).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0_pos.ne'
    rw [mul_div_cancel₀ _ hg0_ne]
    ring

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

private theorem exp_mul_I_eq_cayley_neg_cot {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2 * π) :
    let y : ℝ := -Real.cos (θ / 2) / Real.sin (θ / 2)
    Complex.exp ((θ : ℂ) * I) = ((y : ℂ) - I) / ((y : ℂ) + I) := by
  intro y
  have hs_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos hθ0) (by linarith)
  have hs_ne : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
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
  let θ₀ : Set.Icc (0 : ℝ) (2 * π) := ⟨0, le_rfl, by positivity⟩
  let θ₁ : Set.Icc (0 : ℝ) (2 * π) := ⟨2 * π, by positivity, le_rfl⟩
  let B : Set (Set.Icc (0 : ℝ) (2 * π)) := {θ₀, θ₁}
  let U : Set (Set.Icc (0 : ℝ) (2 * π)) := {θ : Set.Icc (0 : ℝ) (2 * π) | 0 < θ.val ∧ θ.val < 2 * π}
  have hU_meas : MeasurableSet U := by
    have hval : Measurable (fun θ : Set.Icc (0 : ℝ) (2 * π) ↦ (θ : ℝ)) :=
      measurable_subtypeVal
    exact (measurableSet_lt (f := fun _ ↦ (0 : ℝ)) measurable_const hval).inter
      (measurableSet_lt (g := fun _ ↦ (2 * π : ℝ)) hval measurable_const)
  have hB_meas : MeasurableSet B := (measurableSet_singleton θ₀).union (measurableSet_singleton θ₁)
  let b : ℝ := c * ((ρ : Measure _) B).toReal
  have hb_nonneg : 0 ≤ b := mul_nonneg hc_nonneg ENNReal.toReal_nonneg
  let ψ : Set.Icc (0 : ℝ) (2 * π) → ℝ := fun θ ↦ -Real.cos (θ.val / 2) / Real.sin (θ.val / 2)
  have hψ_meas : Measurable ψ :=
    ((Real.continuous_cos.comp (continuous_subtypeVal.div_const 2)).measurable.neg).div
      (Real.continuous_sin.comp (continuous_subtypeVal.div_const 2)).measurable
  let σ : Measure (Set.Icc (0 : ℝ) (2 * π)) :=
    (ENNReal.ofReal c • (ρ : Measure (Set.Icc (0 : ℝ) (2 * π)))).restrict U
  have hσ_fin : IsFiniteMeasure σ := ⟨by
    calc σ Set.univ
        ≤ (ENNReal.ofReal c • (ρ : Measure (Set.Icc (0 : ℝ) (2 * π)))) Set.univ :=
          Measure.restrict_le_self _
      _ = ENNReal.ofReal c := by simp
      _ < ∞ := ENNReal.ofReal_lt_top⟩
  let μ : Measure ℝ := Measure.map ψ σ
  have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map σ ψ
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
  -- Split the `ρ`-integral over `univ = B ∪ U`
  let K : Set.Icc (0 : ℝ) (2 * π) → ℂ := fun θ ↦
    I * ((Complex.exp ((θ.val : ℂ) * I) + w) / (Complex.exp ((θ.val : ℂ) * I) - w))
  have hK_cont : Continuous K := by
    refine continuous_const.mul ?_
    refine ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const)).add
      continuous_const).div
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const)).sub
        continuous_const) fun θ h0 ↦ ?_
    have heq : Complex.exp ((θ.val : ℂ) * I) = w := sub_eq_zero.mp h0
    have hnorm : ‖Complex.exp ((θ.val : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ.val
    rw [heq] at hnorm
    linarith [norm_cayley_lt_one hz]
  have hK_int : Integrable K (ρ : Measure _) :=
    hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have huniv_eq : (Set.univ : Set (Set.Icc (0 : ℝ) (2 * π))) = B ∪ U := by
    ext θ
    simp only [Set.mem_univ, Set.mem_union, B, U, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Subtype.ext_iff, θ₀, θ₁, true_iff]
    rcases eq_or_lt_of_le θ.property.1 with h0 | h0
    · exact Or.inl (Or.inl h0.symm)
    · rcases eq_or_lt_of_le θ.property.2 with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h0, h2⟩
  have hdisj : Disjoint B U := Set.disjoint_left.mpr fun θ hθB hθU ↦ by
    rcases hθB with rfl | rfl
    · exact lt_irrefl (0 : ℝ) hθU.1
    · exact lt_irrefl (2 * π) hθU.2
  have hK_on_B : ∀ θ ∈ B, K θ = z := fun θ hθ ↦ by
    have hexp1 : Complex.exp ((θ.val : ℂ) * I) = 1 := by
      rcases hθ with rfl | rfl
      · simp [θ₀]
      · simp only [θ₁]
        rw [show ((2 * π : ℝ) : ℂ) * I = (2 * π : ℂ) * I by push_cast; rfl]
        exact Complex.exp_two_pi_mul_I
    dsimp [K]
    rw [hexp1, ← mul_div_assoc]
    exact hφw
  have hK_on_U : ∀ θ ∈ U, K θ = (1 + z * (ψ θ : ℂ)) / ((ψ θ : ℂ) - z) := fun θ hθ ↦ by
    dsimp [K, ψ, w]
    rw [exp_mul_I_eq_cayley_neg_cot hθ.1 hθ.2]
    exact cayley_herglotz_kernel_eq_nevanlinna hz (-Real.cos (θ.val / 2) / Real.sin (θ.val / 2))
  have hmul_int : I * (((g 0).re : ℂ) * ∫ θ : Set.Icc (0 : ℝ) (2 * π),
      (Complex.exp ((θ.val : ℂ) * I) + w) / (Complex.exp ((θ.val : ℂ) * I) - w) ∂(ρ : Measure _)) =
      (c : ℂ) * ∫ θ : Set.Icc (0 : ℝ) (2 * π), K θ ∂(ρ : Measure _) := by
    rw [show I * (((g 0).re : ℂ) * ∫ θ : Set.Icc (0 : ℝ) (2 * π),
        (Complex.exp ((θ.val : ℂ) * I) + w) /
          (Complex.exp ((θ.val : ℂ) * I) - w) ∂(ρ : Measure _)) =
        (c : ℂ) * (I * ∫ θ : Set.Icc (0 : ℝ) (2 * π),
          (Complex.exp ((θ.val : ℂ) * I) + w) /
            (Complex.exp ((θ.val : ℂ) * I) - w) ∂(ρ : Measure _))
        by dsimp [c]; ring]
    rw [← integral_const_mul]
  rw [hmul_int, ← setIntegral_univ, huniv_eq,
    setIntegral_union hdisj hU_meas hK_int.integrableOn hK_int.integrableOn, mul_add]
  have hB_term : (c : ℂ) * ∫ θ in B, K θ ∂(ρ : Measure _) = (b : ℂ) * z := by
    rw [setIntegral_congr_fun hB_meas hK_on_B, setIntegral_const, Complex.real_smul]
    dsimp [b]
    rw [measureReal_def]
    push_cast; ring
  have hU_term : (c : ℂ) * ∫ θ in U, K θ ∂(ρ : Measure _) =
      ∫ y : ℝ, (1 + z * (y : ℂ)) / ((y : ℂ) - z) ∂μ := by
    have hmeas_ker : Measurable (fun y : ℝ ↦ (1 + z * (y : ℂ)) / ((y : ℂ) - z)) :=
      (measurable_const.add (measurable_const.mul Complex.continuous_ofReal.measurable)).div
        (Complex.continuous_ofReal.measurable.sub measurable_const)
    rw [integral_map hψ_meas.aemeasurable hmeas_ker.aestronglyMeasurable]
    change (c : ℂ) * ∫ θ in U, K θ ∂(ρ : Measure _) =
      ∫ θ in U, (1 + z * (ψ θ : ℂ)) / ((ψ θ : ℂ) - z) ∂(ENNReal.ofReal c • (ρ : Measure _))
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc_nonneg,
      Complex.real_smul, setIntegral_congr_fun hU_meas hK_on_U]
  rw [hB_term, hU_term]
  push_cast; ring

end NevanlinnaUpperHalfPlane

end Matrix
